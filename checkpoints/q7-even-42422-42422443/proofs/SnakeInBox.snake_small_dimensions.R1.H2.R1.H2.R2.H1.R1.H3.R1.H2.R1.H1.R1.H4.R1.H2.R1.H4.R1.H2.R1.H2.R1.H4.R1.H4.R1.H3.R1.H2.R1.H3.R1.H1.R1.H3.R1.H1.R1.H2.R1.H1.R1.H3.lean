import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s19801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755296490520604) (lf 57349) (lf 57349)) (node (lf 1089973376620322962) (lf 1004393986301149204) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1135030266232520860) (lf 990873288056635412) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3424537)) (node (node (lf 2885787659) (lf 1135009369000722472) (lf 2885787659) (lf 2885787659)) (node (lf 68723570810909) (lf 122607492759602) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 7969939293626715226162) (lf 15503777959) (lf 15503777959)) (lf 3277145)) (node (node (lf 1677910035) (lf 9298167921729048674362) (lf 1677910035) (lf 1677910035)) (node (lf 128107668906121) (lf 127558314950736) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443662515) (lf 1099005860212736104) (lf 16443662515) (lf 16443662515)) (lf 702640708586242064)) (node (node (lf 2214830105) (lf 8855419053356566134862) (lf 2214830105) (lf 2214830105)) (node (lf 1089990970752647314) (lf 1098953083654209544) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141304224719069) (lf 13422100504))) (node (node (node (lf 1089541) (lf 819740902141902876) (lf 1089541) (lf 1089541)) (node (lf 134152566751380) (lf 1098983322371915796) (lf 134152566751380) (lf 134152566751380)) (node (lf 106390194929471083827036192) (lf 1044926379994873894) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3457327)) (node (node (lf 11745222795) (lf 13691191336) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 127558314950716) (lf 565315) (lf 565315)) (node (lf 131957033566408) (lf 118753162035260) (lf 131957033566408) (lf 131957033566408)) (lf 3309923)) (node (node (lf 1946378259) (lf 131955087179888) (lf 1946378259) (lf 1946378259)) (node (lf 129207314784459) (lf 1044957723592818776) (lf 129207314784459) (lf 129207314784459)) (lf 1135041812513980596) (lf 837748699420753936)) (node (node (lf 15302295684) (lf 8265123247394833252438) (lf 15302295684) (lf 15302295684)) (node (lf 9076798002144061472918) (lf 91264834125836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056383) (lf 112162400288792))) (node (node (node (lf 4764852231) (lf 7896134290838605381660) (lf 4764852231) (lf 4764852231)) (node (lf 8120623145) (lf 1004423674323501094) (lf 8120623145) (lf 8120623145)) (node (lf 1990885) (lf 1044926380263669798) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 1204243) (lf 138546787581992) (lf 1204243) (lf 1204243)) (node (lf 1026932878649893058) (lf 122608700719172) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1639378441600868452) (lf 1044942872669454404) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3457393)) (node (node (lf 18143888187405) (lf 1008926176720978010) (lf 18143888187405) (lf 18143888187405)) (node (lf 43435743043599) (lf 134148204101727) (lf 43435743043599) (lf 43435743043599)) (lf 8121147497) (lf 1008916277358231568)) (node (node (lf 57727112241161) (lf 1004413776705437704) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278171) (lf 115454224498700) (lf 51133398278171) (lf 51133398278171)) (lf 17248952545) (lf 117661166649368))) (node (node (node (lf 13745036271621) (lf 11677319208) (lf 13745036271621) (lf 13745036271621)) (node (lf 67623924949035) (lf 122610042732586) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547845) (lf 1044953867785797674) (lf 16443547845) (lf 16443547845)) (lf 3260747)) (node (node (lf 7748434236364146507923) (lf 9298023804341949300790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 118210990497927) (lf 122609103142986) (lf 118210990497927) (lf 118210990497927)) (node (lf 70926084186217) (lf 1098989367538090058) (lf 70926084186217) (lf 70926084186217)) (lf 3408255)) (node (node (lf 1319067) (lf 117661435363414) (lf 1319067) (lf 1319067)) (node (lf 1513271052884099088) (lf 9002758780282980319240) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846315707) (lf 9298122862643030704144)) (node (node (lf 1974417) (lf 122609103093772) (lf 1974417) (lf 1974417)) (node (lf 68725718605853) (lf 9002758786880050085908) (lf 68725718605853) (lf 68725718605853)) (lf 3293449) (lf 14630469656)))) (node (node (node (node (lf 548869) (lf 10469310492) (lf 548869) (lf 548869)) (node (lf 7852171315) (lf 882810540257738772) (lf 7852171315) (lf 7852171315)) (node (lf 794719) (lf 8117540251321749930004) (lf 794719) (lf 794719)) (lf 3408159)) (node (node (lf 13624369291) (lf 1008911876090232872) (lf 13624369291) (lf 13624369291)) (node (lf 1564735) (lf 107764957872188) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 1098976173398786098) (lf 66528037642281) (lf 66528037642281)) (lf 3244381)) (node (node (lf 12282159251) (lf 963882483328925760) (lf 12282159251) (lf 12282159251)) (node (lf 8560262138234951729288) (lf 134148203995216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846315699) (lf 1008885487810838544)) (node (node (lf 4362346513) (lf 123159664394326) (lf 4362346513) (lf 4362346513)) (node (lf 65426781003847) (lf 1044909887320621064) (lf 65426781003847) (lf 65426781003847)) (lf 140754468946140) (lf 123151745089560))) (node (node (node (lf 1409392645) (lf 102265050841116) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418983) (lf 122606686912550) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 891803991053746214) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195187)) (node (node (lf 13892968591) (lf 113257751363624) (lf 13892968591) (lf 13892968591)) (node (lf 1614019) (lf 1004411581708681284) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 134148203872316) (lf 7315742763) (lf 7315742763)) (lf 3228009)) (node (node (lf 6107389979) (lf 1008919579651211342) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478226456770) (lf 1098997069152944216) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 138554908639412) (lf 9664004112)) (node (node (lf 56628003266567) (lf 9298167937122211463254) (lf 56628003266567) (lf 56628003266567)) (node (lf 53332287348761) (lf 127550328487948) (lf 53332287348761) (lf 53332287348761)) (lf 1958111) (lf 1080963973643681816))) (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (node (lf 8120705077) (lf 1098983323579875366) (lf 8120705077) (lf 8120705077)) (node (lf 1990851) (lf 1098976173398310954) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 3422740499) (lf 1008901982096457774) (lf 3422740499) (lf 3422740499)) (node (lf 1026932878448541828) (lf 1004413780866187334) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449731119) (lf 9002983993249698086980) (lf 7449731119) (lf 7449731119)) (lf 3178869)) (node (node (lf 51131384569877) (lf 123158725066848) (lf 51131384569877) (lf 51131384569877)) (node (lf 131405532717255) (lf 74772159496200) (lf 131405532717255) (lf 131405532717255)) (lf 8121131097) (lf 13691387920)) (node (node (lf 1433647) (lf 1004421473286946824) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 7248412684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075) (lf 13422755864))) (node (node (node (lf 9740061028098481635332) (lf 12080021544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 137451705688242) (lf 134155384815658) (lf 137451705688242) (lf 137451705688242)) (node (lf 7986815079) (lf 97861904072754) (lf 7986815079) (lf 7986815079)) (lf 3490127)) (node (node (lf 10182836929063844724740) (lf 8265123229802647207990) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7896134315035445444742) (lf 1044946171204460618) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194345) (lf 118754504278096) (lf 16175194345) (lf 16175194345)) (lf 2684641304)) (node (node (lf 1826977) (lf 131955086524528) (lf 1826977) (lf 1826977)) (node (lf 63228026183699) (lf 801715504489578504) (lf 63228026183699) (lf 63228026183699)) (lf 2072701) (lf 85764591550488)) (node (node (lf 92487031319406406334308386) (lf 122609640030220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12839492374438441861148) (lf 882786895388966932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3244301) (lf 16912449560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134992876326158364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094074901) (lf 81370236452884) (lf 4094074901) (lf 4094074901)) (node (lf 1843423) (lf 91264834158630) (lf 1843423) (lf 1843423)) (lf 3162407)) (node (node (lf 1206980094371930122) (lf 113263120072744) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1581247) (lf 122609103093820) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028456) (lf 909835981346619452) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375457)) (node (node (lf 14429905047) (lf 119859653066816) (lf 14429905047) (lf 14429905047)) (node (lf 58829979639883) (lf 1004423677276291154) (lf 58829979639883) (lf 58829979639883)) (lf 112434676557187077582389300) (lf 6862891436130552741904)) (node (node (lf 15100813457) (lf 14630715482) (lf 15100813457) (lf 15100813457)) (node (lf 119311441748167) (lf 8560280116893024223240) (lf 119311441748167) (lf 119311441748167)) (lf 2105595) (lf 11677319192))) (node (node (node (lf 1122437) (lf 105563585773596) (lf 1122437) (lf 1122437)) (node (lf 1107989974220062870) (lf 122606687060006) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876647) (lf 990883183661285414) (lf 876647) (lf 876647)) (lf 3326259)) (node (node (lf 44531361898509) (lf 16107044904) (lf 44531361898509) (lf 44531361898509)) (node (lf 1613893) (lf 945863686705791044) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 118754504278076) (lf 16846250187) (lf 16846250187)) (lf 3178861)) (node (node (lf 14698127515) (lf 15034024032) (lf 14698127515) (lf 14698127515)) (node (lf 120960038027460) (lf 1044957723861254236) (lf 120960038027460) (lf 120960038027460)) (lf 7986667575) (lf 1134986279256391696)) (node (node (lf 100617059360903) (lf 122605479125012) (lf 100617059360903) (lf 100617059360903)) (node (lf 1549291054346977304) (lf 5369200652) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 8658067569) (lf 1135009369000722456))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 4362412057) (lf 107764957872170) (lf 4362412057) (lf 4362412057)) (node (lf 7852597349) (lf 120952453562410) (lf 7852597349) (lf 7852597349)) (lf 3211591)) (node (node (lf 5570453523) (lf 900822192135553076) (lf 5570453523) (lf 5570453523)) (node (lf 12027736550504854511682) (lf 1004421477447696454) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943823) (lf 972886377069412422) (lf 16040943823) (lf 16040943823)) (lf 3342709)) (node (node (lf 121506840682645) (lf 1080977173957705806) (lf 121506840682645) (lf 121506840682645)) (node (lf 1071978770998050958) (lf 666607517010395144) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615675) (lf 113259361976336)) (node (node (lf 11142328850567594819598) (lf 105013292728332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733373595) (lf 1044953867785797644) (lf 121510733373595) (lf 121510733373595)) (lf 3285391) (lf 123158993305624))) (node (node (node (lf 79174032212100) (lf 112162400288808) (lf 79174032212100) (lf 79174032212100)) (node (lf 35738222026781) (lf 1004411580500721714) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 1098976173398392882) (lf 16040927463) (lf 16040927463)) (lf 3244369)) (node (node (lf 99516339626117) (lf 900825491073138746) (lf 99516339626117) (lf 99516339626117)) (node (lf 128106595147973) (lf 1098989367538212938) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679251) (lf 127550597431376) (lf 7852679251) (lf 7852679251)) (lf 102259078152232)) (node (node (lf 1826971) (lf 131955220676686) (lf 1826971) (lf 1826971)) (node (lf 12470512453668770955282) (lf 891787497708158984) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 70926889558109) (lf 864776894657298456)) (node (node (lf 100617462112403) (lf 127558314950668) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103053766861) (lf 1044916484390223892) (lf 139103053766861) (lf 139103053766861)) (lf 3375377) (lf 117655797940248)))) (node (node (node (node (lf 1138823) (lf 900818891990007836) (lf 1138823) (lf 1138823)) (node (lf 12148170901) (lf 1004421474092253204) (lf 12148170901) (lf 12148170901)) (node (lf 1843297) (lf 9002812839971183280166) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 5301739535) (lf 13422755880) (lf 5301739535) (lf 5301739535)) (node (lf 1581121) (lf 122609640030268) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 111056043720764) (lf 131957033582820) (lf 131957033582820)) (lf 3539297)) (node (node (lf 48929945329673) (lf 113263389507662) (lf 48929945329673) (lf 48929945329673)) (node (lf 12175328519691862294538) (lf 122609640243282) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13724936103172250566708) (lf 8855139796094808195088)) (node (node (lf 352291) (lf 138553498501216) (lf 352291) (lf 352291)) (node (lf 135804116066455) (lf 81369229328396) (lf 135804116066455) (lf 135804116066455)) (lf 2105535) (lf 109963242799128))) (node (node (node (lf 1613957) (lf 981894680399265820) (lf 1613957) (lf 1613957)) (node (lf 4362526761) (lf 1004413778718703654) (lf 4362526761) (lf 4362526761)) (node (lf 942115) (lf 8560262118987189125158) (lf 942115) (lf 942115)) (lf 3506491)) (node (node (lf 10035389081661512728584) (lf 1080987063388209192) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1459221259480481796) (lf 1044942872669577284) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 1099005860212703292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309933)) (node (node (lf 14698373275) (lf 981902379933450326) (lf 14698373275) (lf 14698373275)) (node (lf 14765629636) (lf 127550597431391) (lf 14765629636) (lf 14765629636)) (lf 16577781943) (lf 9298023783451228373008)) (node (node (lf 126455515504774) (lf 1004384089891045384) (lf 126455515504774) (lf 126455515504774)) (node (lf 15034163414) (lf 108857020432396) (lf 15034163414) (lf 15034163414)) (lf 8657969249) (lf 105561169854488))) (node (node (node (lf 13356032135) (lf 8855446047466539712540) (lf 13356032135) (lf 13356032135)) (node (lf 11511308763640348606488) (lf 6375997482) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 7852564549) (lf 118753162035242) (lf 7852564549) (lf 7852564549)) (lf 3342663)) (node (node (lf 14161191059) (lf 12080578612) (lf 14161191059) (lf 14161191059)) (node (lf 118211393167559) (lf 122608834936902) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 9002983994349209714758) (lf 16040714415) (lf 16040714415)) (lf 3219847)) (node (node (lf 120956816408724) (lf 15034056800) (lf 120956816408724) (lf 120956816408724)) (node (lf 62127843434513) (lf 747672308961034248) (lf 62127843434513) (lf 62127843434513)) (lf 16980599019) (lf 123154966773776)) (node (node (lf 1433745) (lf 122607492284428) (lf 1433745) (lf 1433745)) (node (lf 9224371956382669815962) (lf 1099005860212703244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761) (lf 1008919572671741976))) (node (node (node (lf 109960827576454) (lf 1135007169977434152) (lf 109960827576454) (lf 109960827576454)) (node (lf 68723570860061) (lf 972882534818578482) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 972875381953134642) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 98966046916740) (lf 112162669264954) (lf 98966046916740) (lf 98966046916740)) (node (lf 128106595147913) (lf 122610042732624) (lf 128106595147913) (lf 128106595147913)) (node (lf 7718199347) (lf 9003002018643323879512) (lf 7718199347) (lf 7718199347)) (lf 123151745089571)) (node (node (lf 1564815) (lf 8265105228598277226574) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 972852292208787464) (lf 133605092909203) (lf 133605092909203)) (lf 68727329366077) (lf 1134992876326060056)) (node (node (lf 837769598330101906) (lf 134153237331980) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139103322218653) (lf 9002893894868871446548) (lf 139103322218653) (lf 139103322218653)) (lf 3178773) (lf 123153356161048))))) (node (node (node (node (node (lf 90117) (lf 864776894657396764) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 122605478952980) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811278492) (lf 1044916484390387732) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3391773)) (node (node (lf 5033271307) (lf 112163071459368) (lf 5033271307) (lf 5033271307)) (node (lf 11658630518499585720348) (lf 1098983324385181746) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9076870068535266164902) (lf 8117540267814424346674) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067)) (node (node (lf 1677910023) (lf 112163609378880) (lf 1677910023) (lf 1677910023)) (node (lf 1044953874296258756) (lf 7248535632) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577880275) (lf 819734300642705424)) (node (node (lf 2214830097) (lf 1008919574282502222) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 945830694042075144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153060609606975708) (lf 13690535960))) (node (node (node (lf 872488965) (lf 9297978754052024352796) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 1098959680724262932) (lf 1499191) (lf 1499191)) (node (lf 141302345474265) (lf 91266713354278) (lf 141302345474265) (lf 141302345474265)) (lf 3506479)) (node (node (lf 13892706443) (lf 13825065000) (lf 13892706443) (lf 13892706443)) (node (lf 581699) (lf 14966161468) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 120952453726268) (lf 1925227) (lf 1925227)) (lf 3342691)) (node (node (lf 3959660571) (lf 13691846776) (lf 3959660571) (lf 3959660571)) (node (lf 120410282221707) (lf 118760074477656) (lf 120410282221707) (lf 120410282221707)) (lf 138554908754100) (lf 109960826781712)) (node (node (lf 1368103) (lf 8855419057754612645974) (lf 1368103) (lf 1368103)) (node (lf 9076798001593970114710) (lf 1044926379994693644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023663) (lf 12214255640))) (node (node (node (lf 2617434119) (lf 8265069172313467502620) (lf 2617434119) (lf 2617434119)) (node (lf 8120623129) (lf 1044940128051331110) (lf 8120623129) (lf 8120623129)) (node (lf 1925351) (lf 9003056034351061729318) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 1543675923) (lf 6863008546213539004462) (lf 1543675923) (lf 1543675923)) (node (lf 918844288368394372) (lf 1098986074036666436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211023) (lf 107759387934788) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 51129505521677) (lf 1080983770759037018) (lf 51129505521677) (lf 51129505521677)) (node (lf 100949364644900102929465358) (lf 134155384815724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 70926621122665) (lf 1080973871396290576)) (node (node (lf 7046766601) (lf 74773166686216) (lf 7046766601) (lf 7046766601)) (node (lf 67626206978123) (lf 118753162035212) (lf 67626206978123) (lf 67626206978123)) (lf 17248821441) (lf 119860189937688))) (node (node (node (lf 22541666230281) (lf 819754091852234792) (lf 22541666230281) (lf 22541666230281)) (node (lf 94905178124558541550665754) (lf 122610311200810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2007269) (lf 1098997064119549994) (lf 2007269) (lf 2007269)) (lf 3293515)) (node (node (lf 1220629) (lf 109963377573942) (lf 1220629) (lf 1220629)) (node (lf 127008023109831) (lf 1004418179181199434) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722695761) (lf 972892974139195472) (lf 62129722695761) (lf 62129722695761)) (lf 3473791)) (node (node (lf 1319063) (lf 119860458618970) (lf 1319063) (lf 1319063)) (node (lf 63228026216531) (lf 74770817564680) (lf 63228026216531) (lf 63228026216531)) (lf 16846250203) (lf 8855419019271705673744)) (node (node (lf 131954281660560) (lf 6375997452) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725987057693) (lf 81367887331348) (lf 68725987057693) (lf 68725987057693)) (lf 3326217) (lf 15033171992)))) (node (node (node (node (lf 155655) (lf 1008892084880736284) (lf 155655) (lf 155655)) (node (lf 33538661834773) (lf 1004410478975811604) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 9002983966861419020308) (lf 778331) (lf 778331)) (lf 3440927)) (node (node (lf 111061010333835) (lf 105561169854504) (lf 111061010333835) (lf 111061010333835)) (node (lf 516155) (lf 107758515421244) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 107757508788284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277149)) (node (node (lf 14429642899) (lf 112163071918144) (lf 14429642899) (lf 14429642899)) (node (lf 1044953874296258696) (lf 134155384815696) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16309182643) (lf 1080943082922508304)) (node (node (lf 6509830161) (lf 131955757547606) (lf 6509830161) (lf 6509830161)) (node (lf 47834326425623) (lf 74774039101448) (lf 47834326425623) (lf 47834326425623)) (lf 139105000128732) (lf 8053391384))) (node (node (node (lf 4630618117) (lf 837755300651417628) (lf 4630618117) (lf 4630618117)) (node (lf 855784546461073558) (lf 860285396503117862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1153045214564909216) (lf 7969885243834116915238) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227955)) (node (node (lf 7600842263877932630150) (lf 14362001448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1630403) (lf 1004413780731969604) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 1044950569250865212) (lf 7449960523) (lf 7449960523)) (lf 3260777)) (node (node (lf 10537361555) (lf 1080977173689270350) (lf 10537361555) (lf 10537361555)) (node (lf 8043708269824413548682) (lf 1098997064119607384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147507) (lf 1008885487810969616)) (node (node (lf 56628540137479) (lf 1080981566367072342) (lf 56628540137479) (lf 56628540137479)) (node (lf 66526426882073) (lf 97861903990796) (lf 66526426882073) (lf 66526426882073)) (lf 1958079) (lf 100063611633688))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 3557105689) (lf 1098969576328912934) (lf 3557105689) (lf 3557105689)) (node (lf 1089999768121016514) (lf 111055640952874) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293509)) (node (node (lf 5570224147) (lf 6863008549512073887796) (lf 5570224147) (lf 5570224147)) (node (lf 1630279) (lf 108858027147334) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 1044942872938086468) (lf 16175194347) (lf 16175194347)) (lf 3195253)) (node (node (lf 51131384569869) (lf 13826097230) (lf 51131384569869) (lf 51131384569869)) (node (lf 113813078204559) (lf 990866690986311688) (lf 113813078204559) (lf 113813078204559)) (lf 8658034793) (lf 1008918476381487120)) (node (node (lf 25841409253391) (lf 1044957718224109576) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 134148203872268) (lf 121510733439179) (lf 121510733439179)) (lf 3195139) (lf 113263388508184))) (node (node (node (lf 9740061028098951421958) (lf 837769590141796392) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1126004372998078618) (lf 122607492366386) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274567) (lf 972875381952970802) (lf 7047274567) (lf 7047274567)) (lf 3539279)) (node (node (lf 10182836931262867980292) (lf 1008906380142968886) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486430125394151096454) (lf 1044957722653294666) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248952553) (lf 1098997064119550032) (lf 17248952553) (lf 17248952553)) (lf 100059182333987)) (node (node (lf 1269911) (lf 117661569302606) (lf 1269911) (lf 1269911)) (node (lf 12470512453668972421186) (lf 801715505831755784) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 68727732084845) (lf 783712100156669976)) (node (node (lf 92487031301390908245950482) (lf 118760074313740) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567320846489067548) (lf 891794094777925652) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3260685) (lf 981902372551442456)))) (node (node (node (node (lf 1106053) (lf 783712105122873372) (lf 1106053) (lf 1106053)) (node (lf 7852236853) (lf 122605479264276) (lf 7852236853) (lf 7852236853)) (node (lf 1827035) (lf 1044926379994726438) (lf 1827035) (lf 1827035)) (lf 3211559)) (node (node (lf 1206980094170578948) (lf 1638440) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564859) (lf 5369225276) (lf 1564859) (lf 1564859)) (node (lf 132506789404873) (lf 108857020432444) (lf 132506789404873) (lf 132506789404873)) (lf 3473761)) (node (node (lf 963870385950048390) (lf 12885884992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175328519692063694914) (lf 1044950569250971730) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 13724936103172250681396) (lf 7084252365015470014480)) (node (node (lf 15101075617) (lf 138553095848026) (lf 15101075617) (lf 15101075617)) (node (lf 135804250415303) (lf 1044909887589253128) (lf 135804250415303) (lf 135804250415303)) (lf 2105591) (lf 95665565057048))) (node (node (node (lf 13221568645) (lf 864776898415689756) (lf 13221568645) (lf 13221568645)) (node (lf 3691421737) (lf 882810541465698342) (lf 3691421737) (lf 3691421737)) (node (lf 942183) (lf 1044926379995037734) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 18143082815497) (lf 983080) (lf 18143082815497) (lf 18143082815497)) (node (lf 178127595151426) (lf 1004418178778546244) (lf 178127595151426) (lf 178127595151426)) (node (lf 137454927306954) (lf 1098997064119550012) (lf 137454927306954) (lf 137454927306954)) (lf 3195245)) (node (node (lf 12550627475) (lf 16107765872) (lf 12550627475) (lf 12550627475)) (node (lf 120960038027460) (lf 122610311331932) (lf 120960038027460) (lf 120960038027460)) (lf 16577880279) (lf 819734305072136208)) (node (node (lf 127005875298439) (lf 107764958093380) (lf 127005875298439) (lf 127005875298439)) (node (lf 123709622509769) (lf 118753161871372) (lf 123709622509769) (lf 123709622509769)) (lf 8658067553) (lf 112163071459352))) (node (node (node (lf 13355835527) (lf 8265105201110486532124) (lf 13355835527) (lf 13355835527)) (node (lf 8120705065) (lf 122608700391466) (lf 8120705065) (lf 8120705065)) (node (lf 7047258181) (lf 127550328635434) (lf 7047258181) (lf 7047258181)) (lf 3227975)) (node (node (lf 10134659219) (lf 9297996781644673400884) (lf 10134659219) (lf 10134659219)) (node (lf 12027664488512300269574) (lf 1004423676470984774) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 108858899562566) (lf 16040943791) (lf 16040943791)) (lf 3252619)) (node (node (lf 87971467575444) (lf 113263388852302) (lf 87971467575444) (lf 87971467575444)) (node (lf 1071978770998018190) (lf 8117233999950018412552) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8255266907) (lf 8043708236831480463376)) (node (node (lf 11745419407) (lf 122605478772748) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855819) (lf 1098997064119549964) (lf 138003407855819) (lf 138003407855819)) (lf 3293443) (lf 13691191320))) (node (node (node (lf 900799099506311300) (lf 12214255656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 68723839311931) (lf 97862910869554) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 882803388868755506) (lf 16577798375) (lf 16577798375)) (lf 3342673)) (node (node (lf 810733704834072708) (lf 105565599039546) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 110514274869385) (lf 1099000918181838922) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679219) (lf 1099005860212703312) (lf 7852679219) (lf 7852679219)) (lf 113254932480035)) (node (node (lf 1237135) (lf 13825409102) (lf 1237135) (lf 1237135)) (node (lf 102158438020456222074355730) (lf 909801896486076424) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 70926889492573) (lf 10469212184)) (node (node (lf 133602945179827) (lf 12818677772) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733389981) (lf 81371108704276) (lf 121510733389981) (lf 121510733389981)) (lf 3457297) (lf 1008926169741606936)))) (node (node (node (node (lf 1204359) (lf 9297969746852769595420) (lf 1204359) (lf 1204359)) (node (lf 16443154611) (lf 1004423673115541524) (lf 16443154611) (lf 16443154611)) (node (lf 53332555800657) (lf 891803990382575654) (lf 53332555800657) (lf 53332555800657)) (lf 3260715)) (node (node (lf 5301723147) (lf 1671208) (lf 5301723147) (lf 5301723147)) (node (lf 4362575905) (lf 118760074313788) (lf 4362575905) (lf 4362575905)) (node (lf 1080992019110461640) (lf 972888576092618812) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162467)) (node (node (lf 5972893717) (lf 1671368) (lf 5972893717) (lf 5972893717)) (node (lf 120410416455883) (lf 1098993765584724050) (lf 120410416455883) (lf 120410416455883)) (lf 139104664576181) (lf 702640714760290320)) (node (node (lf 417827) (lf 16107110512) (lf 417827) (lf 417827)) (node (lf 9076798002144061571270) (lf 972858889278226444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056439) (lf 12080021528))) (node (node (node (lf 1105927) (lf 1008916278163537948) (lf 1105927) (lf 1105927)) (node (lf 4362526745) (lf 122606687223846) (lf 4362526745) (lf 4362526745)) (node (lf 106994141370981130044981282) (lf 972868786225610790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178813)) (node (node (lf 9731956873) (lf 123153356161064) (lf 9731956873) (lf 9731956873)) (node (lf 1459221259480481796) (lf 1044957722250641476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 134148204101692) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342701)) (node (node (lf 1286173) (lf 1008923977697722454) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 127558314983528) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 112163608985616)) (node (node (lf 126456052375686) (lf 1004393985495842824) (lf 126456052375686) (lf 126456052375686)) (node (lf 15034163400) (lf 1044943972181000204) (lf 15034163400) (lf 15034163400)) (lf 17249050865) (lf 1135012667535654936))) (node (node (node (lf 7305658333200028598407) (lf 1008892086491807772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11511308769137906745368) (lf 14965932074) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 16443580645) (lf 127550328799274) (lf 16443580645) (lf 16443580645)) (lf 3162443)) (node (node (lf 12013723795) (lf 7084387493895012302902) (lf 12013723795) (lf 12013723795)) (node (lf 127007486189767) (lf 1098987168514957382) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855513644349823500462) (lf 1098987168515063878) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479)) (node (node (lf 120957017759892) (lf 16107798640) (lf 120957017759892) (lf 120957017759892)) (node (lf 62128917192721) (lf 747672310303211528) (lf 62128917192721) (lf 62128917192721)) (lf 16980599003) (lf 131951059927056)) (node (node (lf 1974447) (lf 12818284556) (lf 1974447) (lf 1974447)) (node (lf 1810525) (lf 134148204101644) (lf 1810525) (lf 1810525)) (lf 3211529) (lf 1080977167783411736))) (node (node (node (lf 109960827576452) (lf 864793387331960872) (lf 109960827576452) (lf 109960827576452)) (node (lf 35738221977629) (lf 1004421476105519154) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 1044932977064804402) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 810733704834072708) (lf 138550948364346) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 128107668906181) (lf 120952655151184) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577896691) (lf 1044953868054364248) (lf 16577896691) (lf 16577896691)) (lf 1671203)) (node (node (lf 1826959) (lf 8855401038958056620110) (lf 1826959) (lf 1826959)) (node (lf 1089990970954113218) (lf 990866690986704904) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727329235005) (lf 98959536488472)) (node (node (lf 1089973376620331187) (lf 134148203995148) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 139103053652125) (lf 9002902902068126203924) (lf 139103053652125) (lf 139103053652125)) (lf 3277077) (lf 131949449314328))))) (node (node (node (node (node (lf 155653) (lf 109961632088092) (lf 155653) (lf 155653)) (node (lf 4094074931) (lf 1004400583371014164) (lf 4094074931) (lf 4094074931)) (node (lf 1135030266232406172) (lf 81371108868116) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3522845)) (node (node (lf 2885902347) (lf 927847081589604392) (lf 2885902347) (lf 2885902347)) (node (lf 11658900736126696767540) (lf 1098976173398679602) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1908841) (lf 9002983983354093436978) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 3691192343) (lf 13423345728) (lf 3691192343) (lf 3691192343)) (node (lf 972888033719779464) (lf 14966161488) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577880243) (lf 927820693310210064)) (node (node (lf 2214797329) (lf 1080977168320561230) (lf 2214797329) (lf 2214797329)) (node (lf 1761367) (lf 972852292208951304) (lf 1761367) (lf 1761367)) (lf 140754468946164) (lf 113254932480024))) (node (node (node (lf 1409359877) (lf 7084387479601361141788) (lf 1409359877) (lf 1409359877)) (node (lf 3691405351) (lf 1099000914557960212) (lf 3691405351) (lf 3691405351)) (node (lf 1153045214564942040) (lf 1098969576328626214) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522863)) (node (node (lf 11745222791) (lf 1008919572671741992) (lf 11745222791) (lf 11745222791)) (node (lf 614467) (lf 134148203995196) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 127550328799292) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 3959644179) (lf 13826064462) (lf 3959644179) (lf 3959644179)) (node (lf 129206375243915) (lf 118754504335448) (lf 129206375243915) (lf 129206375243915)) (lf 134706416615604) (lf 112159850037264)) (node (node (lf 30239724216359) (lf 981902374564741206) (lf 30239724216359) (lf 30239724216359)) (node (lf 1777753) (lf 1098969576328445964) (lf 1777753) (lf 1777753)) (lf 2023647) (lf 963870381587218456))) (node (node (node (lf 4764917767) (lf 8855364982673246896156) (lf 4764917767) (lf 4764917767)) (node (lf 4362510377) (lf 105014501408806) (lf 4362510377) (lf 4362510377)) (node (lf 1990887) (lf 1098969576329019430) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 3422724115) (lf 7084387489496965791790) (lf 3422724115) (lf 3422724115)) (node (lf 8412634141899923931268) (lf 1098986069003329604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584210991) (lf 1098986069003206724) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 33537050976269) (lf 119860190183514) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364644900102929432590) (lf 666607512983797768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528306077785) (lf 109960827437072)) (node (node (lf 10994736874783047434250) (lf 122604673957896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961290) (lf 120952453726220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1157563658807279808) (lf 123158724870168))) (node (node (node (lf 9739988966106397196292) (lf 864790088797028392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550600218) (lf 14966161450) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876165) (lf 1099005860212703274) (lf 1876165) (lf 1876165)) (lf 3342667)) (node (node (lf 83417800140907063963435012) (lf 112162400829494) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 118211393151111) (lf 1004421477716131914) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323242064) (lf 115455969345616) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3506559)) (node (node (lf 1319055) (lf 1080987069562355808) (lf 1319055) (lf 1319055)) (node (lf 50033618214931) (lf 74772159741960) (lf 50033618214931) (lf 50033618214931)) (lf 16846250171) (lf 1008885489422041104)) (node (node (lf 1466419) (lf 14965932044) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067610) (lf 1098959680723828756) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3178765) (lf 16107044888)))) (node (node (node (node (lf 155659) (lf 1080949679992406044) (lf 155659) (lf 155659)) (node (lf 64325524299827) (lf 1004411578487455764) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 9003056024455457079316) (lf 778327) (lf 778327)) (lf 3490079)) (node (node (lf 9887580933094851559428) (lf 1135012667535654952) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516151) (lf 122608700391484) (lf 516151) (lf 516151)) (node (lf 13282160193960349040680) (lf 1044942872669356092) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293533)) (node (node (lf 12282159239) (lf 8855365002464456196160) (lf 12282159239) (lf 12282159239)) (node (lf 1044953874296242312) (lf 972892981051457618) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9224480056519836713138) (lf 79172890460176)) (node (node (lf 12953329821) (lf 14362280022) (lf 12953329821) (lf 12953329821)) (node (lf 103367511432038939215151174) (lf 1098953083654373384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140754468896988) (lf 138546786926616))) (node (node (node (lf 4630683653) (lf 9297996768450533867548) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974220161190) (lf 1004400584578973734) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 945847186716491814) (lf 876645) (lf 876645)) (lf 3277107)) (node (node (lf 1187857) (lf 14630469672) (lf 1187857) (lf 1187857)) (node (lf 1663171) (lf 107758515519556) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 990910671452045372) (lf 7181262891) (lf 7181262891)) (lf 3309929)) (node (node (lf 10537361547) (lf 14362935382) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478159274122) (lf 1099000919121363032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479) (lf 1080943082922639376)) (node (node (lf 88859811084653856798556166) (lf 1008926171352268890) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526963769369) (lf 1044932977064558604) (lf 66526963769369) (lf 66526963769369)) (lf 9445859000902036996286) (lf 1135007169977434136))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (node (lf 8120606761) (lf 1099000915765919782) (lf 8120606761) (lf 8120606761)) (node (lf 1876069) (lf 5369200682) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 3422773267) (lf 7084369478396991160372) (lf 3422773267) (lf 3422773267)) (node (lf 56630687948871) (lf 122608834707526) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 9003056050843736145988) (lf 16175194343) (lf 16175194343)) (lf 3277173)) (node (node (lf 85837127663781805736280084) (lf 981897982155374670) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1071978770998051014) (lf 1044909887320064008) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121032793) (lf 1080976070419546128)) (node (node (lf 61026049810471) (lf 122604674187272) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 1044950569250865164) (lf 138003542139091) (lf 138003542139091)) (lf 3219847) (lf 1671192))) (node (node (node (lf 9740061028098951421956) (lf 864791188308672552) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 137451705688218) (lf 882810542271004722) (lf 137451705688218) (lf 137451705688218)) (node (lf 7047274535) (lf 1044932977064640562) (lf 7047274535) (lf 7047274535)) (lf 3178833)) (node (node (lf 10182836931263069331460) (lf 1080963974181027894) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8486466157489704943750) (lf 111057922941002) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541480) (lf 120953527566416) (lf 140753663541480) (lf 140753663541480)) (lf 100060054863912)) (node (node (lf 1269903) (lf 119860592590926) (lf 1269903) (lf 1269903)) (node (lf 12470404365078690807826) (lf 9002812823478508863496) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 68727732019293) (lf 819740897712504856)) (node (node (lf 92487031319405306755432466) (lf 122610042732556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709890977997) (lf 81369229656084) (lf 123709890977997) (lf 123709890977997)) (lf 3293453) (lf 1008923970718318616)))) (node (node (node (node (lf 1138821) (lf 6862999529118679597084) (lf 1138821) (lf 1138821)) (node (lf 7852171285) (lf 1004418175557320724) (lf 7852171285) (lf 7852171285)) (node (lf 1827031) (lf 1098969576328478758) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 1206980094371930116) (lf 123158724870184) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1564855) (lf 6375997500) (lf 1564855) (lf 1564855)) (node (lf 132506789388489) (lf 972886377069330492) (lf 132506789388489) (lf 132506789388489)) (lf 3490145)) (node (node (lf 1677910025) (lf 138551351017536) (lf 1677910025) (lf 1677910025)) (node (lf 12175256455500754599946) (lf 1044957723190165586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13724918087124272316468) (lf 7600761199080276983824)) (node (node (lf 1008911880453062800) (lf 131956428636256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311441649815) (lf 9003056017858387312648) (lf 119311441649815) (lf 119311441649815)) (lf 2105583) (lf 819754091852234776))) (node (node (node (lf 1220741) (lf 9298023790048298139676) (lf 1220741) (lf 1220741)) (node (lf 3691421721) (lf 1004410480183771174) (lf 3691421721) (lf 3691421721)) (node (lf 942187) (lf 91266713518118) (lf 942187) (lf 942187)) (lf 3326265)) (node (node (lf 44531361882121) (lf 16912449576) (lf 44531361882121) (lf 44531361882121)) (node (lf 178125514752004) (lf 1004421477313478724) (lf 178125514752004) (lf 178125514752004)) (node (lf 68727060930667) (lf 1044956066809086012) (lf 68727060930667) (lf 68727060930667)) (lf 3244397)) (node (node (lf 14698111123) (lf 1638520) (lf 14698111123) (lf 14698111123)) (node (lf 13758972100) (lf 1098999263142862940) (lf 13758972100) (lf 13758972100)) (lf 16577880247) (lf 7084387473004291375120)) (node (node (lf 100067236438150) (lf 122609103093823) (lf 100067236438150) (lf 100067236438150)) (node (lf 123159866687688) (lf 127550328635404) (lf 123159866687688) (lf 123159866687688)) (lf 8658034801) (lf 927847081589604376))) (node (node (node (lf 11208417415) (lf 8265123215508996046876) (lf 11208417415) (lf 11208417415)) (node (lf 8120705049) (lf 122608834625578) (lf 8120705049) (lf 8120705049)) (node (lf 7852630117) (lf 134148203708458) (lf 7852630117) (lf 7852630117)) (lf 3260743)) (node (node (lf 10403094675) (lf 900825490670485556) (lf 10403094675) (lf 10403094675)) (node (lf 12027736546106338197510) (lf 1044957722384859206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 1098987168514834502) (lf 16040911055) (lf 16040911055)) (lf 3449251)) (node (node (lf 990879889489084564) (lf 14362968150) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 62128917192783) (lf 9002677715489687502856) (lf 62128917192783) (lf 62128917192783)) (lf 8255135803) (lf 927820696129224720)) (node (node (lf 1071961176664227982) (lf 105014500835340) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 1044956066809085964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163) (lf 13825064984))) (node (node (node (lf 900799099506311300) (lf 1008906378532012072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33539064504349) (lf 122607492530226) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257863) (lf 9002893911361545863218) (lf 15638257863) (lf 15638257863)) (lf 3162451)) (node (node (lf 85771907383428) (lf 9298023806540972556346) (lf 85771907383428) (lf 85771907383428)) (node (lf 128107668906183) (lf 115455096930384) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986896947) (lf 134148204101712) (lf 7986896947) (lf 7986896947)) (lf 327715)) (node (node (lf 1564823) (lf 138552290541646) (lf 1564823) (lf 1564823)) (node (lf 133605361377491) (lf 74772159889416) (lf 133605361377491) (lf 133605361377491)) (lf 70926889492541) (lf 1008892084880637976)) (node (node (lf 102816485367955) (lf 7248535564) (lf 102816485367955) (lf 102816485367955)) (node (lf 139103322218701) (lf 1098959680723976212) (lf 139103322218701) (lf 139103322218701)) (lf 3490065) (lf 119854821228568)))) (node (node (node (node (lf 1204363) (lf 6863008536317934354460) (lf 1204363) (lf 1204363)) (node (lf 134702322573461) (lf 1044957719029415956) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555735073) (lf 91264834306086) (lf 53332555735073) (lf 53332555735073)) (lf 3309867)) (node (node (lf 5301723143) (lf 123158993305640) (lf 5301723143) (lf 5301723143)) (node (lf 8657575997) (lf 122610042732604) (lf 8657575997) (lf 8657575997)) (node (lf 128108541542600) (lf 1044946171204288572) (lf 128108541542600) (lf 128108541542600)) (lf 3195235)) (node (node (lf 5972893705) (lf 119860459274330) (lf 5972893705) (lf 5972893705)) (node (lf 129206509478091) (lf 1099000918718709842) (lf 129206509478091) (lf 129206509478091)) (lf 139104664461493) (lf 9297861653864642740240)) (node (node (lf 1482885) (lf 138554572243056) (lf 1482885) (lf 1482885)) (node (lf 8191327264458147414166) (lf 1044916484389896204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056431) (lf 864791188308672536))) (node (node (node (lf 2617319431) (lf 13691486236) (lf 2617319431) (lf 2617319431)) (node (lf 8120705079) (lf 1004418176765280294) (lf 8120705079) (lf 8120705079)) (node (lf 1892581) (lf 9002983976757023670310) (lf 1892581) (lf 1892581)) (lf 3277117)) (node (node (lf 10805715081) (lf 1135030259721961512) (lf 10805715081) (lf 10805715081)) (node (lf 125907840344261) (lf 107764958199876) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441600868458) (lf 7969885260326791331908) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3285391)) (node (node (lf 15944730714125) (lf 117661166927958) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535523139655) (lf 1099005860212703327) (lf 44535523139655) (lf 44535523139655)) (lf 1112522164304265398) (lf 927851484065415184)) (node (node (lf 2751782921) (lf 74771019038728) (lf 2751782921) (lf 2751782921)) (node (lf 1794139) (lf 111056043720716) (lf 1794139) (lf 1794139)) (lf 17249050849) (lf 13691846680))) (node (node (node (lf 1122313) (lf 1080949680529866780) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 122609640030250) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 134148203872298) (lf 15638241477) (lf 15638241477)) (lf 3195211)) (node (node (lf 12013756563) (lf 9297996782744185028662) (lf 12013756563) (lf 12013756563)) (node (lf 113812943986823) (lf 1099000917913403462) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974385) (lf 972888576092667978) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 270351) (lf 1671288) (lf 270351) (lf 270351)) (node (lf 1513271053890756686) (lf 8117315064743311228936) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980598971) (lf 9664659472)) (node (node (lf 1581201) (lf 107764957872140) (lf 1581201) (lf 1581201)) (node (lf 68725987057755) (lf 747678906030800916) (lf 68725987057755) (lf 68725987057755)) (lf 3227913) (lf 113257751363608))) (node (node (node (lf 1138699) (lf 109963645501480) (lf 1138699) (lf 1138699)) (node (lf 68723839311925) (lf 1004423675128807474) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 97863783284786) (lf 16577781959) (lf 16577781959)) (lf 3490135)) (node (node (lf 98966516703364) (lf 981886981401952314) (lf 98966516703364) (lf 98966516703364)) (node (lf 119310502109321) (lf 122610311200848) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846332147) (lf 9003056061838852423768) (lf 16846332147) (lf 16846332147)) (lf 1671363)) (node (node (lf 8191210140627507527822) (lf 963883578008715342) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981902380672499858) (lf 1044909887320457224) (lf 981902380672499858) (lf 981902380672499858)) (lf 68726792364093) (lf 100059182333976)) (node (node (lf 1089971177462849682) (lf 134155384815628) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1135030266232520908) (lf 9002920916466635718676) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293461) (lf 138546787581976))))) (node (node (node (node (node (lf 286725) (lf 927827290380107804) (lf 286725) (lf 286725)) (node (lf 3557187605) (lf 122605479100436) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 1098959680724140052) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 5033517067) (lf 12885426216) (lf 5033517067) (lf 5033517067)) (node (lf 11658900734477227950108) (lf 1099000916571226162) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66528037642343) (lf 9003056040948131495986) (lf 66528037642343) (lf 66528037642343)) (lf 3490139)) (node (node (lf 5838921751) (lf 981894682815184960) (lf 5838921751) (lf 5838921751)) (node (lf 1044945627757707400) (lf 134148203872319) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16846315731) (lf 9663873040)) (node (node (lf 6509830169) (lf 119861129461846) (lf 6509830169) (lf 6509830169)) (node (lf 48934106587207) (lf 990866690986868744) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606975708) (lf 327704))) (node (node (node (lf 4630585349) (lf 900822190524940316) (lf 4630585349) (lf 4630585349)) (node (lf 30239992635415) (lf 105014500868134) (lf 30239992635415) (lf 30239992635415)) (node (lf 1013431976714764448) (lf 9002893904764476096550) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162419)) (node (node (lf 13892706439) (lf 1080977167783411752) (lf 13892706439) (lf 13892706439)) (node (lf 680003) (lf 134155384815676) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 7248412732) (lf 7315742795) (lf 7315742795)) (lf 3211625)) (node (node (lf 6107127827) (lf 981897981886939214) (lf 6107127827) (lf 6107127827)) (node (lf 129207314800843) (lf 122610042896472) (lf 129207314800843) (lf 129207314800843)) (lf 1135041812513980596) (lf 927820693310341136)) (node (node (lf 30239321546759) (lf 8855446079352376918102) (lf 30239321546759) (lf 30239321546759)) (node (lf 66526963769431) (lf 5369053196) (lf 66526963769431) (lf 66526963769431)) (lf 2023615) (lf 1008906378532012056))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (node (lf 4362510361) (lf 122606687453222) (lf 4362510361) (lf 4362510361)) (node (lf 1990891) (lf 97861903990826) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 5570207763) (lf 11677925422) (lf 5570207763) (lf 5570207763)) (node (lf 1026930679425286276) (lf 1099000917779185732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960527) (lf 8560262135479863541828) (lf 7449960527) (lf 7449960527)) (lf 3539313)) (node (node (lf 51129237020685) (lf 1080987069293920352) (lf 51129237020685) (lf 51129237020685)) (node (lf 100949364644899552838074382) (lf 74770817318920) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121131113) (lf 927853683088670736)) (node (node (lf 10994736881380117200906) (lf 1004418174752014344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961242) (lf 127550328799244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371) (lf 131954818023448))) (node (node (node (lf 9740061023700435124228) (lf 109963242799144) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 104466155454618) (lf 134148203995178) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 134148204101674) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 10182836931263069331474) (lf 12214796342) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8486466157489772093634) (lf 1004423676739420234) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323209296) (lf 1044953867785797712) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539327)) (node (node (lf 1564833) (lf 123158993502304) (lf 1564833) (lf 1564833)) (node (lf 63227757748243) (lf 1044909887320309768) (lf 63227757748243) (lf 63227757748243)) (lf 16846119099) (lf 1080943083460100112)) (node (node (lf 92484965266054652776169490) (lf 115461539381260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1567305453124927516) (lf 801722101559345172) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3195149) (lf 983064)))) (node (node (node (node (lf 286739) (lf 85769960357916) (lf 286739) (lf 286739)) (node (lf 64324987412501) (lf 1004413777510744084) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 1098959680724369428) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 1206973497100812292) (lf 13691846696) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 516143) (lf 122608834625596) (lf 516143) (lf 516143)) (node (lf 13282196222757368004648) (lf 107759387836476) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3318163)) (node (node (lf 14429642887) (lf 927847084408291392) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 1004421478253002834) (lf 1663051) (lf 1663051)) (lf 13724936103172250681444) (lf 702640709391581200)) (node (node (lf 15100813469) (lf 123159932829786) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038939215151126) (lf 972852293551194120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138689183988937637950) (lf 819750793317302296))) (node (node (node (lf 10000343173) (lf 900825489059872796) (lf 10000343173) (lf 10000343173)) (node (lf 1107989974220161174) (lf 105014501015590) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942181) (lf 972868784883367974) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 9346855575561) (lf 15033172008) (lf 9346855575561) (lf 9346855575561)) (node (lf 1728707) (lf 122608700489796) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1044953867785797692) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 12550643867) (lf 14631370842) (lf 12550643867) (lf 12550643867)) (node (lf 121509793849541) (lf 1044956066809110620) (lf 121509793849541) (lf 121509793849541)) (lf 8121147447) (lf 79172890591248)) (node (node (lf 88859811120682653817520134) (lf 1080987063925211232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1549304248956297302) (lf 1098976173398310924) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8658067577) (lf 864793387331960856))) (node (node (node (lf 13355786375) (lf 10469965852) (lf 13355786375) (lf 13355786375)) (node (lf 8120606745) (lf 122607492284458) (lf 8120606745) (lf 8120606745)) (node (lf 7315726437) (lf 118753161871402) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 5570256915) (lf 7084387492795500675124) (lf 5570256915) (lf 5570256915)) (node (lf 47834057990151) (lf 1004418178912763974) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194319) (lf 1098986069003436100) (lf 16175194319) (lf 16175194319)) (lf 3309941)) (node (node (lf 121506572230805) (lf 1008919579919646798) (lf 121506572230805) (lf 121506572230805)) (node (lf 999912930287337614) (lf 666607515668217864) (lf 999912930287337614) (lf 999912930287337614)) (lf 8389615707) (lf 112159850692624)) (node (node (lf 11142328850567594852366) (lf 1098953083654496264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139083) (lf 990910671452045324) (lf 138003542139083) (lf 138003542139083)) (lf 3260675) (lf 117661435084824))) (node (node (node (lf 110510650499207) (lf 109963377033256) (lf 110510650499207) (lf 110510650499207)) (node (lf 35738222026805) (lf 1004410480989077554) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 97863783120946) (lf 6912794663) (lf 6912794663)) (lf 3211601)) (node (node (lf 99516339626131) (lf 1135007169977974838) (lf 99516339626131) (lf 99516339626131)) (node (lf 119310502125765) (lf 122609103372362) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990771) (lf 1098999263142838352) (lf 1990771) (lf 1990771)) (lf 102258474024995)) (node (node (lf 1564827) (lf 123159127523406) (lf 1564827) (lf 1564827)) (node (lf 12470512451469747699730) (lf 882780298319200264) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 68727732019261) (lf 837755296490422296)) (node (node (lf 102816619602099) (lf 122610311200780) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103322218715) (lf 972858889278554132) (lf 139103322218715) (lf 139103322218715)) (lf 3326221) (lf 1080981565829988376)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 64325524299797) (lf 972882532805312532) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 801731998506172454) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 3154255887) (lf 131954818023464) (lf 3154255887) (lf 3154255887)) (node (lf 1564847) (lf 14965932092) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461640) (lf 1044943972181000252) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3514795)) (node (node (lf 1677893641) (lf 8043744292016778559552) (lf 1677893641) (lf 1677893641)) (node (lf 12175328513094792527882) (lf 115455969452114) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13724936101522781798452) (lf 8264843985735028801552)) (node (node (lf 319523) (lf 15033368672) (lf 319523) (lf 319523)) (node (lf 135804116164807) (lf 81367887151116) (lf 135804116164807) (lf 135804116164807)) (lf 2105567) (lf 864790088797028376))) (node (node (node (lf 13221666949) (lf 927851484870721564) (lf 13221666949) (lf 13221666949)) (node (lf 8120623157) (lf 1004411579695415334) (lf 8120623157) (lf 8120623157)) (node (lf 876579) (lf 1098969576328790054) (lf 876579) (lf 876579)) (lf 3473723)) (node (node (lf 10035389081661512728588) (lf 1008926169741606952) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1459221259480481796) (lf 1004423676336767044) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 127550597431356) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260781)) (node (node (lf 14698111115) (lf 16913072252) (lf 14698111115) (lf 14698111115)) (node (lf 14765629642) (lf 1099000919389798492) (lf 14765629642) (lf 14765629642)) (lf 16577781975) (lf 9297996761853464100880)) (node (node (lf 126456052433063) (lf 134153237332063) (lf 126456052433063) (lf 126456052433063)) (node (lf 123159866687688) (lf 107757508788236) (lf 123159866687688) (lf 123159866687688)) (lf 8658034785) (lf 12885426200))) (node (node (node (lf 13355901063) (lf 981870488727535644) (lf 13355901063) (lf 13355901063)) (node (lf 8120508441) (lf 122609103093802) (lf 8120508441) (lf 8120508441)) (node (lf 7315693637) (lf 107757508788266) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 12013707411) (lf 9298023803242437673012) (lf 12013707411) (lf 12013707411)) (node (lf 12027736550504384708614) (lf 108858899685446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 8560262136579375169606) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 120957017759898) (lf 14631403610) (lf 120957017759898) (lf 120957017759898)) (node (lf 53331750412305) (lf 747672307753074696) (lf 53331750412305) (lf 53331750412305)) (lf 16980599027) (lf 119856431841296)) (node (node (lf 1581231) (lf 122606686879756) (lf 1581231) (lf 1581231)) (node (lf 9224371956933029609626) (lf 127550597431308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935) (lf 963883575726948376))) (node (node (node (lf 109960357789828) (lf 100063611633704) (lf 109960357789828) (lf 109960357789828)) (node (lf 68723570860085) (lf 1004418177570586674) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257831) (lf 9002902918560800620594) (lf 15638257831) (lf 15638257831)) (lf 3227987)) (node (node (lf 98966516703378) (lf 112163609329722) (lf 98966516703378) (lf 98966516703378)) (node (lf 119310502125705) (lf 122609640030288) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255332403) (lf 990910672525819992) (lf 8255332403) (lf 8255332403)) (lf 548904)) (node (node (lf 1826967) (lf 8043744299713359953998) (lf 1826967) (lf 1826967)) (node (lf 120410953375891) (lf 945830694041911304) (lf 120410953375891) (lf 120410953375891)) (lf 68727329366109) (lf 1080949679992307736)) (node (node (lf 133603213615283) (lf 14966161420) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709890863261) (lf 882786896194338836) (lf 123709890863261) (lf 123709890863261)) (lf 3522833) (lf 1080987063388209176)))) (node (node (node (node (lf 873778601320824964) (lf 7084369465202851627036) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16443154581) (lf 122605479493652) (lf 16443154581) (lf 16443154581)) (node (lf 106390194929471084095471648) (lf 972868784883204134) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359023)) (node (node (lf 5301985295) (lf 131955086458920) (lf 5301985295) (lf 5301985295)) (node (lf 140750441922720) (lf 122610311200828) (lf 140750441922720) (lf 140750441922720)) (node (lf 131957033582792) (lf 115454224498748) (lf 131957033582792) (lf 131957033582792)) (lf 3260771)) (node (node (lf 84628054144109948558278664) (lf 123158994157664) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 113813212455051) (lf 1004423677678944344) (lf 113813212455051) (lf 113813212455051)) (lf 138554908754148) (lf 819734300642836496)) (node (node (lf 1876149) (lf 16912449656) (lf 1876149) (lf 1876149)) (node (lf 9076798002144061571222) (lf 1098959680723648524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056415) (lf 109963377033240))) (node (node (node (lf 4764803079) (lf 113260167282716) (lf 4764803079) (lf 4764803079)) (node (lf 3691323417) (lf 1004421475300212774) (lf 3691323417) (lf 3691323417)) (node (lf 1925349) (lf 8560280133385698639910) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 87970662170760) (lf 131949449314344) (lf 87970662170760) (lf 87970662170760)) (node (lf 112713432342661) (lf 107759388057668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1639378441399517284) (lf 972885277557784644) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375473)) (node (node (lf 33537051025421) (lf 1135024767264325718) (lf 33537051025421) (lf 33537051025421)) (node (lf 61028197556295) (lf 1099005867393450088) (lf 61028197556295) (lf 61028197556295)) (lf 66528440393833) (lf 981894679593959440)) (node (node (lf 7046766631) (lf 1004411577682149384) (lf 7046766631) (lf 7046766631)) (node (lf 51133398278219) (lf 1044946171204288524) (lf 51133398278219) (lf 51133398278219)) (lf 17249050817) (lf 1638424))) (node (node (node (lf 13745036271623) (lf 837765192095219752) (lf 13745036271623) (lf 13745036271623)) (node (lf 33539064487979) (lf 118760074313770) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908965) (lf 990910671452045354) (lf 1908965) (lf 1908965)) (lf 3244363)) (node (node (lf 14161436819) (lf 864791192066850870) (lf 14161436819) (lf 14161436819)) (node (lf 127008023060679) (lf 111057050402890) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946281) (lf 111057922818122) (lf 62129856946281) (lf 62129856946281)) (lf 3383707)) (node (node (lf 86441664369572614215221262) (lf 1008923977966157910) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1513262256791076880) (lf 747672312182259720) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16846315739) (lf 138548129792016)) (node (node (lf 1974465) (lf 122608834625548) (lf 1974465) (lf 1974465)) (node (lf 53332555816989) (lf 747678907372978196) (lf 53332555816989) (lf 53332555816989)) (lf 3260681) (lf 14362001432))) (node (node (node (lf 1006739467) (lf 12482723880) (lf 1006739467) (lf 1006739467)) (node (lf 68723839311901) (lf 1044957721042681906) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 1098976173398556722) (lf 16577781927) (lf 16577781927)) (lf 3211609)) (node (node (lf 1237015) (lf 9298140900131284402234) (lf 1237015) (lf 1237015)) (node (lf 128106595131529) (lf 127550328922192) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662547) (lf 1098997064119713880) (lf 16443662547) (lf 16443662547)) (lf 15033983072)) (node (node (lf 1318945) (lf 8265123242996786741326) (lf 1318945) (lf 1318945)) (node (lf 1089988771729391762) (lf 74774038937608) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139105067245789) (lf 105557411561496)) (node (node (lf 1089973376486105234) (lf 860278798225293332) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1008927827197264028) (lf 972858889278717972) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3326229) (lf 819740897712603164))))))
set_option maxRecDepth 524288 in
private def p19801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188636186208d0b1b6c342469f8dbe1a7a2e9c6df0ba51a0e36f86828d7b1af4366468b8d7a1a2a340c6bd0d0118f635e863c8c671af431946898da61a22338c6d30ce1197e369865e8bd31b4c2f4467f8db219fa337c6d90cdd1a6e36b869a8b8f1b5c2e346758dae19d22c7c6e30b1d1b76373858e8d471b842c746a18dca163a34fc6dd0b1d10ee34f843a8d3b1a7421d469b8d3610ea307c6a308751836350843a82bf18340af460b8c1e057a303c60b02bd174e303815e8023174c00845cf8b9e00422e5c5cb0021171e2e380109b9b00dc32742638516098a132c28b04c90f1e20583c6871b10341c6438f881a0e3a1a3c40f068d0d162078344862b0a9418a4319854a0c62189c2a506250dc6153837090db0a4c43642c785520b1a14fc291053d36ce1548db29b5f0abc6d74d7b831635ea6c5c4ad1b150e0e28583829a7b0a8469e4d5d854635726e5c45d1a651596149856483ab0a5c0ea42c585520b12160c2a905810cb6156832c86570ab41954329855a0ca21a7c417069d0d3620b834c86a7105c1a9422d852a08b2118c29504610dee157837a84d30a4c13442678526099a1bec2af06f90e8e20a83a2874310541d0439f882a0e7a115c295045508be14a822e85db0aac17642eb85560baa173c2ab05cd0ba615582e887030abc1c0439b882a0e6a1cec41507390f6620983d887ab104c1ea43d788260f5a213c411084d109620884248853104421440a5855602926d2c2af1b4935c62318d709a73105469c4d41852a350236ac0371a35180636a86008c1318240af4dc9805a0ae26e3cd85057119f634b867c9b8b14546e0c2b90c961b3a5a9c0c51b612d2e2fe86ce814b016424082ec81430294050801e85730a8415c437f855e0dfa302c6410c0921b62ae82688843102421042c780660b1a1dac41508220ed2266c4770939132e26684cb08951e763ce886d0efe08f43be486d84aa090c436479d84ae0904129879c968b37045a5814902962d125a5cb53028a2d2a6e1c477093137065a78b47028e2dea6dfc02f00e136c6150802d01d2361415c437f8a160dfa46fc8df1b6136f609681529b7716ec2c24db9882a14dc16f83a086ff037c1bf4db78f92018c3a2426b852609aa6dac031009a01c2164c32f0591237e46f8251047621da46fc88b047e237a6d9c039059136c63d5878b04721ee26d7c0d9070136b601780f51b57006c0384da9882a10441dc4da7809a06ea6d2c413082a0dea6d1c47f08f616b20f5c19b03d5368625481991aa50a7e2df829e9b3f0abc1bf4d9d88d600fc24780690d5a178634785e09b37309c0158ba49a5711dc0db461f9a56187a6ccc09703a109b6149826c9b2f114c24744d789ae134c2254d95833202040e34d9387560ea44a44d9188a60ae26c7cd270bc9348615284ad1a42362a15bc02b056d363614984fd0a0209a26c5c199010e071a15dc45709520a840cc80810056071c30b82ba8c971a3c3254d8988ca00e40d0452188c614822fec68f0bf9361e12b85149b0b19342ffc63f0bfd14a624085289b070a442e18193053d36062e184289aff16fc2c44d7d898a0a3c04b81ce9af710242dc835b083d35c610f8d709af30a8415bc457056d35de0408d589aeb11542bc84be8bf3189c2fc4d738556105c20a82ec8857170c21546278dae189a6b8c035034110ae2088193085535be6b78cc308b233d26b7c45508ae33121c1c0df070535b62ed86449ad7009c15b4c478332066c623437786ee25b23a3c35b06aa1d1a6b4c6df0c3d359e0b38179017d180e36d86028aaf15642ab844a9acb0a4414f4d6388b612626b0c4c509cd069626281a503a10d4620b80a906a11a5634b869482b7142c06f81fc82b305640b0815a9aa710ec6a984be9abf083c06280ea9abb11bc02382d68bb71b642ed4d5b8aee12fa6acc023016a023a6abc5c90c85355621d8d538d621b5c34d4d518aee145a6a7c4e31a9b129c25d4d4b895212ea6a4c5790979351e15b84bf1a8b191c35ac6d30d69350e2bc85169a7f04ec07a46179a7e185a2e8c5d10d9a145a6a0c53b022208ba32dc65b1a7f1b5c32140758032005403a4d3d88b200b415d4d3b818e03aa69cc53b02220e7a2fdc6bd0bf503f60a3809481ef0c0403c407b81fa005c07b407980f6004c03c44c1882210aa25ec4c1085a12f269bc58d01e534d625384be9a670aa417d82c68acb15941344d31800e0014698458d81aa034c0be435189b20d42161c2a90585162e2c585910b19349600480031a4934c627981ea9a5f105c1a84d2d8c2a195e34786569a3b347430b4d2b8dbe1afa694c6d70cb5193e15482c88b9317243274d1b8552346a693c6d70c2d348e328865c8c6b12a469145d78bae18d233cc5d10cf11a9e004800108d60b522e6c5cd0d4d18b62e8862c8ca317343284d25894e0c5a314c2a9058d184e30986d90c51348e35884be9a430c5c2ea861c9a3f12fc32d8d1d8dae1ac268dc461059134661788bb88cc7035c07d45d58baa198a308c6d70c2118ae31586198da6186268bc46d091d345606c80fa9a271a4c2f9c6c30be53446085810f003d343e0868109003d343604b80b88a5301640dd45238a5211042914d0b82c605ac0ab4d098fa6259c1d489609a0f11442a3850e9a0b16642cb814f02a205f2681c16502da055a15ac2a10569) (ReplayFast.packedGroup 6 0xcf46928d230d4d390e227846b09c612346f384ba9acf348c18b4743903616ae30e85ed1c7507e672185ab0b3213b40fc8743052e0a446b381e29cc713fc6cf4e618aee34d272fc25f14a1397601382b91ada019a32bc6570c19396e0e180270c9a19142f185cd00d2090c6cb46178c2e0ae272cc0d10b8d1396272861f0d99361e6c386ac9caf0f2c1bd4e55807e01a2729c01b01f1394601f811700d1393e040808e8d3b1a742474e4d89521a6a684cd0912be1d9c3e74e439c8607e2725c29505221b0a724c4ad062d34261c28d09074e0eac3e84e4588a2083c7224e478cf21952722c4f31695390e14a82971a550b1e17982c69c8304740344e3f88d60b4271ec4e30975372e04384ad06313676041809291f709c413f88fa9b0f192c15c4b4b8a8a1452524c4ff0a3d0b0622e82c0948b0a4c14a8a2f81be142c10042c585fe00cc1624a2b806e372a513c4dd093127fe0018005038e18ac0f649d58c4a1b7246ec1171b39208e6c380e8903b03a45a5851483f323744ff89d502ce05bc5178153144e051440e8a2f148a07e42d082930b320a44412825f1456086c52485850af220d240eca2f03f216841498599103a08e4400825f04e628ac71e8810903b28bc0fc85a10526166414a881d04be09cc51588231c7b086c2c248dd83f216841498599052a0a4410f8219149228ac5178a450b0a289c2bc825f11ba220411c88f491a709c44694e3b8102024a40dc25f102f12a46ca4815902e2054139881a9c6b11ac719c03f05ad290e27c80d106dd28ce06c80f8919b1184465c2fd058d07e671a8293052a24ac51581f91c66232c517825f144d07e64958a2b1b1228cc71d8e35052a0a445248a4313fe07e40168e3d119a13cc0f5862f0c4e17f436480e904aa145271ec92b041e28aa521ca4905260a547128a43041228aa71dcd891466115c5224e3985fe38e271bc4f30a2907e61498295018203140fc8a2a9c6b38d41488e369c7311741634e379c6e08e411f87969c6f1dec11d88649487292401a81a108be290c2a388d89c6b24ac5158e3304122922719c92b145635c410389fe928f00c423181a092570a4c14a81fb03f21104494c01703411d0e14a8297009a06d2272c4c509c9154614585510d3d1d060b2816d02a51cf63a1873d12520d643a0473d86b60d5439e47438e8624ac1ab89468a130de41d145058a1214126e7c5c11b9d38c62c983a09c5f027c6f846938316026434984209c1300f401380691ada0ad234bc5bd1c11098e091855104c516ce0c98696883f16cc1ee841e832306442604e2d9a1e007c0f8822e9c570f844cc4e298a9a15246804e1b875626225cdc7c51b2624ea4c1c14902962e6a49ec11107451f064c1893d075a1f024c1c3a707521f223b3c3ad1a111d56098832107ad136626c89af0ece0d5c4c244d989b20d6c1ac898289b31d941aa87548153136405483528aab00dc07c44a19c360ae2094c5550251127e24f843d0941389e01e81ae8d270d0c333c6670d25389606b81f89c4704441d048fd864604dc1eb46078636181a335c60b0cd5181e2c8859507ae05b4697454f8aa2153c47e46018c02181a710c16d07ad1a762e6869c9c3f17bc3264e1d838e00f4008861c9c37123c70cc5cd0c8937b60c78dec9c2f00bc07c4e15805e1e7400f4e138f3a01c2708c0330585383e09c826a9c1b10fc22385249c170b641814e0987ea10a2703c18f07ee37b2702c1851c07018c05c43f98b7a0fe2700c04d003d173e31685ce84cb048c1324dff825604b400f426584f209926fec13102ad37ee2c9859b0b1137e625f86bb8bde1aea6fbc1591ae2162a6fac6c11af537ce29985ac9be313241a145058a0a16b26f7c04f00e51b0634986c10be61a446b48097098a358436681c1017109962a882649bdb17042144deb88c218a26f4c6690d4136466c884e49bcf17343594de59a2610826f1cd690be1375668782308793130c6ea412982520f226f0c4771bbf01340dc4ddd88ee06e26edc18f07ee10a26ecc2d9069d360616c83530b460e821fcc3f91b01375e01881a09bab02641a14dd388b612726e8c5c70c85373e0c884289b3300c46864d918d2a10826c0c18f08511a5634a86c49ad7077403c4d5f88ee369a6adc6790c910f1e2a783c69aa3344c05c4d478c961832690c0351a1b117c0d048df86720cd418d84008f3b0124025817c8d8f057c35045f78bee1b1a373c4591b8910ee35e843a8dcb133c27646e385b20e82370c0df0a1607fa36fc2a11a8d03f601480fc8db711546a846d988aa356a36bc0271b211b4e0438d2085930ab416446cd851e3662361c79d11bd1a5e2088d808d1f0a846b54687805a357a0f3c19b03cd073e14781ce838f06640e341c5833207120c4c1891a19107e204841e85a30a8c16842d785460b5a0d7c197035d06b60cb81ac83a30a3c0e84317854a0c5a0f6c19b03d907a60cd81e88c8300b415a42b385420aca1b7c2a706dd0b4e15182d285ab0a8c16a436b854e0daa1b9c2a706e50db6153836c8793102c1e44343881e0d0a1e2c40b0789182e320860a8c4b190431245f78c8217da0afc69702bd19a634b86688c7f1a5c34345f58d2e17d22f7c63f0bdd178e31f85e28c6318fc31840118d1e0042346c68f0d1917b634785ec8cf71a3c33d46c18d861b02333c6c30ccd)) (q (ReplayFast.packedGroup 6 0x26d41d284070136104419989588137131c1e085530056114c15c86490d7a19342f786430cea172421a83dd0a1e14fc2a1869f0d421a44334809b068e02741c586008137057404d811f08410276334815f083a0d0a020c2cf0baa2bcc4da86fb0b0e003c015876708a60ae432486bd0c8619d42e48437086a10c415084070ae2154c1e08d3515920104263860106ca0e241c5809d066618341ee850f0a861a840af841d15c1183620889588c0310d42188e8a823f00ac1ef860c808334d4564805d136a0e942088407082e0b4416a838b00820ccc570894f0f961074300811e9a6b105420b8e948ae300ac22982b90c921a2c35e864d0bde190c33a8413082e0dc400680c10ae22cfe199894c8feb04ec306c3570119175616784a70baa2d0a2b8c3a500ba00bc2a3850f0a2a15c410180f3027602341f383570132062c6f280b88bab0b3c37d800f086a00ac3b3845305720efc32285cd086217546e2848f0826092c3fa45d58a8e1d9a007cea10ece2aac5638ab308a213c459d800f094e2b02007c3bf054a39b433085d50cf2183400783709677105420b846d08d628d40528aa88b0f1bec16787670b0e2aac5638ab50a8a2bac1df8ea115652bae20989908b0f0b3c37d876708a600ac15c86470d6a2bac2c3854515ca39845934b31882a105c51f80a515a12bae3b38b2d0a9a161a573cb1d077e263c1d38986915b105420b8a4d014a2b7241ec3bf1321161e2cf85970822104c4c8899707ba161c4cf46fb866e1d9c2d4859716662bf427684e312b50d8e20a841708da11ac52080a515a50b3e3b38b31115a2b9c41e8ab7066600ac3b384531d3e2c4404182a5082a104c20b895512ae252c37d82b906c60d9418886430b8e1a6c01d82cf15d52b9e573883d866610440b481710826255c4ac83df02ae20f2456c3370da91d5e1df817b082205a4209841712da263c456841b067a0d5c5688ec10ead22b62098415130e1d9c20b8af9070e2b3405282e9147627140e088ac960305ec208841502d22b8c5728ae715c2106c4c4838715920ba405f8b0113812cc674f8a1b141e285450f844f094e39b469486b11a6a2c862be8a0695d7119c6b98ad295ab097c6c54aa18a02035c10e81fe94ff020c73347ed9c76387c6bc47678ece35c43f64a1d870e0cf453f49f193e2104420a8ad5131927c620884151c351fb64f88da916422a843f68411082a05a40b88a1d02a605145754a7f8822105420b8a7f12f12c0605a875895d7211c1d4884a9577011c23782d494ff0eb44be49cb9b4a1104327476794fe2aec3f6841113960edc590876707562b561d489968ecf2cfc53f8abb13960edc590859715aa2bac3f6859f082210543b3832f16622c0459d8583083615dc4d44767882210543b34ad585d22b543f68415082e2c0419e8973075625aa1dbc411082a0bf41db49cb9d92272c4f8817b02d22c0405f80b50b52165c208875906aa13b43ad4ecb882a104c1be8da5003611146b94ec9939627c40bd8169082e2c0405f8ec7816a1d4275cc65f1d0129fe53f802b13e129fe3f68411082a29fc6d48b211c370eb470d4b1581ae00d407c47678ece257a53fcb3f14fe13c422c82b90c921af42878b3b0af22a8253fcb3f08b20ae432486bd0c86189c3f6841508262c54157838314fe3ae4762c4f308b2083c0628515048607aa761c04f1ae53b0605f82e9882a105c02782f305d11d4e05a833d0ea53afe2b484011d7b04ec0494ebb802e0df275ccea1143903a6074864c9d6f1044209885113260f7c4cc4eb58a0207fa759c32f06553ac62b484008657104c20b832b0652005421f864e9d5f13b420884170fc61f541aa87e4813b026c04e85c68fdb1fb4208841507722c843f383a70fc53ab620a84131d313aae2cf85970b113aa60b4817102ad3a9e11881fa8fdb16a42cb84ed0fda2c0274ac2f71d291fb62088415082e1f5c3f683550fdd19fe33f86449d4b17a42ee4ea38b720d6c6bd86958d2a139a750c41508263a7274fc4ff1b493a7606c837c9d3727a44ec8e99855e0e0a74bc9df014a275a74ac04f05d13a4e428884987ba2122748c567027209b23d7c27f04f21eba698c4590d921b3c313864b1a620ae273bc4571ced386670c848c969711445a54e8f808e06b2736c0831cd919ee0f6862b102d0bae23a82ea8bd7051404980eb0bf617aa317c67b0c5d3a362d184ec9d170dbc00582d69d13355471e407f80fe057a2e7c5cf03d93a1e041808e87fb0ff409884049d03020c7404e8582763672741c46b007e0b52740c4a7062d39fe10b8d43028a1b3c2fe8d3a8abb15742c24e2788da389a73ec46b091d03a62ff80e89cf314742c2493d8a7624f268fc083094e347c18b49f9801a07b2480c4a9097d23fe47f890107be20b24f9c6bd0d6d279e21f84470a3d17e6062802d01d217e40f548f384f223ca4edce790d7212fa4e8c6c90a2124ae49589f913e6389473e8a4513ba274410189e713b6350c73c86ce9cf70a4c14a8e7a9c4b0a4c14a82191c4939f64fc845913b927e6149829513f239ee280821b03f539e63258d3c9cef0ae46a284ba9ceb22ac45783a90f0d39ce25484bf04f2362a6a1c4f11a8539c62a385149cdf12a436c4e6d877e0c62735c46b1cd3138c2464e6781260f8469a4e65861618a2692c11b01d127fe12f89fe9a47) (q (ReplayFast.packedGroup 6 0x35c45a1434783320d1a079c007143e03cc015836881e71d9c0038a1f01e60ae41b4cac1065e2ccc532859f0b2e10440b48171082635c46c48b430b0608641368aa302ae2a0412f857b11fd03ce50f8ea11632192435e80f31ae236245a1820309e239c2079ca1f1582190c7508b19054e29940cc83650826105c6b88b4309e21a6c251832d003a03cc10185471b8903ce32685ef006a03ca1b2c415082e11b423580ce868f0a9c693869b1b2a13e4278825d15022a845a143438c9a17bc72740f39c7604ec079415d840601ea0a1ce3d14b5027623288ca80830cf455d40219c3e024a007c41108260d0a004c33d0d6234a4740400780821d9c0a1844f1d42001c571809d02b9001e00780410286129c0418ea1001200840038767089e104420982b90687193432385ef0d6a024c25f833382763ac2010c767089e2aac59d8ab3054a35c456384f100410c4612f867a80432a340108a5282bb0a9c6b88af31522295c27880218af23682004c035000e050c3b385a902f6165c0b4815d09da02fc004802115c20b3e27180b50eb50086227859f0b2e10442098083094e008416784bf0d7217b4049813b0802362410f8584859f119420884130ad2100409d8a970af22c2c10f85270a02296c3a18a748043020c2278d4f0d763562004c44f082227044e284e31a9e1ac435c8d290bda3a0474383571329001e010802b0046001c555815d1381001e011802b0286129c00480070ece113c75082cf16762acc6b88ac709e2354c2bc8a8c859f00843b385a902f6165c2088169082e119431484ed02ba271405f8d23137e0bbc4e4854d09b1057623282a91d4216a42cf817b0b2e10440b885a508260ba46b881a104321614286808b0966100422580ef1c02120a0a1c0cb028600ac6c48ac0828705744e6814315de032c04182a5059e190c32685ef006a0c4475e80fa8623030406b85c703362a02167c0cb006a06846c4844d05722b020aecaef005e032c7298767005e020c0388077015a2c1404785ef0c9a057456081ad88a60ae20aecea11632105420b82e905fa2b645938a1d067a0e1c3eb4143882a105c01f803d019f2b640528a46819705dc2cb81690b4a0864046cd65045e1b0a020ca0f00821d9c2d48597082e284c19e8a1f09da011627189708083283c3b38a0d008201145058a1f082e10540528a0105d226e401e81c100463b2c50a819701060a940a1844f094e02343528e69142502362e383690d350116507876708a600ac15c8a1f094e02342b48044811b191c35a8453094e12dc2718a12808b003c50787670056114c15c86431a52020c18b864d0bde0ac42d485970822104c2768a13066a138c20187f512c90106506804114160ba44dc87670b5205ec2cb81690826284c05f8a1f09da02d4271876280831d9c041845300560ae43218d2901960c62007c767082a05a40b88417059e003c50d8a0f02aa28942288041141600ac15c86450b9a02340a18045141a029469a8a01137207042a38d96808b289450d8a0b08a200ac15c86431a52020c0b4817102aa0e940228315067a284a022c14308a200ac15c86490d7a190c2e482a5136210542038413077e0f0c50a82af070628140cd84f3019e14fc2a1869b09560c44350867d02ba0e341c7804505a905762088415082e25e41ef88408287105420b846d08d628040528a0c819f13cc287857b140d02365128a1b0ece10440464041944a1d9c2088041011b28642a28aeb132e0f7c4274041808228541df808c8197129c50f408d82f605a42098a13011a033c50682e9137202fc06540cf8826105c19e8926811b284c0bd81690826105c17782fd141a26e405f875280830aa404182a5082a104c1c18a051b4a0df40cd84450882030400d88cb1ae626e45068a1300460cf401f85cb0ca23a0a007c17b02d2105c37d800f1d42010404680cf076a0bbc17e80bf02862bdc56789c7067a3b1a0a1c6fb001e01041df808d15d5033e7508413019e20f4208899708362bda08fc9c705d22b3a067c413107a2c3a046c6fb059e003c0208ea11b520232065c0b50e7d02362088415082602345738b2c811b1d9c2a28757161d0106208841500820ee457240419d420e94580400f8df60b3c3b385871d42003c1508453005601040468ae315e613c415c8643013a1a6c0cc8a56813b105420b846d08d628e40528ac8811b00ac3b3845305423a84041809d011a1b5c321864d0c8e34a42f786b5063229fc58c409d805639b404dc65b057102363b384531d42271c69a82b9159e190c6948317067a2bda020c6fb059e161c007802b0ece114c75084110826105c21a804115c62c7404182b90c921af404689c71a6a2b3c1998af7067a25344a783dd1a0d0236750808d016a2bda046c02b08a60ae432685ef011a052c54c4041886a10c437d82cf0b0e003c015876708a6105420384170572190c32686750bde17544da8af30082270404d8371001a002c06580cf013a131c08f8a39014a05740a181ad015e023a0d6c66b0685050e0158143016602320aec17b02d202d419980bf060e1cea08fc6430c22070472d8e26813b104c20b8b3e813726d40158453057219142e686430c2217242188415080e105c2a983c101363a0c56480a5147200f40e08e27035a38242478e5d091a14bc26281050a8602bc05986c68137) (ReplayFast.packedGroup 6 0xf7c4c444ab87b63a7c208816902e212144f48007028e038c0aa84ab15ed12d6271833d070e25ea1f0c41508260e1c4c34309890a0c240a14371870e290a184c3091b52033c165848506060dc4026803100ed0c266d480cf0596104420a848506120f8425a8d93125912d66d4811713910f866d480cf059612141f044879d26212a1e1c81b14b90e0e4b8899506ae1d6a1b8c3711b5228fa1bec415082636941be8441002e18a21b8c48507860e0c51a8143090e0dc44dd4383890a050c24284b508a60f0c06784150572192435e8383147a0e1c4964383882a104c1c144b5805a050a1c1c2af07063a7c5168e4514990f0e5238485096a28e4067841507863a7c51e83dd070e28ec271898a8787033c1d28417078625cc19e8a3a896b033c1d282cb090a12d47598302896b12144eb800701c62904208816902e2275c0aa8147147612ae20d884a890f00cc1d28deb126a0f0e5268545147d0e366d48b0e86d3009472841bb8b0a1002067c1bb089e033a0ddc369090a06ec1c68da9077f119401c8e64871b0da4242814303760e346d48b3106120dc608c87be86d312140a181bb06d200e41df4369890a050c1b488ad08c606ec1b883bf9b520e345988119061a1efa1b8c417082a02941c685a90b2e18a41778b311476046475743699d960efc0dd838d090a050c01280cf06d239fc1b842cf88ca00e416740cf882a105c06741bb890e2a3c24381bb090a0da40038029028a0ed41e18ad90e862952243c415082e029451d848709c6291a243c417082a02941748a351a6a2cc4242814308a600b415c86450b9a0f04234c54d091510de0718142837722b40dd8d35166210762a289f10fcd06ee0dd843d1bae080c242814301c622b4228854704423ab41df82a709e2145436483c114aa03cc56c41bb890a3b0c51b804d03760f0c75683bf028600c46d38ddf03920ed445682150a8e13c446c81f103e61074228851515521b2415484651a4e007c225807d0946071452a441d89e2114c0168dc48807031c69241bb9d8628dc02681770b4a079411781ba87c30c243df43c3882a105c1e143dd8b52165c27643c188d611b424283c1000e0da21e1ca71014a28b21e0cda908d611b4598811b0a9a1f9a1dfc415082e28f40528ace876b118c10d8dd6871b105420b89bf014a26ea1b8ca8f082a105c0528a3086d3105420b8e9686cb18442ec4363942a3a645024143800e050c4e943479b5227b2167c2ef0c51050e4fb87670286138c4f241439ae227f43b385470b52165c276899a81e706642278e4c801f035c10c81ff08820682003c0070ece03cc0a1800f02860d1c50c8a0301e6286c1678a2506d239bc50586b908ca232c2f68a131aee26e2167c76701e6050c50183471432286c2d4817b0b2e05a41b18a0b119a13b450989b9017e0b3a1b1c4a9089e00ac1b1400f9406113c0074347800e050c501876701e6113c1a3800f9d66282c015800e868f050c50d80f302860d1a1b1cb210dbd0d1e3b385a90b2e10442768a1309c6106c4ca431187c20a2e1f1898e82871d9c079844f000e0c447508371071a1d9c00380f306220d8c1b883650516113c01582b90c8a173432486bd1ae229a42a2850f028610c425a848a8287113c01582b90c8e1ad40a1428b8ece03cc227802b000e0c441b182b90c8e1ad432685ef0c86349c150837107b6101c2098199010212a41a38817011e1b7c71d84bb0d360a2c12e854f024609e40c184df09c211a40a686050db90dc6750844f086a13bc1da802b0572190c693837109e213e46b88a8714d2035c10c881704ba07fa1b8c44f00560ae432386b51c7a2bda1b2cea106e20ed41df836514b90efe2788d7106ca29a21dacea10b3e05c455984f109f22b1c537826d15410dc6750844f06e20e365298b3b1566066425482a71d122aba1b8c3651b5229821b2c02b089e003e15c84a9010200ac007436386221d9c227836506c6298c52982a11d42297415b86490d7a0e342788370871b35c453443718aee143a1b1c3110ece3a841b183711ae22b1a1b8c76706223a841b1838d089e0dc427783b5163a13e415d8a8704ba035c10c81fe876b118c10f8eab0a4d0e363b3846d08d635c44564371854212a40cc838a86c712a40cc844f06e20a841b48363162213c41c5cd47056d0dc62548199089e2acc59d838b156d0d961888767089e3a841b8836514a62acc59d8ab7158e0664254838b854e15dc1c4c4f11aa50d9618783650a8e29a21b8c21f1d56148a1b2c02b06e20d9425480810056113c20884070826105c36f8347057215cc2b6852b0c8619343238d270bde1ad440b81c51c76393c71e84bb05160f841f1809709be25fc6f48df086cb0d9459b437180563a841b48b1109e20d1a1b4c2a11cde351415b4365843e12a422786df068e15a42778520868f12a40cc844f05420ae432186470d361ad424384ba862335c475087670b52167c2cb841102d205c42098eb30b0613b46c48203043209b40ab831106ca12a41a38a99162229dc2bc825f11fd0d1e22784f1068e35d42bc85d10d6d0d1e54b8347153d0c465348b1d154e2a1c27c80d106210d965318a5b068f15dc271899c865712a472140f38ece287c079845106d103ce3b38007143e3a8458c8a6506ca104c20b80f30652128c1958ac100560d1c32182b886d3)))) (q (q (ReplayFast.packedGroup 6 0xbf417789cf1c6a2b6a06ac40905ca2562039c40f081201cc18d80d512dd10a615482bd125903565a08a67158a00dc1728a2b167a138c2d9840f01aa37b448687db04aa261206ac76301ea03541ea85910b3a13b44b842e5884a063c21385910ec622aa039ca67158a00dc205840d156601cc212818f084e164c3b18163073e261a039cab314ce2b145a08037081e102c2068a2b167a138c039897713020ecc70389af13a901ce5a08a67158a28ac59e84e31566102c206831f00e61b944d140739682299c5628a2b167a138c4fd8037055226dc20383b30e7e273c214834b05ca007c03980bd0b1910a6205842912852ace2058409131d17062e084248e7f102c20480b51282250c6e7873e8dcb17043724aaf85e22aae4e78aa995b60b4e01f82d2950b103c206803b009e0b4c56d437389f20dca533c9fb1552273c015840f08122d046bc86430c8a349c337835d09c62cf46cc8219154a299c40d8a84955300ac2078409016a0d7c3378645024b35e45a040859a4e02140e381250b8d2a8e27c81ea892315342484319894e0c62550c02300cd12e62bc8455097103b604f80ec88531704267842902ca0d4a447c5370741140e28385030b591ef63de873b00c6223a54bc6710c8d13ee27e84fb0b5918be27980d1061218bc1b7461f85b21b8c210c17306a501ae2dc806a80db12242da80971ac2187c0d2406b83160d6c210400180da00040354a9188fa16b2547c543092d275619b832d087e18a419c488d88ca18a2264c3f7031d03b62648e2f01da074224ac40f051e13244ea81d0858700dc1614493892612542ab40ed8cd2188a067c0cf0ecd039e076800501cd2006139880090f7200c446827910f51a7e22a869e8d2700a434949ab8ace26aa546c0270ae120f629d883c8ea712043a94509821614222c3c5630b0d2a1e1fd8df68eab013c3aa4a0b94162102485c25104a61f9a441c1e114a91ece44187b3150e242a3d9c25304ae1eca1a1c34305712a1e12887d2939b1f7c4e689968fbf386c3ef44db88e2136a53fc04d14811a261f286890c8d29be22c802d1b82146223dc47b036d21ae43582710ffd29963c388b3075a22ba52dcb67037e2d5a52bca57172606fc5af4a57838606f46204a5588be262a529cd771b1e15ca526c0871c91220e3c188a104aa220a523c0c71b61290623d81b8947b0e8c1dc4a3b84621b0a51cc4f10a2d28de0e181bd186528d62278457198d28c601686e6943b13c428849c78a16271a509c4a9010237e40474a0f8b3a16542c44a0b8b721a524f8c5b91b2127364c683a90fcd272e18d834e8fbf1f7c3f1496982c605cc05f495392a625a239cc7110e711cd61fa83388e27011c0d747118e221c4c13c8734925b36e4225483584ea09dc41a471184e609fc388476599d6151c67344cb8b3a24b43b284ca938f037c1c049b183de26c413547cb8f9613024e2c2e500b527062ce85950b0917562ea89309373058c11849a793722e12491c0ef02a523c62ce85a312451fbe13a88f08ec7036407a43ab8ec60eac3f787f687570eb41d589a68fdf0e9c3f749bf87220c1a4ddc2d90771254e1aa89529373045c5ff47c18a9e1f045cd492d8a3636ea416c97b125909f6137827b04fa20b24dac46d18551f7e1d387de936305ac11749af803a03d2123c24711b126ae0fb8e0e933b08bc116810d0371262e2388498898f1354263497b855e0aac1cd4973855e142c225494d85620cd2496cd11074121361d0884d0735249e6cf83d892470f640b583a2920715ec2bc8cf691ff064c34b472b830e061439548ad978e151c5e548ab82c20f52426c10b0701172e2ed85ca908316e42104133827204cc1c0483d822208c23fac01b00e51f5e2378e8e8f97058c1d047658b3a165473c4763935e1fec1d489aa8eb71ef44818255124517e611284f30bf11cb639687270eaf0d54395475580960e8a3a9c059037117562ea87be8b6f16dc0c383ad084102562a38cfe81230254001809085d70be402782ea8df735b434746df818a0c2236bc4570dbd112629984488d3f085c6a1469388aa39fa33dc44f1c7919de1ab869289cb1314272466b88a63722306c02b057118162278e6a8c03113c6a743df87be38aa2eac3ad1269069614781a48ba3070471345098a661422131c27904c5161e1f98754856f0a8415b458388d611b46144573810212a40e2457188b20ae2224c4491a22007c17083a08adb0c7c051834e8aa700bc23082f30c51153e29d8e228a8711c423985ac858b1174162453f82620f520c7c18f084d14ae2af813106ea0fcc1ea4521895e0cb2287c3f307011366344867689a3232404b8764898f1344225434587da0c6c303842902c205941eb859d1a5d026604c835909860d1225bc18d1ac912ae19e895087c311946d9437d85fa0df2184c4f303d5055620a84131d76272a067c0cf02d205c42428da906120f844f6800701c612ac0aa8485000e2c7c0a385a90b2e104420b884b107e2be42768355109912ae2d48597082e12147598ae5164e13b4022c04515f10f861848e9f019e16a42cb8417090a0f842558b111d662b8c58c84ed15ee011619e8044895712140678387082a0f744c588ab091226321f0c0cf090a12ac1c383db082210540b4817107c2211c0aa80e3000e262420d89e487c30e1c208841507c2) (ReplayFast.packedGroup 6 0x2aca337c31b066219ba48bc9110663245c19884c102c605946c0840b130a24ba198c3b3081624bc1a28330922f102c2068971130d1fae205840d0a7f245c12a87ea89fb13f427f853e92bf257c18d833492ef04e42b3826a91e3102c20689a48fa3102c20489ac872f166c1cb834a87a705e40b984070b5a0f4c16c8409123d0f4e1d183d3069913363e882571139108622d851e86eb1354171835280e7262447884cd12f613040b3816502c6108421283ed130201cc20386fd132225dc2d184c706ea0e7a4bbc55f0b5a34bc2998976931323c421084cd12f626bc212497b930223c421084cd00e6103c2c9859112f626244d189b7084e05840b183d707aa36e41ba844b0642252a4dbc42111e226244d7c40f07da252a4d1c989124b103c4924989899a26044c4861f8b2a164c30f4991888a0b8c4bc498991e210844c2c34512352606207840d12d610844788971868a0f32478c93911e210342048981130a24e4266840d081225c24c2c93908421334039840d08120abc4c2893911e210342048980930b26241ba897892e325c44c4498185b2262209ac135003d25e6263834d06a60c9c0b9888f089525de193844a869705b41a583d892e30e741cd81730b460d4a4abc2d9125d243616c890c884310342058987099a2acc486842105b2250a210c40f081610840b181650742168c1a9896c884313042c98595074210844a1495585b613541a94943881e102c4b6493b869a0d3c2d186ff82e60e8a2b1c34d069e167471044cd80e613342b1893b0dfe23c620489308dff103c205840912de263c37f82d9115623c41ba84c69277158c488c40d081226222b1c5630cda158c2068911068a2552488c40f081a25aa455c34d1a5e0e44171816d0abe0f6233fc8f10699158e1d9840b0cfe24bc1f6891a8abf157c2b1844a8cff0ecc2d98904899b133433f88ab1221241649a87bf04aa2412488c409099a256233fc3cd099b103c2068911099a19fa49cc40f081225ba488c67f1222102418d840f12dd244633f831b081e0ecc492467f8cfe2acc2d9840b13221f8412a8910923b00dc314467f8816103433f891d130e103c206840907da0c6c4bc492d8812257a48ec67f07992436205892e91d3090c6a088e88d03102c340467f8cfe102c204898f0d030ecc497467f8cfe1a04455c3b312351a06337867f881e10241f6831b12dd19ce00a89ae8ce311cc299844a8cdf10244ac466d881610344c343e78d160f9a198c4090661026e015809b06291366207840b081a10244d082d912fd0f962de842480e7119403943b18cde19721aec01b01e90b96205840907e60fdc4a0407385ca2afc039840f0812117c55c84e306ba19bc3598d4915150ebe00a807086630f3448d83b312b10b960398441089a0b941d883af0566190c198867506d50cc632186450b9219bc39f83e5162e2b5c592839106f6103c20683cd0662133618d896a87cb103c20484e306b90f36206895487630b940398441089a103c20483b100560ebc1e682b90c8619142e48d290cde1cfc18a835d09c62c5c56b8aed164a0f2c1c8837a87630ec417243af881a10242a282b30cfe0eba1d8c44d081e10244fa84e307620d7218ac40f08160c52172c073089a0f9422f82b30c86192469486750d160c4c1b582e515d22c4c59783cb081e102c2068409125e25b44c3898f05b20ecc18143e588be2ce21e6c2b91ab60dae205840d09e20daa1d8ca9705650d7e205840d09e20b9426c836a85cb102c20482e4824b102c20684f1024a35e2172c57707c904966ad836a81fb02d45504073824a2b140398a23081e102c34089cf05ca19b43398d290bde27ec05a83e101fa0c5457840fd865e03f459a4313881e102c253831285cb0b941d88b3c85cb1a044e7840f08120b943298671079a0d7a172c681139e0494562840f081a0b940928ac508ba1034266849d149611d46ae8ada8d03049456286811c722cf2340c6810cda17245428125158a00cc39f8adb05e601da39fc40f081a38fa340c125158a103c204835f015a0ec459e82ff00f10ec6204840f0e7d04960398a23081e103420481251656190432186490c8a1724340866f07620d7c08c89cf150a1b96056836d806201c2092c073144600b4092836d081e103420486430c8a1724337835d0dca2cf417a830115550f3605a89fa86db01cc511802d081e10241e68b2b06da113415c86450cde0d7426e88ab093e2cf2455c409081e01cc511802d079a2cac1b6844d05721914337873f86ba1b962718b40879b01cc511840f081a102432086490c8a1a0433783b106be04640568079139d0db60398a23005a102c204836d166a0ad4324868b07ce0524552436d80e6288c1b68b1b136e103c205840d08121b9432186450b9219bc1ae84dd1682138c59e83cd0e7e2b6c1c8893b07da24e239fc40f081a0b44233849a879b102c2038409123a247c1e68423151d0c5604183148dcb01cc511802d02490db601682b51ab60b0e205840d018e0db2039cb4114ce2b141618b3d08ba01cc5788037081e102c20684a7062619743288e39155e18a2172c2f115510b0e0398af1081e102c5a084a7062634a4358860080e7299c562807301ab0cbc1f0407394ce2b1401b840f081610245a080730586193c22e8b3d09c60d7433685c905ca03544ab42e5881a)) (q (ReplayFast.packedGroup 6 0x161205bc18b016d1bfe0b08d648dc7063414f46c5898627c2360c27f02dd09f60b7827d11a51a5612788648d03229c1ab88b88abb13fc1c04095812a33ea140c28111e90e7e2df855c8557118c10f852682170aac16f810b073e0de4225467f8b7a0fd4212466f9966087c5f7466d83921d4a334c06d0f6d182e12f89f9038d181e1ab87da801713cc104800a81cf371c07345c38796271a2d5c5ab102d107e10d8d4086cf047472a41cb807a072a14ac03f054e17242e383671c69072e0de8e40835313fc1e5838082df205413e88351049059e0b381a91b12072a0b3ca9b13d62c8c0b78b2902ce29e45228b0d0d26389450b416f8b86059e0fc85a10b320a541488a9b02ce087c5948225164616142bc88ef11c2094c43c4167942e2a6c4f5814502ce05bc0a981f905260a5414882250eda207c128886a83532c8c0d48b29083e170e73d8a78883f27ac0158a5f03522ca420f8a9b028a35c450b441f8e862a6a0d4c1a914bd06ae313819709e6031434d85c703560c221f1c45f040606820d4c3e303522c321f1c9eb148a29e415d825f153506a61f18a7909e603440d482b713d506a62548457054207e40cb86431a4e1a6c4f580810ae606a401585c687c712a422b82b1054207e40cb8e25148a24ac50b8b0d0056020415b80c709e2190c2e38d270d3606a42b94399882a37ca0e9c5050401064e27880c71039060e0e981b8820b0e641764099851a0414305406d8fce181c0c187e90326075c0ee87070fc60d6c3c384890b6a1e442f58d610f7e0e943ef806d0d8a14ec088854f0cd21b8c16580990fa9064e0c986970f99060e0c18d830fc5060e303841f0ee60f8c2d7878703ba1c1c0c1835b0b85181e0ef87e48b8735ec36081d70f21107e3f3841f0b86376c3e6441f8cda1f8c0c5818d03be1f941ad86070fd216bc0eb87870f22122426286c11d46107c1ed8dfd0fc119b60ee87068c0f2a1c3e6406d875a1c1c3d187870f220d6c03645eb898a14fe2dc806b06b61a52266c9c71279125e17e8e108847034455143ef8b4629fc11843cd88ae114c22c8d00872f110c21f8498853b00ac3f6429b888610fc24b42978a9e1d4c41e428983e208aa0f5c45d08ea0bc424e41cd9bfe054a0e5c1eb14da0a5c4d981f905260a2414a8291044a27741cb8a89157a294446d820510360a6c14e81cd0396186c31681e703d2033406484f709ea1b1a14bc29703d629b41cbce5f151107ae4958abd03d62a2214bc293052a0a5c14888c3118a08e442f434b8052051404941eb85260a545178e7b1c4a2ac456186931411002e2368225037e123c35286110c4e06bc00581ea82f305e40a1876715fa2ccc54f8a6313de051425480290cf60b3635d8e3a82f32ccc4f78179156e00ac6bc864d0bde0e5c0bc8ab7005635e432386b508ae0f345314179855e05e458f42af85f60f4a0bcc3ef0b2e167c2c48a9f1b1227bc57e8b3314c612a4040819906962b4c0bd8411082a05a415782cd0af22cdc10f8a1b005205e2166c93f13520bfc1ab80bf0ec10abe15182cd070e2c4474f8b37055e11542bc8d5287df05a40b88157153e36244f7841707de286c0a2883e87df0d2c5698415082e087c5158ea1166e2c7c58883870a9225f21eac1990102171a0bcc179040617ac54f43d3807222321a5c415082e0bc41a543af80320eba1e6c0ad15fa104420b8b330672352c3a38359129d0e5e7278a6286eb0d6c45243319c721d9a0bcc0c7018a05e2157c4f309e205e653e8ead162101ce03982af02f2103c206833102f224921a5c47505cd0cc61d9896a80e70abc0398397079a0dd41a58461084e05845248330879b05e44a1439782f2103c205896d02f2103c1cb833912950e5e157837582f226ba1a5c5bd07de1092198c3d50b221092157c179127104de1f888fc826b04dc09a4179869605e41cb861f06ea0abc20483310636247a198c34b06620dd40bc83970c3e10240398461066a247a198c34b02f20e5c30f83750812247c0bc82af06620f4c0394397855e0cc40bc8073072e0f341e9c6070b02147a1e6c40d06ea24b21cbc375081a1024039846112be0aba1a5c375055e05e42ca8591072e0c6c1a6834b07220ee21cbc40906ea13344b3437586ea05e415785c312e20ecc1a2875a86eb0abc1a281790b8610341ba83971212103412a87ce872f0dd41578345081a25821bac179055e0d1430f891a855f05e415785c306ea0e5c34087ea872f05e415785c306ea102c206853f0b86187c3e18255120d0abe204840b02f20dd44a0840b081210344d085950b260b6415787f3138e23a21bac8f10fa205e420583750c3e25121bac179081616f419880730846147c230833912c50cc6198866d02f20cc403984ff0b2a164c48682ae866305e403985910b2a13fc1a5831b06610d2e1a6834b1a5d0cc61e6817900e613fc2ca85910b260abc16c834b1a5e0c6c48d42af8dfe0d4a0bcc07308120cc448b817909fe0abc49d82d912610abe198840b081219bc4c74179922e0cc449782af02f20e5c26388ab064e0c6c225853707a60dd21cbc409066224bc1cb831b12b10e5e039846108120cd44ac4179922e0cc4039840902f2118422d8e0b126105e648b892f055e101c0bc42af855e0ab4155867e82f3131c4c889790abe112c1938d2f02f20e5c2d6492f8662) (q (ReplayFast.packedGroup 6 0x41e199845f008a116432386b5020e10c42338a270975041e02284590c9a17fc32486bd023e191c35a8107086a13cc6ba8170820f011422c864d0bfe192435e8333023e117c32285cd05da0cc432186110b92050c1888411080e104c51885170b5e15ac1be84a7094a12a41d48a290fae1c4c6ae828f020e14bc350863f0cfa0f141c783a7116d0ea605f89391bc10df632386b50c860ba402282a10822105c25d869b0de60d5437c43338c8a17341768331008a0ba420884150ece0f046cb86050a8a0ee459342ed808a116417480bf1a6a3b0c02782ed08ce1d9c246848f09c615145934329817e0c041944331808a116432486bd0c9a17fc3218627023e2b3c7568a711d8a032a194c2e90822105c44a889106aa0d5c44b81e10e450ba64248da915f1055602284530cd6193432485ff0d7a047e022802d02860c440bc8411082634ec1998a3881e710544c640458662047c05f82e9008a0c440bc80f3065e05541948b2d15a22c9c4f68ae508aa0cf4740865d1a521944358837d157628fa1bec465094e02fc33d8d4d0ece137417f89228653055408f831102f203cc19780bf05d201141948add15e60cf41d44329823e02fc71c841d0ecd055608f831102f203cc1978331008a2c2c5828ae115f21154253832902aa2bda198c11f076e02fa194c11f017e0ba456683870662011458584150a8a26320aac0bf05d22b3415181431d5a0df43d78a7515f238e40cd8767078210ec5a540f3823e02fc1748045082a0b143b380f302aa2c2c566832915ee15141c389608653011475081ba82ab03cc08f80bf058a165c02285a909da1d9c208841702aa138c5a185450f850556079811f017e0b142cb85a909da104420a83aa81e7047c20180bf058a1d9c1e085a90b2e13b417480450826105c0aa8b2d15a22c3c5938af9054613c427184ab15ca0ca453084a301e5100e24b80be81e703cc358867a87bb11bc34d43a98822105420b896b12de0ea43ea4045808a047e6d488491569011618881791d3e02fc20b88cd05d200cc23082c91c721d9c06783dd096a047c2018ad1164e0114572411f817e017408f8ae315ee2c6432cc041067a3ae43294403817e38e4174876707ba104420a8403159a2b6427183aa880702fc18881791c723a7c46682e900661184164876707ba12d40038029019e050c48f86590bfe100a25ac415082e27b44fb89e113ca27a425a89de8b3f0c1423a849886c7110424c417b882a104c1b1417195323ab453540cb88b224ba05fc0bf02e2348421b40bf8822105406583b9139a02fa0b8c1bb1b5205c4424817b1ae2212a0bdc1430f3505c6424821f1b5202fe4258a1913922a740b4817b02e2054c4f680bf15f2051449641bb82d205c40a9831102f2167c2cb8411082606ea49cc1db1b8524c62228524840b3ab452741fb88b215e44808a02828707ec6b88143040e081450341438406050c22f81a1002e07ec2cf817104da3ad46b88a6b042228120fdc203028607ec10a82131a42281a0fdc143040634845128211154d050e0a18215042207ec0678aa683f7050c1088215154e050c10382110406068c53585a502ee08c42cf81710a0209b40fd492f841e2d4a496c0b50e01196e32182430cb524ae22c82250f7d0bb620a841705d903a608d802d01d21902176c47505d924961c3891f1c8e290a491c4770935039e01680e681d700b40758d850569247e1c38d5c923710542098a811d322c62425c9c9022e2862424c411082a27323b8c91b12dd1dbe20884151ce90c463b787711d6e1dc420884130622212442543118822104c18847af89de13c42798da514ed1dce53b838714e11dc61ed8ea88edf0f6c75545918f5e1dbc139877084d709ac4d8822f0b221dca48dc35706b2265248bc4f308aa15e425485170d92349c313860a921b085408b81929213179471d49078b72139a31acdcb1a5218d247ec0a7003d1d5e1ac87568caf195c16a48f58ab61612478c037146511e623c8a908abf34b43eb42a98552157a338c2a90ce104d61548134839b0aa40e648e9855237fa470c2a91ba9124e154849289970aa426544c78552131a46dc2a91c59135e15484d691af0aa470a45578552155a469c2a91a1d23161548d10803f0aa400f444b8552112a411c2150d7a17ec41146d9886a1b62461cde7091522e617a849a91570a84306802b1ba11fae3f5833488fb0ee418542ad88ae0ab213ec29904f9041623e810485131164306410982120a22039c0731421229e0398aac911b01cc4e1486b80e62bfa432c07315f5217e03989e2906b01cc581482580e62b7a40ec07315e920560398b088fe701cc56540a1855202823f6c26f106904ae09589228fd70ce41f9832c8fd301cc52c47e380e629ca3f0c0731529127617a849c8fbf06346fe47db8b7613b23e8c3ed06591f3e0b981d48dff08b411585930ee5134e26981d484d7166c2c986ff04d51f0e4a989668f7f13cc69885148f6f09e446b47a39762328c0a38bec8ee7058c6b2476d9bc61b323b0cea500c9172e2e580688d8b0d54362424b8496095c46c43c783163542093c127078d1bf60b0826c8d8316446b240d189f2034232dc6110e250346068825f03da18ac6c542ad867a183432d8e8085530aa415683350df909f6360827c8c2f00ac30b85728e2711bc389475b8b36) (ReplayFast.packedGroup 6 0x1d2c4a7835912c9150e5ff8bc3028a328229cc5a30b3a143426344b189620ce21b1c44506c514de4ac874906b6256a139c82910a209cc418452f908a1c641ab885886eb1cb4340872d0eae0dd2282c4c706a5140e44f872506b622721a1c02b068513ee1d388e0896b005c6d5443982c6054a0aac44f02a90f261068916801f00d400741f78ac207da082c3590791015e02b8104817f068c05f429588720a52042c199010912460e1849089631f4419a43b187620cd2256c8d3045d12ae459888704aa1e1a128c25304a21f7206ec0dd00fd07de0fb8268894b20cc120881e892f125c43d827f04e2220224bc8111002200a1ffc58b11ea0ffa24ac7b7119d0a063f6828089272e1c08b8c0087330e6404644838af22e3223cc55b011907e60fc8b7d037a30820fcc1c3037e2d6205fc1f9017d10ee71c8338871f0b7c170838e886f05ac04588d2884f159c493409f813e1252211c4531b0e122a089c0cb0225105e0a1851e848b092c20b8245049a1ee220bc41711b1107629b8482875714dc1d5441784ae094c3cb44158b263a32209c2030a45104621e84450a3d0ec619683d106710d86012890c810f0cf41b083b1149901062568087067a359c02042498ef61dfc124878a880f16443bc440384ae090c38f43d7874e08ba085c449021614221e2c1071ac50f0e23a888e82eb169c0ba83a08783166c25983a6863f0c7c69741a7834e06d21dbc3a50f810e661cc853708950eae16f848287531d441aa8758812b38a404a43a78a7214d4225438f855204d41eb40a5872602921c6c52f0f490df6258808c86630cc4194c11d06510dc61b88cb90a9232ba1b8c5470a9a32ca005c54708a2002a152c2a3054a32421a3c5bb09261612199c21311b10cc65a7811b16f10ca608b8bee8623166c2d184b28227044c03f42ed8286112a175c4531c321832174c0d7003d0ad62be857b19e907f610181fc851b23141ce426b93fe1d0a132c4b1065903466718c7918b232840688cdc844f30d460e857d1861081609a8323011507ee213842502c638c20f6ce91138d074e338882c837707bc13541ad89ae028605081d4834f0154028807e83030d543844069807e070c034417d840636220bdc4511a2d01a608b802500d105e641e837e81f3007407c4007800e384a0bbc00708f105c600381d282d3001c2814143800e13ea08fc0071a6d041e003854281e7001c28240cf800e235a065c0070f3902fe0038da2811f001c2c6408d800e16b203fc00702f901160068005011d001e20b80bf00fe023400382eb008a00ac0a18d99019628347508da9043e08645678ad115ba29c427c80e8819702fc03f808d000e36640678045005635e432386b5019603cc502821b140e07ec51240f3819603cc05f807f011a001c6cc8da9043229ea065c0f301960114046802b019e35e4321862700fe001c05f81430846088c6af8da9044a28fa065c0cb03763a841c640f3823e041c022808d0056033c6bc86430b9202fc03f80071b32105c17580f3123e35740bd8ea104321dca08fc107008a023401580cf1af2190c33a8d2706e2032c08f8ea107862a6208fc19b008a023401580cf1af2190c22b807f05422804512846f09e639345014107817e01fc0468007009a37840ec836c81e702fc03f808d000e366450082191459033e20b80bf00fe023400382eb019e3a846d48b2716322b641c38d99043e2d0c2a480f281d710c418b40e98a921b9a067c07f143d032e03f8e9f1ae22852046c07f017e050c0bb85a5082e274c75089e9086e36641758d710432277c4fe822f13b2357c4eb82250c5e0e1c1a3407f80fe36a4022808d005a0ad43218675018e050c0758417017e033c1758d990436032c0a289d913da0dc44ef40cb9b5202340638045028603a454e407f808a00b404680c7056a19342f7864300fe0a8405f8a6913fa0f54040808f00761b92046c045005a02346bc864d0bde01fc0658a6913fa02041a58aa681970114016808d1af219342f78e9f14ba27a4040834b1531023603f8b431d3e2c6203fc17100fe023448d407f882a104c03f81711d3602360228459005a0ae43218627028613cc06580c50612090c518407f820e047c03f808d02e205a2046c04508b200b415c86490d7a050c28b84350dad01fe0cb804508b200b415c86490d7a19342ff86430c4e02340a1840709e6032c06283090d0e089c0f6851703020a340d3813d04ca22ac03f863882e3011422c802d0572192404680c709e2208a08fc107023d05a62bc8170823f011422c802d0572192435e864d0bfe190c31380bf019e050c08f8a291abe088c36f820514b9041e0228459005a0ae432685ef062205e420884130952020475f86d6819f02343b381bf05d201140168767035a191c35a8453019e041c5a18a6902ab138c6a541078ece011401681ad0c8e1ad4229808d1b52055408384890a8a2c9c6a58a60820f0ba4022802d0ece06b432285cd08a60f040a1848b1462138c279891a811b02343208044811b02fc0bb859702d2169408382ed1b320ca43b78b2d04360232176c2ed0c8a173402287670782114c246841708220ba419888a50eae07743c4825511110cc620b82e906b60d5439381dd0f0a095444242ed85d2104420b88bb11520d5c1aa872f03c222fa083c3330652041c2088a65164d))))) (q (q (q (ReplayFast.packedGroup 6 0x205c04982791201105e227848d1bce352a1d9c02d00562e7a176c2ed0dc60912176c6e305da05641d9821f0b150f466b7802087671b8c176c3fb0f650a6e0518dd8845b162c2d38d050b4108165a88b49171a1a4c5c541d98b261d6a0c8c5810afe041c24c4175950e0f820b3c5810afe050c35041138e8e118c17640db9c761aec48040ab806237ba044c08907660b6430f80ab06a5022616c85950b460ecc3e5402f805e0be43a5402f805e07743d9406f845a1404225402f83c2022401780bd053e0dea017c02f087601bc200842b06f5033e25481c6805f077406780bd087638e43ac802f07da0fc419a83d101960c8419180bd017607840ec8d990062117c00f80db0442136c20b406f9b3200bc3ac80bd025636f471c8031066a01bc3f540cf8b32044a017c02f0b32033c089c16702ea0642067c1e1011100be0f0802f01130c0424f402f817a07646f080bb011e1d9401787591c72078422f8219066a01bc32880cf0032022410281130ce20e6c1b18dae819f0ec4067406f83c20a6c192806f003d1d960178d0c8eb302ec441835282f305e40f6473b92421cec1ac891884f709ec4da8cd68a5b05b4296458d8eb2260c2c6475997de2ecc0a38cac8e230c841c0427d877226fc1dd427b88d611bc61c426f84fa1c4413d826e8eaf12a439b44c18982224a266c4cd1a811346268880880b3016400f439f9d220e7c20047519716070c678474d88c224723a5c1e1093d1d2668e857285530aa45c881bd187d1d1e21e89308e87109c1d14739879a1ce4666845519951ce62278451199d1c463f7882e8acb1594388473788aa276a397cbd907922eb2396ccf719f215e4656471183ee112a0e0ccaf16f2070460f43eb828e0faa2d0c5a10b0914b60b980e101450e36296838c89ab2f246028145194d11e65c78c3b038233ea220c32108950ace22982b2880f0b6427641b38366236a138c40700c609c2010c0210c190b8e0df871085231354171420f852211e20d5c20f0355042e220810a8caf0a8c32b470588b21efa1d4c4491b5d0e0e1c1872d07510c7e297831e89af07cc1d3823109ae1f3a297c2dd03e91296382876886ab14bc252835b0a5e0d5425241c5810238ec6c781c48e5b0d6c3b845a591d2055a24bc4970b491c9e6a083b88e3b10dc1174717917621d412187888e2b046c08e8b508e23151c0bd4535888a14d44ce44278b26109a010c02b0041167e3b285490a9a33ca1a8c59f0619047e01a811e84e31ce4388873704e21c72053c3510ea6029a370c4c71a5d125e24b87a28b8b005c3fa41f581460d4a09ac13503e90c7e00f80a3063d13064998489126902ae0b284c080a7014c05544978292052c5cc4495802634320e6c18d0399107600a81a0882f171420b42818b4e0d72099c133092d09f646888d504e22062053c34f069a029c520416f883a05bc13e8280883b09f424a816e830306043ec83590fed028e05188fc84df09bc413435586aa1c52171c2e30839169e0a8814f00fd03e600a80f88b3b05145ea43ab8b3a0eaa283c0a103c50e662c9839884d334e44e641339d22271c13482670a0e04ca1ccc59b0b460e622c8c9c71d221b82268c8b504f221fa252c52f0e2e0d6442144278b36168c2d3839883db07b451743d991d6232426881a484a3094448782570b210aa60df81c316b907d615483d8827304e44bb81f5084d08e62528253047220822c3c4a9094e312a295c5870a56112a103c207042a08245f3420797ea081c6384725805a009c5a7467d914219f43c1471f80da21cc12188b28e332e540df8b608e17043c05389c48abf157c55d4709895239da2ddcd4b1a8a0ae2265c5bb099510de0b984368e0b203c12187fe8b53296c0e181bd182503ce07981430441015e10d8056846b20f41dc4233846a08cc2d446f983b61d4a2abc5571b751bce0ef837b8956242c3348257122505a60b4837a8b2309443da4235846a16a2203c591080e1eec13887b08dcf09043d046e588c2292202dc2e100b51b7e1a980a71bb91a86083844a8d2b11746e14687874e08c202bc22d00ae08aa33dc67b0f011a0611f825711c519f612188708cf721bc12188988cd708fc472457b8d8615ec036465d8f3e09043e4453d811a05dc29e435d80260d72328c3a7045919163e384890f9115860bc8a2e8a33167c24f451384821e9a11bc519085e144a11ac2350f1608dc3be4235849e08d2126c56104961f241268798852f0a5c0da8753036e043c447463f898a27c22b0c561113118be06d81fe8467092c126823289db131c1a643cf86720cd41e7826484e713b413988f3122918466588caf09c63282276c8fb04e5132e26584ec8c0f00bc0a8814f000d17fe191801e85b70b6c18e844a887305ac21c45af83020d6c3034191832227321e0c5a3078116a646c85a911b2218c121877a81bb13341dc40db81b603722d6c23f11dd0eae1d585568b53095c2d4456190ce093c3c0423384661eaa11ac24b046a21da23cc5bf08f10df6257837c848f091c2b04357915e22c41ad872884930cbc68d42478e8e1d341ab8950848b091412485ad04aa091a2d6c6951115060638581810e0916a612087948b4b328c5e281451801165e42689cc8b1b2f3c0a28c088af7095c11f88e68ad70ee46a085c31279159e3fc823f11d510861b184208ac3) (ReplayFast.packedGroup 6 0x229c2a9888d01f6021c10f807b010e1d34177818f02ea136427e82aa81f7008c043803708c20b2441a88250626199433085ef0cf2087c74280fa81ab1fcc04388a70daa035443581250e7d03ee01b80870816103411483df01f620743f180c106e5035604386d51c72223406a81258caa194c345865f062a20d4412832f10ca1f842058409029615f41f440d5881e1034169408790be205441a80d510ca15dc14488a7024a01cc2328dcd081e102c2c58975010e264a092c125042e1f82092c57708120fac34586b70d1a1b3c36c86da81ab205441a80d5103a115420787e10af2347c41285c30fc6083448b87e881ab0494453836b104a0d7c06a886486d7103c74086610cf20daa092c02b0249121e2438dac8c5f18bc6bc43e78c92051c1f342898816102434482888c5f355c39f46178c2e095c37346178cd61f4a075c08301d5181e6c181e28b7b11146d74589918e1e4412b886085ab0b5430383f511fe16f430b85890ab2086c34b816307ae1b0a30bc3f505aa16f43038525141e050a303c3f508c2162a089ce4b0225059e72581668323392c0c843999c960e62140ce4b0501169e72585a6878b392c1e241699c9605a229ece4b0a79165e725862e890f392c303437d9c960df20d3ce4b034d001e725800682ef392c0bb41719c9605c20a1ce4b0285041e72581068197392c065408d9c96023203fce4b00fd0f7e10e86628517121c1ef828b1325133e38a89a6836711fc0d9449189f61b0a226c51b0a3a112a194c75d13360d6c4cb40fd85b61b82001c003038d02ee26780a90dbd00062268be90b2e00045f88e3905f60bc45a78b9717da0ca45f58be3016a008c01f80ba80032fb45f9844d17d2185c5a781c30b2e00041778beb007e181435685e101fa2e5a000cbf309c6185c5a781c3089e2fbc19484910d5a178400080b5172d185e5f9844f0b2e11345f482f305fa2fb45f58bef09c62f8c235854d1186352a2cbc44d07a62fa2226cbf3089a2fc45f68597172d11365f9868f169e11346f081c917c62e5c22b8616889b1a3c5a78bf308ae0a845ee8765089a2e5c5f5802b17c6011c25482b91cee190c32685c907aa17bc55d875b00891d965f88bed172e2fcc2cbc5970eb11a3e5f98457172e1a3c32685ef17da35dc5f1449b88ba11d4178849a8ec31174327475b86b22fb2250c453094110d621a81e88eb3114c306474b818a039205fc57f0b0202fa104c2091c6d013602684db1b7d028e051834e8b3b12a42dd86b1097105262ce8149028e2ed22cec59d19691d1e22f84988e8727cc11b41d583aa078a0a9c18d02a51be62f5876a8d77115422c8c8e8d43187c1814671976e0514645453589e614d2010c1450041187e018804f09b601c230cc1c9036d17de26d836c8b77349c31384f30c15165e32386b502aa2f8a1eec2a307b914be0df8c2683a313140e842a79b120c1a085c447021508ae153822a8397009c0e5418380a2060a259c02f00f111a61d285968767004c2974139935604e216ac3f50b1508a601b8d1481e70cbc25940b9817217dc48340bd8aee036a043c31b066d00f6607803d017a2fe201ec08705aa2d5401e82f117f600fc17d8c0b180e04745cf8be5004602d405dc7611aed00f6043803d093d021e043846916a9021e6078c0d173e2f9405d8bfb059e16ec04340bb838600fc05d8c06810f302c606803d0a9a04743fd403d97ca301c043846916aa08a45f0803d01e508a6043846916aa1be45fd803f01e702ec5cf408788d22d5426e8a210c32303427484eb180e06f45f0845f08ee2e7c05a83b317f236240ed86f9044203cc6958be517f608a4225808706fa2ff21d9cc0f09ba115c1d9461988d2070c5aa45e783b61272234c2d5181a303c23485bb89c6301a234c2d5181a303c2278be50b760ecc5fc82fd05e6301c605846917f516ee16a8c0d181e113c1d985ba88d3055423586b30b9a11a22ddc3d317f10ece5f283b30b750b5671c8bf9181e02f622b8b9f07662fd405e8be481d734a42e4803f067a03ac16a4267918a1d0a115c19b1cb10436086822a823f047c13345ad9b860e5c3284293825e1e3443c8243118104be09785ad0ff904be12b82410f59047e149816102da04bc08f45db84322c522d0c503063e0dd22cccca50a8e32a228bc4590a2d14d62548d551a95145610c8d8889b707741bd443783e614d20dcc1c903710e6e278851487330e641cd4231886e0f04118449d88be370a24ac6f3093d0be601782f91bdd113601782f900f1023e0478bae817b0ae4049c0930c8d023e0478d8918ea00ac05e8b6d1912375c22685a118e102f604780bd0939024624a8ddc811f2ebc0478b6d0122136c63a8221189216640118e4f0bce176c0328aa1023a070c6428a2b190d136e5d7808f16da02f60118c8908ae1a3c32384db18e102ee05a8d771d4a2a82048c08f16da2ebc644803f007a31dc60c8753039231fc5298c48811f08846448baf0c3e02b430c8c8718fe02ec54180bd011e00c462481550d7217b407a813b0121187e30c8c87191200c46da80711832013c0df8c77189212a47218c7e8c332ebc6448c711c7231d422b802b0b430adc26d864681ef00bc07b4599816a31fa26dc093189112766c48c74891b11d424e4093810218642f480928877020435286ad0d52349c2f680938d6a)) (q (ReplayFast.packedGroup 6 0x164c2cd85a31aca1bf40b8404f83ae0774303404d83ba075c30383df046900f645984d106e1008604e8d0100420f7c6228031012a01dc0278cdb17b606fc3c0804d007a00a41e981bf17b611b466787590cb6128204ec0f7012b008425983df012a3112010c021199e0bf41a54021838e340401083df188a06fc026809c838f00845ed8d990406086465d8c67011e097c0e38223044a357c62241c781020bac30686431a4e189c21a81c685d710b421781c70c5607a2010c03d05d60bf46678301079a319c65d8bdb01020082175c03d06960bac667434b87be311417f80959a0202540df88b285d72f6c6338cbb0102190470f834a813b0254459404d809a311407b8d010bee0a0404e8bdb037e33d42368ccf06720bac26e84db0331042e15f810b085105262328ba917ae2ed4254814917b20f2422a85791aea2eb435886b70b921af46c4840707f22f445ce869f179a0b3c1f088cb0a16037c6cf89c717762d341c283bd1c6618d42338441177d0a1e06b8554829336245eb8ba909522ed423280390406087c10d8b9d175a031412f840917aa05242be82870c7618f469386270d6e182c21784be88132ea45d6825f05922efc1e08bc715aa1b4c30d833d0c5a2eec0f38529044a2e8a203c54904062ea45eb8bb5095215e43a18d7487f32ed45d48bd7043e086439743338a920cca1f5c4f3041a15e428b40fd81fa1412103c3a1040d0fa612788b2839f1b3470e81ce87bb067c6e143b392d21a1a1c3c59f1165043e6e682f10ad9016e087805a86df065c1ee410b8a66042a1a6c01b076504a642e871b10b635ec3488683105604a442b416788b6059a053c31b014d0bce6c183b885a7058c0b9859685830b5439a40cb819617da044c4e901110a96278838706dd07ee22f81070931066628185b30f65051e3a9847b06a501c61a680a301ae14e2019c465028e01c41e982f305fa38e40198199176a0a9463683df196e329464b864f1842196464e82c903f50a9610c8dd683f7329465a841b1842325c112892519560b0415283710a9e07ec47542a5996a32dc1608e9d06e232e42c58323064215dc27d88ee833300cc0388199034235c410c8cbb18de002c1ef8c22833300cc1e982f300e20a940cc84e3034235c410c8ca918d2002c1ef8c1c854b11ac23683df18350666227803300e20f4c17e8e391ae20dc424586a90d6a35346a584bd18aa312c2bb82c918a1051e03880e307a60bcc17e8e3900663254657861119620a8c235844f08ca06843378219189e31ac0cc853480e311941e982f305fa38e40198071194232546578cb11766051c16480091935051e0008bb3005232bc658844f0c2216341668c4e80e3051c1e982f305fa136c71c803300e2170420a8189875e20b44e6407187a6051c1f0833705e60bf426d803307be01c425a83af009601240c089cd085610942ca81d483030e7422487110851051e01984650592051c1e982fd08560f7c11886c2828f0fa46c4822108ca0f4c17982fd1c72051c2658a4901aa27320a3c03308ca0b241f483d305e6362411083e7054a080c00084db1c7201740c08375194e32945498c9305a62ec464c8c69188e3134227858708d6046c014869d091e105c27b84f50d4a1ab435784e109be051c69385ed0bae17cc2b98e870312096a1e0c3c10e39060626d8e39030232940df8db518390606232803307a60bcc16483e91b1208841f3800109b6046c0c043e988ca375c1e982fd1c72086c1b8800102361f9a1f3c4ed069e13fc280852c87230c742764327850217da0e5c1cb15190b9e0df8cfc85a7153465242c189fe0b4a0adc2fb0582374c20882d5077504e61c8815b1d3225cc51782e7064e04e20e5c64d0bc6072a1efc4db1b690f2e6c183ba8743084c108803c871f18341c6c02b012506062d7818086ef00a40128b4686e715dc651436b871a1eac29887f08173062c05c42cd859a352a0a1c62502850d7e6b38e82868b11d445c432599da15e467743159b9a13244e64313859208c2174c4eb096e0dea004c0090c010b9640688070e1e202c0c586c485a7118c10f852485030124025828085870d4c0b983a085570a841518cbc853717946ce4289872614f2134c325066d08a61d28268842f344c035407380e61b1a04cc073013106a60398550831f01cc304415f80e6057a0a5c0730ba5051e039858e828701cc36e412580e61a8a07dc2e90959026e1fc83ba8113116c0a1844a810f0bbc6f54073811201cc6b880868113217c044802b0816102441a809b10ca0f9c6bc409b811220d422b808701f6207427f885f081e102c092886b028e1fcc04d88250352395c1e5895706ed051e42f8089005618ba092c08701f6207442f8089106a115c015845b149215a43f0814501b61fa207dc85f01120b0c33c8649056e20d206ac9e70731022606a885f114e01cc07d812510be21940a38089010e11846d94089810e1184207840b081a10240a582bf0112210c42a885306360e3c2b14089881e103441f8089108d052e207840b081220dc41d8345107104961f083d300e6103c20481250296210c0a287e082970cbc043846112220b641a6893b09fe131a092c40b081a0fb44a18089130d03ee0ac83e1010e1184207840b081a1024172832f07e60fdc15f897f1342136414d8509080d035642f808701aa) (q (ReplayFast.packedGroup 6 0x142c06f81ac80530084028810701aa00a43a840d596a2070c60140298042014408381e90952036c0e4802901aa071206dc021013a052206ac14503c102760e18b4880a3076c24e80510042036c67840518042121406d81c31715006606a80d107c204140838169013a06dc0da801908f6014423081d283d3316c0e18b6483c32dd40e18ca483bb2dac0e18c7a83a711fc22284430a3e0bb405f8497066e0cb41078238813b362410d87530072041c20f83bf08c20f0421b82c903a601544b4851f05e602720e9c22f07ae37ec4f341059b1208840828ca71716070c0de8cf1186a34ac0b681ef03a504166c4822101b6041469581ed02cd041606d8d89044207bc082856102cd036e0ee81c31806329462d8cf3029200940a2845501b507765c48b5116ea2d945c68b49089e00a40a280da82d328dc5ad81bf171104166c4822103de119401c816d1a660a5c082837f02d2074e34a818983c2077c1748270820b32a45ba800108aa32842a4836106fe327a06ac02101a32edc6618c8b18ae03445fb80290ce203546628d6f01b715e406d40d581aa31cc10d850108c603445fb8671176e00a462b8cc30b56097449481fe81ab03445fb8671176e00a462b8c8b1986082c40d825f018a187430d85fd0c5a18f43a581e704760a0a068ccc318ae12a46458bb7006a35c46628d6f0af203446868203043231cc40d825f09e616ec30d863b0d9218b41428511047a07a2068ccc11986322c6b88cc50af235bc62b84a901a2151c06a8c7309e603ce2dd89d081ab35c46628cc10a8e322c068821911b103461098211198a35c45fb4095860e1c8a03bc1050cce35ea010c0951b1201dc10c803908ca00cc465862909b60b1c1f083df06da12d41d78191090e012c086817501a20c54361829303be240c01040d1873a223c29583a880ef00e471c84db07be0db425a83af01a2035428381e30b4601dc36140d5882a238436140d188ca00e41ef80d102b20c4c03c40d188ca232c01c84db1b120ebc163809504420f7c0bc828d1c720f8421589cd03be0a6400380d1065e0c4c1a780d481a31634334884f04ae202204ac94701a2086c23283df007218a426d836d021a012c466821f000e025416383e11c72132c28d82ed0a0a03544e6818908520eac2d180f31bf503561c181d281a3086c23283df0072136c1b6810d043e080c04a82c707c2233452480d5139a1b0c0ef81dd02b20cbc1f3838301a10776466821b08ca0f7c01c84db06da043404a82c701aa273436181df0a3e13bc019821f000e080c1f08e3903a60e0c1f389cb05920a2c2c68c5f19062f3c67b84a904d5074e2a18ce7185e06fc252409588ca0f84466842b09920b5404a803304e607dc28f409587c20b5446684c90856119404a8d8d0a4d06c61c28e9c83230d742fb417b80422e320b4c2051705059e0b381bd17162dd45c68b5116921a4c5c14167983a2e8461a8bdf185a1a4c61b4137898a157a083c16703ba125404481670b7e0134215813708b61bcc6e1829f131612641cb816302ca11cc08383c30d0e2554107823304ca0e0c101817b02d2086c068416789b6074c04481370de6013422d898b09320e5c0c881e302ce11d405483e503621b5412384cf0f9906c6379849f057e06c20e9c0890de6116c71c802f13160e5c0b3833883631bcc22d83971b8612420c8c6f3009a116c28c41378112064409b80150362071c0268495060a1d8413481d283231bcc2bf8581078904de37980890b7e04dc2bf83c4826f022409b85591afd04de00e80150362071c0268495060a1d8404481370aba0bb433981dd085615b4379845b090a0e644e681d70b1a0d5426781910ee9074e0e3801d002a1bcc22d898b1b861b0c1d98506826f156c09b41c7803217da0d8c6f308ea358a0ccc6170cf902e6262809706b602e20c8c7010df21dda0c0c4e91315035652480d482f7116c04489cd089a146c213847508e2083c234408988b610444f380890931056e389836506d101360ad804c82e314b4282404d811e1bcc026833882df13142da84e682db117c23b8d890aae0f720a3c1d70b11042e04b8e0281771f944588257133502760f18ddd14821f6a04ac16f0065024e2a2817a811313ac044408f8f9a226c12b895c80a306d40288146805f12cc180802f08561eca017c02f0a6e00c407b8397011e00bc1d782f91a12117c0e9408f81ee0b140478cbe800f05b40b28006811f32845e18c59012a33a203cc57b0e3d01de009801903622382027c4c30b7219da026c45b0322108201ec753017500860ee81d70c0e013401885f700f2187c1ef803d009e0bfc2fb804b096a0ebc010808f0c2e01dc4e6818903020c44085408f9166167c5328c6319b20cac67e404f85fe012c2a783ef139a0d34675807706e900f6026803103ba0ebc1ef8021009e23842c9859b03b2359425b81fb02c21ce4049826d011e00f204ac2b708ae0e32027c57b009d024e5ec8c6519720e3c666408f837e14bc1598ba51b3630940498c1480ef0b9c61e404f8466067c0ee81d70c0e013425a807900620084027898b0b422994675404f916607740eb860706e21ce45328bd318c60e3c664404d83ba01e42fb83df05fa013402782330092012c0ee84b5077201dc0478221050236b411683390526185c4388199044a089a03bc1790eaa) (ReplayFast.packedGroup 6 0x2e645d08215007a2d245d880f7178615245378579179100f6002800b003a2e640268bab08be06f40e5803d17862f040328bb908ea0bd409c406588b21bec1b4404d842a17e201ec01d1732085400284590016291a012c1bd02b5007601e8bc3009a2f2c002801d1692009c6908bb104322eac03280250d9d019600283eb179100f601e8d71179500f600e8b49000a116454685490c921af4690820904322eaa00ec0051ae2366407b8bcb040608645e18bab0a921c1449582231abe2e82005c00b003a2f0c2a48064803b002c1278243003a00146b88bcb115a348410c8bb117562f2469883ea803b2e6400e8117169100963258570803b03dc2fb803b0c3e2f1c1ef85831742002c12b8243115a06bc309803c801700945e1800b009a2f1c00e800507be2e8423681bf1b2e1a94313803d87be2e844a383b51ae2080c5d88bab17322e9c062822504be079a005c01d004a2f0c07b8bc7000a2f2c00e83df17420b8c00586ad1756192c69e8b9901ae086470b401d807a2d2408b8b99003a00145e584591a42080c10c8bb1175613cc5e48ba70af212a4079401d803a22ca01ecb49022e00f2012c02500cb2f2c08d803d9ae22e62012c11d1692046c5cc83df174200145d8821312562eac10c8332800b00945e18bb7004200145a48b99023200643c340059ae200a45db806500322f245d8802517862f2c22a8549042600845a4811d00d2144436886cb0bae173412c8223000a2f1c18580930a522e82002cbb1179600641098025178615245db80211692047401480651792115403485110da2175c12d82990d9e17843648675007e34641b38005054a2f0401e813280d313cc2788bab17820864478402580d2009401f8029003222d2034c02501660094176821f00f500965db8b9901060b3c5dc83e1119a2d240268bc7004a2f24227811700d217642ef85dd1a4e17242fd86b51c6a0e140398bb10422039424b832f177a39cc5d34083976e009400c802116920abc1e982ef17722f2c5e38451115a2372039c0c1018e398c5e04025804a00845a4401d813a2f1a00ac01d002a0282008c10102060042033c1071795017622284771d4d00f61588029007a0bb445a403f81a2019400c8029007e0764459859f05de05d401b83e105aa014607a876301a628f201fc58b006e1d841f8845d05920d1c1788a2b0d2a12641b1803f08ce36bc6758cd119ba33a46178ce30546129c22a8197071100fe515845d1b9a19fc5324029805200fc039805106e632a201fcca71ae20142014c0d1003201940338d71005212141c34029805200fc6b8805d05e2324c2bc8cd480bb020c652403f99e20bc466940298ad200dc0148ce919e2117417f82c91716337c01f808919e900fe5e48023194e04741b382130a92177c2ee86330bd2096c13f8d9c80530b2c01f805d005200cc71c80838af233ca02ec569004202241df403f859615a401b805d061611741648083007e32642bc808919c1020e2b48bb10af202245e5403f8596017418585690112020c011803f054600dc0578367023a17742f486e91b3a02b42e540af994215e4675406780ce01ce2b480b280cf034400c8065015e03242bc82ef05fa0bec1ed803700522c1c6798cd5089e03341648bcb19c2008c03385411cfa10ec62e4067894e020c1af8341067e008c2ba856f024a1a1403386f5094e11ac151844f01aa1a6a033c023007e17642f28e5500ce36740c28115027e01ca06ac03f054634a42e38295024e0c62066c46501a1032605782ef05f615a46528c93054611ac0598465006e0b2464c84a70192145463440c999523294227819b09e6166434e40af8ad2329c0578203050e31f4106852319e902be01b80af19be119416440af87c20bbc66982fd17160bec6788037179202bc28a8c7c815f020c011803f054602bc09d83f31b3a17942e4822b1c6a06c467240af81061d8c0578ce504f208ac14d40b3843e148a057c19b0ec603d467280c109f2173a056c0c11a7d01961e980d080a30ad419240198032034401ec03d0042362410f821903d207840ee8751079233cc0e18b8c807b38e451581071b12080c10c803d03be127402880db037a2e2c5b2806502f500f66c48219040638e45158107007a2e2c5b28b75171a01965b580d5170900f601e81071456362410c849b08ba00dc0de80ed194e30746268ca919422ec4649811d054600fc032861d0d7215cc73781c9194634ac16483c080cb2ec40118c4d01022a4c6c4821918d2329c62380e30bc217b400880650192033405680af0166063c0f18603039215cc6938e3b0d6239bc0a640ed820e28ac6c48219007a06f4101849d01b730d461b8c11182e30bc06ac4a90af211542dd84f30a92274201ecd890432080c71c810709ba00f402880d5037a2e2c5b28b8d0b3a2daa06acc35186e30442ce8c1680a32dd40de8c1c807b38e451581db1b12086422e8107006e068c695803d07820c3c0288b751952328408e85490f2603b41284051820e28ac71c8d890432076c6958ddd00aa11741eb84a308ee15940b680d500a206245c540d5820e38e46c4821908ba11dc2b2816d03122e32028c4dd0432080c2bc845509721ac435b86bd00a206245b540518b7613cc62c85490a2100a65c5848316e9006606880191b12119401c8021005205a4083822102ce)))) (q (q (ReplayFast.packedGroup 6 0x2ca06cc5810afe036c0478107065e0fc422180bf02ee0c0c1dc8291038e0cb2002c10701b2023c70683f10b02118c0028349083a0cb206cc947011e0cbc18380bb07f6036c2c08463000a0eec2ea861100e609bc0d0801301b2075c52040d9855609ec231852509de15a403980dd08f228d46d080d918c1037643e880504ea219a06dc3f5011d003e379800e81b31bcc26040d78de61d1a013c6f3004d00b6379802c81771bcc05d402f8de600ba06ac6f3116102f637980bc816b1bcc05a40b38de602ca058c6f30161034e379849c815f1bcc05740cf8de616b2056c6f3015903363798350813b1bcc04e40cb8de60d8a048c6f3012103263798396816f1bcc52a40838de6020a051c6f31b8502663798498810b1bcc3fd40818de61ea203fc6f311d901ce2318073043621b2039cd8d0a4901c605180d900e1018603980ca80bf0874393400f893e0094267800f19cd01666a081f1107a044429d818d01e2060c03f812d0262016406e882c8023131404b828f03162104035863f0bd602dc348869900be01846b48d7d0d9a12a40408011010a032448440118132052c2e880110c29032604b81230242073a03ac6f300e9030e21f80c2811b0a2404640c789ae1942062c5db023d01be1d3806e8187111c1c840b786b6085c05b406b86b60f1c03540c185ee02a204ac4db0129014e26d8052800f136c00340bd89b604a205ac4db0c0d02ce26d82e48163136c19440af89b60752056c4db0a0d02ae26d83d88143136c3de409f89b636da04ec4db06ad024e26d84b48123136c1c1408989b6100a043c4db0e55020e26d873c80eb136c0f1407389b60652034c4db0e0d019e26d872080cb136c394404d89b61d7a023c4db0e9d011626d87448087136c381404189b61c3201ec4db0e6100ee26d871a8067136c399400d801a070c0004027872e009a016c19f004f127434340098ea61332000cb7f0012009c0838b8108aa2d8c6a586b90c9600b46908d89000234f45b7402d8012041c0168221004e2e0422a8b631a961adc35e8b69006628ac5bc8549041100ce0048b4716c6009c0838b8108aa352c35c864b0c1a2dba004c00d004e00b45b48b7516fe113c019803908ca2d1c5b181550d621acc69385c90b9a205c2b98261039200ec02081f9037e1d4c5b8800909162dcc2a3854b0a822e0404f8d7105921a9c5a282cc80772dd4019800d16fe2d8c0aa86b30b9a00e43028b711166151c2a68b81010e2de2019cb7f001a2dbc0198b74804f2dd401d8027000200b45b4803d16b2041c5c08221168e0ddc6c48b6f16fe1aec5b182a11a7a12a404081ab0c8500f626e849c804f1374021845f007a13740218b7f16ea2d8c2548b47005a2da40838b8109e6115401a8d0d0406066c112802709362dc4151846f008e0dbc30786570bca18c41ac80450611009e0168b6909e6115422f819b16de00ac074802716f211bc1a28b7080872dd401dc00d09c62dfa016c02d043200d45ba8d891a1a2dfc5b7800d00672d1c015803a805b2dd4016800d16fe00cc5b78725007735e432386b502aa2d8a019cd89005a2dfc101821b170200342a3803300722dd4271844f0086122c35286ab0b921af41cd8b770a16037c02683e1059e2dc46cf8381070a0b4416b833d007617fc5b9404d801a2e042a383310fcd010e0068b7509c60106006846d16b211ac5b88431089e1d4c0e484bb168e1d245b14033801a2dd4271800116de1c945188433084500b6083802d16de1c9400081e5168e2dfc5ba8b6f170234f432685ef0c86349c15089bd16c60a7438482bb0eae15cc7278141027a098c05886390c6e057c31080c303a2010c1ea402d805a2dfc22f8b750072041c5b18b470066137424d8b7105922dcc020803d9b862d62019c08109522e0422a8d4b0d6234a401982c916e500ce18b833d03d62dc2016cb7f16f600040838b8116c62d1c5a2837708aa02f2013c2a1071500966b58904804719ec340865c803b1f1412b8948801f19143c0400d801a00cc5be8ca5176a02d426d8707194a00340198b7d08ca047408b8caf00020f8448e82ef192e35c465c800f18a600cc5be8bb5016a008c65b8d77142617942bb80eb196a0cbc64e400d996e323422b8bb5001a137430686470d6a352c629400d991a32940068bb50062115c26d801d01560f7c03a85c5192e3084156860d193a190c2e48abb06761cec39e833907da360c2908506803b0034350800d194a323422b82f7192e314c2548bb500560d0c3068e7706b2190c2e48abb07be3082007c455196d00365be8c8d194a009c6bc864d0bde2ed46bb8c528017366430f802106050016706811280072f245d384a917620074002800b173235c45e588ad079215e4109823717561b24367800f1a4e192c12e80030ae1002e5d88ba71792001400e8bc708a6002c01682110572291c6d880e70c8619245e0800d1a4e1af401280cf179622b413c8236804b2ec46b88b990422001400e8bc708a6002c0128b531755009610d8590803b041c5e5801d17320014012847708be00f46958091086e112c2518bc9176215e439b403d8bce00960338ba1003a2e6422f803d0446013407b8b49004a12345dc404d807a20f4002800b003a2e645d0804d1756085422c802d1786072c2a48b49032636645e0810903e6367a01ec005003a) (ReplayFast.packedGroup 6 0x15f4154824906161004054813505ba024200dc37b0022004c0a38d83009e05e42bd802f107a08a401a83b90382024c23c401980220f8402883b880270dec0a3866d060e0dec0a380111b060ac4009803f0cda0efa009c05508c20ac41bd8011028e360c03a80610026006c327831f003101561bd81470cda0c1c1bd8147009e00446c182b100aa025c01fc3b9007e006204bc37b028e015e336830a80ab19b4030861903da015423f83a308f900c603b85b100ae06fc0de8031002a00a204ac011010a003414980938af200e202bc4c5051e139402b86cd0ade0dac0a1408f828e0dea046c17d061901361018524801307240044031839200c2014c1c9005100ee0e4803a8097080c026400184060002020c1c9009500b60168040811306cc02040878b12031c0204083840608ca040c2031a4101f6101824c80f704240204075839211ea039c12b008101c610d804080db08640204067833e0102032c19d0081018e078804080c307240da405f8a36010200cc0910031017612b88f880af061402b4035817600d4244899e801301d40c68d8300060ee40ab8131001100be14f81d91371002e01781d70b1200c42b380b9001501662dc835b1be9015e3b6810a806f025c14780370832048c0a585f100ae042a01fc03f011d012e00884890b12131401b804b06b601a412b80108097282c12983ad0cd1004606a87870956017c04380590b62023402e88b3075a01842c484c5009606ec008809d0b6e282c34885410351004606a806706b6035403386f10dde004202ec08d00be12ac0eb805d0b1101860eb84aa80bf360c2554059916a01643c388b3075a0954052803301aa1bd437b8065013a00440a3405d8f0e22cc12183ad01aa022401e86ed0dd6004202cc033115d0026004883c80af0274058825700d900fe41e82d9014e133201ec02f06b6024a018c02104ae090401840398e32070c0de8c42806f062c0c380688053025c0d287ab0156018c05c4015812e13143118d690bea1afc702816f120e1fe2007c039006e117406481810146125417d800f085601d400a8490801f121422e849505e20bec08380a300720ac402b805901220064014803f19a230bc06a88bd007a003c29f405988ba00e424a82f105f6041c0c0809908e6015c6e6803700e225541a6810f05920c6c68180fb0b160a2c396829280af117404c84730302125417d82f1056229944e680190586024201ccd89092a0bec064845d014600e421580b5018e1b0a01cc061092a117404c80a31c7206042398d8907c200e40138109046223840b18439015a0c7c1648323053e01b4048828b0925013623982d300b900d605d89990bd60132001c057010600d41dc8003033100be06a802f04ae09040404057806a1eca001c08300060c9c000805f00e61014078805900f610f40594051812a02440b4403580ae020c03e8003000219cc04d80351ae2176c0cf876301420bbc19780510622099a050cd410ce623143b180a10a520b6416f8393066a0f3c286844b06420df420085bf1475028619383068137020c1dc407d86f60fdc0a8800101e203bc02b8d650b2a0c7c04883b90bb635040a8814f074a075c0d3807d01aa16243c388af0dea019437b801080fb000c193816880f720f449e848100b1000e04180cb0bb600040cf80cf006a015c17a81071456032405b83b9084e014407781f500f6099c03e8091027603441e8800280f7143c0cc40539b062412000c001013601ec1fb808e8003026c000807b00a6169c1ca83b880a70eec07c80011376014c0eb82448137026c19c808e81370b3c000c041004a02fc060807b0136031449b83bb07ee23dc0508277000103060478d89067102fe0128d21054d02f610f8040807700ec40985eb10b502ce327827c8153253400c406b812e01aa052c9130cd2095c443409585b215b4061870b05220c1c15e82bf0896099c1bc801e812700842b38716810b009452b407f840e013a03cc02502d101de005808900d1013e11080408097010412583e880931b0413640438376010646c804105320912020c66904ae21a2012c007004900ce160808e8063020402180b90f1d008638b82570a25001e0038021009e041c350402f80fe08fc042400b808208fc0194007806217dc0258093038e187c1ef8077009e001c010800b033e0884181802f0302009c06580c900920ce407e87eb015e080405a839e8017013c00540778bb60f7c2fb810d00c301e4361404f811e013c17e82f707be012405a8339066a15ac2bd40498bee01240e380a903ae134c3f583b109620182027c07705fa023c19a830f01aa0e9403288a3009e023645780839b060dea03bc0c100ea023c17b82fd06720cd41938d8300ee0d4c0b28741053e237a03bcd830b2a12dc46f8005138101ce2df86e31b060ffa015c1c900e9003e2618136800b00ac0128005043e086c2c0857f01b6023c083851b0a3a0cbc18783db033a003c22680bf02ee01cc1488e5702e101ce05d808302d2025444a80771121003e10f831d0106015c2ea800e80af0f2c482402b8b0215fc0478005020e146c28e832f00560c1c186817705b61134257837d011a029402b402b811e001406c8073043e113418e84a301b6041c1fd832f07e20c3c2b483db0c3e0c0c1d280bb0122000c068802b0dae135467880bd0912)) (q (ReplayFast.packedGroup 4 0x10c016825700ba03fc21c804712ce00dc01d4003800600040408001020e000c03f845f01a6032c1f180b7002e02bc0fe8173004d000e000806701a6032401580870d850006012800500060004046400386f6004c0c6800500c6360c0a384b70b26006400180090772342c2d287df1a060b8402d83a30b7a186200cc37b002600140a3806d017a1b8c02b86ff0129004e0028191000a057400280bd06f6360c00280110026051c033806500da1bfc05d8763001a00e404a80850b5215a414f85bf0b16161422a83c9120205fc1ed800307561adc01a89cd0d7a095c50e8c8080270014047806506ba19cc0dc808900c10016012837b000a1b8c00c841300260066002837b031a36f425b85950b26051c00886e31b0601943a0815302b201cc0e6801b00e212b405d800d025e10441fe8619063e016c0488030800b001c00280190026118c0268445088e01bc04140138026004200cc37b028e19b4002817d060d004e1d0800c800b001c1bd8d830026019c032801b00e21bfc00c80cd077200bc14f83ab02c2058c0b28d7f00b60014045801f04fa0382017c0110332237c0174035802201a402c80210ff100661bd80130022006c03886ff00ca019c6c183e100320a7c02f816501fa00be04880788033006400883e10dca104400680850526) (q (ReplayFast.packedGroup 3 0x24dc0198905028e175400240038002014c0088001120a051c24a8023000619b41db8005803a02ec0088041013e01ac0224003804a003404286ff0af201c401c4001800e000408380050006020400040038006360c0028001090a051c00880bb01a601b437f8009001600f40de84c5002a1b32002c0050002032c001807f08be0f8c06b8017009607f4013816b02c60122002c0030002004406b847501a6019405b807f1b06003c2428147000a0c141d28179002601ec18f809102cd004e05d8011001200f400a85eb004200a2004c077002100160018d830002051c05d801101ae11d4064800f090a0c141d286170f9a) (ReplayFast.packedGroup 0 0x201f400080110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19801 : (runProg 6 (evenMask 217) (s19801,get4 s19801 0) p19801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h42 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5061 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1287 u81 81),Z6108,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2397 u106 106),(R Z7154 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3434⟩,⟨⟨(R u1 Z200 1),(R Z5257 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1519,(R Z6444 u118 118),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z7618,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3729⟩,⟨⟨(R u15 Z513 15),Z5704,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1864,(R Z6644 u104 104),Z1864,Z1864⟩,⟨(R u113 Z2947 113),(R Z7852 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4733 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5829,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2134 u106 106),(R Z6838 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3215,(R (R (R Z4927 u36 36) u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5125 u124 124),Z35,Z35⟩,⟨(R (R Z1337 u92 92) u94 94),Z6166,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2479,(R Z7350 u94 94),Z2479,Z2479⟩,Z3540⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6524 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7713 u94 94) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3773⟩,⟨⟨(R u15 Z619 15),(R (R Z5758 u36 36) u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1905,Z6680,Z1905,Z1905⟩,(R Z3013 u124 124),(R Z4772 u84 84)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5853,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2240,(R (R Z6925 u70 70) u104 104),Z2240,Z2240⟩,(R u127 Z3256 127),(R (R Z4982 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5166,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z1403 28),Z6280,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2527 113),(R Z7395 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3620⟩,⟨⟨Z406,(R (R Z5312 u84 84) u124 124),Z406,Z406⟩,⟨(R Z1759 u106 106),(R Z6564 u118 118),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7751 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3829⟩,⟨⟨Z682,(R Z5779 u36 36),Z682,Z682⟩,⟨Z1990,(R Z6711 u118 118),Z1990,Z1990⟩,(R u28 Z3080 28),(R Z4864 u36 36)⟩,⟨⟨Z980,Z6000,Z980,Z980⟩,⟨Z2302,(R (R Z7016 u70 70) u104 104),Z2302,Z2302⟩,(R u127 Z3298 127),(R (R Z5015 u36 36) u76 76)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5215 u42 42) u84 84) u106 106),Z152,Z152⟩,⟨Z1465,(R Z6332 u85 85),Z1465,Z1465⟩,⟨(R u113 Z2575 113),(R Z7480 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3666⟩,⟨⟨Z455,Z5607,Z455,Z455⟩,⟨Z1800,(R Z6604 u104 104),Z1800,Z1800⟩,⟨Z2870,(R Z7802 u104 104),Z2870,Z2870⟩,Z3882⟩,⟨⟨(R u79 Z742 79),(R (R Z5805 u38 38) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6778,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3163 127),Z4893⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z6072 u70 70),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2358,Z7067,Z2358,Z2358⟩,Z3357,(R (R (R Z5037 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z1292 28),Z6130,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3462⟩,⟨⟨(R u65 Z238 65),(R Z5264 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1553,(R Z6494 u94 94),Z1553,Z1553⟩,⟨Z2665,(R Z7632 u118 118),Z2665,Z2665⟩,Z3745⟩,⟨⟨(R u79 Z550 79),(R Z5719 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1868,(R Z6651 u104 104),Z1868,Z1868⟩,(R u113 Z2956 113),(R Z4747 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z5839 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2203,(R Z6866 u104 104),Z2203,Z2203⟩,(R (R Z3227 u94 94) u118 118),(R (R Z4933 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5131 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1382,(R Z6236 u85 85),Z1382,Z1382⟩,⟨(R Z2504 u104 104),(R Z7363 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3555⟩,⟨⟨(R u79 Z346 79),(R (R Z5290 u84 84) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7717 u94 94) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3795⟩,⟨⟨(R u15 Z634 15),(R Z5764 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1918,Z6686,Z1918,Z1918⟩,(R (R Z3017 u106 106) u124 124),(R (R (R Z4777 u42 42) u84 84) u106 106)⟩,⟨⟨Z936,Z5859,Z936,Z936⟩,⟨Z2249,(R (R Z6943 u70 70) u85 85),Z2249,Z2249⟩,(R u127 Z3260 127),(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5173 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1407 28),Z6290,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2537 113),(R Z7422 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3637⟩,⟨⟨(R u1 Z420 1),(R Z5504 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1763 u106 106),Z6572,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2826 63),Z7762,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩,⟨⟨Z690,(R (R Z5784 u36 36) u124 124),Z690,Z690⟩,⟨Z2015,(R (R Z6724 u70 70) u104 104),Z2015,Z2015⟩,(R u28 Z3087 28),(R (R (R Z4869 u38 38) u42 42) u106 106)⟩,⟨⟨Z1129,Z6012,Z1129,Z1129⟩,⟨Z2319,(R (R (R Z7020 u70 70) u104 104) u118 118),Z2319,Z2319⟩,Z3318,(R (R (R Z5019 u36 36) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5228 u42 42) u84 84) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6348 u85 85),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2596 49),(R (R Z7581 u94 94) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3686⟩,⟨⟨(R Z483 u42 42),Z5643,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1813,Z6619,Z1813,Z1813⟩,⟨(R u88 Z2892 88),(R (R Z7825 u104 104) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R (R Z4053 u76 76) u84 84)⟩,⟨⟨(R u79 Z746 79),(R (R Z5814 u38 38) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2102,(R Z6807 u94 94),Z2102,Z2102⟩,Z3177,(R (R Z4904 u76 76) u84 84)⟩,⟨⟨Z1257,(R Z6080 u70 70),Z1257,Z1257⟩,⟨(R Z2372 u38 38),(R Z7118 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3375,(R (R (R Z5041 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5072 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1300 28),(R Z6143 u104 104),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7300 u85 85) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3498⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5269 u36 36) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6504 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u36 36),(R Z7697 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3758⟩,⟨⟨(R u79 Z557 79),(R (R Z5733 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1885,Z6660,Z1885,Z1885⟩,Z2987,Z4756⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5845 u42 42) u106 106) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2217,Z6878,Z2217,Z2217⟩,(R u127 Z3248 127),(R (R (R Z4959 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5141 u42 42) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1392 u92 92),(R Z6252 u94 94),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2514 49),(R Z7379 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3561⟩,⟨⟨Z357,(R (R (R Z5295 u42 42) u84 84) u106 106),Z357,Z357⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R (R Z7725 u94 94) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3810⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5770 u36 36) u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6692,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u63 Z3037 63),(R Z4783 u84 84)⟩,⟨⟨Z960,Z5882,Z960,Z960⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R (R Z6985 u70 70) u94 94) u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u63 Z3266 63),(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5177 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1411 28),(R Z6310 u85 85),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u49 Z2543 49),(R (R Z7440 u85 85) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3644⟩,⟨⟨(R u1 Z426 1),(R Z5522 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1786 u36 36),Z6584,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2846 127),(R Z7777 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3849⟩,⟨⟨Z710,(R Z5793 u38 38),Z710,Z710⟩,⟨(R Z2027 u104 104),(R Z6741 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3128 63),(R (R Z4876 u42 42) u106 106)⟩,⟨⟨(R Z1154 u24 24),(R Z6030 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2330,(R Z7028 u70 70),Z2330,Z2330⟩,Z3324,(R (R Z5025 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5238 u38 38) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1503,Z6416,Z1503,Z1503⟩,⟨(R u113 Z2621 113),(R Z7587 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3691⟩,⟨⟨Z502,(R Z5653 u36 36),Z502,Z502⟩,⟨Z1847,Z6627,Z1847,Z1847⟩,⟨(R u49 Z2920 49),(R (R Z7830 u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4207 u84 84)⟩,⟨⟨(R u79 Z750 79),(R (R Z5820 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2108 u42 42),(R Z6830 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3189,(R Z4910 u76 76)⟩,⟨⟨Z1264,(R Z6092 u70 70),Z1264,Z1264⟩,⟨Z2382,(R Z7125 u94 94),Z2382,Z2382⟩,Z3392,(R (R Z5045 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5105 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1322 82),Z6152,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2454,Z7331,Z2454,Z2454⟩,Z3521⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1606,(R Z6512 u94 94),Z1606,Z1606⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z7705 u94 94) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3764⟩,⟨⟨Z580,(R (R Z5753 u36 36) u38 38),Z580,Z580⟩,⟨(R Z1896 u38 38),(R Z6668 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2991 u42 42),Z4765⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5849 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2235,(R (R Z6894 u70 70) u104 104),Z2235,Z2235⟩,(R u127 Z3252 127),(R (R Z4969 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5152 u36 36),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u28 Z1399 28),Z6264,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u49 Z2522 49),Z7389,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3595⟩,⟨⟨(R Z378 u24 24),(R Z5307 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6559,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2775 u22 22),(R Z7731 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3816⟩,⟨⟨(R u79 Z660 79),(R Z5774 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6703 u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u127 Z3062 127),Z4858⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5960,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7002 u70 70) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u63 Z3272 63),(R (R Z5010 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5187,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1418 28),(R (R Z6323 u85 85) u104 104),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2549 49),(R (R Z7469 u85 85) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3651⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5570 u42 42) u106 106) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1796,(R Z6596 u118 118),Z1796,Z1796⟩,⟨(R u127 Z2852 127),Z7790,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R (R Z5798 u38 38) u42 42) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2040,(R Z6768 u94 94),Z2040,Z2040⟩,(R u127 Z3152 127),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6052 u70 70),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2347,(R Z7035 u70 70),Z2347,Z2347⟩,Z3351,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5246 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1510,Z6430,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z7613 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5678 u38 38) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1854,(R Z6636 u104 104),Z1854,Z1854⟩,⟨(R u49 Z2932 49),Z7845,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4237 u84 84)⟩,⟨⟨(R u79 Z754 79),Z5824,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,(R Z6834 u94 94),Z2125,Z2125⟩,Z3195,(R Z4920 u76 76)⟩,⟨⟨(R Z1282 u81 81),(R Z6098 u70 70),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2390,Z7136,Z2390,Z2390⟩,Z3412,(R (R Z5052 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5062 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1288,(R Z6112 u85 85),Z1288,Z1288⟩,⟨Z2398,(R Z7155 u104 104),Z2398,Z2398⟩,Z3452⟩,⟨⟨(R u1 Z201 1),(R (R Z5259 u38 38) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1521 u22 22),Z6446,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2645,Z7623,Z2645,Z2645⟩,Z3733⟩,⟨⟨(R u15 Z517 15),(R (R Z5708 u36 36) u38 38),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1865 u104 104),(R (R Z6647 u104 104) u118 118),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2952 113),(R Z4738 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z5833 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,(R Z6863 u104 104),Z2135,Z2135⟩,(R Z3224 u118 118),(R (R (R Z4928 u38 38) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5126,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z6167,Z1341,Z1341⟩,⟨Z2492,(R (R Z7351 u94 94) u118 118),Z2492,Z2492⟩,Z3542⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6528 u94 94) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z7714 u94 94) u104 104),Z2700,Z2700⟩,Z3774⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5759 u36 36) u38 38) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1906,(R Z6682 u118 118),Z1906,Z1906⟩,(R (R Z3014 u106 106) u124 124),(R (R Z4774 u36 36) u84 84)⟩,⟨⟨Z917,Z5854,Z917,Z917⟩,⟨Z2241,(R Z6929 u70 70),Z2241,Z2241⟩,(R u127 Z3257 127),(R (R (R Z4984 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5168,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1404 28),Z6282,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2530 113),Z7396,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨(R u1 Z408 1),Z5431,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1760 u106 106),Z6566,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2814 63),(R (R Z7752 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨Z686,(R Z5780 u36 36),Z686,Z686⟩,⟨Z2001,(R Z6712 u118 118),Z2001,Z2001⟩,Z3082,(R Z4865 u36 36)⟩,⟨⟨(R u28 Z990 28),(R Z6003 u104 104),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2303,(R (R Z7017 u70 70) u104 104),Z2303,Z2303⟩,(R u127 Z3300 127),(R (R Z5016 u36 36) u76 76)⟩⟩,⟨⟨⟨Z158,(R Z5222 u84 84),Z158,Z158⟩,⟨Z1470,(R Z6336 u85 85),Z1470,Z1470⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7482 u85 85),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3668⟩,⟨⟨Z459,(R (R Z5615 u36 36) u124 124),Z459,Z459⟩,⟨Z1808,Z6608,Z1808,Z1808⟩,⟨Z2871,(R Z7818 u104 104),Z2871,Z2871⟩,Z3884⟩,⟨⟨(R u79 Z743 79),(R (R Z5809 u38 38) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2095,(R (R Z6782 u85 85) u94 94),Z2095,Z2095⟩,(R u127 Z3164 127),Z4895⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z6075 u70 70) u104 104),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2364,(R (R Z7071 u85 85) u94 94),Z2364,Z2364⟩,Z3359,(R (R (R Z5038 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5069 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1294,Z6132,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7166,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3463⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5266 u84 84) u124 124),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z7690 u94 94) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3746⟩,⟨⟨(R u79 Z551 79),(R (R Z5723 u38 38) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1869 u104 104),(R Z6652 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2958 113),(R Z4748 u76 76)⟩,⟨⟨(R u15 Z767 15),(R (R Z5840 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2204,(R (R Z6867 u104 104) u118 118),Z2204,Z2204⟩,(R (R Z3228 u94 94) u118 118),(R (R (R Z4935 u76 76) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5136 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1388 u92 92),Z6242,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2505 u104 104),Z7365,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3557⟩,⟨⟨Z349,(R (R (R Z5292 u42 42) u84 84) u106 106),Z349,Z349⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),(R Z7720 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3797⟩,⟨⟨(R u79 Z645 79),(R Z5765 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1919,Z6687,Z1919,Z1919⟩,(R u63 Z3019 63),(R Z4780 u84 84)⟩,⟨⟨Z937,(R Z5860 u124 124),Z937,Z937⟩,⟨Z2252,(R (R Z6964 u70 70) u104 104),Z2252,Z2252⟩,(R u127 Z3261 127),(R (R Z4989 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5174 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1408 28),Z6291,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7436 u85 85) u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3639⟩,⟨⟨(R u1 Z421 1),Z5509,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1765,(R Z6575 u104 104),Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R Z7766 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3843⟩,⟨⟨Z691,(R (R (R Z5789 u38 38) u42 42) u106 106),Z691,Z691⟩,⟨Z2016,(R Z6727 u70 70),Z2016,Z2016⟩,(R u28 Z3089 28),(R Z4872 u38 38)⟩,⟨⟨Z1141,Z6020,Z1141,Z1141⟩,⟨Z2326,(R (R Z7021 u70 70) u104 104),Z2326,Z2326⟩,Z3319,(R (R Z5021 u38 38) u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5235 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1496 u94 94),(R Z6408 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2597 49),(R Z7583 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3688⟩,⟨⟨(R Z484 u42 42),(R Z5648 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1814,Z6620,Z1814,Z1814⟩,⟨(R u88 Z2903 88),(R Z7826 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,(R Z4201 u84 84)⟩,⟨⟨(R u79 Z747 79),(R (R Z5817 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2104 u42 42),(R Z6811 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3182,(R Z4906 u76 76)⟩,⟨⟨Z1259,(R Z6082 u70 70),Z1259,Z1259⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7119 u94 94),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3376,(R Z5042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5100 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1301 28),(R Z6144 u104 104),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7304 u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3500⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R (R Z5270 u36 36) u42 42) u84 84) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6505 u94 94) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2679,(R (R Z7698 u94 94) u104 104),Z2679,Z2679⟩,Z3761⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5736 u42 42) u106 106) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1892 u38 38),Z6663,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2988 u42 42),Z4757⟩,⟨⟨(R u79 Z794 79),(R (R Z5846 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2223,(R Z6881 u118 118),Z2223,Z2223⟩,(R u127 Z3249 127),(R (R Z4964 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5146 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1396 28),Z6254,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u49 Z2515 49),(R Z7380 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3585⟩,⟨⟨Z364,(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124),Z364,Z364⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6548,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7726 u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3811⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5771 u36 36) u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6696 u118 118),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u127 Z3056 127),(R Z4836 u124 124)⟩,⟨⟨Z963,Z5915,Z963,Z963⟩,⟨Z2273,(R (R Z6987 u70 70) u94 94),Z2273,Z2273⟩,(R u63 Z3267 63),(R (R Z5003 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5179,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1412 28),(R Z6312 u85 85),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2544 49),(R (R Z7441 u85 85) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3645⟩,⟨⟨(R u65 Z434 65),Z5531,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1787 u36 36),Z6588,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R (R Z7780 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3854⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5794 u38 38) u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2028 u104 104),Z6744,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3138 63),Z4878⟩,⟨⟨(R u88 Z1161 88),(R Z6032 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2338,(R Z7030 u70 70),Z2338,Z2338⟩,Z3325,(R (R (R Z5027 u38 38) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5240 u42 42) u84 84) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1504,(R Z6423 u104 104),Z1504,Z1504⟩,⟨(R u113 Z2622 113),(R Z7590 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3696⟩,⟨⟨(R Z506 u76 76),(R (R Z5656 u42 42) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1848,Z6628,Z1848,Z1848⟩,⟨(R u49 Z2921 49),(R Z7831 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4221 u84 84)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5821 u42 42) u106 106) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2109,(R Z6831 u94 94),Z2109,Z2109⟩,Z3191,(R (R (R Z4914 u42 42) u76 76) u106 106)⟩,⟨⟨Z1265,(R (R Z6094 u70 70) u118 118),Z1265,Z1265⟩,⟨Z2383,(R (R Z7126 u94 94) u118 118),Z2383,Z2383⟩,Z3395,(R Z5047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1323 82),Z6156,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2465,(R Z7344 u94 94),Z2465,Z2465⟩,Z3522⟩,⟨⟨(R u15 Z315 15),(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u28 Z1618 28),(R Z6514 u94 94),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2696 u84 84),(R Z7707 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3765⟩,⟨⟨(R u28 Z581 28),(R (R (R (R Z5754 u36 36) u38 38) u42 42) u106 106),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1899,Z6671,Z1899,Z1899⟩,Z2998,(R Z4766 u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5850 u42 42) u106 106) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2236,(R Z6896 u70 70),Z2236,Z2236⟩,(R u127 Z3253 127),(R (R (R Z4972 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5153 u36 36),Z88,Z88⟩,⟨(R u28 Z1400 28),(R Z6268 u104 104),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u49 Z2524 49),(R Z7390 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3598⟩,⟨⟨(R u88 Z385 88),(R (R Z5308 u84 84) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6560,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7732 u94 94) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3817⟩,⟨⟨Z671,(R Z5775 u36 36),Z671,Z671⟩,⟨Z1977,(R Z6704 u118 118),Z1977,Z1977⟩,(R u127 Z3063 127),(R (R Z4859 u36 36) u38 38)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5968,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7006 u70 70),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u127 Z3292 127),(R Z5011 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5188 u124 124),Z139,Z139⟩,⟨(R u28 Z1420 28),(R (R Z6324 u85 85) u104 104),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u113 Z2569 113),(R (R Z7471 u85 85) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3661⟩,⟨⟨(R u65 Z446 65),Z5587,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1797,Z6599,Z1797,Z1797⟩,⟨Z2855,(R Z7796 u118 118),Z2855,Z2855⟩,Z3875⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z5799 u38 38) u42 42) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2050,(R Z6772 u104 104),Z2050,Z2050⟩,(R u127 Z3153 127),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z6058 u70 70) u94 94),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2348,(R (R Z7036 u70 70) u118 118),Z2348,Z2348⟩,Z3352,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5247 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1512,Z6432,Z1512,Z1512⟩,⟨(R u113 Z2633 113),(R Z7615 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨(R Z510 u106 106),(R (R Z5692 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1858,(R Z6639 u104 104),Z1858,Z1858⟩,⟨(R u113 Z2940 113),(R Z7846 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R (R Z4593 u38 38) u42 42) u106 106)⟩,⟨⟨(R u79 Z755 79),Z5825,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2130 u106 106),(R Z6835 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3196,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨(R Z1283 u81 81),(R Z6099 u70 70),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2394,Z7144,Z2394,Z2394⟩,Z3417,(R (R Z5054 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5063 u36 36) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z1289 28),Z6120,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2400 u106 106),(R (R Z7156 u104 104) u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3458⟩,⟨⟨(R u1 Z211 1),(R Z5260 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1522 u22 22),Z6447,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2647,Z7626,Z2647,Z2647⟩,Z3735⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1866 u104 104),(R (R Z6648 u104 104) u118 118),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2953 113),(R Z4743 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z5835 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2189,(R Z6864 u104 104),Z2189,Z2189⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5127,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1343 28),Z6168,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2501 u104 104),(R Z7352 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3543⟩,⟨⟨(R u79 Z343 79),(R Z5288 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6531 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z7715 u94 94) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3793⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5761 u36 36) u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1907,(R Z6683 u118 118),Z1907,Z1907⟩,(R (R Z3015 u106 106) u124 124),(R (R Z4775 u38 38) u84 84)⟩,⟨⟨Z922,(R Z5855 u124 124),Z922,Z922⟩,⟨Z2242,(R Z6931 u70 70),Z2242,Z2242⟩,(R u127 Z3258 127),(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5169,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z1405 28),(R Z6286 u118 118),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u113 Z2531 113),(R Z7397 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633⟩,⟨⟨(R u1 Z414 1),Z5443,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1761,Z6567,Z1761,Z1761⟩,⟨(R u63 Z2815 63),(R Z7753 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩,⟨⟨Z688,(R (R Z5781 u36 36) u124 124),Z688,Z688⟩,⟨Z2002,(R Z6713 u70 70),Z2002,Z2002⟩,Z3085,(R (R Z4866 u36 36) u124 124)⟩,⟨⟨(R Z1046 u22 22),(R Z6004 u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2316,(R (R Z7018 u70 70) u104 104),Z2316,Z2316⟩,(R Z3316 u124 124),(R (R Z5017 u36 36) u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5224 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1471,(R (R Z6344 u85 85) u118 118),Z1471,Z1471⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7487 u85 85),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3670⟩,⟨⟨Z480,(R (R Z5623 u38 38) u124 124),Z480,Z480⟩,⟨Z1809,Z6612,Z1809,Z1809⟩,⟨(R Z2883 u24 24),(R (R Z7821 u104 104) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3885⟩,⟨⟨(R u79 Z744 79),(R Z5811 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2096,(R (R Z6786 u85 85) u104 104),Z2096,Z2096⟩,(R u127 Z3165 127),(R Z4899 u124 124)⟩,⟨⟨Z1235,(R (R Z6076 u70 70) u104 104),Z1235,Z1235⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7081 u85 85),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3372,(R (R (R Z5039 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5070 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1295,Z6136,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7171,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3465⟩,⟨⟨(R Z269 u38 38),(R Z5267 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6496 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u36 36),(R Z7694 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3747⟩,⟨⟨(R u79 Z555 79),Z5729,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1870 u104 104),Z6654,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2961,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5841 u42 42) u106 106) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2210,(R Z6868 u104 104),Z2210,Z2210⟩,(R (R Z3229 u94 94) u118 118),(R (R Z4936 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5137,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1389 u92 92),Z6244,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2510 49),(R Z7377 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3559⟩,⟨⟨Z353,(R (R (R Z5293 u42 42) u84 84) u106 106),Z353,Z353⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6543 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7723 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3799⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5768 u36 36) u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1923,Z6688,Z1923,Z1923⟩,(R u63 Z3024 63),(R Z4781 u84 84)⟩,⟨⟨Z940,(R Z5864 u124 124),Z940,Z940⟩,⟨Z2261,(R Z6968 u70 70),Z2261,Z2261⟩,(R u127 Z3263 127),(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5175 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1409 28),Z6292,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2541,(R (R (R Z7437 u85 85) u94 94) u104 104),Z2541,Z2541⟩,Z3641⟩,⟨⟨(R u1 Z423 1),Z5510,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1782,(R Z6576 u104 104),Z1782,Z1782⟩,⟨(R u127 Z2837 127),Z7767,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩,⟨⟨Z694,(R Z5791 u38 38),Z694,Z694⟩,⟨(R Z2024 u104 104),(R Z6728 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u28 Z3091 28),(R Z4873 u38 38)⟩,⟨⟨Z1142,(R Z6024 u118 118),Z1142,Z1142⟩,⟨Z2327,(R Z7024 u70 70),Z2327,Z2327⟩,Z3320,(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5236 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6410,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2598 49),(R Z7585 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3689⟩,⟨⟨(R Z485 u42 42),(R Z5650 u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1817,(R Z6623 u118 118),Z1817,Z1817⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7828 u104 104) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,(R Z4203 u84 84)⟩,⟨⟨(R u79 Z748 79),(R (R Z5818 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2105 u42 42),Z6817,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3185,(R Z4908 u76 76)⟩,⟨⟨Z1260,(R Z6084 u70 70),Z1260,Z1260⟩,⟨Z2376,(R (R Z7121 u94 94) u104 104),Z2376,Z2376⟩,Z3378,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1304 28),Z6148,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7306 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5273 u36 36) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6507 u94 94) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2685,(R Z7700 u94 94),Z2685,Z2685⟩,Z3762⟩,⟨⟨(R u28 Z573 28),(R (R Z5737 u42 42) u106 106),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1893 u38 38),Z6664,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2989 u42 42),Z4760⟩,⟨⟨(R Z810 u76 76),(R (R Z5847 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2224,Z6882,Z2224,Z2224⟩,(R u127 Z3250 127),(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5147,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u28 Z1397 28),Z6256,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u49 Z2518 49),(R (R Z7381 u104 104) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3587⟩,⟨⟨Z366,(R (R (R Z5297 u42 42) u84 84) u106 106),Z366,Z366⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6552,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2755,(R Z7727 u94 94),Z2755,Z2755⟩,Z3813⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5772 u36 36) u42 42) u106 106) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6699,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u127 Z3057 127),Z4838⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5922,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6989 u70 70) u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u63 Z3269 63),(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5183,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1413 28),(R Z6316 u85 85),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2546 49),(R (R Z7443 u85 85) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3647⟩,⟨⟨(R u65 Z437 65),(R Z5532 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1788 u36 36),Z6592,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7781 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5796 u38 38) u42 42) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2038,Z6747,Z2038,Z2038⟩,(R u63 Z3140 63),(R Z4881 u124 124)⟩,⟨⟨(R Z1181 u85 85),(R Z6038 u70 70),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2344,(R Z7031 u70 70),Z2344,Z2344⟩,Z3326,(R (R (R Z5029 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5243 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1506,(R Z6424 u104 104),Z1506,Z1506⟩,⟨(R u113 Z2623 113),Z7596,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3697⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5662,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1852,(R Z6631 u104 104),Z1852,Z1852⟩,⟨(R u49 Z2927 49),(R (R Z7832 u104 104) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R (R Z4225 u42 42) u84 84) u106 106)⟩,⟨⟨(R u79 Z752 79),(R (R Z5822 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2121,(R (R Z6832 u94 94) u104 104),Z2121,Z2121⟩,Z3192,(R Z4917 u76 76)⟩,⟨⟨Z1267,(R (R Z6095 u70 70) u118 118),Z1267,Z1267⟩,⟨Z2388,(R Z7127 u94 94),Z2388,Z2388⟩,Z3397,(R (R Z5049 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5115,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,Z6160,Z1324,Z1324⟩,⟨Z2469,(R (R Z7346 u94 94) u104 104),Z2469,Z2469⟩,Z3524⟩,⟨⟨(R u15 Z318 15),(R (R Z5281 u38 38) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1619 28),(R Z6516 u94 94),(R u28 Z1619 28),(R u28 Z1619 28)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7709 u94 94),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3767⟩,⟨⟨(R u28 Z585 28),(R (R Z5756 u36 36) u38 38),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1900,Z6672,Z1900,Z1900⟩,Z3009,Z4767⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R (R Z5851 u42 42) u106 106),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2237,(R Z6898 u70 70),Z2237,Z2237⟩,(R u127 Z3254 127),(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1401 28),Z6272,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2525 113),Z7391,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3602⟩,⟨⟨(R u88 Z396 88),(R Z5309 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1750,(R Z6562 u118 118),Z1750,Z1750⟩,⟨(R (R Z2777 u22 22) u38 38),Z7736,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3823⟩,⟨⟨Z676,(R (R Z5777 u36 36) u124 124),Z676,Z676⟩,⟨Z1978,Z6707,Z1978,Z1978⟩,(R Z3068 u124 124),(R Z4860 u36 36)⟩,⟨⟨(R u28 Z978 28),(R Z5985 u94 94),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2295,(R (R Z7009 u70 70) u104 104),Z2295,Z2295⟩,(R u127 Z3293 127),(R (R (R Z5012 u36 36) u38 38) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5190 u124 124),Z141,Z141⟩,⟨Z1447,(R Z6328 u85 85),Z1447,Z1447⟩,⟨(R u113 Z2570 113),(R (R Z7473 u85 85) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3663⟩,⟨⟨(R u65 Z449 65),Z5597,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1798,Z6600,Z1798,Z1798⟩,⟨Z2859,(R Z7798 u104 104),Z2859,Z2859⟩,Z3880⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5800 u38 38) u42 42) u106 106) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6775,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3154 127),(R (R (R Z4887 u42 42) u106 106) u124 124)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6062 u70 70),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2351,(R Z7057 u94 94),Z2351,Z2351⟩,Z3353,(R (R Z5034 u76 76) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5248 u36 36) u84 84),Z194,Z194⟩,⟨Z1513,Z6436,Z1513,Z1513⟩,⟨(R u113 Z2634 113),(R (R Z7616 u104 104) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3722⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5700 u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1859,(R Z6640 u104 104),Z1859,Z1859⟩,⟨(R u113 Z2943 113),Z7847,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R (R Z4596 u38 38) u42 42) u106 106)⟩,⟨⟨(R u79 Z757 79),(R Z5826 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2131 u106 106),(R Z6836 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3197,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨(R Z1285 u81 81),(R Z6100 u70 70),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2395 u106 106),Z7151,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3418,(R (R Z5056 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5065 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1291 28),(R Z6128 u94 94),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2401,(R Z7157 u104 104),Z2401,Z2401⟩,Z3460⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1525 u22 22),Z6448,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2652,Z7631,Z2652,Z2652⟩,Z3739⟩,⟨⟨(R u15 Z531 15),(R Z5712 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1867 u104 104),(R Z6649 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2955 113),(R (R (R Z4744 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z765 15),(R (R Z5838 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2191,(R Z6865 u104 104),Z2191,Z2191⟩,(R Z3226 u94 94),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5128 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,(R Z6234 u85 85),Z1355,Z1355⟩,⟨(R Z2502 u104 104),Z7361,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3553⟩,⟨⟨(R u79 Z344 79),(R Z5289 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6532 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3794⟩,⟨⟨(R u15 Z631 15),(R Z5763 u36 36),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1911,(R Z6684 u118 118),Z1911,Z1911⟩,(R Z3016 u106 106),(R Z4776 u84 84)⟩,⟨⟨Z925,Z5857,Z925,Z925⟩,⟨Z2248,(R (R (R Z6939 u70 70) u85 85) u104 104),Z2248,Z2248⟩,(R u127 Z3259 127),(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5172 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1406 28),(R Z6288 u118 118),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u113 Z2534 113),(R (R Z7416 u85 85) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3635⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5492 u42 42) u106 106) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1762 u106 106),Z6568,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2820 63),Z7760,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3832⟩,⟨⟨Z689,(R Z5783 u36 36),Z689,Z689⟩,⟨Z2003,(R (R Z6720 u70 70) u94 94),Z2003,Z2003⟩,(R u28 Z3086 28),(R Z4868 u38 38)⟩,⟨⟨(R Z1048 u22 22),Z6008,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2318,(R (R Z7019 u70 70) u104 104),Z2318,Z2318⟩,Z3317,(R (R Z5018 u36 36) u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5225 u36 36) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6347 u85 85),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2594,(R (R Z7488 u85 85) u118 118),Z2594,Z2594⟩,Z3684⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5636 u42 42) u106 106) u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1812,Z6616,Z1812,Z1812⟩,⟨(R Z2884 u24 24),(R Z7824 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3886⟩,⟨⟨(R u79 Z745 79),(R (R Z5812 u38 38) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2099,(R Z6790 u85 85),Z2099,Z2099⟩,(R u127 Z3166 127),(R Z4901 u124 124)⟩,⟨⟨Z1256,(R Z6078 u70 70),Z1256,Z1256⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7096 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3373,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5071 u84 84) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1298,Z6140,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7172 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3467⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6500 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u36 36),(R (R Z7695 u94 94) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3756⟩,⟨⟨(R u79 Z556 79),(R Z5730 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,(R Z2986 u42 42),(R Z4751 u84 84)⟩,⟨⟨(R u79 Z788 79),(R (R Z5843 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2212,(R Z6876 u118 118),Z2212,Z2212⟩,(R u63 Z3247 63),(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5138 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1390 u92 92),(R Z6250 u94 94),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2511 49),(R Z7378 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨Z354,(R (R (R Z5294 u42 42) u84 84) u106 106),Z354,Z354⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6544 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7724 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5769 u36 36) u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1955,Z6691,Z1955,Z1955⟩,(R u63 Z3025 63),(R (R Z4782 u84 84) u124 124)⟩,⟨⟨Z941,(R Z5869 u124 124),Z941,Z941⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6970 u70 70),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u63 Z3265 63),(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5176 u42 42) u106 106) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1410 28),(R Z6300 u85 85),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2542 49),(R (R Z7439 u85 85) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3642⟩,⟨⟨(R u1 Z424 1),Z5521,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1783,Z6580,Z1783,Z1783⟩,⟨(R u127 Z2840 127),(R Z7768 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩,⟨⟨Z704,(R Z5792 u38 38),Z704,Z704⟩,⟨(R Z2025 u104 104),(R Z6737 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3127 63),(R (R Z4874 u38 38) u124 124)⟩,⟨⟨(R Z1153 u24 24),Z6027,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2329,(R Z7027 u70 70),Z2329,Z2329⟩,Z3323,(R (R Z5023 u38 38) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5237 u36 36) u84 84),Z174,Z174⟩,⟨Z1501,Z6412,Z1501,Z1501⟩,⟨(R u49 Z2610 49),(R (R Z7586 u94 94) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3690⟩,⟨⟨Z491,(R Z5652 u124 124),Z491,Z491⟩,⟨Z1846,(R Z6624 u118 118),Z1846,Z1846⟩,⟨Z2912,(R Z7829 u104 104),Z2912,Z2912⟩,(R Z4205 u84 84)⟩,⟨⟨(R u79 Z749 79),(R (R Z5819 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2107 u42 42),(R Z6829 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3186,(R Z4909 u76 76)⟩,⟨⟨Z1262,(R Z6088 u70 70),Z1262,Z1262⟩,⟨Z2377,(R Z7123 u94 94),Z2377,Z2377⟩,Z3380,(R Z5044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,Z6150,Z1307,Z1307⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7325 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z308 15),(R (R Z5274 u36 36) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6508 u94 94) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2694 u124 124),(R Z7702 u94 94),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3763⟩,⟨⟨(R u28 Z579 28),Z5738,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1894 u38 38),(R Z6667 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2990 u42 42),Z4764⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5848 u42 42) u106 106) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2229,(R (R Z6890 u70 70) u94 94),Z2229,Z2229⟩,(R u127 Z3251 127),(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5149 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1398 28),Z6260,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u49 Z2520 49),(R Z7382 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3594⟩,⟨⟨(R Z377 u24 24),(R Z5303 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6556,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7730 u94 94) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3814⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5773 u36 36) u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6700,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u127 Z3061 127),Z4848⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5951,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6994 u70 70) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3270 63),(R (R (R Z5005 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5185 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1414 28),(R Z6320 u85 85),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2547 49),(R (R Z7446 u85 85) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3649⟩,⟨⟨(R u65 Z440 65),Z5541,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1789 u36 36),(R Z6595 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2850 127),Z7788,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R (R Z5797 u38 38) u42 42) u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2039,(R Z6764 u85 85),Z2039,Z2039⟩,(R u127 Z3151 127),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6040 u70 70),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2345,(R (R Z7034 u70 70) u118 118),Z2345,Z2345⟩,Z3328,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5245 u84 84) u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1507,Z6428,Z1507,Z1507⟩,⟨(R u113 Z2624 113),Z7604,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3701⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5663 u36 36) u38 38),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1853,(R Z6632 u104 104),Z1853,Z1853⟩,⟨(R u49 Z2930 49),(R Z7844 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R (R Z4227 u42 42) u84 84) u106 106)⟩,⟨⟨(R u79 Z753 79),Z5823,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2122,(R Z6833 u94 94),Z2122,Z2122⟩,Z3194,(R Z4918 u76 76)⟩,⟨⟨Z1268,(R (R Z6096 u70 70) u118 118),Z1268,Z1268⟩,⟨Z2389,(R Z7130 u104 104),Z2389,Z2389⟩,Z3399,(R Z5051 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5116,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1334 82),(R Z6164 u118 118),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2478,(R Z7348 u94 94),Z2478,Z2478⟩,Z3536⟩,⟨⟨(R u15 Z320 15),(R (R Z5282 u38 38) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z6520 u94 94),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7712 u94 94) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3771⟩,⟨⟨Z587,(R (R Z5757 u36 36) u38 38),Z587,Z587⟩,⟨Z1901,Z6676,Z1901,Z1901⟩,(R (R Z3012 u106 106) u124 124),(R Z4771 u84 84)⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R (R Z5852 u42 42) u106 106) u124 124),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2238,(R Z6900 u70 70),Z2238,Z2238⟩,(R u127 Z3255 127),(R (R Z4981 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5165 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1402 28),Z6276,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2526 113),Z7392,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3613⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5310 u84 84) u124 124),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1751,(R Z6563 u118 118),Z1751,Z1751⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7749 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3826⟩,⟨⟨Z679,(R Z5778 u36 36),Z679,Z679⟩,⟨Z1989,Z6708,Z1989,Z1989⟩,Z3073,(R Z4863 u36 36)⟩,⟨⟨(R u28 Z979 28),Z5996,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2300,(R Z7013 u70 70),Z2300,Z2300⟩,(R u127 Z3294 127),(R (R (R (R Z5014 u36 36) u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z146,(R Z5210 u84 84),Z146,Z146⟩,⟨Z1452,(R Z6330 u85 85),Z1452,Z1452⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7479 u85 85),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3665⟩,⟨⟨(R u65 Z452 65),(R Z5606 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1799,(R Z6603 u104 104),Z1799,Z1799⟩,⟨Z2860,(R (R Z7801 u104 104) u118 118),Z2860,Z2860⟩,Z3881⟩,⟨⟨(R u15 Z741 15),(R Z5803 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6777 u118 118),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3162 127),(R (R Z4888 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6068 u70 70),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2352,(R Z7061 u104 104),Z2352,Z2352⟩,Z3355,(R (R (R Z5036 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1516,Z6440,Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R Z7617 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3726⟩,⟨⟨Z512,Z5701,Z512,Z512⟩,⟨Z1860,(R Z6643 u104 104),Z1860,Z1860⟩,⟨(R u113 Z2946 113),(R Z7848 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4660 u42 42) u106 106)⟩,⟨⟨Z758,Z5828,Z758,Z758⟩,⟨(R Z2133 u106 106),(R (R Z6837 u94 94) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3209,(R (R Z4926 u76 76) u84 84)⟩,⟨⟨(R Z1286 u81 81),Z6106,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2396 u106 106),(R Z7153 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3420,(R Z5060 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19801 ok19801)
