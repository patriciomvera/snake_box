import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29426 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 111057654333476) (lf 155653)) (node (lf 100616656707719) (lf 954855485616750616) (lf 100616656707719) (lf 100616656707719)) (node (lf 581701) (lf 1117024657037197364) (lf 581701) (lf 581701)) (node (lf 7315693637) (lf 936823494652854280) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 1135014319756378152) (lf 8707854088174666743850) (lf 13624254603)) (node (lf 7315365925) (lf 1135024762163740696) (lf 7315365925) (lf 7315365925)) (node (lf 114912858267791) (lf 1135023662652096588) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 1098955282677268492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 123156241842252) (lf 9002839868166017318962) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 7084333443002902364200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 936823495659749384) (lf 7852433429) (lf 7852433429)) (node (lf 2072769) (lf 1098955282677825548) (lf 2072769) (lf 2072769))) (node (node (lf 121506840682645) (lf 9297942718657935556624) (lf 8707854098070271393852) (lf 121506840682645)) (node (lf 68723570860085) (lf 1008901980485484590) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 114356189388880) (lf 51133398294605) (lf 51133398294605)) (node (lf 3522881) (lf 909818389160312868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 1080953530431176720) (lf 828753594659766310) (lf 1089541)) (node (lf 31338833174537) (lf 100059182432280) (lf 31338833174537) (lf 31338833174537)) (node (lf 663561) (lf 8855446061760190873654) (lf 663561) (lf 663561)) (node (lf 66528037642281) (lf 8117396129536604045320) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79174300680324) (lf 107214597963828) (lf 990893079265738800) (lf 79174300680324)) (node (lf 7583703087) (lf 8264898035527627112476) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412305) (lf 8855392031758801862734) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135043461982863572) (lf 909804095509233676) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 116558702747794) (lf 1008923977362178134) (lf 9002920932959310135346) (lf 116558702747794)) (node (lf 31339772813353) (lf 819747496258879528) (lf 31339772813353) (lf 31339772813353)) (node (lf 990909030104334484) (lf 882786897200971796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211529) (lf 8707628896098669903892) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 8855301925681393827856) (lf 9002956971651933814852) (lf 270351)) (node (lf 139100906021021) (lf 7822347324439237607470) (lf 139100906021021) (lf 139100906021021)) (node (lf 105180088500219139439820828) (lf 7453115184498247565320) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3162451) (lf 101158828245028) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 123156241842200) (lf 882798990016774186) (lf 4764803079)) (node (lf 12349415590) (lf 102259682131992) (lf 12349415590) (lf 12349415590)) (node (lf 1053962173196812426) (lf 1116998268757835840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 8707754990291166740488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600842263877932630150) (lf 136352529055796) (lf 1062957271447273520) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 7084369465202851627036) (lf 62126769446929) (lf 62126769446929)) (node (lf 131956429430990) (lf 9298276019115222040654) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389615707) (lf 7231970430594467725324) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410057) (lf 783705503086870544) (lf 7674728341350577111096) (lf 3825410057)) (node (lf 66524816023593) (lf 927833887450169384) (lf 66524816023593) (lf 66524816023593)) (node (lf 5839167513) (lf 107758515421232) (lf 5839167513) (lf 5839167513)) (node (lf 3195173) (lf 7305712375291212873748) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 8265096187314162008080) (lf 8707854109065387671632) (lf 2214830097)) (node (lf 11806208975238779502624) (lf 864793387331960884) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 794719) (lf 828737101985251336) (lf 794719) (lf 794719)) (node (lf 3440993) (lf 936846584397053988) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2751668233) (lf 1008913529384468508) (lf 7305757423382114566186) (lf 2751668233)) (node (lf 4094042155) (lf 136347495530520) (lf 4094042155) (lf 4094042155)) (node (lf 59929625468997) (lf 9150593972437638709312) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577312605488510992464) (lf 666609717644263436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936828446616682632) (lf 105564055633984) (lf 990907372917112880) (lf 936828446616682632)) (node (lf 33538661834773) (lf 8855364982673246896156) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 9298276023513268551766) (lf 1744981) (lf 1744981)) (node (lf 16980353213) (lf 8707754992490189996044) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537050976269) (lf 756683907336044560) (lf 882808888037507132) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 8265105207707556298792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 991257) (lf 936856481008582724) (lf 991257) (lf 991257)) (node (lf 3424565) (lf 9002893894868871446548) (lf 3424565) (lf 3424565))) (node (node (lf 352291) (lf 819740897712504856) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 136347495530548) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 8707610875103090622472) (lf 1876131) (lf 1876131)) (node (lf 3178869) (lf 936852081955274788) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1062963868517138468) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1080956277062172696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094343) (lf 7600923349557583544374) (lf 7047094343) (lf 7047094343)) (node (lf 6778560549) (lf 1098953083654111240) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 864786796906020910) (lf 846774590507466800) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1080987063388209176) (lf 1433647) (lf 1433647)) (node (lf 114363102478478) (lf 1117010363385823308) (lf 114363102478478) (lf 114363102478478)) (node (lf 112434676557187077582258228) (lf 6936741460621285212172) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46731190542357) (lf 136352529055820) (lf 7305793456577180106802) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 8264925063722461151272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1062924286098661384) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974497) (lf 828743699055018004) (lf 1974497) (lf 1974497))) (node (node (lf 103914386137229) (lf 954842291477315600) (lf 9003074060844199149628) (lf 103914386137229)) (node (lf 4362575925) (lf 9150404811357684154414) (lf 4362575925) (lf 4362575925)) (node (lf 68725718605853) (lf 1062964968028889170) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260741) (lf 93461709930532) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 92369915805720) (lf 91266444820518) (lf 4630618117)) (node (lf 26940786647049) (lf 117653515960344) (lf 26940786647049) (lf 26940786647049)) (node (lf 50032947060747) (lf 864793388137316410) (lf 50032947060747) (lf 50032947060747)) (node (lf 7315742795) (lf 7674692286165279014920) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 10939367476) (lf 882808885621522480) (lf 3154255887)) (node (lf 35737416622097) (lf 7822203199355556839452) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436448785) (lf 8265105228598277226574) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 76972793659404) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1008926176385433690) (lf 945853785262669874) (lf 1237015)) (node (lf 35737953558553) (lf 7084387486198430908456) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 81370840555540) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3522833) (lf 882786895388868628) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 954842291477512208) (lf 9003074065242245660740) (lf 778267)) (node (lf 1135012671898730652) (lf 8855401021365870575662) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890977949) (lf 9002641686692668473352) (lf 123709890977949) (lf 123709890977949)) (node (lf 3342675) (lf 111055640854564) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355786375) (lf 136350381572120) (lf 1062942977795948586) (lf 13355786375)) (node (lf 1400875) (lf 954868679756480536) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8855365002464456196160) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168874) (lf 990866691792273416) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 82209907429036952849072140) (lf 981891933365026870) (lf 108858631045168) (lf 82209907429036952849072140)) (node (lf 92487031319405306755432466) (lf 864776895462899740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1080987069898670224) (lf 8855446078252865290324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329366109) (lf 846753702739410956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 79169937670160) (lf 891813888269008952) (lf 6107144219)) (node (lf 136902151184567) (lf 1080956277062467624) (lf 136902151184567) (lf 136902151184567)) (node (lf 991319) (lf 120952655151152) (lf 991319) (lf 991319)) (node (lf 3211559) (lf 801722104512135188) (lf 3211559) (lf 3211559))) (node (node (lf 4362346521) (lf 8855401004873196158992) (lf 1062970465587101788) (lf 4362346521)) (node (lf 565315) (lf 1135009369000722484) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 909801896485879816) (lf 1843297) (lf 1843297)) (node (lf 3539297) (lf 1062947375842476068) (lf 3539297) (lf 3539297)))) (node (node (node (lf 756683911430455428) (lf 92369915904040) (lf 8707709972986590625834) (lf 756683911430455428)) (node (lf 2885984269) (lf 981897974504865816) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114947140) (lf 9298276011418640646208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312604388730732592) (lf 765688905285795852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 963877535526600768) (lf 120953259130928) (lf 1204243)) (node (lf 64324987412501) (lf 8265105201110486532124) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933397) (lf 9150666044325327929434) (lf 5704933397) (lf 5704933397)) (node (lf 139104127525053) (lf 909804097522712588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 8264898028930557345808) (lf 7674737350748855124028) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 8265123222106065813544) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 909835982755938374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522871) (lf 9002956945263654748180) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 963856087935844376) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 1117005965339246644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 6936741458422261956616) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 1098981670956531748) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 756694357259911184) (lf 1098993765584617508) (lf 1204359)) (node (lf 1384489) (lf 819750793317302296) (lf 1384489) (lf 1384489)) (node (lf 7047012361) (lf 9150449851752004452406) (lf 7047012361) (lf 7047012361)) (node (lf 134156258156740) (lf 8117369107938839773192) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1946296333) (lf 963865988708352046) (lf 990889780730806320) (lf 1946296333)) (node (lf 96218744414351) (lf 1135039055815114776) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 1117012562409111628) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028083) (lf 765688909446594572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371656237074) (lf 1080977173353726030) (lf 9002893911361545863218) (lf 83418980840616371656237074)) (node (lf 101717107859607) (lf 819747494782468136) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 76972189679628) (lf 134704470319301) (lf 134704470319301)) (node (lf 3162371) (lf 936830091722522644) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 7084369458605781860368) (lf 9002902928456405270596) (lf 6936696433977169445004)) (node (lf 8389140541) (lf 7822284274044454305838) (lf 8389140541) (lf 8389140541)) (node (lf 68725987057741) (lf 134148204068959) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244363) (lf 882798990016725028) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 107214597963800) (lf 882796793409601574) (lf 9463472261)) (node (lf 57727112224777) (lf 138546787024920) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 1008908577555447866) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 9002857859474782650376) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 116561319460916) (lf 103361072824368) (lf 9731956871)) (node (lf 3288670225) (lf 864776894657495068) (lf 3288670225) (lf 3288670225)) (node (lf 7584096337) (lf 8855419053356566134862) (lf 7584096337) (lf 7584096337)) (node (lf 66528306077753) (lf 6936777489418304241676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 1080987068958376032) (lf 1098976173398753330) (lf 14429642899)) (node (lf 66524279136281) (lf 7600923341861002149928) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430126278) (lf 108858027065380) (lf 14430126278) (lf 14430126278)) (node (lf 3326229) (lf 945837291111579668) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 1080943082922934288) (lf 1062958370959196230) (lf 1319067)) (node (lf 532543) (lf 9150666020136072118318) (lf 532543) (lf 532543)) (node (lf 139103322218709) (lf 6567707497755597504520) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490139) (lf 6979715108) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 8707664936990316838954) (lf 13355901063)) (node (lf 129205167055019) (lf 1116998268757737496) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625469003) (lf 9150539929242110165056) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 9003074032256896827400) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 864793393975787578) (lf 111057654333488) (lf 114908697059469)) (node (lf 1089973376620322978) (lf 954848888547278876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438002440724053245970) (lf 9298276022413756923988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020088513050675216444) (lf 7453367388276404027404) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 8707800052675719594040) (lf 12550643867)) (node (lf 1116998273120780456) (lf 8855364989270316662824) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120967253) (lf 936846585403932722) (lf 8120967253) (lf 8120967253)) (node (lf 3457325) (lf 8707691946493453205524) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 9298140877041540218896) (lf 6510092321) (lf 6510092321)) (node (lf 1614019) (lf 1080969471201902644) (lf 1614019) (lf 1614019)) (node (lf 123709823778976) (lf 1062924286098178056) (lf 123709823778976) (lf 123709823778976)) (node (lf 3342691) (lf 891813885987192868) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92368641532038) (lf 92369916100648) (lf 8707746001783609655338) (lf 92368641532038)) (node (lf 7315218445) (lf 963886874261880856) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 1008919572671742028) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 846753699786424332) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 134148204068912) (lf 10134659219)) (node (lf 31339638464533) (lf 8265123215508996046876) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 630578720997998600) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007711) (lf 936825695286984716) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 783705503489703952) (lf 7748542341442337062972) (lf 86322065875085)) (node (lf 103366643761306) (lf 8855446054063609479208) (lf 103366643761306) (lf 103366643761306)) (node (lf 120960977617050) (lf 108858631249990) (lf 120960977617050) (lf 120960977617050)) (node (lf 3506491) (lf 1098959680724336660) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 1116978477548142616) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630151012359) (lf 1080980466318344244) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990851) (lf 765686710423339016) (lf 1990851) (lf 1990851)) (node (lf 3473785) (lf 990899676335603748) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335435) (lf 89619861962768) (lf 129749620686884) (lf 1335435)) (node (lf 57727112241189) (lf 1008901980485435416) (lf 57727112241189) (lf 57727112241189)) (node (lf 860229) (lf 8265069186607118663734) (lf 860229) (lf 860229)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 1080971124630487086) (lf 846777889042399280) (lf 86321394720907)) (node (lf 11745411214) (lf 756690504405811228) (lf 11745411214) (lf 11745411214)) (node (lf 6510223439) (lf 1135030259721961548) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028053) (lf 828739301008605196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 1080980471888609364) (lf 7674755359649806499890) (lf 117108525670547)) (node (lf 101167352037526) (lf 1080956277062271016) (lf 101167352037526) (lf 101167352037526)) (node (lf 121510330671253) (lf 945832893937762316) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 747678905225494548) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 864770298393133072) (lf 936856481612562500) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 9150449847353957941294) (lf 68723570810909) (lf 68723570810909)) (node (lf 51132995575837) (lf 630578717843881992) (lf 51132995575837) (lf 51132995575837)) (node (lf 3457357) (lf 990885382684229668) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 116561319460888) (lf 1062940778773151782) (lf 13221601413)) (node (lf 57728185999369) (lf 1008906378532012056) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509461643) (lf 963875879145537600) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930637) (lf 882780300735184904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 131954482479156) (lf 909834881834975280) (lf 13892706443)) (node (lf 7583703057) (lf 1008892084880834588) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353743) (lf 9150593980134220103758) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114361) (lf 7305739392490930634764) (lf 16712114361) (lf 16712114361))) (node (node (lf 963870385950048390) (lf 1117024659922944112) (lf 8707709980683172020280) (lf 963870385950048390)) (node (lf 31339638497305) (lf 8265006128515753967656) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211594469526) (lf 120952655151140) (lf 118211594469526) (lf 118211594469526)) (node (lf 3490077) (lf 1098959680723877908) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 8043708236831480463376) (lf 1062960569982451786) (lf 1269903)) (node (lf 1581121) (lf 954863182198259764) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520916) (lf 747672307484622856) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293533) (lf 846774590507466788) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1677795335) (lf 878307490923020316) (lf 828755796904312874) (lf 1677795335)) (node (lf 1053944579064422562) (lf 117653516156952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162629) (lf 9150548936441364922432) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 6936642381429482881036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817677) (lf 1008908582051905594) (lf 990906273405468720) (lf 114909770817677)) (node (lf 31339638579237) (lf 1116978477548535836) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211795902611) (lf 8855446079352376918102) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549853) (lf 8707745985290935238668) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627467) (lf 6420223621556246741008) (lf 7453367414664683094076) (lf 12550627467)) (node (lf 136352328261800) (lf 8265096200508301541416) (lf 136352328261800) (lf 136352328261800)) (node (lf 8120868889) (lf 936852082962071612) (lf 8120868889) (lf 8120868889)) (node (lf 3309875) (lf 8707709960891962720276) (lf 3309875) (lf 3309875))) (node (node (lf 12953329809) (lf 9298239956233342550032) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 117653516156980) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581)) (node (lf 3457393) (lf 1098979471933243428) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033517067) (lf 1080971124227833896) (lf 8707773023381373927466) (lf 5033517067)) (node (lf 4094042125) (lf 1135023662652096536) (lf 4094042125) (lf 4094042125)) (node (lf 100948774286038799349235726) (lf 981901273039798348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 936825693676011532) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 116553870311459) (lf 7305739413381651562546) (lf 12013723795)) (node (lf 64325524299813) (lf 9298167905236374257692) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852499029) (lf 828737104602660872) (lf 7852499029) (lf 7852499029)) (node (lf 14093861976347205419070) (lf 990868890815528972) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 121506572230797) (lf 7895990169053459496976) (lf 936852083566051388) (lf 121506572230797)) (node (lf 4362575931) (lf 9298239969427482083368) (lf 4362575931) (lf 4362575931)) (node (lf 53332555817045) (lf 111057654505546) (lf 53332555817045) (lf 53332555817045)) (node (lf 3408193) (lf 801731996492808228) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120682653817520134) (lf 819747494782369816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 1117012562409111604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852597349) (lf 828737101985349640) (lf 7852597349) (lf 7852597349)) (node (lf 3375485) (lf 108858631045156) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 1062960569982205988) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 963862685005709336) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047012421) (lf 1135039055815114804) (lf 7047012421) (lf 7047012421)) (node (lf 7315693605) (lf 990866690986606600) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 95668450787374) (lf 1062942977796407338) (lf 11476787339)) (node (lf 7315169293) (lf 1008926169741606936) (lf 7315169293) (lf 7315169293)) (node (lf 113813078204559) (lf 981902372551442508) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 747674510937079820) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 123158389325900) (lf 7674692309255023198258) (lf 7748434236364146507923)) (node (lf 1499191) (lf 783718699239850024) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 945830694914506760) (lf 64327672045637) (lf 64327672045637)) (node (lf 2040049) (lf 9003074034455920082956) (lf 2040049) (lf 2040049))) (node (node (lf 103914654638221) (lf 819734300642934800) (lf 9003002003250161090620) (lf 103914654638221)) (node (lf 4094124061) (lf 1080959575597154350) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605909) (lf 1062963868517261392) (lf 68725718605909) (lf 68725718605909)) (node (lf 3547567) (lf 936839987327189028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 882796790993518630) (lf 1409359877)) (node (lf 57728185999399) (lf 105557411659800) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047094281) (lf 9150593966940080570422) (lf 7047094281) (lf 7047094281)) (node (lf 7584161833) (lf 828737105206640648) (lf 7584161833) (lf 7584161833))) (node (node (lf 85771571798154) (lf 102265520603188) (lf 101162049536048) (lf 85771571798154)) (node (lf 35737416622121) (lf 8855193845887406506012) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434513) (lf 9150539936938691559502) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117027414004498644) (lf 936825693676109836) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 1080981571400237142) (lf 7748569357542543196210) (lf 116558232961156)) (node (lf 31339772813337) (lf 7600878305864728363048) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 891794096455729172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3375377) (lf 801722100888240148) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 9150449830861283524624) (lf 8707854102468317904964) (lf 778273)) (node (lf 139101174472861) (lf 8265096203806836424750) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715726983196) (lf 8117197971152999383048) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3227987) (lf 103358119936036) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9597689991) (lf 123158389325848) (lf 936842186350526506) (lf 9597689991)) (node (lf 11342758024) (lf 1116994970222805016) (lf 11342758024) (lf 11342758024)) (node (lf 44535388921925) (lf 1135012667535753280) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399416036) (lf 9002920909869565952008) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 138549404860468) (lf 1098986069003108400) (lf 1187857)) (node (lf 1466419) (lf 7822239228152575868956) (lf 1466419) (lf 1466419)) (node (lf 123159329751184) (lf 8265105231896812109908) (lf 123159329751184) (lf 123159329751184)) (node (lf 8389615675) (lf 7305757406889440149516) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 79168327057424) (lf 7748515317645549535288) (lf 1946378259)) (node (lf 66524816023577) (lf 954855485617045544) (lf 66524816023577) (lf 66524816023577)) (node (lf 794711) (lf 111057050353712) (lf 794711) (lf 794711)) (node (lf 3260709) (lf 7453286327881157722132) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 8855391997673941401616) (lf 9003002014245277368400) (lf 4362346525)) (node (lf 11806208975238511067168) (lf 954865381221548084) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 778331) (lf 846751500763168776) (lf 778331) (lf 778331)) (node (lf 3473761) (lf 945853783786012708) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79790579942186610048679940) (lf 1134996726765027356) (lf 7453331375972059414570) (lf 79790579942186610048679940)) (node (lf 3288686605) (lf 138546787221528) (lf 3288686605) (lf 3288686605)) (node (lf 51132458639373) (lf 9298167925027583557696) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992432) (lf 8707529812508821061644) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 936836693155233932) (lf 107215269232704) (lf 115455700910128) (lf 936836693155233932)) (node (lf 64325524299827) (lf 8265096193911231774748) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820755) (lf 8855446081551400173658) (lf 6241820755) (lf 6241820755)) (node (lf 139104664527069) (lf 9002902897670079692812) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237020685) (lf 7600815242275805528080) (lf 8707746011679214305340) (lf 51129237020685)) (node (lf 103916399648939) (lf 8855401018067335692328) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 990899676537126980) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 9002902902068126203924) (lf 3359031) (lf 3359031))) (node (node (lf 417827) (lf 864776894657298456) (lf 417827) (lf 417827)) (node (lf 116561454579844) (lf 138546787221556) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 765686706665242632) (lf 1925351) (lf 1925351)) (node (lf 3277173) (lf 990895278289027108) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1098992666072973348) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1116985074618007576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436399625) (lf 7822284278442500816950) (lf 5436399625) (lf 5436399625)) (node (lf 16443613413) (lf 6936777487219280986120) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 878307492130979886) (lf 882803388063301680) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 1117015860944044056) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114363102445710) (lf 1135024762163740748) (lf 114363102445710) (lf 114363102445710)) (node (lf 112434528969722038816768052) (lf 7231889365801174908940) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 138551552344140) (lf 7453367409167124955186) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 8855220874082240544808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330785989) (lf 666609717040283660) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974465) (lf 846758097832935444) (lf 1974465) (lf 1974465))) (node (node (lf 121506572181645) (lf 1008885487811067920) (lf 7674737355146901635140) (lf 121506572181645)) (node (lf 35738221977629) (lf 8855274920576303972398) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767885) (lf 120953259155548) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293509) (lf 801734195516096548) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 107213658325016) (lf 1098969576328527910) (lf 2483200005)) (node (lf 57727649128485) (lf 123151745187864) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385855918146) (lf 7822284280641524072506) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 8117414143935113560072) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 13086851124) (lf 891816085010481200) (lf 5301739535)) (node (lf 62126769446959) (lf 8855220867485170778140) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 9150548944137946316878) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 1062926485121531916) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 1080983770423492698) (lf 9002956961756329164850) (lf 3691192343)) (node (lf 66524816023607) (lf 8855274917277769089064) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 891794094777827348) (lf 3178773) (lf 3178773))) (node (node (lf 778263) (lf 963849490866470928) (lf 8707773038774536716358) (lf 778263)) (node (lf 1135012671898730652) (lf 8855446057362144362542) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053766869) (lf 666607514057605128) (lf 139103053766869) (lf 139103053766869)) (node (lf 3359067) (lf 114354578391076) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 136352529055768) (lf 1098971775351783466) (lf 11208351879)) (node (lf 3959808043) (lf 963875879145439256) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688581) (lf 9150512907644345892928) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 8707854069482969071624) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82209907429036952849072136) (lf 1080971125167358006) (lf 1062958370958917680) (lf 82209907429036952849072136)) (node (lf 102816619585683) (lf 7822284264148849655836) (lf 102816619585683) (lf 102816619585683)) (node (lf 131956429430928) (lf 9150593983432754987092) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727329366077) (lf 8707709956493916209164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1008885487810838544) (lf 8707755016679445807160) (lf 6107389979)) (node (lf 136901614297257) (lf 1116985074618302504) (lf 136901614297257) (lf 136901614297257)) (node (lf 712729) (lf 6980100144) (lf 712729) (lf 712729)) (node (lf 3326247) (lf 9002812830075578630164) (lf 3326247) (lf 3326247))) (node (node (lf 6509830169) (lf 9150548910053085855760) (lf 9003074078436385194076) (lf 6509830169)) (node (lf 581699) (lf 105558217064500) (lf 581699) (lf 581699)) (node (lf 6510321745) (lf 936823494652755976) (lf 6510321745) (lf 6510321745)) (node (lf 3162467) (lf 1098976173398310948) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79174032212100) (lf 878301994170105896) (lf 7305793452179133595690) (lf 79174032212100)) (node (lf 7315218469) (lf 1008919572671741976) (lf 7315218469) (lf 7315218469)) (node (lf 100344237589254090412032012) (lf 954876376337989708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177937) (lf 76969035464716) (lf 16175177937) (lf 16175177937))) (node (node (lf 3422724115) (lf 981891934036115520) (lf 1062970465587003440) (lf 3422724115)) (node (lf 33538930286629) (lf 8855401011470265925660) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 9150666047623862812768) (lf 51132995625029) (lf 51132995625029)) (node (lf 1139544861982818492) (lf 8707773006888699510796) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 85837127663781805736280076) (lf 8855193839290336739344) (lf 8117459208518689669180) (lf 85837127663781805736280076)) (node (lf 846779546229620890) (lf 8855419032465845207080) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439179) (lf 936857580520210502) (lf 121510733439179) (lf 121510733439179)) (node (lf 3359035) (lf 8707854076080038838292) (lf 3359035) (lf 3359035))) (node (node (lf 3557105701) (lf 981870486713761816) (lf 3557105701) (lf 3557105701)) (node (lf 5839118407) (lf 963886874261880884) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 7231889363602151653384) (lf 1990891) (lf 1990891)) (node (lf 3375481) (lf 891820483057057828) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 878297594512916496) (lf 120953259130916) (lf 1335431)) (node (lf 26940786663461) (lf 864786790262095896) (lf 26940786663461) (lf 26940786663461)) (node (lf 663621) (lf 981884780365316150) (lf 663621) (lf 663621)) (node (lf 1892455) (lf 8707664918298619166728) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 963877534318641198) (lf 97863514603568) (lf 42333143965709)) (node (lf 96218677297294) (lf 1135043453861691416) (lf 96218677297294) (lf 96218677297294)) (node (lf 53331750412365) (lf 1135026961187029068) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320661) (lf 8707628891700623392780) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840614172431630340) (lf 963886881576763476) (lf 7748524321546269409330) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 864783491727261736) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 882782499154460684) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 81370840072212) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 8855256889685120040976) (lf 7674755369545411149892) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555702301) (lf 5460866824533992112136) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260747) (lf 891806189405683748) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 107215269134360) (lf 909818391173873702) (lf 10000343173)) (node (lf 31339370061833) (lf 864791188308672536) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233317385788735498) (lf 8265105217603160948794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 7305793433487435923464) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 117660831105076) (lf 1062952873400696880) (lf 11745239183)) (node (lf 7583703081) (lf 85767007666204) (lf 7583703081) (lf 7583703081)) (node (lf 6510223377) (lf 9150566958536455831630) (lf 6510223377) (lf 6510223377)) (node (lf 8121131065) (lf 9002812825677532119052) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159239) (lf 1117015863829921888) (lf 9003074055346641010738) (lf 12282159239)) (node (lf 35737953542185) (lf 7822284270745919422504) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211594469526) (lf 111057050353700) (lf 118211594469526) (lf 118211594469526)) (node (lf 3375389) (lf 990873288056373268) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 1116971880478769168) (lf 8117504252211544850506) (lf 1319063)) (node (lf 516155) (lf 9298239972726016966702) (lf 516155) (lf 516155)) (node (lf 123709890928797) (lf 6936642379230459625480) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178845) (lf 129749620228132) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13356032135) (lf 89620667072540) (lf 6936804527508742930474) (lf 13356032135)) (node (lf 129204361715851) (lf 1135012667535654936) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688525) (lf 8043744292016778559552) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 666609713080860684) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059465) (lf 878307492936286266) (lf 1062960569982206000) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 963856087936237596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438020455122562727954) (lf 8265123247394833252438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020088513050138345532) (lf 7674728317161321299980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698127515) (lf 702640711807500304) (lf 1062950674377801784) (lf 14698127515)) (node (lf 136352328261814) (lf 9150512894450206359592) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510256153) (lf 990889780932476978) (lf 6510256153) (lf 6510256153)) (node (lf 3359023) (lf 9002839851673342902292) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 8855446040869469945872) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 1116998268757737524) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 1098953083654012936) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 936849882931986468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92368641532036) (lf 107213658619944) (lf 891806191687614506) (lf 92368641532036)) (node (lf 4094042149) (lf 1008922871206674456) (lf 4094042149) (lf 4094042149)) (node (lf 44535523139655) (lf 1080977167783411788) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 882782497342259212) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 1099008059235991600) (lf 10403094675)) (node (lf 64325255864357) (lf 9298140883638609985564) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 666607518017028104) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 8707800028486463782924) (lf 974959) (lf 974959))) (node (node (lf 103914386186389) (lf 6715398548333900709904) (lf 8117477222917199183932) (lf 103914386186389)) (node (lf 102816283967642) (lf 9150593959243499175976) (lf 102816283967642) (lf 102816283967642)) (node (lf 120960977551514) (lf 1062958370959122502) (lf 120960977551514) (lf 120960977551514)) (node (lf 3522875) (lf 9003074038853966594068) (lf 3522875) (lf 3522875))) (node (node (lf 56627600613383) (lf 1134992876326060056) (lf 56627600613383) (lf 56627600613383)) (node (lf 127008023109831) (lf 1135023662652096564) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 8707628889501600137224) (lf 1990819) (lf 1990819)) (node (lf 3539321) (lf 107759119400996) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597579) (lf 963877532305375248) (lf 134148204068900) (lf 1597579)) (node (lf 31339370061863) (lf 1080959575597105176) (lf 31339370061863) (lf 31339370061863)) (node (lf 565257) (lf 8855364996966898057270) (lf 565257) (lf 565257)) (node (lf 15503769766) (lf 7305739390291907379208) (lf 15503769766) (lf 15503769766))) (node (node (lf 86321394720901) (lf 1116988376039227438) (lf 882806686598234160) (lf 86321394720901)) (node (lf 3288719401) (lf 7822176177757792567324) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 1117024657037197388) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205973) (lf 846753699786522636) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670533) (lf 1117009268907638868) (lf 7748542335944778924082) (lf 117108525670533)) (node (lf 100617260679318) (lf 1116985074618105896) (lf 100617260679318) (lf 100617260679318)) (node (lf 134705007206549) (lf 76972794044428) (lf 134705007206549) (lf 134705007206549)) (node (lf 3318163) (lf 6567788569145960087572) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 7822284257551779889168) (lf 8707800059272789360708) (lf 8117414157133615890572)) (node (lf 8389107741) (lf 9298023799943902789678) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556701) (lf 6789032397843495747592) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359055) (lf 93465468026916) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 117658683621400) (lf 9003074048749571244070) (lf 13221666949)) (node (lf 89464347826477860678565896) (lf 1080963973643681816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173398212802) (lf 981890277923455040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389533805) (lf 8707745983091911983112) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222791) (lf 136347495333923) (lf 936856480001851440) (lf 11745222791)) (node (lf 35737416572945) (lf 1080949679992504348) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 9298167932724164952142) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712106168) (lf 7453313345080875483148) (lf 16712106168) (lf 16712106168))) (node (node (lf 31337759285257) (lf 1135039060579942512) (lf 9002857885863061717048) (lf 31337759285257)) (node (lf 66524279119913) (lf 8855301938875533361192) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510272597) (lf 6980100132) (lf 6510272597) (lf 6510272597)) (node (lf 3522845) (lf 6789203541226405904404) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 8265069165716397735952) (lf 9003074068540780544074) (lf 1237135)) (node (lf 35738222010417) (lf 1008906378532012084) (lf 35738222010417) (lf 35738222010417)) (node (lf 1135030266232520860) (lf 765686706262540296) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 882803388063301668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 107212853313564) (lf 8707691958588081111082) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 119852807847960) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 8265123235300205346880) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 7305577262904345001996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817673) (lf 1080966176089964602) (lf 114356189265968) (lf 114909770817673)) (node (lf 31339638579221) (lf 1134992876326453276) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361361107) (lf 9150593984532266614870) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549821) (lf 9002893890470824935436) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698111115) (lf 6715371526736136437776) (lf 7674728343549600366652) (lf 14698111115)) (node (lf 1531963) (lf 8855392010868080934952) (lf 1531963) (lf 1531963)) (node (lf 991329) (lf 990895278490615868) (lf 991329) (lf 991329)) (node (lf 3326259) (lf 9002857866071852417044) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 9298275985030361579536) (lf 15100813457) (lf 15100813457)) (node (lf 5704884293) (lf 119852807847988) (lf 5704884293) (lf 5704884293)) (node (lf 1925349) (lf 6936723444023752441864) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 882808885621522468) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597722763) (lf 1116985077504344104) (lf 936842187961401386) (lf 9597722763)) (node (lf 7315365937) (lf 981902372551442456) (lf 7315365937) (lf 7315365937)) (node (lf 100949364644900102929465358) (lf 1008922871206674508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134156727763122) (lf 945832893064970252) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 14161207443) (lf 116561319460940) (lf 7748461271151486107698) (lf 14161207443)) (node (lf 64325524299797) (lf 9150666010240467468316) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241820693) (lf 882780300131205128) (lf 6241820693) (lf 6241820693)) (node (lf 2072825) (lf 8707854071681992327180) (lf 2072825) (lf 2072825))) (node (node (lf 121508719730843) (lf 8264925050528321617936) (lf 8707800054874742849596) (lf 121508719730843)) (node (lf 35738222026781) (lf 9298275998224501112872) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817037) (lf 1062960569982378058) (lf 53332555817037) (lf 53332555817037)) (node (lf 3440961) (lf 828753594659684388) (lf 3440961) (lf 3440961))) (node (node (lf 100617059377319) (lf 864783491727163416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 1080987063388209204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258181) (lf 846751500763267080) (lf 7047258181) (lf 7047258181)) (node (lf 3391869) (lf 1062958370958917668) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 990906273405468708) (lf 1106053)) (node (lf 100617059360903) (lf 981877083783626776) (lf 100617059360903) (lf 100617059360903)) (node (lf 4765294601) (lf 1135043453861691444) (lf 4765294601) (lf 4765294601)) (node (lf 7852564549) (lf 74773770403848) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 819750800632234030) (lf 9003074050948594499626) (lf 11476885643)) (node (lf 7315365901) (lf 1117012562409111576) (lf 7315365901) (lf 7315365901)) (node (lf 114363102478534) (lf 1008923970718318668) (lf 114363102478534) (lf 114363102478534)) (node (lf 68727329169461) (lf 765688905688498188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 131952334995532) (lf 8117414167024857743410) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 7600842277067709333544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995510293) (lf 990866691188293640) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040033) (lf 81367081975828) (lf 2040033) (lf 2040033))) (node (node (lf 121506840682637) (lf 864770297587728400) (lf 1062952873401057340) (lf 121506840682637)) (node (lf 8389107771) (lf 1116988373152989230) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605901) (lf 990907373118521426) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178821) (lf 91266444738596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 1116999919636250640) (lf 891803990382477350) (lf 2483101701)) (node (lf 57727112241161) (lf 5100699672) (lf 57727112241161) (lf 57727112241161)) (node (lf 860169) (lf 9150666024534118629430) (lf 860169) (lf 860169)) (node (lf 8121032745) (lf 8707691939896383438856) (lf 8121032745) (lf 8121032745))) (node (node (lf 85771370446980) (lf 105564055535668) (lf 1062950674377408560) (lf 85771370446980)) (node (lf 26941189333009) (lf 9150341751067296202780) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510223437) (lf 9298113889528636407886) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513980628) (lf 945832893065068556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 1117010368419266646) (lf 8117504239017405317170) (lf 954848892909928580)) (node (lf 66524279136309) (lf 8855256902879259574312) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 936830092729516052) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3457297) (lf 828743699055116308) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 9298023783451228373008) (lf 9003002007648207601732) (lf 221207)) (node (lf 105565801365660) (lf 8855392014166615818286) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709890978005) (lf 630578721601978376) (lf 123709890978005) (lf 123709890978005)) (node (lf 3277139) (lf 107756703318052) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10134560903) (lf 131952334995480) (lf 990885382684278826) (lf 10134560903)) (node (lf 101166412513416) (lf 105558217064472) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132727140427) (lf 8043708263219759530048) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399416036) (lf 936823496263729160) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82209907356971112272592904) (lf 138551552344116) (lf 936857579513495600) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 9150404801462079504412) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955422773392) (lf 9150548947436481200212) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255135803) (lf 7674692288364302270476) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 819734300642705424) (lf 882806689014251576) (lf 1946378251)) (node (lf 66524279021593) (lf 981877083783921704) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967255) (lf 114355585286192) (lf 8120967255) (lf 8120967255)) (node (lf 3309861) (lf 7674647256766074994708) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 9298113855443775946768) (lf 9003002015344788996178) (lf 6509830173)) (node (lf 12953559225) (lf 1008908577555300404) (lf 12953559225) (lf 12953559225)) (node (lf 778327) (lf 882780298319003656) (lf 778327) (lf 778327)) (node (lf 3490145) (lf 990889780730806308) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92918464454791) (lf 1135014318951071772) (lf 7674692304856976687146) (lf 92918464454791)) (node (lf 7315267627) (lf 954876376337989656) (lf 7315267627) (lf 7315267627)) (node (lf 59928551661581) (lf 9150666030031676768320) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510795824) (lf 9002677717688710758412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936836693155233928) (lf 927848738507571264) (lf 1062964968028782640) (lf 936836693155233928)) (node (lf 29140480991253) (lf 8855392004271011168284) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933445) (lf 9150593986731289870426) (lf 5704933445) (lf 5704933445)) (node (lf 139104664527037) (lf 7674755338759085572108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569877) (lf 7822176171160722800656) (lf 9002893916859104002108) (lf 51131384569877)) (node (lf 103916399648923) (lf 9150548923247225389096) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 107759119622212) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408183) (lf 9002947938064399990804) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 85767007469592) (lf 1368227) (lf 1368227)) (node (lf 125357547602052) (lf 1008919572671742004) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 6567806576947399835656) (lf 1990887) (lf 1990887)) (node (lf 3309941) (lf 103361072824356) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 89619861536784) (lf 115455700910116) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1134999473395925016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 860231) (lf 8265006136212335362102) (lf 860231) (lf 860231)) (node (lf 15906676933) (lf 7453286321284087955464) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946263563) (lf 95668450983982) (lf 909824986230177840) (lf 1946263563)) (node (lf 91277957943850287122169870) (lf 1135030259721961496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813011087502) (lf 1008926169741606988) (lf 113813011087502) (lf 113813011087502)) (node (lf 112434676543674628493180980) (lf 7305676342096147333132) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 954876383787122766) (lf 7674728338052042227762) (lf 46732801187861)) (node (lf 101717107957927) (lf 9150368779262130241576) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206611) (lf 76972189581324) (lf 134705007206611) (lf 134705007206611)) (node (lf 1843393) (lf 882786895388770324) (lf 1843393) (lf 1843393))) (node (node (lf 121508719730837) (lf 1080943082922737680) (lf 891820485338775620) (lf 121508719730837)) (node (lf 68723839311925) (lf 864786791067549742) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 1062970465587028060) (lf 68725987057749) (lf 68725987057749)) (node (lf 3342661) (lf 828755793682972708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 95668450738200) (lf 828753597881057318) (lf 4630683653)) (node (lf 31338833158153) (lf 131948911951896) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 8265006138411358617658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 846751503716155400) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 113262784528436) (lf 936852081955274800) (lf 5301985295)) (node (lf 62125695688721) (lf 9150368772665060474908) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395921) (lf 9298122896727891165262) (lf 53331750395921) (lf 53331750395921)) (node (lf 2039929) (lf 1098955282677366796) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1135026965952036954) (lf 990889781536456754) (lf 5838921751)) (node (lf 31339772715033) (lf 9297996775047603634216) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839151175) (lf 93464864047140) (lf 5839151175) (lf 5839151175)) (node (lf 3277077) (lf 909808493555744788) (lf 3277077) (lf 3277077))) (node (node (lf 778255) (lf 981863889644388368) (lf 936857581124190278) (lf 778255)) (node (lf 138551150198940) (lf 9150593962542034059310) (lf 138551150198940) (lf 138551150198940)) (node (lf 121510733455517) (lf 6272559592575707807752) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391835) (lf 115454224236580) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 6936777505910978658346) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 1008911876090232856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 8265096213702441074752) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168868) (lf 9003001974662858768392) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907429036952849055752) (lf 1116999922186387510) (lf 936859778536783920) (lf 82209907429036952849055752)) (node (lf 133603213631667) (lf 9150449837458353291292) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 9298167936022699835476) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347548) (lf 9002857861673805905932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10537361555) (lf 1080943082922508304) (lf 8707773031077955321912) (lf 10537361555)) (node (lf 136902151184553) (lf 1134999473396219944) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120885273) (lf 129749620613168) (lf 8120885273) (lf 8120885273)) (node (lf 3424553) (lf 6936804515414115024916) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 9298122862643030704144) (lf 1099008059235991656) (lf 4362346513)) (node (lf 614467) (lf 954868679756480564) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 990866690986508296) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260771) (lf 846777889042399268) (lf 3260771) (lf 3260771)))) (node (node (node (lf 756683911430455428) (lf 837761900606865448) (lf 7674728333653995716650) (lf 756683911430455428)) (node (lf 4093992973) (lf 1080977167783411736) (lf 4093992973) (lf 4093992973)) (node (lf 100344827939109294114947084) (lf 963883575726948428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175169744) (lf 801717702841630732) (lf 16175169744) (lf 16175169744))) (node (node (lf 5570207763) (lf 1008913531800387648) (lf 1098999263142838320) (lf 5570207763)) (node (lf 33538930286613) (lf 9150548916650155622428) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045651) (lf 9298240000213807661152) (lf 64327672045651) (lf 64327672045651)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 9150341744470226436112) (lf 891816087292264508) (lf 85837127663780156267462668)) (node (lf 103366643826858) (lf 9150566937645734903848) (lf 103366643826858) (lf 103366643826858)) (node (lf 120960977617098) (lf 945864779774967878) (lf 120960977617098) (lf 120960977617098)) (node (lf 3391803) (lf 9003001981259928535060) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414891845003001860) (lf 1008892084880637976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912925767) (lf 981901273039798324) (lf 6912925767) (lf 6912925767)) (node (lf 1925315) (lf 7305676339897124077576) (lf 1925315) (lf 1925315)) (node (lf 3408249) (lf 909834881834975268) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 89619861766160) (lf 1062970465587003428) (lf 1597575)) (node (lf 31338833174565) (lf 95662612267032) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094341) (lf 1008906378532192310) (lf 7047094341) (lf 7047094341)) (node (lf 7047274567) (lf 9002812823478508863496) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167521805) (lf 1008901984982138926) (lf 1062947375842476080) (lf 5167521805)) (node (lf 11745444006) (lf 6420223628153316507676) (lf 11745444006) (lf 11745444006)) (node (lf 62127843434573) (lf 1080987063388209228) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104664576213) (lf 9002776796880513089548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 981901280086278228) (lf 8117459203021131530290) (lf 83418980840616371454885892)) (node (lf 101167352135846) (lf 92364077432872) (lf 101167352135846) (lf 101167352135846)) (node (lf 134704470319253) (lf 909804096918732812) (lf 134704470319253) (lf 134704470319253)) (node (lf 3260675) (lf 1062930883167944724) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 9150404794865009737744) (lf 8117477227315245695044) (lf 8117414157133615939732)) (node (lf 4094074909) (lf 8265006131814288850990) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057693) (lf 630578717038575624) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293515) (lf 936842186350477348) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 10939367448) (lf 936839988938145830) (lf 13221568645)) (node (lf 57728186064937) (lf 100060658843672) (lf 57728186064937) (lf 57728186064937)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 123156241842228) (lf 1098981670956531760) (lf 13892722831)) (node (lf 4362477585) (lf 954848888547082268) (lf 4362477585) (lf 4362477585)) (node (lf 7583965201) (lf 9298140911126400680014) (lf 7583965201) (lf 7583965201)) (node (lf 8121032761) (lf 6936804511016068513804) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642887) (lf 1117015865977405536) (lf 7674692312553558081592) (lf 14429642887)) (node (lf 35737953542169) (lf 7896071247040891846696) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430126230) (lf 114355585286180) (lf 14430126230) (lf 14430126230)) (node (lf 3391773) (lf 81370840170516) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 1134986279256686608) (lf 8707800062571324244042) (lf 1319055)) (node (lf 516151) (lf 9298276001523035996206) (lf 516151) (lf 516151)) (node (lf 139103322218653) (lf 8707529810309797806088) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244381) (lf 134148203610148) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7305658333200028598407) (lf 878301993364799516) (lf 7305739408983605051434) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 113254932774936) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 8265105220901695832128) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 666609713886167052) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 102265520750650) (lf 1098989367538040880) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 981870486714155036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410953392339) (lf 8855419057754612645974) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020088509751603462204) (lf 8117450174931155845132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12550627475) (lf 8264843985735028801552) (lf 9003074058645175894072) (lf 12550627475)) (node (lf 136351858475176) (lf 7896161319033439420456) (lf 136351858475176) (lf 136351858475176)) (node (lf 991317) (lf 101162049855544) (lf 991317) (lf 991317)) (node (lf 3408175) (lf 7305757411287486660628) (lf 3408175) (lf 3408175))) (node (node (lf 12953329821) (lf 9298167898639304491024) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 1135012667535654964) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 6272640657369000624136) (lf 942187) (lf 942187)) (node (lf 3375473) (lf 101162049536036) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2885787659) (lf 963877533915988008) (lf 8707755008982864412714) (lf 2885787659)) (node (lf 3288637453) (lf 1080980466318344216) (lf 3288637453) (lf 3288637453)) (node (lf 61028197556295) (lf 1117005965339246668) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 891789696731217932) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 6936804531906789441586) (lf 12013707411)) (node (lf 64325255864341) (lf 8855446047466539712540) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 74773166325768) (lf 64327135158293) (lf 64327135158293)) (node (lf 974943) (lf 8707809035685718540300) (lf 974943) (lf 974943))) (node (node (lf 121506572230805) (lf 6862972500923845558288) (lf 8707773033276978577468) (lf 121506572230805)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 120410617757850) (lf 936859779543466058) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 765703198936973348) (lf 3350935) (lf 3350935))) (node (node (lf 56628003266567) (lf 783718697226534936) (lf 56628003266567) (lf 56628003266567)) (node (lf 118211393151111) (lf 1008923970718318644) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 9002776794681489833992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1062957271447273508) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 1008895936393117712) (lf 1099008059235991588) (lf 1597587)) (node (lf 26940786663433) (lf 1116988373152940056) (lf 26940786663433) (lf 26940786663433)) (node (lf 7046995977) (lf 9150539923744552026166) (lf 7046995977) (lf 7046995977)) (node (lf 66527500754985) (lf 7453313342881852227592) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 702640716170477700) (lf 1135002774548742190) (lf 891813885987192880) (lf 702640716170477700)) (node (lf 4362477615) (lf 7895963154052764991516) (lf 4362477615) (lf 4362477615)) (node (lf 5436465169) (lf 1135043453861691468) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040563618513108) (lf 882782497342357516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771907383428) (lf 1135023667417153620) (lf 8117477217419641045042) (lf 85771907383428)) (node (lf 1515577) (lf 1134999473396023336) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 81370236092436) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326211) (lf 7305676346494193844244) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 7896071233846752313360) (lf 8117513256112264724548) (lf 270363)) (node (lf 106115557187741) (lf 1008901980485681198) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718491165) (lf 7231754255613330292744) (lf 68725718491165) (lf 68725718491165)) (node (lf 3457359) (lf 1062942977795899428) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 117660831105048) (lf 828755793683021866) (lf 1105927)) (node (lf 101716168335497) (lf 1116992771199516696) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982089117834) (lf 1008911876090331200) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194637) (lf 7674737322161552801800) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706439) (lf 136350381572148) (lf 990899676335603760) (lf 13892706439)) (node (lf 62126769446953) (lf 1116978477548339228) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595473) (lf 9150666037728258162766) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389615731) (lf 828739304229896204) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893641) (lf 1135043458626453624) (lf 7305793459875714990136) (lf 1677893641)) (node (lf 66524279119897) (lf 9150449844055423057960) (lf 66524279119897) (lf 66524279119897)) (node (lf 712789) (lf 129749620613156) (lf 712789) (lf 712789)) (node (lf 3359007) (lf 6936777493816350752788) (lf 3359007) (lf 3359007))) (node (node (lf 87971266216078) (lf 9298086833846011674640) (lf 8117513262709334491216) (lf 87971266216078)) (node (lf 11806208975238779568176) (lf 1080963973643681844) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1135028616763703452) (lf 74770012209160) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375457) (lf 891810587452260388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1677860873) (lf 963877533110681628) (lf 9002839863767970807850) (lf 1677860873)) (node (lf 1053944578863022218) (lf 123151745384472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625501773) (lf 9298140903429819285568) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722499121) (lf 7674512144379207122956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 720655664502898824) (lf 1080971125435793466) (lf 1062963868517138480) (lf 720655664502898824)) (node (lf 64325255864371) (lf 8043708243428550230044) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206032956583854226) (lf 9298167937122211463254) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980484317) (lf 7453376395475658784780) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698373275) (lf 6862945479326081286160) (lf 7748515319844572790844) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 9150539916047970631720) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794649) (lf 891820484734795844) (lf 794649) (lf 794649)) (node (lf 3375413) (lf 7748515297854340235284) (lf 3375413) (lf 3375413))) (node (node (lf 303139) (lf 756690501989793816) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 123151745384500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 7674593206973476683784) (lf 1990885) (lf 1990885)) (node (lf 3506545) (lf 891816085010481188) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10403029131) (lf 1116999921246863400) (lf 8707800044979138199594) (lf 10403029131)) (node (lf 7315267597) (lf 1008923970718318616) (lf 7315267597) (lf 7315267597)) (node (lf 100949364644900102929432590) (lf 1080980466318344268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 76972793561100) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 117660831105100) (lf 828760194950823986) (lf 12013756563)) (node (lf 64324987297813) (lf 783718697629237288) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433477) (lf 891787499385962504) (lf 7852433477) (lf 7852433477)) (node (lf 2072817) (lf 9003001976861882023948) (lf 2072817) (lf 2072817))) (node (node (lf 88521223348365) (lf 8855220860888101011472) (lf 9002947960054632546364) (lf 88521223348365)) (node (lf 68723839311931) (lf 864786790262145070) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 945870277333106768) (lf 68725987057755) (lf 68725987057755)) (node (lf 3473729) (lf 846767993437601828) (lf 3473729) (lf 3473729))) (node (node (lf 96218610196615) (lf 92364077334552) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 1117015860944044084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 882780298319101960) (lf 7047258149) (lf 7047258149)) (node (lf 3416479) (lf 1098987168514752548) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 114356189265956) (lf 1138821)) (node (lf 127005875364007) (lf 1008898681950502936) (lf 127005875364007) (lf 127005875364007)) (node (lf 663623) (lf 864791189114060854) (lf 663623) (lf 663623)) (node (lf 7852564517) (lf 1062924286098276360) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 837765199141748782) (lf 828760191729549360) (lf 13624500363)) (node (lf 11068532865973654683660) (lf 1135026961187029016) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 936862535504150670) (lf 1080981565829988428) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 112434676557187077582389332) (lf 6789167508031340363788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004497941) (lf 131954482479180) (lf 9002857882564526833714) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 7822203205952626606120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045589) (lf 74773770788872) (lf 64327672045589) (lf 64327672045589)) (node (lf 2040001) (lf 801722100888141844) (lf 2040001) (lf 2040001))) (node (node (lf 121508719763613) (lf 79169937899536) (lf 1098981670956892220) (lf 121508719763613)) (node (lf 68723570860061) (lf 8855256906177794457646) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 115455701016658) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227973) (lf 1062940778772611108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 107212852920344) (lf 936839987327270950) (lf 1409392645)) (node (lf 31339370061861) (lf 116553870114840) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033081294923) (lf 9298276005921082507318) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 7231970428395444469768) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 107215269134388) (lf 1098979471933243440) (lf 85771571798148)) (node (lf 62125695688745) (lf 9297915703657241051164) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965261) (lf 8043744299713359953998) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982748884) (lf 990868890009862156) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558702747780) (lf 1135024766928781398) (lf 9002947954557074407474) (lf 116558702747780)) (node (lf 35737953558569) (lf 9150404808059149271080) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 990873288258060308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490065) (lf 846758097833033748) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 927820693310636048) (lf 1062957271447568452) (lf 221199)) (node (lf 138551351550138) (lf 9150539919346505515054) (lf 138551351550138) (lf 138551351550138)) (node (lf 139103322218715) (lf 8707493781512778776584) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293523) (lf 108856349163556) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208302727) (lf 131954482479128) (lf 93465468076074) (lf 11208302727)) (node (lf 12349415560) (lf 927847081589604376) (lf 12349415560) (lf 12349415560)) (node (lf 59928820162635) (lf 8265069192104676802624) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957302051044) (lf 945830695518486536) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 82209907429028706310520840) (lf 963877534855512118) (lf 990900775847247920) (lf 82209907429028706310520840)) (node (lf 92487031301390908245950482) (lf 837755297698627612) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080987069898670224) (lf 8265123246295321624660) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2072701) (lf 7748479264659274694668) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 864770297587499024) (lf 8707746009480191049784) (lf 3959660571)) (node (lf 106115288719529) (lf 1008898681950797864) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510272537) (lf 115455096930352) (lf 6510272537) (lf 6510272537)) (node (lf 3326245) (lf 7748434233061047418900) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 8265105194513416765456) (lf 9003074072938827055186) (lf 2214797329)) (node (lf 106115490054304) (lf 1116994970222805044) (lf 106115490054304) (lf 106115490054304)) (node (lf 778319) (lf 891787497707962376) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 97863514603556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454789) (lf 783718705078321192) (lf 846770195413827626) (lf 92918464454789)) (node (lf 4093992997) (lf 963883575726948376) (lf 4093992997) (lf 4093992997)) (node (lf 59929625468941) (lf 9298239982621621616704) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577312605488242360368) (lf 747674506507878412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936836693155217544) (lf 954870336271843392) (lf 1098993765584617520) (lf 936836693155217544)) (node (lf 64324987412517) (lf 9298113862040845713436) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433491) (lf 9298167939321234718810) (lf 7852433491) (lf 7852433491)) (node (lf 139104664395965) (lf 8117477196528920117260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569869) (lf 7895963147455695224848) (lf 7453376421863937851452) (lf 51131384569869)) (node (lf 103916399583387) (lf 9298122875837170237480) (lf 103916399583387) (lf 103916399583387)) (node (lf 104575551798932480008470554) (lf 1062957271447494724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3424567) (lf 8117513229723985657876) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 954848888546885656) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 1080977167783411764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 6789167505832317108232) (lf 1892547) (lf 1892547)) (node (lf 3342709) (lf 1062952873400696868) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138823) (lf 107212047581200) (lf 1062964968028782628) (lf 1138823)) (node (lf 8486322024707295297670) (lf 95661001654296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581641) (lf 8855301946572114755638) (lf 581641) (lf 581641)) (node (lf 16443547845) (lf 7748434226463977652232) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 927837191689322542) (lf 936846584397054000) (lf 42333143932939)) (node (lf 91277957943850287122137102) (lf 1117024657037197336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (node (lf 112434676557187076642734132) (lf 7674611223571009454092) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980732527781374738436) (lf 963883583041880142) (lf 882803390479368242) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 9297942731852075089960) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330785941) (lf 765688908842614796) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461647171776) (lf 891794094777729044) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 121508719730829) (lf 1116971880478572560) (lf 8707755023276515573828) (lf 121508719730829)) (node (lf 4362575901) (lf 7600923345159537033262) (lf 4362575901) (lf 4362575901)) (node (lf 53332555767837) (lf 129749620686943) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162443) (lf 846770192460890148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 13086654488) (lf 846767996390572070) (lf 4630814725)) (node (lf 57728185999397) (lf 136347495333912) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 9298023806540972556346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 8707709954294892953608) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 116553870114851) (lf 990895278289027120) (lf 9731956875)) (node (lf 4362477609) (lf 837755296490618908) (lf 4362477609) (lf 4362477609)) (node (lf 62127843418129) (lf 8265123242996786741326) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131113) (lf 6789203536828359393292) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 1080987066810892384) (lf 9003001997752602951730) (lf 12282159251)) (node (lf 66524279136297) (lf 864783492532666408) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 107758515421220) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 936830091722620948) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614215221262) (lf 1008885487811264528) (lf 8707854103567829532742) (lf 86441664369572614215221262)) (node (lf 138551351550108) (lf 9298167915131978907694) (lf 138551351550108) (lf 138551351550108)) (node (lf 139103053766813) (lf 666607514862911496) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473755) (lf 120952453464100) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208417415) (lf 878294296783290396) (lf 7231925411090868355114) (lf 11208417415)) (node (lf 102816082649227) (lf 1080969471201902616) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 8855392024062220468288) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 1062924286098735112) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 1135014320695902262) (lf 990902974870536240) (lf 79724190736521)) (node (lf 837769598262853778) (lf 9298023790048298139676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020456222141603906) (lf 9150666041026793046100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020088513050675347516) (lf 7305793435686459179020) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10537361547) (lf 1116971880478343184) (lf 936849884542795832) (lf 10537361547)) (node (lf 105565532897448) (lf 8265069178910537269288) (lf 105565532897448) (lf 105565532897448)) (node (lf 794709) (lf 134148203995184) (lf 794709) (lf 794709)) (node (lf 3326251) (lf 828743702276407316) (lf 3326251) (lf 3326251))) (node (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 680003) (lf 1008911876090232884) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 74773770305544) (lf 15101305041) (lf 15101305041)) (node (lf 3309923) (lf 882806686598234148) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92368171745412) (lf 864783498371137576) (lf 882798992432857130) (lf 92368171745412)) (node (lf 7315365931) (lf 1117005965339246616) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939109294114897932) (lf 981897974504865868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852679251) (lf 828739301008506892) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 1080969474624847936) (lf 129749620686896) (lf 5570453523)) (node (lf 64325524332597) (lf 9298122869240100470812) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 9298276037806919712880) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007727) (lf 8117504218126684389388) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 9297915697060171284496) (lf 8707755018878469062716) (lf 85837127663781805736230924)) (node (lf 103366643826842) (lf 9298140890235679752232) (lf 103366643826842) (lf 103366643826842)) (node (lf 990912328639266970) (lf 990900776048754758) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440955) (lf 1062930883168501780) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 1080949679992307736) (lf 1368103) (lf 1368103)) (node (lf 5839052807) (lf 1008922871206674484) (lf 5839052807) (lf 5839052807)) (node (lf 1925283) (lf 7674611221371986198536) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 936856480001851428) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 878307490117713936) (lf 1098999263142838308) (lf 1204363)) (node (lf 22542605918217) (lf 954858784151683096) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436383241) (lf 1116992771199696950) (lf 5436383241) (lf 5436383241)) (node (lf 7047274535) (lf 6936804508817045258248) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167620109) (lf 1080959579020197934) (lf 1098976173398310960) (lf 5167620109)) (node (lf 11745443982) (lf 7084306414808068325404) (lf 11745443982) (lf 11745443982)) (node (lf 44535523155985) (lf 1117015860944044108) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028069) (lf 801717702841729036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371656237060) (lf 1008922877850550356) (lf 9002902918560800620594) (lf 83418980840616371656237060)) (node (lf 101167352135830) (lf 1008898681950601256) (lf 101167352135830) (lf 101167352135830)) (node (lf 134705007206597) (lf 936825694683004940) (lf 134705007206597) (lf 134705007206597)) (node (lf 3285391) (lf 1098959680723779604) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 8855274904083629555728) (lf 8707773037675025088580) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 8855301942174068244526) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556749) (lf 6272523563778688778248) (lf 68725718556749) (lf 68725718556749)) (node (lf 3391821) (lf 945849385739436068) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 13086851096) (lf 945847188192903206) (lf 10000375941)) (node (lf 57727649128457) (lf 954863182198259736) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439435) (lf 927847081589702720) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389501035) (lf 8117450172732132589576) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222795) (lf 123158389325876) (lf 891820483057057840) (lf 11745222795)) (node (lf 7583834161) (lf 981870486713958428) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192721) (lf 8855446074954330406990) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543863466164280) (lf 7231952416195958210572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 1135030264486920288) (lf 846777891995222072) (lf 14429905047)) (node (lf 66524816023605) (lf 8043645199630836695080) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430027926) (lf 115455096930340) (lf 14430027926) (lf 14430027926)) (node (lf 3440925) (lf 1062930883168043028) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 7822347307946563190800) (lf 8707854105766852788298) (lf 1269911)) (node (lf 516143) (lf 864791188308672564) (lf 516143) (lf 516143)) (node (lf 139103053717661) (lf 9002677715489687502856) (lf 139103053717661) (lf 139103053717661)) (node (lf 3277149) (lf 828760191729549348) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 7674674290458467172394) (lf 1122313)) (node (lf 837765199679471754) (lf 116553870311448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 8855401031261475225664) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856946281) (lf 6567707499954620760076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 963877535123947578) (lf 945870276460675120) (lf 114908697043081)) (node (lf 33538930286643) (lf 1008892084881031196) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605092925651) (lf 9150566962934502342742) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549869) (lf 882782499758440460) (lf 16980549869) (lf 16980549869))) (node (node (lf 14698111123) (lf 9297861653864642740240) (lf 7305793462074738245692) (lf 14698111123)) (node (lf 1116998273120780456) (lf 8043735271623384268840) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 696345) (lf 882808887433527356) (lf 696345) (lf 696345)) (node (lf 3162419) (lf 7748479269057321205780) (lf 3162419) (lf 3162419))) (node (node (lf 15100813469) (lf 9150666003643397701648) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 116553870311476) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 747672308155727880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408241) (lf 1062950674377408548) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033271307) (lf 1080956280485314600) (lf 9002902914162754109482) (lf 5033271307)) (node (lf 7315267621) (lf 1117009263874179096) (lf 7315267621) (lf 7315267621)) (node (lf 100949364644900102929465414) (lf 963886874261880908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 909804095509135372) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 7231952437086679138354) (lf 14161191059)) (node (lf 33538661720085) (lf 9150593952646429409308) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820741) (lf 74773166424072) (lf 6241820741) (lf 6241820741)) (node (lf 909407) (lf 9002956940865608237068) (lf 909407) (lf 909407))) (node (node (lf 103914386186381) (lf 7084333429808762830864) (lf 9002920938456868274236) (lf 103914386186381)) (node (lf 35738222026805) (lf 9150666016837537234984) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 990902975072010314) (lf 1810525) (lf 1810525)) (node (lf 3375425) (lf 91262686642212) (lf 3375425) (lf 3375425))) (node (node (lf 88859811084653856798556166) (lf 92362466721816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 1008926169741606964) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 801715503818473480) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1098986069003108388) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 765703203097755686) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1135002771930857496) (lf 57727649128487) (lf 57727649128487)) (node (lf 860241) (lf 8265105215404137693238) (lf 860241) (lf 860241)) (node (lf 8121098345) (lf 7674674271766769500168) (lf 8121098345) (lf 8121098345))) (node (node (lf 702640716170477700) (lf 100066497314868) (lf 936849882931986480) (lf 702640716170477700)) (node (lf 3288719377) (lf 8043537106642709839900) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192783) (lf 8265096221399022469198) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982863588) (lf 891789696731316236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848892909928580) (lf 981902379597906006) (lf 909824988243640370) (lf 954848892909928580)) (node (lf 35737953558581) (lf 7084369471799921393704) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 81370236190740) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 7748398204264028389396) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 8265006115321614434320) (lf 8707809066472044118084) (lf 270359)) (node (lf 139101174472891) (lf 1080959575597350958) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726983244) (lf 7305541231908302716936) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3490127) (lf 97859890708516) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 119859854393368) (lf 846770192460939306) (lf 2617319431)) (node (lf 101166412513416) (lf 1135007169977434136) (lf 101166412513416) (lf 101166412513416)) (node (lf 1053955576127045770) (lf 1080969471202000960) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389501005) (lf 891787499989942280) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892968591) (lf 136347495456820) (lf 107759119401008) (lf 13892968591)) (node (lf 62125695639569) (lf 1134992876326256668) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353681) (lf 9298239990318203011150) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389615723) (lf 8707691942095406694412) (lf 8389615723) (lf 8389615723))) (node (node (lf 3825410069) (lf 756683904919994384) (lf 7453367412465659838520) (lf 3825410069)) (node (lf 35737953443865) (lf 9298023796645367906344) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120885333) (lf 936842187357421610) (lf 8120885333) (lf 8120885333)) (node (lf 3178789) (lf 7231925398996240449556) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 8043735258429244735504) (lf 9002956978249003581520) (lf 2214830105)) (node (lf 11806208975238779568160) (lf 1116992771199516724) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232471708) (lf 801715503818375176) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408225) (lf 909824986230177828) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2751602697) (lf 981891931620196380) (lf 7231970447087142141994) (lf 2751602697)) (node (lf 3288686629) (lf 131948912148504) (lf 3288686629) (lf 3288686629)) (node (lf 59928820162573) (lf 8855446067257749012544) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 7748299120674179547148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674566190327676371080) (lf 1135009371618508858) (lf 1098992666072973360) (lf 7674566190327676371080)) (node (lf 33538661834789) (lf 8265069172313467502620) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 9150666042126304673878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980484285) (lf 891789699013197836) (lf 16980484285) (lf 16980484285))) (node (node (lf 1286173) (lf 7084306408210998558736) (lf 8117450201319434911804) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 9298113868637915480104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967193) (lf 909834883244310596) (lf 8120967193) (lf 8120967193)) (node (lf 3391797) (lf 8117450179329202356244) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 85765396856856) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 131948912148532) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 747672311913824264) (lf 1876163) (lf 1876163)) (node (lf 3539313) (lf 909830483788398628) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11476770955) (lf 1134999476013858856) (lf 9002956957358282653738) (lf 11476770955)) (node (lf 4093943821) (lf 1117010363385823256) (lf 4093943821) (lf 4093943821)) (node (lf 114912858300615) (lf 1117009263874179148) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 1062926485121433612) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 119859854393420) (lf 8707691962986127622194) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 6862972514117985091624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704818709) (lf 909801897895477256) (lf 5704818709) (lf 5704818709)) (node (lf 2072801) (lf 1062926485121990668) (lf 2072801) (lf 2072801))) (node (node (lf 103914654638229) (lf 9150368766067990708240) (lf 990895279094595644) (lf 103914654638229)) (node (lf 4094124085) (lf 954858784151732270) (lf 4094124085) (lf 4094124085)) (node (lf 53332555816989) (lf 990906273606893648) (lf 53332555816989) (lf 53332555816989)) (node (lf 3506497) (lf 882796790993436708) (lf 3506497) (lf 3506497))) (node (node (lf 127005338443943) (lf 927833887449874456) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436399685) (lf 1135030259721961524) (lf 5436399685) (lf 5436399685)) (node (lf 7852630117) (lf 891787497708060680) (lf 7852630117) (lf 7852630117)) (node (lf 3441021) (lf 990902974870536228) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p29426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4638880028e6b07142e085cd0f7e1ff439a814702d21fec36186d10f7a201c3b582e906bd4a8601d851907d10d7e1d9835e86c30ecc1b044798b8e11e223bc5c708ed11f62e3847c885b0f342164431879a10c2215c3cd0855134e1e784d2a52b0f4494a43e787a20f9a93ec1e524f947561e891d4a5070f5c94152558c32495292fc1cf24bd4a7e0ec9264a4a70f5492952578cf2495a922c3d5248948be024922ea36b0f548da43e587a20f92093c3d1024d4a762d7920084af079c12b425b83ce096a12cc1e704b10f8e1e883e287d30f441f443e187a20f8221ec3d5087910ee1ea843a841b0794106420f83ca083a12ec1e704b90b3e0f482ce85a707a416944df87ae137a104c1e504110ff61e983fc85a307a416842d583d20b521fdc3d307f50fde1e983f687f30f4c1fc443f87aa10fa220c3d5088113761eb84dca29b0f548a6527583ce49d291ec1e92479481e01d9206a53703dc09252998bca1a7a3a6c7ef0e991d9e3f78766a41f483c163478b8d161e2c3f252978e5e1f9294ac60d07d14a4e05d80b7003d493e255924ea5233ccc85781611d4d4a3e15882b313414a36273850109fa3d72945c0b305310dee0e1837b028e05a2944c4f5233928ce0e287c902d21cee3c1873a87cf00d41f3453f8ab2154429f8a7c865f0cbc51989fb065627e2519c34306622c7a197c345065e0d0451952859ec213a48d044f39eda469427991c4964f2c9c942528787ae0f442924c1190fa212c02d88248e9f1dd43a74b2798220cfc1948b2698232cf41968c10a50b28f4505832714a14a0e07b84dca503003400a8068a4ff0044034527d808e0832163c1e3058d0a1613d82851cd549ee054828ea4f3175c0fc871f0fa149de0a88196a4eb18cc043825ca4e716d426551f58d021b42773c1d5078d3b5676a8e931d1209947654e93a3a609847494ed59d0a3a6c1378eaa977f2efc7738ed5089a3bea773cbbf1dce112c76c4ee788a22efe7758ee708c23b425dbcf25027a37e2510d1f5144249cc5db8343177d49ce194833117a528868fa8a2f14420cac511527188a6113c8d146018c020f723c5c7bb0f151cbe3dd872e8e631dd4398519b8c32466a937c4bb24db02d4244526b8ca20edc15680a9051949a636086390b0a1b4c33292678ff61ff43eb52658166038a1e0c3b103a20e441e052638ca2498631d8664a4bf170425b85cca4bb076c053525b827a140408947578fea1d5a073c63b0c7a3262070c0e7036a038292cc2a7057a25da92bc10109bd0c261da8308a4ab0c348cd5253810210f2928c64d003e05340de524f896e127c4d34753900e1d4a926c7bf24931ff439a51fd83b2029e05980e48147028c00380a68417079410551b5810210fa8cdc1e523f9464e22690cc9dcb3b948cd924923253b96772844f089a3bca772d1b508ca3b92925c1490ad1492622a844d1da5491e05f8488a48b020422052418b82074492085cd24871dfc3e2c7c70f8949060e883c2a47f00dc908801e87cb00ec1f2523d8cf20404169523b8166066e0ec80dc833306640d8819aa4730ba428480eb02291fde19f832d180d1d062fe81ec8e431d043fb8720a46f00dc08e523581ea48d22dec15f0b7948d601b8189023948ce0c780a4a4631ba4324522f8bbe17641fd522d813a05c40be81bca457060c06a809ca4531b2c3465227826e0c5a3c7c78f0fea1e12912c00f000e01aa911c01b000e0f92910c4f501da045290fc1370a6948761e7866f01da134a90dc11524331d0c396c7d30e59049e01c83e48243049c0048120a42f485c13b82751b4d485e6ca827d1ba101ce03f809c80e301cc0028070a4270f549095215a4220472909c633010e10fa908c0f301e206f2907c7570fea1f82906c3d10c1a0f927ccc3d108fe0f942ed843e8e9709bc7cc471f8e3e1d2a905c7f50f1d1e663ed8798a40f0f4490347a588a242f238bc7170f4948263578eac8e931fdc3a452078c1e14741f3479587a20f9238dc71b0f2948163e187258fb61c92326c131026a007a324c64d0bb61922901c133025e007a900c1530ae147fe05482a9019547f6029820ca3f71dac40387f8a3f30ec41e046a780ca019c00f46a18d4e177435051f7a3ee0cdc18f8333164d47de8fb8c1106422cf28fbc32506762c7a8fad1f523ee0cf41928a32a3ef47d4608832314a147d619b831f066a28f28f9d1f11d0a0a0c82451f184ee09d412f8e92a3df39ac7d982711f1147b680e8fb504fa3a028f5c28304ee3ab28f4c5530aa214ec53f4c2b86fe30aa8f3c65f0cba454a8f2c1b3036e065a8f1ca61192e151c644514d829e054c220513fa3c64534232913ea3c711542279146a3bf06d40dc8196a2030c341a9482383ca1794166820e85af0b5c41191de9d633ac473882e71d99208e4118fe905b2441a16bd10105de0b5c1758fcaa3c3478417782eb1f6922660a8836e90470b741798fb89027204c4788817055a222a409c81311320aa441151dfa3be440688082e305f23eda880cfd905be44028f0cfa105f2429a8efcfcd21ea0b9c89d51dda3ba197432c90b0a3bb42cc32f9184a3b347648edc4a70962126c63851d99376325425989b09377129425484911375204e15582c11025475e025804f0379475601c83e8a3a70a1413d826f1d094746137827b05023e228e7c1d1077d) (ReplayFast.packedGroup 6 0x2f4c1c88379180a2f1c0a8836f06e22af404c809b25e6096c05980e5037a3a4c07c801e957b05441b781d301c249dc0c885b7006622fe07a812291772fa4380870b180a4af46004143a5c6050a351c5db0bd61a8a0a1cabd100e2fa40a288bf117630145f092f7012e0e6c31f8ec522f619243858bd3053a0abc5c28b1b01660a5c03f8631014a192c01080670bee49740a18bfca5ef4bdc5f48145215a0e4c5e9870d0e162ff49858c00a5ef07140e192f6a63309ac8324ddd9c8a372c10c8ddc8f5b1eb43df5313a3f205ac4c7c7390efd201e5f4931317a6263c15a8145215a0e3c55e8379178e05441b8880700fe02840188039262f380485d841d21b54bce31892e7a1ba0a047d5480797d20ad44038ea2a5b718e497952bd8c764af25f4cbe925ce4b6a97cc2050596007a96dd31317a6300415b8c0126262f4c96d8be1028a4be298ac14d029e1a9a989c70d25b54c4604d9250a5d7051c975530f829a053c00f530d82aa06f2985c593085e1efc3e187d10fa61c0460286390cca1bbc1cd86d2a61308f414c52eb870e4baa983c31305a54c160a88370a15f053408c819497d342bc4c793050e162fa2982d0af131e0ae460050afa15e1c240a290af0e1a2f4c6008be125f318f497c86ff18094be636383910c9242ca857c14517fa132c3858bd317c24be49828591072242ba97cc98f0e162f4c97c8577254a0e44982c6fd18094c0e125903ea603113c86052ff884e4bf6329847aa5f7075493b514da29a123297cc1cd039e4bde5e9870d17f94bd6024806aa5e702a43288b26a5e30e4c8fc52ef8b2a10ba976c14725d71b0c1b04145828a4b5e96b870917f94ba631882589d1f09d474752e7897e4b6a95cd1f90da64ade3e88778a55f073415a8095256d2fa615a8bd2945f07ec18c81bb053105166008be1094e30040a292af056e2f4a0a2c1450dfe30049578bd317c20dd46028639145e4ae43324a2f98022f846028639145e263c0a2864f17d212ec95ec64921b928be60082b9145e01749578bd3039a0dd48fc877f0e4e2f8404a80cca55f1c340a24bf980ba032a0a2cc01255e0dd45fe84b1028a0e8c1d08bd303a20adc8fc92a50efa15dc3e98be10c7a15ec3328bf90c9e19440a992bd0ae505166028bfd18022f842c892e7255e0dd41ce8bc70d860512973cbd303a20dd415b92a4a45b48b492f52e580720f8a957d2af25c74b5c37f8bfca5c3069c95b478d8e8e1e3296fc7530e454b76056847ca49b16540e284b70572024492f924d0f86069c39280c8a55f4abc96dd2d717f94b662ba857309aa16fa96bc55d145d4b560fd8a20a5a739e4747825f1d454b462ee82d2a59f0aa405492b6a59b00dc04f52b7a3f24ab406452af8e1a0eba3e5c65105564ac43cbd25b0cc91cee31c859d02921b0421386d3256e15a235fc6d30d7b1cec402446f85063a3a0a2d2af2591050e0e28595085e1efc3e8879724921ef43cd80970c7e4b24237816b02de11b436a86ef0d7e1b0435e81a702860514284868b0fc2482c3e5871108660fc423e52cb808e082a964c5910c7e4b1e916842ea58b18341f052c382a615ca960c64f08f54afe30c83fca57b49d45f48b85257702fc14b52b98fbe1e048fc81c9145d4ade3ba8802a56b1b94294524d838a493292cc6c324c6194412587d50ea61dac92c828ca56705742b952b1838647e2957c1cb145d4ab6393877ea557135494e52a982c63cd2926d25f249a05aa953c0b3052d4a968fc9243a48610ba951c7d30ccd4a3e0a3816aa50b0204052527b88b23a72938c16b249a10ba92dc7810fbd49660d38360a4973a4c0365241885e1f143ee428f8ca60a3a394c0cb0e52199a91cc7170f1148b6369922b8fa21efa8ffc2251f61473e852903d04e23a62749c043008a06f238cc7190e392c9e06486650e531ca43ef480b801e01a23e3c6c10f8d202605580ca900f02545f047fd8fa619923e4c7730f911fee080867905a91fd601b922c8fdf4a3494247e984f23a4a3f1c02324b50ec61d892408fb70abc94747d988aa49c2142c28105090ede1db927a865f0cbc5934601857e49621e4c3c90c011f1e2e1924a8e8307743a047bb806248aa3d8c02d24710f0e1d883c2851b0edc146424d83c20932219c3cd086517360e691fe885f17042e641f983be07e20fbc1df03ed0a3e1db828e85170edc145435d879a10ba185c3b506150c1e1da8306860b0ed418242c987660d720f6c1dd03d9078e0f182c88f070ec48e743bf87620efa1dec3b107790f761e483dc89a30f3c26844cf879e133a2b3c5c30acd15a62e1856888f7171c23d47818f061e023b9c7830ee51da63c187688e531e0c39447398f8e1ce23cfc7c70f3d1dd63e387b08e4f1f1c39340038eea000a3a3c7750e8d1d6e3ba875a8e331eec38c47b98f761ee23d3c7bb0f4d1f4e3ed87d88f3b1f6c3ce47518fb61d423b0c7ef0ec11f463fe87fa8f5b1ff43d647978ffa1e5a3b6c7fd0ed91d7e3fe875e835f201c0d747ab900e1eaa3cdc8070f351dae403876a8ec7201c3b147cf8fa61f8a3dbc7d30f6d1ed63f487b48f231fa43c847cb8fea1f2a388c7f50e211e863fa87a08df3202437c47cd90161be22ebc7cd0bad1f2e3e585d68e7b1f442eb471d8f9e175a0d7c73d035d000e38e80028e331c6400147158e2a000a389c7130005)) (q (ReplayFast.packedGroup 6 0x36a681d8da8a10b0c341064da98cde03b43d48da909a140ee1e7866f007e03b439887e2a03b185c984403f85fa0bec17a82d305aa39fc7388e6f06060c341b18e671cd2077c30b8225007e18ac93c4eb39d660ba417e8e6c9d673acc11b82311cd53ace33780ed027a044c395872d0f421d0c26887411b5314ac1fe8749882239d20fcc5dd0bee008400481f91d0236a4118874924323aca3a4c0ed1d0208c47818749276a07b274ac4bb07f51d2617b82d51d9a0d8c1358e9483f303b42ee85f7004200241e793f1203a39440ee8231275e45549f9913327ea0bdc16982d523120c0c18683632076421430b803f00ea07e4389c7490e254fd680e81dd1ca21c4638881eca7e708c40109218a7e310949f7c2831ba5473622a835c9edf0c3416947118e8a1cbc0898bd700b21c42780c5dd0bb2008400480051e023dba8d8c7a90e62044a7b7cf6f1e260a0c7304f01899a46c41fe852b243e3c049f88e4f27de4732780cf011b4a4fbe09e93eea7e34fc409e82831b9d4fc69f7828320354fbe076866f09a21ea4398811305d20bf41698fc6a3634fbc76f8ff9050646c29f7c40f1c9e373c1418da4a7db176c2ec847f07f64fae007843ea7d3005c05247578a96044a163c6070ce207b416387570e7d4f9e0e19312a7cb044c2b0868aa7c700c4052467381de19cc26953e18c5e192a9c8c60b27214f7e3c087f2a7bb003c05053ab80624eaa9edc00927b3005c04f53d78012005c05053d58dd2192a914c4f50cde48a29e9c68b27a315342684a1186560d0c50853cf827e044a9e6c29f056a2e5a9e5c2ad0582284a9e4c5e30c954eb612c93ad04ad047e0c6811ea36b18bc8da53c78c161b8c34e432d865a2c429e2c6b102854f0e32193c18bd61a7a9dfc0050022048a9a1c2d1059e1794008820ea3c7478c642934314b14ef653093b9a772305a90cc13d2431478e29591e30a8a153452e53bb8bc610fa9dcc329066231029dbd2970fc54ece2fc82e92765486607582e524314ed63a2872f027a044a9d9c67127411c4639f87450e221cbc0478114a7631864029820ea75f00ac178813b24314eb62f1800f041d4eae03593a9801e027a9d3c47f24254e962b59244a74701241fe53a18d5e1404345539f8c1e145c8ea539d8c5e190a9cdc4bd01c94e664d1829f17314e5e08992970d154e560c58120a727005c09153918cea1b8c352538f8d5e050a9c6c07f04ad486608992190e814e2e33980ef09a14e2607b8122a70f00d43ca43e78c1e0f9a9c2c6710d154a0e33a9282865b4e14193832d14454e164fb832916254e0e0238208a5c719449715381897a122a9bfc38d077d4df60f381e505294dee36186d2a6f3183c09353778c62190a97ec0ad25f91f163e28775085e06742b451358afa1b040e292ef073244d2390c72103d94dd60ae8570a6e702bc058801ea6e34ab41e151b38af6109c24991b2a5db0e6c12592eca6df16540b5536da1de393c1149018a6d708b47d846d5a4561b5235fc3870d7d4da69b48235044e40629b4cfb3045e43ba9b3d36726d23f5411490a2a6d308dc1188fa0a6cf37e4711822b1b814d9636192c6a6c7193429b523f80fe079c91f536180fe0292570c4b109322b829afd35f050609f47d8535f9d5209dc73e535da6ba3a6413b8e6ea6bb0a0c13e8fa0a6b73afc13a8fd6a6b3406487782751dfd039e0738ced0c7e32529abd35315164d562a48a7ca6a7152c2b08cdaa6a3156c2a78a76a69f187c5bd53458aba4d129a6c54314054d2e31d86d4a69304dc29c49f38afa27ca9a3c6c1258d4d162ad854314fd46565df87d9232a11948db53438abe478a07dc0ff01f606f29a0c6c325912bce2c885930af62bca99fc03500dd4cde99b863d15214cf626a8530a6774cec2c8859513c94cee531859313e54ce624684c0a66f18fc31d8a5e95cf16442c9858b15cd4cd6002800f01494cc60e49330a667075c2d985d0a6630e3419a83bea65f1b042c292b8a60f05440de482390464c1a0a2c14504b532f665e8ceaa65b02fc24546ab9f463a6c134903e825b04b4355532b82fe4842994c07f264f18c412d532584b6020c03f80e2a6470e849824cbd9936124c65e47558562024473546c58d8a1d5296dc1c101264b6a064c0ab03821284977920501914c8605d820505314c7e018809ca63b135429a531b861a090a985c60b0d3d4c2601f81f8a5ef041c0df8168a5e71b0436952e3855a1992704c2e71c114b5e16a86790ae14af6019806aa54b1e743e1526b829a04640c9525f81ea0b3a916c1370a6d44d691586d0a00b0a640fe820506a915be1eb83d50add301605f82988eab092c935875506c11aae35583089803491c93a92ba97fb004408e4be982ae06f25f0c573037212225e9c347145d2f1e35e816a8eab1db43aa46bf828e1b0c35f816a8ffb18ec15c84b724be48b43e186ef0ff92e167778275200901ce01b80728e6b165439a414382864b5c6004b1b80724a5255ec0331d26007a45dc1b901c9201e01a83e2828b18cc244414397c2129c0a28be9100e050c0e988bb157a2f4c1578b1b053a2e14059829901ca07ec11e8a21226a09cc7e94abd9176201c0a181d317d2051438583c718020acc1508b1b170a02cc98491fc9183054c2d48196917b074495248bb900e050c0e98be9028a230445e90ad1176) (ReplayFast.packedGroup 6 0x1c6e1e18673a5461df2313c1d10d8215f41c6937f0c3b4adc36846138a9a2fd22dec3d724ad133617e81ec886318bc21d43f180920fe21f7c59d095e024c0e0839305824b8498943ed82ba0dc21aece551e5a113c79441f583ca09020f9c053257d02364f589f313d900860f98035007636ac2188d93011a07d417a8dc105f6370c3888059000e133429180211b9211042d685ab06ba16f43258dd086bb0f141d44021806a00ec6d581f505ea370417d8dc30e2203b433780590042002400283cf00ee0d743d487a30e2e1d6c3c893d51ba217fc314808f07da077c0f08db91b760c3475982ce87db11c400183ed0bad0d7601a803b1b5607d417d8dc301da19bc02c80090ce6179430e93d51ba107d601a803b1b5603b433784e1000e00140fa8dd106ba1e9c38d84d309a2158c29584411b92023c296847120390fb630983f11e0107d60fa835d8fca00d401d8dab0cde373c126c5f9274107d601a803b1b5603b433784e100b2008439787a711f248842698dc302be058c2b18dcd0dd2190c38485ba83e70a0c126802103e610c46c984e103ea09fc17e808d0cde016401a800706ba181c3f2868d0d8e192c6fa8da31c5d0d7633784e10e5e1e9c1ae424d804207cc21886071b2613840fa82fd011a19bc02c80350076001c1418269049a1a2c3f087e50f421cbc1aec75709a1093630384e104fe0bf433784cd0a46044c3ac87e50d1a1b1c126864b03c637d41ad825c849b382c7098da11bc9044e39787a727a2044a0fac035007609d46d741f3811a00d401d800701de03b46d8827f04d236cc6d18dac811b00d401d808d01da07ca046c035007602340f9cdab050636d413486311b5902366c984310bc619bc01a808d03e619cc3d087e12766373a0f9c283006a09a413a8e07006a18c46f1408d806a0d740fa827f03e6023471782690c6237a20f9c1f50c0e00d41ae88af0c4e19bc27083cf0f521cf426883ed000a178c29583fd006a390431882691bd9023601081f50c0e138417e803506ba22bc313866f079e1cc43a39221022607b40b1826904ea023400181f30bae1f3c38b93d283e708442f18059006a00140f9813f049a1c7431883ef1c951c766f290851ba90fbe6d08e06849b38846f38da11c4907d601a835d115e0fbc2f186270cde13840108009079e37446e48dbf0c6201dc6dd86730f521e9c398874f0006390c38e81f51b820bd49e741f58bd6189c16a82d306b60c3412681f51b71390e2fc8dce8ce7138401a80050ce61342457c1dd03c237443188dba86bb09c401085ff115e17ac01a8009050636ec6df835d1b851db63b6835e87df0fbc01a862f0c6637d614182691be50fbe01a86330c5e0fba339c52b0a5a19ca388c71105ce0ba46d547119b620bf46df43ef87de3742339c3fd1b8d10c601a8dd308620a0c7284431806a10c47218dd31b261384003862f0882158c38887a10ce6385413f8df48e23364c00380351ba600ec6db80ed00b20084899872b09c204540b18710886300d401d8db71ba6364c2708059004240ec728915508621c463888e4c886301dc076816308a6159408a872b24161e8421885d509a5455601a8dd3007636dc003913385ca0bdc70a8df59bea38c281dc03527dd37d614182691ca237d43188da2a03b0fe46e34f0187f6371a759c35b06c636fc17481e29b531e9c3ac4da386c609726d0c6e90e59364e02c83e091f30bec0b092208e83159463c472d8c62192a38fc6310c8d1c4613487110c6237d238cc62f087d1c4613f864b0dd238c231bc25b0bc6082a1efc6330881016601c80350076183c30683df007e13a431b80588b7316e40a985be8c6f18dc2738f728c6f0a0c2738f1680b3139c732403f9e0200fc212805886bb0d8c16a41f9a43e0b4a047c0770c52473202ccdb51b560a0c6c9403f8bba176c2fb85d900420024003800501da07e4337803f00b237446ca88af1b860d743d087e1011e18761748dbf05aa16f61b183ef84e236ea1aec3cf09a2134c295856307fa11046e38dc90c2a01dc314845511f20fbc38c40598cde03b41e781dd05fa01646d3835d09a2134c295856307fa11046cf8da10c2a18a42b285d71b461f3c396868d24421b1c2de435d85fa07743d487170f421d1c3f087410d1a1a2c30e86370bad016617e866f00b21ea43d087470fc21d04312868a80b30a0c33780ed09a214ac1fe852d1c8100fe07685dd0bee176401f805906ba0bf4899435d8cde03b42fb871106ba0ba481d871e86bb108c2ed85d91f823acc3d1879106ba11547df843f08fe36a21aec4231f8217642088fbd07f64fb42388fbf00ee18a41ae4eb389a214ac1fe8da988223ef238fc7e5011d1c463378fc905d21c443f293a08e2303b481d40598bee17643888059042208e4112871f1fae42147c3471f8bba17dc45792d105aa089411c871e915f0bec91481610fca1cbc910471f915e0c349b340598bb217dc388866f01da177402c82fb05ea0b4c16a871f0f52134429583fd08223f747fd836304e23e4a38fc3030e3e4074457830d1fae3f3413883631f1922be7c382711efa0d8c7ba405981da0f3c45787e50fce1cbc02c48af8bee023e33793a080b34884089805917ae22bc04780028e2303b41e781dd05fa08c4388403f8cde03b41e78eb3007e36a4899c23103da1d1481dc72f0fc5))) (q (q (ReplayFast.packedGroup 6 0x479c8a8865b229d2c7e58f89fb06462c4aa46c345149d5196027820c964b282459d83291649518e80c94651ba129c62a4855514e15176a2e9462a91730fc14e8b9ea6a74d149a98a889e1f3ff478782e91f7952265d9829f13b150ce03e9432a90f02040505485a9023fd2a41c03500d551f60a78159075939fe7fa8e7f089e400aa1ad47d26b2100ca1a948184fa39caa3fc1cb268d51f673a827d1ff551ee20c8e72a8f328245bb8b638a9a2d8aa29ca0916b6154c5b85423a8a60ae415082b312b11f6ea1187db056e0ae44af5477806250baa3ac0b7014151ce804827d1cf1372e31d8c429b8b372c21084131b89372e7f7841b1b95510ea2182b705420acc580547198be1574527546f96e21574504546d807250baa35d359084a485a7f6cfed20063fd42259014a887510c59d829d161551a6029820aa8cf36e410f8dce9893312424c8c5ea863013ca185465883a3fd2a30c63b0c7a2d32a16d461285a09947cd84111f25518e7ce82631cfd505e05b9416a8c33744a2fc2651b75517613e82651cd1516e3888dd2a8b340241328f94a8af06e414c545582ba054c1d65453a8a625ac14d897ca8a70a7c1588b0aa8a3253414f8a1aa89f263414f8b82a89b0d9416a544b8ab62a3a9a8c55d26a1512662f829d17551cde3b08736a88f2f4414e8b82a88b2fec2ae8a2ca79b4f344d0829d12f9510e157829b172d508ea1187db12d545ce8b98ccaa883074c26080e4a87f076c260543d84b650ee003800f00dd50e60238045063550de1b1831aa75300149d45435a0323fec2018ff4a86705dc04e53d9806e4f62a18c311041950aea18865d285550c680c865f2011371ea188dc50802371aa18c40f08363faaa17c07d02ee0292a16d019284e3742a15c65b200d50a62008ff8a84f10447fd541780fe0a4a3f8d4170fe150960dd80dca28f10648a353d983124f6408e4fff831e028a7f8c585084e46da7f6cfff1fe211447f64fff889a11847ff5423856a0ac459d54218836370aa0fc41722f1507620d8ff4a83716cc26454198f86505e3e98660a373113c8dc54159fc2035c6e15413a8260cdc19a8a8ea827050c1a18a2ca8232cec5bb83431411503e632829d1761503615b82a11731502e05981d301c9502620e8de89cef39dc7f684551ce539de232844d1ced501e03f80a0a80b06c40dc80dca37746a48dd844f1e05500e07c82d2a80337449ffc0d727fb00c405053fb83a606429fccb490c7e2de29fbc04907f54f4e9e9827b04f239fa9e9ce7104fa3f9a54bcb3f07362a5a9c8c0b326bf074c06e50058176401297cc1e925f1382e2ff8e0aa4530bec91442c785ce0b1a9a3c57d268d208e0278822a6b34d7c9ac536f838a4dba96dc4af25b549661c29258a59f0734967473587021cd266dc29f27a514fe29f8cdaa44315fc9104eb38bfa3aca47cc02911f144ce1749132a5ff02b497f524d87364932931c2a124c54b862869390826704cc97052f183864bc2460c1d711814bbe0e292eea50714549415381816a4e029fac27304be419a9f9c1b10372038a9f8c27304be41929f7c29d053621ba9e9c29b10214f460f481e7279f0e9c9e4c3af02a20dca9dac0392509368627a8da0a7674d9c11382351b9d4ebe2b58440a7430a6412b536ba4220492989c5ad26254d563548308a54b01fc03d829688fb10bc952847ca6271354900530983ae17424ddc05107f1269e0db81b3032512ce02681bc893b26ec25989af093a31c2259c4b30932269a4d8d309096612c425289b0a6134c244e984a7135d4c2625a84a919294b861008318a5a308cc11c936a88f302ac2508478a5434a84666855715194a862a7855d14f14a5e0e980b1037938f69688e3d2542104494b4e3da5a238f471a84091c714b4697092a125a24a5a970ce3d1c654b46950842323154a5e94b9198a543105c95052bfa57e0b9417e9126a57f3d941738f449ec74afc17382e51ec54afe7a082fd222d4a8e951913105fa3d22951c2e705ca3dc2950c41d080a46b294bc4230816463271ed2971c8a100c71e5297882a0ffc71f483d816a06f241dc83b107a17d28b9c6ad26a64d528afc7b50f4545668ac8461089a45ca8acd15f08a245628f4d1e9252e2f340838a48a52f04340848a22a3d3278c558810b1595336e8f48a8b23d2150466d5295858a0c0293cc633010e16bc220525780fe0972910c149038a05aa6d0c02b05fa368290dc18900e54866023806aa41f19dc34f51cd8056486c0f64ca19942332425089c2a2ab183c28b83e8a26703ac338920f276540ee24a8b4ea03b12645fd4f2d89ea1a2a780cb7109322d42759c23103d92fae5f7854717d5394611e927c9c9b17ac2ee864a9c8701fc12d474189d6112c3a046139c86184c5154e438a8a157c5144e138c1a049a343c6af0d0d382e36486869beb005c08e41e381ea0472077c0ef03c5379e318825c9bcb1b9c3524dc9806608f46dac04700dd36ce01d92949b6319dc6d6c0f505a936ae37185ba9b47183c9c34da18cde1cf49104cab8abe32aa2b2c5650d92324a536c5d9279127ce5ee8ab30afe2f6a4f5c60d254123e622783dc915f17ac26f47a78cee0b523adc493093e297a3acca55095629b23abd2b70d9d1d3e18d83528e7b4a5c346408d811a1cf45418595150d1cf62bf858915191c76229816315a5) (ReplayFast.packedGroup 6 0x4f2e2ce89ae98af090402389d2818b03142174ba9a7b648da5cac10109b92e4e5c98b9513460cf44a34b95866a0cdc4a74b93828626141a1894293a700c4035497993a654ec4bc497b972625ea4e9c9d3055a0aa462b4b93a7960b045ca49d397260b045d4497b92f6274aa9dc99d055627229e5cc5f05522eaa50dca1b2796251c1558940972b0ab45ca4a1b949e25341548a1a92f725ec155899e81df19c407749e193c60cac4f04f0f88063c3aa9cc60b0c8554de2ad8a2aa91f0564a47553583b602d425d80e2aa670c5c11e831aaa6354c42b0855b108154c6499855d10911d3e11e874eaa5f07a407e86a6a2fb04dc8b95127a43e0d4a805d12705be402a881cfe122060b9c8be465ba2f6196c8bc552d8cee0b4a243c0b5090d29fe53f8419084a389a53fd161083638b2538ca710a9615842ab8cc494e329c453b853d14fd54ae41e84c0aa532884a83d22d22e550960d9942480ab004c00780050402480c02a50f5a2763d3417490f4a9af535c52e5503a2e64d8ea7a9362aa03239424888e2a6af06cca8153458a6e45ce9a29356989314fc9a89172988f19dca80416f8716541c4c7816e986f3124623849f095630daa93c59d0b123232a92c07d00f606f2a16c04d07f537ce6f98dd09c2b50b412f82771c29548e5b9854316c9548604281bcaa3f09dc834551d82e20292a8dc5f309b922ee0d888baaa33148429486750d3d5406a708524a7e323b4471849311c94bb619e8b12a51f4fc47f082611f2947ee0d995008ee3165497691fb0ee209f439c928ea98f531c14f82b5142547ee1cd92ed23f64dea4bfd51912fe0ad45cc5519853e0a744d1551798be0ad44e955158a9228a2a1ad43504ea3b82576c54b15d9544e13b82751cc5544631d863d17c5543e1328f8eaa1b09d475a535ba6ba4d6a790c27704be3c8226dc5ad09b5203e2af880eaa17004c1fd5509a57e1c442058f0eaa0f070c1c583beaa0b056412d550383760392a80c1bb01c5135e26b8534a9cb166ca7247f18d0218e43f886b6a9ff06dc2b854fd83ca07a418a54fb8ff6487a3b0c77b0ec20c02a7cc00d0036029226dc4db240153de37f83aea9eb0f5c1e98530a9e70b0c1b754e183d20f5c33c85f4a76700c40374233a76608cc9b35459a9c25162a65d4cb053e2e52a78cb7d053e2612a77c63f0da953b62aa8a8aa9d70cd40a154e98106096a5cdcb9b053a0a6c59f4b9b97360abc5874f1b83e23c6a665c5570aba158466554e184ee5382a73c6c10292539636886bd8d7a05a2a71c6850285538683e825f20115356a70829b29a953865ca82af1611537e2b08b72a9bb157c5a554db884e1b043e2d2f30f8a200aa6cc55b14c1535e2b08c9693eb27d4157829b142527d64fa829d13f5535614e8b38a9a7534c157829b1731534e586829d1679534619e83431625533e11582131bbd5336a669007042640d2a66c22b043e3e0aa2ec237043a08a47c24df384be37ca8f8d1f128b9532e4cf94c9853a25eaa63c941053a251a921c1c90b22490c99854c58b5e4b0aa61c55f1291516e1b1825892ef516ca6182af053625daa61d45b12b20a744af545b85620ad414f8b00a0db41ec20e906ca54704dc18d4f1189264d02777c55f127d1b5634086d49cc3164c0498eee95773d8c78784110e21042e1ca810a8dab165497783990da9042e340922a821304240858aba8213041c0848bf08217042c5724e5d9cba197c78982751cc1397672e82751e2128ce519842e92e30a8415c89709ec74a8c7b194bf20354afe95f900b1e220ba47e047118e22516a743d4c31cde097c74354c384ea098c7c654c184c639caa5fc2e905fa3f1aa5ec2a1057225fa4b9c2a1057225ca611c55d184552ee3808648a9730abc52754b7949e0ad44a654b58ac2155c6674ceb8aba158467554b383a620f2a58c6ff0c9152be1a98240a95b09d476b54ab949a1584630549b8aba526aa54c12b26a9529e59e94a58abe27ea947c1c507064a3aa51d2430f051fb63e887ec9ec74a8c7894f0f9ec63c3aa50d06f04be3fcaa4fc24303f652761a98246a8931c84a4e855d2891527615082b70aba2e52390c72105420adc5094721949e0a7450d40638e42018aa25d44b1511526e2ad8a50a93300bc1ee544d8a963362623c49b188d44fe1b481bc9d7f03f40de4ebba27e3afc75b844d1d7550fe22683c8a40b04dc18c4d979b2e3a342088e9083db00bc0f64eff802201aa770ceff29323b626d3ceff1b4e1044770505185ca4142062d2050189463e07e944ca0eb070c1c983be9c830374a1f80e09c2b38546f94e3ba0ea39042008e3aa0eb106c207918e9c2b41d420890828e231c446db82e51c295156a2a857282db05b40ce816ea933100c770522b8b2a4bbc915934aa92f2f9c4c684a117f525164a282b91849525615b82b91335524e15b82b9134552461328f8ca91f05543535475831e0eba58fc03128ea00c4a038292932b2c9415b8b1e843708d410d8f8493072ec414f89d6928b26544c18943064a25124c1c331067a260a4cac99502860c8c4a74c25984a050c5de833114593096612833d064a28ea612cc2506462a3a4b1c96b12c6503624f8968a79b4f3415b82b9054225da8f3d1e7281a511a8f3c2b70542479aa06d40d053a0cdc5d8540d949e0cf463251e7a81a284c19e8b7ca2a3)) (q (ReplayFast.packedGroup 6 0x246c34088b0a9c719fca71557fa1d6433c22a8ea69dfb1c649098eed816e0a5a76dc50b25891d067768efd1db61d0477b557d839a55ee1c891f8851f046408d9292815b02b4147557989963002332c64f094619929b8c1cd26e2032aabbc2c1078555d621b848ca99b074c9fd86e903252c0600c844092b314bc02883fc8f6318143d886710e790ab62f185eb09ba00441fd422f855a2c2c4b582a91675088e87684f721850856a668215045e088c7bb42ad855a0b041558958855b2c04156895eaae707cc14c5571a6fa007c9498047053155be59e896d05822ddaab6c61f163140b61098227205955ae005801300d9559e0e68d9e8fdb1fb43675495aace0ad4a4a5567aace266aab4c2b513ad30ae615838906f22f0a615cc2b1799559e15b89c2a92b52546275565a9263192a85c5e92a15558e29e891aaa5754ac85e90ed0a123ccaab0c06d0086012424554cda14653347d0555f96ba187c5ad555d80760f8aaadc38d0c3a4cc28cac2bd0c9e126c3334769833e06743b443098ef61ddc3b3876b232a0c22a7dc5b70dd51dd6a7d9226822f47748564111806a36d2000c1170002044223dc4270c9e18e42c286c10cc21f743ba879f0ad2069c23d555982c6059c79352a9a5523aa2aabc403215552a63118668a08f3aa41349046a29f42fc754844f21a145068a08419229d36863038da0a45317fc914482381f2208a96dc2ad25b5496615092589ecf47c47b3450f8316143a96ec3312951194e32992dc9d67009475954698c3251a2aa7c3a11131044e07681129d6f3af475c84031d6d5506851909b08064272814c45b0471085681482151f61533610c902094ef0cfc1a08a76a8cf0af41558b02a3e7519c64d4ee59dca462e8c5845908be111c7684239847253348f98c40a99b0d041a28a44a8cf550464a51ff8d661ad487851f3867e29828f7c0d70cd9476e004801100dd111622b844521713d9e8f78f6723e609a47554ef388de519c7798269201146b68ff84fd09fe3ce28c5d18b0892116c8cb518b9db2110c775503ba076462c2069198a077106420091aca04f53348134c73a076476c248849918e54a36005801300dd45b62008419082646b26d2c1c91b491fbe3f7928d09fe13947b45133a1d243b484891331e6540ee8ed849119293c061518b9e996f0ffc20a916c8923476c2528491196d1ed630693868f0f1ed43c34b419e022d04255903aaa5754ac79c85031e5154ae28385052185533e15182bd1749409e7d590db0432409aa33c46f20f9517605980dc9b4b36941e15241aa9e31826ebd2410cc936e66dc8dd6a8330384a0294252a551e5e3cb83c2a7d315045b0529ba83210ba237d29b04d611ba94dce7904e23e52590c9fd165e0ca45904f85855e0acc61f4f67a3de09ac8f94e4f9c0e08c47d94de1965e0ec45a34b41968e127c5a04225844a40e480c82171c9d08961128dd104323782112c2310449369692d86629b3f1e5c8fc4d9d9b3a367c2018da49bbf18943118cce89f713a427d91c49bb3140427c84e71ecd36e6a2e94cf28cd2c1e5838b3305562d6a11cc9fd16960d0c59742259f0e089480c422d844208b46e78db904463702116c22d045e08546ef422d9bb2388a110d29b047208841168f84a5374a6c7bd82251fa94a6e11882172059376610c8dd8a3ff430c2808f288a1f00dc287929a9baf47fc7028dd71b7947fe9f491ff1eed4fa61188217205140be702822f1b793df600493e89baf08c410c8dd69bab37c410c8dd49c5b19bc3464ddb9efa38b46e182191bb53df68178fe5044a3df2817c217046240ba582c29d160955267038dbd04d6378aa91d0dd04d6410aa0fd0472162099c7d85317a62e507c20a84231bf9507e7028417217d471e9ab88bb01ca20f4a1651a9a35212942588904a3532404253892e9c53548c2a4855b16c137767148ddca06b40d4836c55b0aba282a81ad4df140d407e312862319353e0e7c1822504623dd27c1cf9b042e407a714ce29044a08c47c14e29a00e085c81a4def9c5237ac6f884151bdd38a683684232a91389e8d48e2d1c4e105471451a9a352108c20e915aa353507c8b0519fa38e46a4273919ea38f139427e91c6972b19e45ca5555a13642742028df8a8e751cc13b8ef304ea51caaa9cfab05063a8a85bd0b72192100485f50b7881a106485b4ac5a0922b12aa5d54b1c0a106c85f52b1a5623ec2aa5c425083237f2958d04704d643ba8e8d1d12a9642fc1ff90c8a3a342ec862840321b541268e8904904ce3eca81fd03f04e242ca8e9c26d23a64122562d03f216609ac7d146738ce64ac24f0c9e1158930a61c18c2893c30d0c4f055518016006405254ed8c3e199a7afcf6709e23d7a9a8d351199653b4539554f98aa1534526554d86560d0c51a42c781d60b1aaa5c409082a42da610cc2106522a22aa4c41720dd54161b6950506dd037e0d981bb01bd1af636181470d7a1b4a562cac5065227c23e6c1c9038627c23e4d2ef0f924baa3b9d31d0b751db6305920e8ed31db49aa43b387661aa419282c50f9a1da43b99271a6aa46560d2835e977f073c93847d9977e46543ec846708c6465a4cec545133949c6049859324e1551e0358242aa8b1fec9a4476d8eda1d92aa1c63926f555062af8a5eaa7f16a4961416f820e05baa9ec2470622090aa9dc9d30485) (ReplayFast.packedGroup 6 0x1c1498485b314e11da69169469240904be0978ebf062d1c4e987819083ef1c4c0fb475d88fe10fa3abd2110deb00cc0914657839207344a541f1864e07c481044d3aab239540b28e9a877f2b44640859518f50ece2ed9222861312ac217430781da13d433784d285ff18349ce42c98e1613120d5c325058a1b0c34086f50eba1fe417f86cf03561dbc13582c883571a0436182c5064a1bd43fc86cf0d521fac35b875d05fe0c243ab83bf06061ab43b3830725ba4d5410c81ab0766195c2ad8769108229343858a88908307bc38694ae8ed31da438689fa8ed32dc43858b388eaf0c9416287688deb1d8c3b592708c5b51a42cfc0bf1c7d15ce0a981d70b5206520add54f02a249dc0ca8037117d037e06f859f091e457c0ad8d890dfe183c2e881b10e0a15c433a85110d39056e8af859f02b610d628b95b282b7171c21a85c3091e037c3868c450b3e19f437881a30ba24c240ed8a6915ba1c1438486ff137232cc6588cb505820d0c1c983c318661d5a0abc15b02ad135e018923881bf457c26b85c1086a171cad785c51952170c657848f093a4e1c09380df263914fe2f586a489af56cc2cf44838c5a15ca22ccbc70da110d6ad7845929ea123c4e586f509ae569c24191a90bea10d424480b51361120e247845929ea1bd4ad389cb09ae167c2e087030a7e13542418435108114fe38186fd0d3911662e285c11396314c66c86fd139617142e0845909ae314c66c87030d3e167a22cc9cb0dea167c2e285c10c1e182c64295b70a7e146c2d68bf508b22ba40838a7c8a7f272c2e285c10b3e182c30786f5190a56dc36c8cdd2b5a330cad8863919b21c0c29f49cb8dea1c3437f87090b8a307c4e58be1190e30e46458cc50b4a570463b4cc58b3e19f437881a30b8a123c9848a5915a60d0c1c98c330eae0efa5f0c6f50dfe1c242cf848f198a16945f085d1086a06c4a9c85710a2256da662c6ff0e0a342a4e5cc1f0dea1bfc384870509ae167c2e2848f19be338464484af0c72272c0ed926f0ba215ac2d293c71a56331260fc6f50dfe1c1426b859f091e56ac6a946f58b3e123c37a8c1f19d2568a60fc6f50dfe307c35684d70b3e354ead7869c8deb17042e18c1f0dea2a0c2e085c3067a2fda3f9c1d9078d1bd660f86f51aa6170c0d185c12b2a1bf43858ce70fe6316a37ac59f0cfa1bd420f86b68fe71fcc3c0937f17ed354ead186ff183e1ab426b859f091e56bc34e8ce9a2be144428b95a90a6930ce2cf867d0dea068c32c865d27bd307e60f85c30b8233943819594983f170c38287092b6a33a2499c1db0ba1135e60f84d72b46307c2cf8675091e14d40d989330ba1307e2e084d70b86123c2cf86750b8a334c2f58c8d0952273c05a8489248a123c33bd1fb0a69135e2cf86750b8a17046c493750ae248040d881b709ae19dc60f853519862ba42cc8d8509d2139469392071ac5307e33b859f0cea36242b881b70b8a170429a8c848cef123c2cf86751b1215c40d885d089af123c2e8859f0d2a19dc2e285c109ae33746428ae917ea30cc2ce83991aa6356c16283a9183e0f1418b4d898b3e24ce49995bc8907121424184889a5756c46c4920709d234aa499c51722bd21062fa88411265314e2e085c52b3529ee2e185c518a60d0c53d55c18ab22962690c5c515a5342e350859e88b3167c695845f08b2342c9cf8d20ab7f05741b7416f866a05baadec59f2b66457a9efc3c327be1adaadcc5e10be61a72adbd5b72b7156ee4b484af16e156e66b184591b1956de22b845d1acd56d62538c90ab67183c1f0462d87aa182c31655b19ace139427b8d890ad63632ad7c59f0c1e457aad6c59f0c16183cad68d7b0886359aad6c44708b2357aad5c5a5263a56a60d985d0ab4f0fccad3415782ae007a9f2c4f927c937d60038df4ab4f122c0dd85368b3f107c2cf915f270e108468348418ac22102241c1b9090615d2ad2cce50ac22a0aad1c5c50b861c2466a84a719052c0658085f4ab434e1c070559f895e2402acec15d0ae9566e2538c84ab3302d4245559780760fa2acacc8d094e338aac9c4f91ac5168621681630f261edc2d053e58a02349a316c62f0be901e62e385c300f218b42194d918bc6191a2cfcd9122be18342cf841f1b1d353613a8d4c8b3f17dc2ec841f1a7610842038d071ae24e8c2108d070b861704403859f1b0e142c26a8d8b08ba1b2464686ff1925167e270866f0b3e133c6c587a90f42146439887e11a5200ac17e80ed27c91ece21587b32b15167e22e859eab2316a49844d578502355aac7c2751a81563617e8eb2885b171c2e1842cab17170c2e0958a899f170c2e2866f099d457e209841f1ac9167e2e185c50cde13b42cf915f099d167e2e185c10d9213b42cf52398102007a278c07f003d0f262e185c509e219bc91c83c8ab171b242cf5239a472133a314c07b01021222215c5c70b8618a4215442d80ee10b26c8c41f1b21562627083e2ab0f058c2d047b3a4161ecaac2c0f7003d560e30683e4ab031464aae557d896e128c5f254a383a2528aa8ac2b52af90f7e04383dea9c712f4059906f853238fe0298e3ea0d7002c00c80a09e1b475c107491b92360bf41738f3e9bd741ac83784111bd538fe30c83fa927b100471f48b19162050a48dcf0d05d23eea458c5612a291a0e458891d127a1a0c46248b1a9c6)))) (q (q (q (ReplayFast.packedGroup 6 0x400410f8f808c03087c73e42a5933a267a151c60112fa0a9415189a092fb25f415d8b96950b253c7bd821f1fa929263368a438dfa192a4a7c22b2059212695280a48fff307c524411389d2044a3f4d23d211d1f066c983e28ebb02d425e848888f7125423d46638c62495a315c4af25c5175e36692670cc511be1ba8ed50fd2474a142c375050a09cc9e94285850a3ecc13f8eaa879f425c1728f3887972b747fb40418a1a1f02001c04108ca117c001910d08aa442c138904f274e103488441e188fe38fa02cc3df257610f2020c465221e000e23384550006078402c840f0081016602c8f490a3244b20f0c40d0083000c22f845508ce01040f0803f224a56047a241e19e82560488a4041a23a56047a1403fa7da11fc3ca8005000e4eec1fd400388aa117c0018007007e022c3ca894f010e01049f6846e80830a0c7de403f85060f3c2ff803f0082142c1e5800309c211547e18fbf01da19bc296808709a23e2c38b81e10c56175c30a8fc6879f00fc0208517081a44c203ac60f0f290106233840d2259000e01f845f08aa119c3ae85e30ffe000c285911d224a0f3c54240038eba178c22a80410006446c03a9113079f0f3c7cc4075881e1ffa001c7ff0eba176c2f1803f08aa119c0018795000a103c03a83fb08fe447428b912080eb445428b911680071ffc076875d007e138401384550cde0a0c4248fbf1f7a18cc7c581e100ea000a424c5db0bc61e547df83cf800a11fc1fd404188be290a001c3cf008214b400187a909a11ffe01f84670eba176c3ff850b0a2e4e1c70780210f291ffe9c38e108ebb00fc23387ff0eba4e1c4248e110a16383a424c75d007e2a3c285846708aa117c424911b087e11fc2079112951f119c22a845f0eba212488e843f08fe2a123aec7ff08be1154233875d223a449421f938708fe3844542c40f22291d7622f875d14870a0c7e0475d807e145c3ff87950042103c22a82831f7e1d747de47ff88be11541418fbf1f824fb43ff494f85063efa3ffcfc7081a3ef201fc03f00120f8a01fca43129e1ffc02b81050c6a022c1f095b307c600fc2129128929f2a144a787ff08aa1d9c212911e950b1ffc23384252259290e4a7845508ce14042748a43150a1d9cad99120950b56cc8974a43ab6644aa4a7c5dd07c121268929119275e448a3ffc45508ce01623e0c6750ecf15ac26e405987c2201c1f185db1c2238340038059275e383a3a8c2e705f20bf479e47398e720b9417b91068e733d6c16f8f4a8a7f07ec14c4361a55a031a185c32905561e5a182c147070e05aa143d545244d069672c8f2704ea3c2a0cfc5db0a7d06760ce896f05822cfa0cec2bd057e26920b6c56b250504a60b68a8f02521c04674416d8dfa04a60948a5102da0ad44a7416d9a162a2c53084a51526342c5458cc5025229441c88d0b151604a452880b30532528c15792d5141504a65498d0b1516212c4248d85129e02cc0ec8299052e04a40b686c30d82290c542824f02ba06f40ce89f125de123c07193e301c9067602781d901660e741e3836f062203e41aa8139047a4c4491d416d81660a5c1248143053207645498a8b072e0c2c0b689f11b121ffc3fc87670ed606942478d2b03de067c0ce836114860e741e38899063a4c1c1618313060a28f20d2c0b305320764425884901c60394952809b008e49448b9416d872e02cc14b8249053207bc42588490b2a4bbc369848f0ffe200c40080e301ca1d9c39c875101164a94018804726de48840b68287003e069454282e505e20c145f49203147904a66c2894f1a162a2c54987c10f7e1d9c3e88d5313e204a46c4c14315260e5c1858cc50da504a63618a4302a20e74a7981289aa71efc3e887bd0ed61f043b38d85129e02cc14b824902862a4c6858a8b0b2a4bac1cc8a4306164bcc3698a8502ba3624094430b8c7e2982094c0b3053207bc0ec86ed037a04a41858a3d17a6282c1598d529b132a4c0a183991a162a2c2ca87bf249236240b6809714c136263df87d105d24d2c6a94d858572354e3858a8e9a574b245304d0b8e122a3c3868ce9856e294266fc2c10946367a662c59114c132d629493af0a4932ce09b9227063607ec1ac4cb18cde03b49cb4ca9800e4832535c08124dd1d6e0e98194819b00ccac240c7818e068406647598eb22a2452e849514d51d663ad87588f5b0d6418c4569885e1eb42b447a5889a1e92629c1eb1b792efe2568bbe988b38fc9164c3385d23ed260fc7070e1a4d425f0c63d14ad23862ec85e50d49227e1cb87fc83570e040d5408384ae020ca90486998821584522483791c6238400f4835906e20d400f476f8ede53ac530476f866e0d0c5124677a2c2456c2049156855b17bc2f0864a83e307c45978b8d054e30fa0f8d4671e022d2207fd591261216cc0eb86770ede53d438687090e0a1bfc07f8137026247ec04c818f17c255c40f281e92b720d4c16b81f5113e21a444188a5288607c207fd4f50a6a14dc02480ff037a20f406780b30c923d9c156932497c3033c04c81791d264c4207fc0ff2a364c3a5e3d4f50a6a06f407b937295bb246c88882e51ec129a60a185611449272e1a0948c93732a3c19f8c64929718f431f8cee908317b42ef86428fd717641fe4677813654d4ac893090b66026c3b787eb00124fdc2f284dd0ced1fae8fd85368edf) (ReplayFast.packedGroup 6 0x109c7c586350f32025423647998f321f0c2174f8b9cb2238c2e483d107aa084c7bfc4c31dc939862e48e5911ca130c40b88e3092e006c00683d5236623ac2b78859013e39827a5c3d107a646bc20291a2821b043434294e48fbb23ac45383992441199647888170572205c72c88e511e2128c76684c50cca1f72593c5a90add1f761e890ba8ccb238c72c88e511e2193c25180ab1e9619943ee879f2582109c225844f11d62c9c37f81c1108221642d491c09e970f548c94ecd91da150ca7a88e8818f1f7439380c69cff0e1c9bd4e77803a005400d800d1cbb109c41b4e5987a60f541664e0d836e06cc0ca474b9c1a1d2c80a4e0d84ce0a04840456f82a615ba4d9c3d107aa1f6447d4999855622f2316c54729ea244a166c0bf0919084e00d800d0141069622788fa82f74b94aae819280db05ec3818049042605ec0388ce91f964a2c8cd806f006a538c71f8f7f150a074c03686fd0e1630040d28359244e0d8c1668a9704f20eec73742cd9ce23f847e690291fb50696036821302f6069494587090e1618b4166891b9e9625a2316ce5912d90b3677782b52949069648d821319d2466c0bd862d1f964df4a1d8e3f1efe18641e9827304ea09dc0d28e0d1801069618e922725f20d8c16680331d96069472e82f11d9a4f14764491b82f6084c8cd870b19d23e640bd8213233638fc7bf8fcb19d2246c335935a9237489c600836304e65432036cfbf1efe01b4115935885770ac4157899880db05ec7fb8e3f1efe3efc024891b0cda1c2c03681e109721c0c01a8e771f160aec4d94e779cee39fa7fbcfbf042605ec602928b0cda1c242614fbf82f61c0c7df4fcb852a18b414b4fbf82f6087c1098ce927ee301495d919b0c6204dca1d825d1f7e3f2c11a822b02f6084c9fb92bb0c6250ec12e93f71efe30148cd804900e201bca7193f3006a0dbc1868fd3082a3f3a7e5cfcb04ea09e47f24fcb9efe39f41398ec89f7f0d8c18b83c506b13e6692a8cb29367530c4d942bb8576156c6204f8b935e0aec61e4f878b362b5a783c3450682294a706d4e300e133a60f98c0507e132562ae8b7098bf2d2415b8b2e82f7084c0bd8299016601c20bdc17b00e119d67ac8fe705fa46220bdc17b0cea495471f8049276654d40378035006640d435c899d1ec610641e54bad975a0be439c4bad975a3c5c1718f06975b0b8417d8fca933b2c5c2ae89f68ceb38fc02482130c5a07cc8cd92bb276654d40378033026e18640bd92270cea20f40ec80db03a61224319853529c240d435d869b1c1a514a33ac1f32336489c71f82130c5a4aec0d88c95243d05ee1098049133a18b471f81f323364aec09b8071276614d433a817b0df6317c67481d919660d643fd8bad13964d6a62fc2131c7e466c37d81f3026e14d495d862d18be33a664a87011965325618987fa98bf01c40ec80db19d22e7637d835882f70acc33a899d03e6466c09b8e3f00e201249d9953500de00d431682131f0e317c0f080db037a32543ec877302f62e745fd4c5f80e24ecca9a929f18bd3e1e109855d29721c1c2ad81288ceb19241e98213133a0794316861903e6466c09b85350cea38fc0388049276654d4037803500663e0637d86dd0a524d427bac1431d071584a9b47738ee616fa33ac6751cbb182c72e4bad855e31940ec8f45037a050c1b38b9d83d64f4a4cec213180a0a640dc81b50166492c01a899d098a25f2109c21300e125f62099026923712f4336421392fa172448d82132069087e37e8a6c84270124a1d93b328d2084c13a826304fa087c547497d809201bc01a943b2766246ca348e83042626744be83fb0bc6096c7ba829b04ea098c5d686251f3525f6a348213016a54d44be80e303b253524bec47f12fa113c14d8b9c9d073e04741870b29a93e06a348f758e121c347bd4e8396e20a845844a85816a12f4071494f8b2a0714963421b929e086c542421fa64e3dd410f8f9a9ccf50ec21f460180924cfa109ce6704261802733ce830456399a2c5c5910b162d7a48dc7030e0e510a1e5c91b07953dfe02493b29ef70afca214f4b856a2ce27a4c58d16993d163808cc58e16192215fd28b0fb50af666282bf057a251a7a1c6750d493c06148930d1bcd3bd615a8b2e9d7f276415d8c6693370af44cd4e5d8bea18c414b4e5985620ad459e4e1193460abc4b64313862644fa4f7c10913de0434516494d929a2822707d30f03a606f407180992405383615b91e91cb9364e9a982b31c51362631892a698bf362462f82b31671362615782b716e136160c593089aa7176c9e0425384a64a9a695cb5109422dc2685d2a30203040490f4a3b865e4544a3c497b947625ec194832317a133a6a15822722a125364a682bb149d331649f89fb05822822627c4d9183f04c429a46918d221a5c2fa498d97f612b44c64a1b83b6038a4bdca2d063e293a4bcc97b1436151c4bc49d7aade275c15f82bd1345275e4eb82bb18c92fa6ab294932ad1270e4e18be916b5303e602921297d30aec6274bbd857e0b04599465ba3ba196a5cbcb4729ba27f251dcbbd14760cd46074b9189ca3bd256ec36f04ad13c60f3804907a600c42784a8f951e087c1158f86951f40641099038854f533c5c882a7189d26862df85bb0ad614924cec99d1efe087c7f9499d8456084c818497d92fa08ac109903292fb)) (q (ReplayFast.packedGroup 6 0x550c40188010f3e1f4c329840d0cc1016e02d80c908f2229c02d80c908f23964472865511da126402d80c907d611e442c83d707aa02acace88eb029223dc360865511da0e640e2810d11ce16245199135020a19f494346558e12016c06483eb08f20f5c1ea80ab2b3a23ac42c88f707323964472801d002a006c00688f10e7620da055c0ab00b511e60ec847917a64a9c05580b30caa0f1c1b386648cab11e405986550531199600e81d9002a19940de447981660a640068db508f11996a7a81388157006c2f680aa87d71c041f54655847a11e6a7c923a87d71bfc76641af91ce155c41940c99cb2016c06488e50bbe006c2f683d507ae06bc47b8479254e1c2412e88e30c9623b49f8959d0c7e0fac2c888eb06ea536a23dc1fb251506be02d80b3035e074c00d85ed25164a9c12e83132a9d06be02d80c91cb223942ef85ed035e238c23d88f70c9618fc1f5447b80b6006c2f692a704ba17c400e82d32a9d11e60d7805b0192396447285df0bda23c423c88e30c8e18f41ea94c511d6238c21390d322ea0f54139900288f3016c06488f1035e177c2f688f70c8a016c0648e5911ca18ec1e883d307aa0f5c23c838511a6567447588e3084e11ec8d58403232d11e602d801b0bda0f548ba80ab1cb2016c06488e5003a005400d800d07aa0f5cace8e5d11d50fae00d85ed07aa0f5c32a83eb1fce45d412f847920d10fae1ea83d704e60e1480183eb11a5195600d85ed07aa0f5c56290d308f309741f5d59d1cee23aa0d7c37500b6032472c88e5003617b41ea83d7035e0974ace83a111d623dc36083eb0e12238c47693f10c7e161421387c487d7016c06488f70d820dd472c88e503a6177c2f683d107a623c4322864f0c760fac2bb818f0da64994400848f0fa650d493043eb87aa3fc4471421387a20f543ec88e2835f4a9c02d40c981922f4c0e980b3002a006c2f685e705324a9c12e839d02d642141e340c98be2007400d85ed05a605ac055c25d254d016e10983eb0156016c38581af08f2032445c8e59115a128c2f885df0bda1c0438388c50d3e191415c863b21ba43cca0d8682819317c4181801d05a603220b5c39d113103262ef800d0192396400d85ed0caa553c12e84c70c8e02840b54655819211e42bb8e590bbe17b4322801b07a200341ea84c701423b944838903113e242a064c4791cb217c42ef801b001a16a42d985b50d4a210405080c9123a23ec48c863b012a1992064c84107a20f54064893b120e1a1431f91ba819303241e883d7233d125e3a8873888d302747b341af8e1a21842ae882680b702ac109805b07d505ae1e883d51dca3bcc481924f120d016e2ef801b0bda016c380882702d6125c2f885df10622f4c1a4884d105e20ac425869f072e1a040f58fe882d7177c2f6870b0c8a006c2f68ee7031e0e7412e8f6680b71c0423c85f10bbe06bc23486ad0d3e05ac340805b17a621541cb86550e1642d415c88ca8cab177c00d85ed092f063c095c39d04ba192c7b3405b867a1ab4940812b10d60d5402d81eb1b8104ae1e983d72692125c02d812a892f1a042f8801d1ba60e5c0f58e31109e06341ce82d50e2105ae1e983d7119e4d240b5446988d22f4c38388cc88d306bc23c928108d21c1c608446988d21c1c43e44698562314a0d7c3d307ae22849a488b30a9a1c1c0a1416b8a9a249a055c21307d61a74055412b8a9a21d2055c70b08f202440af801b001a02742bb8e590bbe17b4322846917a602ac15c8eab019318ec32a40ab81220f541eb89111276232c24b839b015624acace870d11ba24c436180c9129e09943e440ab876a02ac2e381c1029205ac39981af0256211a234c47902be006c006809d08d1125e24b890688d3177c2f68645012211a415c8e6b1d5618ec44081eb118911a643c846911711a7638082128cff191c7b3466587a23b641ea8eeb07ae2e4448a842712190fae10983eb08f31c1c412870d101e207a1f5c21307d61c04383856f08f1195631e890a8adf17c42ef83d107ae1a7c28f44798ade1c0438385f10bbe1a7400d85ed07a200341ea83d70142192c4d987d911fe242c48485830cfe472c3a0827d21d90fae109801b001a027c1f544758a8e209a236d09121da0b9c7d743eb87d61c042ef85ed0c9511a6158809103d639aa1f5c3d107aa1f641f5885b10e61d540f588aa87d70f441ea83eb08d2177c2f6846b9486191a234c7d90e16241a1f5cbd30caa177c2f686470be200741e8800d07aa1f6442d82b901220b4c4558e971cd60b9408e8e5484270fac47688171cb22394471846910b22c9c4758427042602541e883d307aa3b7476884031dd111a64718817002a006c1e8800d07a6057c049809f106601ac02e8d9c87d7205c72c88e511c6125c2f885df07a20f4c1ea83d7039e39842bb846d11d65674469846908d623dc361842f0f7e49243e883eb08ea11e4479847d10b216b4473869d0cfe1b34226919088fb024c18244798e0619921f5ce610aee205c72c88e511c6125c0e780ab08fa53d41f588e888d71bf43324469902e396447288e3092e39842bb80ab039e1e64234846b085e03143de879b080a11e2234ce5911ca205c4718497039e39842bb879908da23ac2e483d107aa022c04988590b5a239c23486351efd11a61ed846888db39842bb8817039e396447288e3092e) (ReplayFast.packedGroup 6 0x5400d800d1206151c41a405b80b606940e1812d042615241e985471096084c02d812d105e1c1c055838d10990f4e49a8937116e0e34184c7070155084e0d281c3042616dc23b421388ea21820e1c1c30a9614f441c41c38b66152c41341a5834a1524109412d825a070c227830884270694a7a85f10bbe17b42f3821306f7248410ac55f1075084e2f885df0bda179c10989270b62244c2ac883a84270f441e983d50d8e23f43848923108218e430f91a723723b820d2d4f5042606943828924835f0e2c45941a584260694386838f0155069602d801d002a006c006812d03860c2422781a5042a146c45581af07a60f5c23e41a582be0c241bd81a5025911f67aa852d1ead0dee00e800d07ae13841bd84e5024a3d5a23bc477122e18b441c44778a76150442143eb922624842a9883a86f70f441eb84e909fe457210ac3d107ae14940af821486130f441e983d722ba14b48ab4213a9ea084c49083018a96210a063ce5911260f4c1ea80c710361d742438923091e2662063ce5911260aa445e848f018d084ea7a81be83870f4c1eb8ec30a5a3b1a0dfc54302d317c42ef85ed0bce157441d412d87a60f541eb91670a5a45c2095c149038a04ac2f8801d002a177c00d85ed0bce003441d8835084e124c21785690f7a1bbc3cd87ab08ee14b42b3412b82be00741e8800d07ae151c49286990425047e38680aa80b753d408f805b1226152c41c405b803a0034184805a821b0f541eb837b021a235cace891e821b070c0a4816880b7043418e83eb0be2177c943867d0dce1a7c329805b025617c42ef86e70e0e1a7a095c375015618ac48f892d119204b43b187770f0641d449485b310bd016e1f5810d250e19f437385f10bbe1a7c0df831d06ea17b42f3805b1076213423e862701560d340f5882a80b70fac08692870cfa1b9c2f885df0d3e06fc329831d06ea00542f3830100b602ac107834d0256152c42e8875118e224c0838f1a8257177c00d85ed02550c062b185770c4e11e418085470b6624da329c31d06ea15dc1a480ab0c5611e418085b30ca6189c4268547126d194e41f8547125118ae1ea83d72b3a16b41d446278aee158c31386c10602556c2d98842837f4a1c2f885df0dce1a7c33e831d06ea15dc00e83d507ae0b4c16a83492b3a02ac23c83010b66194c2a38929037e24da180c62b10ca2134496810702920c0439b92f68c5718ac360885f107e041c3b090748c57556c3688827100a1e0483a44798be2177c2f685e71076247c49381bf8d82556a086c3eb0be2177c2f685e7037e11e441d85f1003a0b541b183d30caa1b9c086862b0cca1a0c1348eb905e2396a341d05505e23c72315c5df0bda0f5c296862b0d0639ec7cb82710c96403a341c3d705e2397c1348f1e8cab17c400e82d506c60f5c32a86830a5a3bdc808826920fd1a0e1e98ee31ffa09a483b465587a6195433282f31d7209a482a466587a63e4c73a82631f4d19562ef85ed07ae14b431582f31cf63e5c13893d5201d18ae1e883d70802450a23cc3eb07a60f5c32a847908fa146c33282f30c5519961e983d7225614b488b4655837e17c42ef85ed0bce20ea329c3750be2007400a85df003617b41e8800d07aa0b541ce883f109a20d442180ab0c961b040e8918b259111e61e983d708f211f4178862ba1f214b487d447d87a60f5c7e1852d1f7906fe2f885df08e24a1c33e86e70d3e152c0df447987a60f5c7a3852d1e8106fe1f583750aee17c400e83d507ae11e416a86fb2b3a249c48f86c12ab602ac1ce885d020e06fca73447987d60f4423c8fbb21ee4444178810d1e7d11e61f5837508f22174382818d0b5a248447e891f039616dc493847d1d5e395c1788e6c88fb116c232934688f3007400683d302be041c08e84011e8111c60c6821487d753d4459854b105d047e270801d07a200341eb83eb023e1fba1f5c4e10be2177c6f24309831a0472086c51b021907b630481ec860b05441b54215803a003408e4213823a14920d7c1071069043600e800d023d032610d821481573b3405586ff11ed031e1e983d5090902ae76680ab10b2031c2d981ae818f238c36380c90e1223c442086390426022c24780ab10b22c9c475858500b6222c1ea91b7084e239408684bb11e2205c409862b1e96031a064c0ab10b22c9c47588e30b0a1b1c1e983d50e1223c442084850c7246bc47291c108e646da055c6c70156210438486c70156210431a88e30b3a0f4c1ea83d711da0c140e29381102e024c25686bf085e234c3df959d24921f72055c3d301560c2418280c9270223c2182c8ed038a238c2ce805b11160f541eb88e527e210bc3de87bf0f3649243e892ff25fa23acace88d3060a115473f4309815623b40e288e30b3a057c363801b07a200341ea83d7102e027c25687d9085e16ec3df959d249211f446940c9815623b40e288e30b3a057c363805b11160f441e983d507ae194431c84ab06124a6c3df87d11cfe234cace85bb235e100c8d140ab91c6016c44583d307aa0f5c055838711a656741f588e5021a23c496d80c9102d0fae47588e30b3a016c4458471084e1f1c3d7879d2a024bfa055c8e301561c24478410d87a60f5425c84848157016c44583d307aa4b6c40b80ab11ca032625d84868157016c44586390ca216741ea83d70e761254475959d11a6))) (q (q (ReplayFast.packedGroup 6 0x13ea182c1e70557548c7d5424b823e092c45141af8bbe0dac0f3811f035e092c7c785e10bde191c274414b82961b120d7c1e903ce06bc1b685df05561bfc2f442ab83d2079c0d7836d05561bfc46c42ab823e07a40f3836d0bbe236c18288d10556194446a836b03a217b631e8d9e8bd3236c46a84ab11b1177e37e81ae8b9b3a141338e6a86d706bc380836b03d2079c1b685cd0712228a2e6c37906d707a40f3836d11a20dfc45243058e0206be08f8305049606bc0f382ad06d641a2182c3050bbe047c0f388d1053a0ab4562436b83ce06bc08f824b1f1e09dc31a8ac4860b0dac18244e9a0d209dc562436b83d2079c1b581512aa10c1627481af8b9a177c0f481e707220e6c0d7830510ad17362ef81e903ce23d42e68379071e237c18288628b9b047c2ef88f5053a079c2e6930311bd179e06f8d588bbf17842f7870b0c8a1c1c38685df108a24e42af892e8bbf047c0f382a1158917360f481e706d9134e0f28db888d300640f3800b08d111f6957887088f30dcc1d244778c3e19ca02fc05f00c220320d7c8f5070a234200ac1cd0029047e9be811f035e0a8e2f785e10c8e15ba08fc11f035e223444b863d11120adc2f785e10c8e134c0f4955103123cdc7d9909505ca220a0d7c2a308fa047c4448709112a11dc0d794a288ef1c2444a888d0b221bf444e42a3801a2234269847d023e22242f985e10bde17a40f384792aa241ac0c78709112a0744249888f0eba1bf4580889d055a0a8c31f859121024054443825f08ed11e623c856f83ce3d9a269c47d03ce134c562856f04be547a2b7c1e70ad3543c7f344e983ce13a42a085679ce2098c7c7454184be09d474444e983ce1aaa269c5e10bde11e4323447d823e22241c4888288f31bf415644778d864ae210ed1831fc60b9c88241af9106047c44483351059047e441821d09a6221441681af11360cc423e8479023e221c16281ab25ba22743b283a30ebe21440839294843b134c442847d023e221c0f481e711060b147dc904d04be42220d7c21d10ce07940d7421d89a6221408f8887043a11dc441421d89d2084410e888289d308442698885023e221c441835508ed134e41681e903ca4a8c44894fd0692153444d4477858a11da23ec11f110e220c1c08701113911e64418701113a1a0444d8479069a087223cc8830e02227408f888703d217842f781e5062a2214162870b112e191431d90ff05e63f2223bc1e9064207ac7db421d90ce07ac08f888703d2004c0f2800b069222141628f791f3e08740378dbe823f07a40f3836d03d2079c08f839f03ce55441568f66854705741514475801a02d409b9533107a54bc03e80e288e3075c2d9819288b30abc1de444585960dca213cc9718ea127c65e43eb92da259c2a2896887af02d49cd43d5945a18ec51843d381024b321e8c1b5037216d41d0819487972fbc25b8988876f18741de437b86f61114867844321790dee86690d9089642ea184c38d15b50c0627e84e723390b0e27c84f709c6468215ec4d325210a8e0f481e706e503160e28593095a024c062422f854608ba10acea121721194869421393862ef44cd896483870af44a641c180ba4dc20dfc3cb1e1e3d8a0d7c34d048106962e692df076d05a620e9072829343ac3d290ce825b45648ba916308964602095c5b70a4d047e1ce8304803b3a1c00e410da07a3e8413590a4815b0ce41a28142803b40f47d082691d31006e0f780ac801b53d400640158c9e337a006c00d0be2177c2f685e7037e005441d89210dfe1c142b789250ab2244a00ac00d0036007437f856f0029006e3828300801b53d40068543003653d4180800c803753d400d800c802b1524ab1400d825a047c00685f10bbe17b42f3883b021a062c00a812b0aae244a095c5770b5a4a1c459867d08f1005600a810d90ba17b42f385df0be220ec0e4800d011615dc0b788b2818f130426580ab816a123200ec54912690036055800d003a0c02055c5430019016e20f918c803b003400dc5490e0a152c425400da9ea006c2f885df0bda179c006801d00b624941bd892706ea15dc2d985a510ba23f448f86c1029202ac40d81c10126116434088b2815723f449383d107aa1c2449188410e763b9425d890e80b7016c382892080b7003400e892706ea17c42ef85ed07a2179c1ea883b039611c445992870cfa016c42e85ad11fa192c48f863f23164d1a02dc1cb0aee0f541eb810729ce247cace88d711fa051c36187350d7a117c22c401d87a20f5c37384710a49003600680ab124d003602d801d10ba003416188fd0d8e24942f885df07a20f54459869f07321a047589165089e45da055c05b124a17c42ef85ed0bce16c41bd405b803a21742bb86ad00b602ac08689270b6216ac490891f0256243c0d780c6821b17c42ef85ed0bce0e4c459883b020e4cc44c7810c825b05a4490405b82d21c34490401d801a15dc00a85b30b5a249c49088fd123e0074459830907aa0e34063890f0926109ca5182d91fbd007649085f10bbe17b42f3805a801b17c42ef85ed0bce53d40d2800d10ba006c2d98921003a016e10a8924803b006c47e85b31242005449385770be2177c2f685e7116620ec184838d018e490c249890e8037244c2f885df0bda179c2ab883a802b17c42ef85ed0bce16dc37f83ea801b06940e1805b003a) (ReplayFast.packedGroup 6 0x182c325423f827618c4994827904e61d549e687010e0e19143b282358c1639f43588e80827709ec3aa9369027622943f982350e06510a09dc28500fe095c72185e30eaa09cc13d881f115204ec3f98255047e37444568039283922b613d827320060a141dd88ab01620804029804f091a3fec45688b3a60e0292456c0d9201211cc6258c090662291a455c1af003e083c0aa82cb06dd095603f82571c8606bc01880650f5e09541b7413b850a01fc9fe813a84ab0954510413b91560a1403f82571c86178c13d82730eaa06bc11f8dd1115a531c09d8f15259a00dc0b8836f23ae095478648ad850a01fc13d8273077606cc0da87f51e2a0bb4a7848ab850a01fc13d82730eaa3b9c966931f1e2a3744176813b12860a7c50748a98e0622a438393cc91531c0c13982850eaa1fcc0d7824701aa035c06786a72856229e097897a914b25dc451c70b284508d611a87558eaa09cc130827b04f23e347eb93291cdd08d63f98234914303d400f4235a9a653444fa42278eaa089c11a8fe48eab3f3412f827704ea414c89c93291d690f3e1e787548a23183c2888f42913f103474f489d83a605440c9489b85e20bd47da42558596095400f48979f6a47ac8794895a8e6554c86e415782ae15c2449cfab1d4609fc856449989621262448c0f90271126624c8c1a879f0bf41e7488f9f5e411413590ea911b4d6c44644cd8c0e00ac266488da6ba4292445c64d0a652226157829b171d0aaea2c82aa8ec74b4c04587631f5609a4821488789362b7a442c88509364072442cbe709622f92441c54b19b922063fd92b30b7921fe17b82f91e7121f60aa801e90f31444ad9487586520d0c60b4873a52e4cd2438ce9d2176112485c486f8cda21b6709860d2b4121ae9e4836c902f074c9834497892e205c7854867ab325582432c24f052d218e1b187fa8c131824a4c48618cd647ea42fc5350262048a281c033242913ae42f84eb1ed2140c7ae44eb89d613b47b0485f9ebe3db242ec64d0236269a42dc0d90f3921660de87bd2429215e06a80cf10a606f242ad1f71622050c1958b128aa70c749688233205d14ee29d855316b2151c5aa45538aa64fa229dca01140614ec503485382e24852428c4b307f520a65798828909f00c46da484d8726528a425c4b7169d211e2a1855d145121160028bfc90870c8c60648418066047241fc57d153d1ec617487b08f1b187c3118aa483db07b4304878d293105ae0b58c9e8f1718143c59498907726fc2c689d09073152c642476f8ede3104522833d179520de4da857d135920d661d857d188520ae5a6857d168920a640a8adb0afa2b52410ca630afa296a40ac57f0b2a324a408c1d11055202e2f585dd0c8d1b9e306864688d300149ee43a38a9e155c52e424b800e202a0b5c4a10946332204ec59d012605ba048c09114de151453340918a8e32aa02fc24100e1004e009881500be004c0d7801903ce002c0b588c308d222941cf83a30496214c04e80911d0911a608f80a9035e0dd437f88b5115212b4957416b853e047a02fd06b0d8e0ab42b74013802655ac0b5805f10220174414416b802605ac3738468903b119c86048198b2222f239ac70b0dfa1cd23a8c2fd1e750ede3608589076d17ce84790df05ce3eaa23ece6b1d2e0b9c756446983d220d20b5c16b00261b9a0b5c01302d61c2c3a885f3102221bc08f81af06ea02a423e416b8be606bc1ba811f03ce004c0b586e508d21d44408886f259e022c7b3446982d606bc37283a308d105ae00985f30ea206bc1ba811f03d217842f78877102221fc328864524b218ec234886d2ace05ac43745f38be6178440c87050dfe1a7a40cc8371032208449784ad1209206640c84b72b3d206640e84ab103120de38185f30bc21bf434f48359b7a38246fb483389aa14ca418cf391e460b9c7824013802607940059546905f100476f44b380a212ca416c681066e1b3c95b83bc90570adc6cf48278f32064a412c7bd0325207e043863304b5206e0a883a10eb517b632782b70bd9205e7f482e91f71204e05e801e901f0e3c45e480d81364fea402c4d5263a16aca7f4803a8d2491c71f47ef894650323eec07d2a391f2631c92f2850f0a1c71f92048f8f00ec07b8513024500360068e0e8d23003434840cd801a033226bc00d09ad055e00681568e27003438947c5801a55c2147c00d051d1efe00693108f7b003498747af801a523a3d5c00d2629015600680548f3f00349b9479d801a48fa3cdc00d25f11e660068abc8f0700349284777801a480a326c00d0c991a9e00686a6803f003400f45f5801a17d23b2d4bd13051d8e3b1825f1d1d1d8e7ca82631cf11d7e3af91ec80b33bb402c46138c26050a3b0c27504ee3b623afc27504ee3c0a3aacc331f3d1d4610881e5251a36e23a0cf831baa36ea39dc357065e007239cc1e903ca0c6a2efc5dd0bbd11661c88458860313e4180473786ea2eb239ad3d1035d11160aa84448caf074432b4733839a55da373ccdb023d1b169f7811e8d7f037c69246bd81be3512352c0df1ac11a7606f8d008d0b037c6c0468381be35fa332c0df1aa1195606f8d3e8ca7037c69a462d81be345a315c0df1b05189e06f8d748c3b037c6be45f181be35aa2f4c00d0512047c94945df8bca311a27dc3b913c105be0e4816e89d30e6c915436b8a02)) (q (ReplayFast.packedGroup 6 0x1fc09793ff14fd04be132884f0cc602f409786310dfa1c2c38188b525160a640dc81bb06de192ca0385dd0062090c9eb87ad05a522d609780bd0dfa099442786630c6209cc148864b0c1a22d471348c5a2760bf47a648b99dea258245ac07f035e00c40239407014a03543df800d11322244983484f825e1bf413982751d9209cc13a82650c6223242a0c60d0c9504be05e854101660a640978e130a8209cc42780d714fd213e09782650cc602f42a080b304e6213c45a88bb01ca091c1b781d310163df47b748b580fe198c0d780d50f5e1a9c78088a781f20dba427ce13109e389a3aacb13056e2c622a0c26504e602f40978e130a82301426288cb1c4d150609782650cc602f47a287db03f6192405193d72a9e202c169412f84ca18c413a82730a8209cc13a812e8a831b9c760426584be09cc05e92bb0a820a5471f906127ea384c201905e84c300e40504255a9160adc1508b8c847f00e4a0340bd817a08fc9e9875504aa098413d8f9d1c86176c093946284ab02f411f93d31fce09947c78e430bb61d54a1082548eab02f411f93d30eaa098413d8f9d1c86178c40f90191196035c936900927ee10247fd4755817a08fc9e98fe704ca3e3c72185e3103e3f943aa80d724da3f849fb84091fb91d5605e823f27a63f9c13288cb1f1d11ce130827b1f3908fe11f80bd08e64ca47098755114e08fc05e84732652384ca108754847f11cc994823f01ae4a3c05e8e130eaa22d413084151f3522d62399329047e035c94780bd1c2623143aa48a38bb2178c5244473817a11cc05e88a304f2159c9938007241a51ea451c0bd0ace4c9c00388d08acf159c13082791cd1222644488c6847f02f411f88a32652384c3aa88a52842229e13088b4914b48949ff48a3817a11cc45188a504c209e47348d95264e1074003920d1ce5229605e8e711b86098c20e8f8f1fb632a499348a3817a22941308279114639a2452c0bd1ce2098c7c788a3a44a4c9a11fc0bd047e4ca4709928f0eaa10547f282611f351d567ed82611f2108fe05e823f08e519d67f084231b8511ce7f282791cf908fe05e823f04f2107c73c423f817a089e20f8fe0817b09dc12f8273017a089c11f80d708e641a48c28e2f1c86176c469447384be09cc113932920ce384c82f80bd047e035ca04423f844e02f413b825f04e608fc83491851c8601fc2ed81270777458c20e93ff1c5d08fe12f82732652384c833905f080610748308de900920eea113c27304ea09dc76588cf0a8104be20c8ec8817b09dc12f827308e61d543858701047e4ca48bd9185017a108c71740bd84e609dc239825f0eaa1c3405e870b0e0208fc994917b03b2207c9368e430e0e089c06780650f3a354c33a8884817b1d54386847304ee09cc09788a3068e1c2c452881f265201fc8bd91d9028a121405e93b12a751d56239827704e61d54452881f2652390c8bd918524da178c21184091c5e4fdc8b748a588e609dc12f8273117241a23aac47304be09cc9e6866d265222e2239c27304ea3b2420f8ec4847f1924834422784ee09cc03688a30e16033c2458227103e4ca4455917522f645bc547847323ba2d42113c27704be09cc834928f20ce41848da865f0456418c2398b5082770764071412f847e235472185db025e04ec1138255824e3f6a113c12f0276508411f881f027604bc7ef88a50fe6089c3aa81af11aa4ca4721807f01aa035c0678fe724da178c7f093f70cba3f7423988c704aa1a9c38188a691ab08fc09793d3264e001c09d8fe511a3483420c8fda825f08fc4688e430bb604ec13b812f265238bc8c288d3883a049c8b1412f84ee22943f9823f103e04ec11381af11a24ca4721807f01aa035c067917524da178c12b917b27ee45bc23988c700ca1a9c3d7812f01f60dbc0de8c1f1121234613b813b04ea3b2c09d823f119f4c9c0038ec9241a232620c8ec0914b232412388a4919b106c7ed48c9919a4f3409d88c90eaa1c0c4bf86b51fc92336464823f1dce4894993931f27a5232611f88c9119700c4a0348ab8062011c45548c9827608fc13b827511924f343aa870312fe1ad476448c99dce4894993931f1d95231e5828b30916f0bd47f448ab9c8601fc2f188ab04ad08fe45b813b1f1e098c73882651fce384c7ed9421027622dc7c782631ce208fc06b8fe104ca3f9c70984131fb5231620a8fe4918738fc23a93b0847f08fc12388b702763e3c1318e7118ae08fa45cd28f1c26104c82f48b784ee04ec12f90690a8208fc83382470482011c709905f0776035c20a928e8777274c2a0423f827608fc7c7813b04c639c41328fe7114a3f947098fdb082a1074a0a423f84ee04ec12f90690a8222948338e1320be105420e906501ae37a209dc27304c209ec13c813b1f3a39a411f8e131f220eec06b88b5883636ea1ddce131f22104c7ca423f847e1c0c3aa83bb047e1c2c9cc826104e604ec35a8f9a91535494050423f84f20984139813b1cd24f3411acee7014504ee4548703103e08fc454875d0fe604ec318827304f24ca43aa8235048239f471f8e75081219ac73c423584f209cca698235148522a609d88a9115b1bec32448a9847e1fcc09d93290c6209e43aa83bb04e6191411a86468c8b2e641508c64847f08fc38186fd047e1c2c09d8631265209e43aa83bb04e64e6473e86b11d02) (q (ReplayFast.packedGroup 6 0x2cc945853f03fe3944081870323de23da081c0b3025202f41d788f103a6019c1d38251049e1f1407d932b06c60194144811f0f7a14fc94581ff1ca21c24325883b0c161aec081474f8e061d3a479c1cf1e21229e60688a718c123c6094870b11ab090c0fd8129048e21d63818352907718343964579907615e42be89c48f3b072c4a34761936e127c4e046b58df60d4a081c1030a4a1934624469190ea0cc4603427986ce05dc1d5412991ba04a413c86910482091c0fe89d30e0e4d6c5e989448d2309e41ddc3c5017909e613c81290ec109e609488dd17d209e49ac83bb0d6a4d6a1ddc79d047a0a64a2b827902522fa4144811f077623542ac855f292a1a44147847091ab04a41dd8be9017a157ca7b869084f31e7409482788f3b04a4a4f876187761c142ae8691aa2e0adc46a412991ba23c403380650d222f4c38381d9251607fc728870d0e0223cc9ac935b184a187c09481430646308a348c76111e2019c05988dd0512047c3ce88d9048207fc0fd88f711fe1a443d581bd120a269c8aa86ba920b4844091851d0d751a468f88289023e02f41d783a504a21a4435d48ffa6b2036c20f94728f3b1d84478879d11b24de435d479d91e203543b0806500ce02cc144811f017a4a9c952879d0d4e03ec47f818f100e4de42914903a29609dc7e848ffa54a4a9c06a80b3017a0ebc1d286ff04a22326464917291e74a9c0598289023e02f495291730f7e232412883ac8ec32374479876111fb10649ac47618ec25212479c8f1254e01940598289023e02f406b80d500fe23cc0c787bf19d24cb44998c73207523ee17290fe91e701fc47948f794424d6a479c067014923c605e8247078a090c46e88f503fa091c05e88f1293e51ac0598289023e00e403f801f0d7223cc0e98189031e0f8c07d852291eb4aec71f8e1491e700e49b048f1848607f405988dd0512047c05e88eb03e623b4952949f0df60ebc0e987be91db4d6490b841d0ec25204a3148eb9b8e09dc71d48e98286239e513855f17dd2396a898e5304fa3c52471c8e304ea3ada471cfcf1faa100c7e848dfa57638fc6e3825f02d1237646380bc91b718c42fa48d9847a4a2a46bcf9b04c639f246ac2b9133d234e7e9825f20ad23467ec825f20b9233e927898a91930a2408f825d0c9a232209cd32b02fe05cc09c48cd817e131a465c367010a379a464c3670379231e36f8648916b0a845be446b8c6211aa453c3311499216e0db87af01051ace353879f011119d633a86b50d66461a39ec29d14222e241948a1c8cef19dc65b9179080645a208ac73d0229101632689ba82d337ac20281691bd9101620184051be1213e24487f59c7e38f23b8cb2b16162a8c5b8877116f119d689d86af226d198ea0293fa88e701fc56e43d187a20fae3818a2087a325ec1dd82b705722644191898487770eec15b94b68777251c15c8a4e84f73e1462f4227867a0cd4322412f837a1ddc78640bd825e089c1dd847300fe0f441f5827b017a4ffc6e140bd825e089c1dd8473017a0fac13d823f11990fae11383d1077611cc03f812f280204bc11383bb08e602f411f941c817b02f405983eb053115a610687bd0eee06f21f5c22707a202f405983bb08e601fc097856901ae370c06c81af1fca50842088fdb1fba00e41f54569844e0f4405e80b3077611cc03f812f035e09ec06b8dd101b24064a31841100723fec1f5c0a503e6014c3df43d1844e0eec239807f07a200c41f580a0802300443e243eb817a4a2c11383d1008e274c11383d101aa0f4402383bb08e602f4148822700620fac03f812f035e198c13d8fe5082a10247ed85691fb9198e0238031203210542048ff51ff615a66748e3f0f064ed492343eb877604bc7f0827b20110f461dd812f07a209ec33a8fe487a33744804842320310eee113812f017a384c1dd8c05282e4a2c58f83eb0986028405182950532001401b866307a2371c53683fa8777089c05e83bb0ad24a949ff479b837206d40ca45698ad219ac1dd45b5996652741064569844e0eec05e92a50ad2192426584c50142028c0eb85b5257602fc01b8e0d260e198a2b4c227017a0eec3248e13025e02cc6c492a70f36191c3058dc71c7e12ec7c043bb87d6089c05e92a527fa4a9401887c501aa0eec95343eb844e384c0978dc4854b0a9415a82b116722cf42a28b34854b38441f582af054906160c28179037911ce09784730ad11e6e06c87f48c3302cc04d81512a9e4c1c3cd91d70c9a2242027c07f009e4b321e5c3cb17e1159e95280310f8a0eee3318f0102aa229a13cd2a527f9099654b838f07222a9a113c22704f204bc73e8265084a3652132c12f044e09e473e93d30f6a51ea113c12f1fca089c2b393d30c620994a108fdb0c1a09ce335864684cb04bc9e9841904c9089e097822684cb1ed47ed412f817a09949458273025e09dc8c2825f20d209d4765807f0c3208fc1dd4619a30a107c8bd426584e604bc13b918504be41a413a8ecb00fe02f414882650c32035c2128e2e8c33213c8b18039035e45ec204842322de38bc0298619274638fc06a8783276a1222427c415083a45ec06b8e2e8feb00dc42d87dd23ad099613b827304be04bc834918504ea3b2c11f9163080610748b78e2f00a6274a027c07f0fea05f4027879c827304e40de412f909e384c1328273109e) (ReplayFast.packedGroup 6 0x7405e812726f250bc2ec85db0bba17847868e43048636e413d883b1c2a471c2da8263026219341698099120e10947b1465d855650ac32e865f04be420a2dac4b307f909562da801d04aa508a2dac1030e02007432486d50b6a026412b87708b6b1b542da810303b218a4247870d0d851b5600e85b502d251a46dc810303b218a432486d50ee31f6c13d46d5817a0e7499a883b091e390c2f183fb09761c1c08546c3803a02f41ba9335041236e43b882a115fe2a545848b0f16061b0c0e292c88217042c5518b7716f22dc49fc86d482170a845868a951612042c587483b95fa0a8458c47db884a106ca50462982d200746e291c704be178c7218dee8b6b007412ac243276205a2081c5b504aa18a4081946b0c1a20bc3964629803a510c12193cd04aa02f471f80b526be0ebc417946a8b6b095446e88ec85d3074c0c942558b6a00749e69443017a095401c942f0486091c3ed882f061a080ca9e80bd04c60ba470a8373238e074c1d242e9848e0d2c121801d103e49b471f86ff2a0d095600e94430b6a090c12393cd0fb620bc05e86e1041a0c34100953d03ca05a40f98e3f016a18a406c826303c254943df8255074a241c7f6836705d23c82314c01d1b8a18a40a2825f1bdd20be36f80bc8fb700749d881691c2615a62b48e1482d300746e388eb04be4ca40b447118bc604ba2dac01d279a510c05e8243048e16d4a9e8203061a08341d383af02a2074c0c48263238e38f49bc95088b6b0074a2182430c924ec470a88eb0ad3390c01c83ad8bb61e52174c25f04ee414213dcdf304ee517a0dfc1b5037d098e06c80d103790836a2382b7116906fea7485e31e19007600e820d037e4a9c038420d837e0a5410692bb1c7e237c7098103820609d413188d7108610446dd420d91ea06fe00e827b00da08340df870705771c34a8341bf84f6083400e80bd037e0e74038943b0166097414c85e324f900460078010837f0834383820d04f6007405e807123b6210438580b328760aec465935900da0d5438082990f8a4d6c1d6927d006a30941b185d90bca187c34f81bf02850aee13d807f27c50ac67ec8fb705d23c22157c05d12d509ee106801d017a1c1c1e2870d04f50a9604d8568825350d413e82770251083600e82af1196083438182a5121e01b43849506855f0ac41068703003a0abc14c81bb0f590abe1588207003a083446586fd0e220abc15d863f26420a9438487030cda123c05e9359242e08dc3ed890903e60d8c2da47db8e121c0ca8342b1854a08344658703003a243a157c83b055e0ac44d24755a6b2242c90b42bb857622e2388c2a5041a1bf405e80b326be0eba152c0bd041a232c37e827900fe1c24381866d003a4ffc38887550146060c1528c05053236e447981bb286d0a9610687090e06007414881bd026e0a923aac66d27fe0a2408f80b329c603640de8777007223aa388c20d003a1c0c1ab870904f708cc81a420d803a1f6c059820d03a609ec9af806d0e22515c74989028e2300743ed80b3041a09ec9af8047267e01b4417427b803a1f6c10681d3017a05dc04d827b057f3a4c037427b857e1c4437d827a857f007415f427b80fe00743ed820d01360a2408f81d3016602f40bb81bd0c9a1ddc0c4827b1196475c4488755069e08cc4ca88fb0c7a4fe247dcfd711f63d42388c01d0fb6083403f809b0512047c0e980b3017a05dc0de864d0eee06247bd919b23ae519444885d90bc6179412e83a10d3e2aec3aa420d921a1bec388801d11960834036890f2642240e99f882e8e23243437d801d0fb602cc10680dd03b6232c05e890f074a0d641b192271b25083648686fb121a4cd403f80a5006200dc10680bd003a0e941b18cb30dfe364a106c07f0df6007446580bd1ef60d5c197919b041a240c2f186db04ba0d8c3aa871108223d8a485c90b0822369c13b8e74921f0d5c197935a921b0ebc05e490b84ea09f49ac9427242d232e05e86df1195241e7be92368eab1d5415782b317a1232e66280bd119618c400e83a7075e093c324864b14da182c4858907055e0ac44c289a503d626144a383390e060d644d186811fb1241e00e80bd11960ebc1d3824f0c9229b448586490e12007448d8703120d242e144811f0166074c94581bd23ae08343bb809b10c1241e48394a6921320ec05e83751236242415a865712c24d044ae4909965e257c5948591039e4d92479c0bd06ea20ec48d8907165e257c59488f31661241e15a8eef1c212416506855d16e923c665a935090772cfc15a896e825320ec739401d82521c2c00e48e3a47a14c246ad4c11f21210e73a82631f251d2637e83a687a3141427541a789d6142427941039b2e097c46b87491b2900760948103052a07ec0ff88d51ca20a5c02592a713a60fac00e4187979e210c526410382521bf4094870b020500460028010818b069c0624103817a0e9c1b188f10252040c14c824103761d3a081c0bd074e0d9c12883af020623c409481ff03f607f472889d307a22414325870303f623c40ff8e5103fa274c1e8860b00d600cc2388035052202f451085290a4a061c8b981bd0a5e238a1e8c3d126b52416384870326a123de2f5825c905f23dc13a882f1d9e103476b48ff9fde107c7f9482f883220ba47bc8f71fd610347f948f7883250a241dce75080639f2081c8f10252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c0fa86c3003a1b1643786908d871c2c0338065270202d49d886fd001a0eba348ce3f23a1197e335848c8357298c52081ab1469110e438845b08863a82322c79f26bd12367b382b7891a0adc38486451c26197600e954a8c8b4ca4059807f0c62019c06a88c8856f123412a848d056e18c411e928b29d2516c33591fb02761d3a320c6072399134e20f90be856f091c38584d30166190437e82b701c5190626980b30a7e019c385848d003a4834a718a212a81134e032848d048218c4a2d866b23f60c5c10fc21f041d123624684d301661c2c314c53f06a5134e269848d25161c24314823d0cda5094a7193448c531234059853f0e162884446448d8e1612322b4c143144a157c5ee4533881a431a246c66d097e123440f875d06a645cca838137243e38fc431831a80073a5c0019094891b1234269d1ef048d05069de81412a9a2912249d09b0832428a246c241111a207c3ae8e3f0cda12fca9441418d224ee2094c0d5025104fe09f81411b5d0f5e9a68a06877702fcab984cb26590e7e37f83a686e7541c1a942b98dfa0ade0e983ae85431364299429f8eee0d3a13ec77706a909d6a3b88ba84bf06244834129819e4844353410381021232080c0370fb903be72182aa817b0404913408d81de36a49c5401d8206023403880bd003a040c018808d27660354a178e92803b040c046943b003a097c8f8825b0bb601b49c3812884bf0234081806d003a50ec993825e841b00c41b9408d841a1c0c046829f041902361068103017a019413e8709011a47bc06a80cf0e1608ce37e917305360eba046c20d0dfa0834384827d02060074046866d0e16036c06991f122e6079c42d81bd026e08cc1a9888c84671cf4a4d88a6811b0834384827d003a0adc385866b10c20a8429a9351263a0234119841908263bc413a9006846708cc20f82b90a16404c13a8ef8857352b447f42338572142c5c2408d811a15742b0823319ca162457b42b991fe09d476942b7841a1c2413e810300ce074c542866b10c2038c15085370a6a542c3cf84d926a10a86106827d053b1c248b9429b81320ab43df427d8e06083212fd1f102061ed412f42778a86292a106c20d0e0a007410687072891089e04c87be841b007414d827711ba007415b82270e1a0832113d173056e07d400e810311ba09dc11381d923e2216c120935b017a0ae41b1839d244e30940df82a0844f0074106c721041a089c14e827c856f02f41e2801d11ba09dc15b935885434d641508103003a140c472861f028628740838aac84fb3af413e9152857300748f88241275a04dc04142b78e420a7614e8561281d0a7615b861f0c8909de1dd82b90e020a741dd88dd04ed0a7608183bb0572035c46e839f03ce1974380829c873f237408183bb057202f437f80d7003a0e7c32e8ceb28950e7e06780d50062216c03f938d037a1ddc1cf83528777040c01880bd06e750cc91289d30f763a4a15cc10301ae035446e801d057207d412083bb07ae1c348b988c30206035c32e94590e1a56641b943d791ba0ae413bc01d020607d412083bb23ce09da1ddc0cf01aa00c442d8e4300fe1c4215cc0bd078a0ae21b9cceb0eb10ae608180cf01ae019401888dd017a0d4c1d7800d03ce197414ec11f053a23ba12fc2b906e6100c421825f04ea3a3213bc27720b6097c7eb427784ee524215ac60b278504bea9280a48207040c3818103025e0a7e00e870b0e120ad414f432392b60c8c49f437391aa097c13a8e8a8573235c12f82751d210ad64bf855f298d0a7ea6582b5299108ce631829d175d04be119829f26be040c09781d307ae00748f894e90bc650b43aa429f82061c2c00e81030466074c0978099013602f40bb866d04c60ae41eb86c5053e10142b442b9848e54f413dc70302d31c2c1a9412f82060954081823303a60f5c05e8099013605dc097827b1c26098c14f870114da21440b4429f8d8a10140b4427b82061c2c081823303a60f5c05e817726ae21cc072812f0e12026c00e93290d8a2224a6a88a30f3e082c6dc827b0c82049c314427b803a02f41d38b9b0e060dcc22294d306a21db442a88d311a2124c3408b14825f02f4119817701360074994809903a6040c121824703ca475c00f827b01a204bc36f8a6c84f7007405e88a31e1a0d1c4178445074d095633580e0846702f4081810b8e161bf41d74103803a040c08582330775042e081810b0e0202f41ce801d0466134c12a827b0e0e1d940d582b9132e0a7c5c542b985720a844ba42338206042c11981d5284a5014159c83d01c21c34260425592e60952085c01d0216508c123801d0216508c081834d05371d942b0865e84f7522415c82a11301042e1198103003a02f4070848f0e1a1c1c380827b02160acc14d86c317562ecc5558bb129de2e0a361c6c31691042608489ef14e91b0e14d8b9e8cbf514415c82a11281134e4b8944e84ab264c14f8b868467040c00e825504660eee32f94228467040c0ec8255003a02f432f84d304660e743808099013605dc32482570eee098c41e870d18e65162119c10304aa197c269870703b200747be86c3091e0eec386823287770eec08146c38c52039401c879e89a7047c26982a110ed08ce11987010217042c41d465f868e091a12ac103003a02f412a942304f70f14123425584aa384c08181d90072) (ReplayFast.packedGroup 6 0x21921e0c56b0a16176c22080170bba13720fbc01d0781077e0ef81f690df54c4a81486d8c5e32d2435c4f519610c2e328830a82b70e840ad486182165102154c10b1c81069615481a490b7188c8ca4855965e27f419a8b148d570bf43558f348e9f163c3a78ae28887110c43890cd089e3a8a3b8c2ad0ee1210e17b82f91ea520ee06081bc905f3e9486082831d39208e00e8f051e6e0a0c72a48179e523e94172908a8fef042c03847dda1863e9417e8f28864f1fdc19343ffa13a426c1ff909e8fb70be41718fc48f7f31ec2ae8a568f77142c2df43d189de0f448d0445b88b63aac93d8ea288b7116c85d846521b9116e22f845b21811dc65ae8b33068628023b6d21f22e51d96a6b855d29b106ae0d58a60830f061c3b28a2b063e28e23b2c329066a2eea3aec74f15f2165c5714327948a0c9c51a415582aa098a3aac3ab20690a1e0378049050d1d3e2cc859d19991ade34086b68e9329342a58c548e7b27b42a58ae88e770e8c63d47358a96330a390d3b1048513ce3268534834f13cc0d3928909d5163e2e48ae7077e16342c78ada845308a480947118a86157452c46d5868653aa1e7c0db01a606f2082c105079d082e8eb820a8d57086478c45418132026c00f44bd81361ef2218c3af102e0e9a20ac7b50e32453a09ac135044d0a6e25288bc84ab22741d341698d9e4adc998410b8dfa05a40858e130cba05a40858e1301ae00c400e8a6d08624744024829a82d31bf4085816904aa09b4318801d0a8105a6085825504da007420a87b502d242da20ac25505721aac37e841482d3042c318816929c650f220ac255003a042c13686310c96183485490b1082a0ae425e922f2aad105600e84152161082610482cb003d1b0e0d78197033200cc3de4553836e02243bb44bf872a2ac41c88abe87070e0c558448d86f20e3c56343678b220d9a237c379071e2aba203c4251bfd095638182548757154c9b3425584aa042c335886c84ab095432e43678b3a2a821a2c9fd169a2d1ca3f8b4480b740ec8b6840700b50d0682c8ebd04d23f52156c0ad055a0ccc19d8a50855b0ab40a142a182620a82156c3450682288a0acc0890f7a05641d542759d5a3ed4134904a84ab095406b827501aa05a42374255891a21bc08586fd14da0ab4384870b23f605a4a1d83670bb6182c25f82550f5a00cca8388f1100512fe08581690e7649f4945932686cf29b4325872d1b124b2c1b3448d8cd6042a237ce9327650ece7d290c305ce422a1b3c7ad0e75042e085866c80c71a641f44025804a018a1a8c3510846105c8a243519c3210547114315a0f609ac80342a58eee0d5a143d43b2a0509566da825484cb41f4133917a84af3e541378fe084ab50ec3bb87ac82171c0c0854233a1323e8414090a484430eb412d421f988a4a8a103c9f713f60cdc505420584b20ecc12b410d88de007481f8ed482171c2c18a810b0d224a9c24680d101b212fc25e8169050e0074562835104aa043411088548217123418a8169003a08cc38586d506b21c2c119807f03ce034406c8169003a1b0c2a9810b043e081437e826501361ddc983420580fe079c0b4938d2742081c10286fd054a0992085c07f03ce1d241b382630eee026c08546d586a21b0c2a988548d8737e484e841121450a1e00e8ac522e60d6409b9227050e0d941314691803a5522119c07f03ce034406c84bd29c608cc12d80050bc60fea246c31502d25014a1282851ece12342f1870b02161bf49af9297074e02cc1058363063636e41a888551119123618a84bf02d245cc3858f67050a0d64246888d06c6489c510448d874a4e4412c431581ae12fc25e8169050a3d9c34883630e160d644468a21091a38fc18a469181ae0a143858748891b541c197423380fe4e3420288b282d312341198e1302d2197232fcf2705fa42d2119c1690486123411981af003a19b456280d101b201fc32e81270072176c0528e4324ae07f42b3d307113203e400f448d82d208cc24680e08a831504aa5421fa16242ac2088dfa82d31c0c119801d0cbe05a43368e13043e08f49459329283e1a442b385cc8d231b0c8564567882a41041338fa48537033c06a93810eba4e8c14d9284843f05a432f866d1c26033c06a806700ca08cc0d7801d0482159c10f800d250a1d74348421fa54e087c33645678ace22aa362d0ad21621b0e20a90a88b9b00747d58267208505a632f8233050a09b40b4823d2516207c3ae86fd08610e561c48395072e2b3a218c01d10de29b49fb91d082d308cc32f826d02d2007412081fb103e1d7436242b9803a224a0b4c169057109b600e84310b9a09fc1368f888b9b00742e646ab803a1aac13f841f1f611aae20f8ea8857308cc38582b88cbf08cc06b848d8cd60a12218c01d0d550ae651082b7803a426474c827f1f410a1600e82851f463a6c14190b284671c0c11942558dfa042c1d39307104621aa119c23304aa0adc953824704860ae445d93570cda1bf44398a6d041e10c418693ce857308cc1218255097e45cc37e82b90e160eba15cc1e5013205dc04d864d04c508ce385825501ae19b406780d500ca1c24119410d803a043212ac48d05720952218c1d9068e3c3215cc7090e1610c415c8a8488631cd436182b7091a197c1a9823d23f64fcc033917326a2342c98e84310d651b0e12082b7254e)) (q (ReplayFast.packedGroup 6 0x4c4204832d06a90aee8d680c900321fdc0389351097604c438c841511ca0d7444782fd067103260648da300321fdc8ed80c9087a54b415d90b7075223ac4498063062d10f63fb801900e2032415d83a9087a12ec37f8d53087e018c18b8893241e48bc85b443d8fee006406482bb26b20c5c03188eb2a0d0ea619c8a6911da42fa15dc8f50c1654643728199057a1c041ac82070f1a428a10cd52d01f303f407c81bc81931fdc10c80351b6a0aec1aa84090192050c19c89f716220cc485142bb843218041d482bb08110ea60a1884b05770aec1ac421984320ea2204c4491f423c9417e90a687530d54292884b247a12540a1433982861894ab64317a03e2d2430f8b4a843300640388219062e0cb603188eb087908664368219062f29a417fc31708321f7217bc3211479021e17b808684971254309421986ba223c47288ff229d085610a8e9d103a42f210ac21508c2118c7554215a1d6119475341079ece0d8c1424091a4020ea2043c2e52111018e46b821480331fdc04886ab006a018c1258219002e006404388cb020d086610c86ab006a092c9f988aa84331fdc04886ab00c6092c10c86012b3210fa125c6ab0fee018c44c824b006a1efa031c0630d56180415fd0db081a4312034c7f71159018e00e86ab006a180403493f3057e566403142bf83b60afa031c06300d21aac04887f7065a4a7c380881f05fe3d9a196c7f711a5018e355860100c61022191c62f0dcd01a635580350c02018c3fb8069008e010c064840906461c3424587ee86471aac0318601006a01a402380c9008601143fb88390632122c461832d09460c8a0f8c84103aa07c477342198c66041a036c33906662912031c06301221fdc03893f323f608640368601270e176cacc8e6684331c340ec883d092101b602d87f700c60d6403688ad08b5018e038806323f64fcc0ec883d0fee1c3463941f182e6209a098cbd7114e0c5a031c7f706b2018c3828b4909622d1a031c3590fee018c036870503e24cb46394107a54e510a031c359069e02443fb8071251a50ec8ed93f323f60ab43828131006a1e7c08380630df610c4142410780e247ec9f9803500de4a5c6da86010fee56644428759110e0c5c08382191e0904c61ac87050d720d3c038928d2876476c9f991fb055a0d6437d807123f64fcc04887f718e652cc09840638c1e018c17f4131a35a26842948a5715a20efc5eb81071e65041609881051045121eadd84ad095625aa224c89b1e0a0bcc79c442785f63ed21ffd4972afa233a197c01128850b8e17182f91f810c5e47d8fb0855b3724401831a841349b41f8419f833e54e2103c2ad040e1b549768b3c812301c40488a1b0e1a02cc10487f728850826243807101221c1438683590dfe286c05980af27e6076c74980ff23f60ffc3008035084e082418c832f081108260f2938304120c5a213c3a905090ffe243844900e20244382870d06b21bfc499953523f61fdc21382390d4214341ff853507e1121e3fb94b10123024438380910df6225c03886ab0c02121c8fd87f7112a3d9c14288d308620e9c4468043015e02cc1b1834f0c6e0c6a455c1d9057d225e3da86ab8d56134a401c0331172078a269c80309a642ea401c4130832436a32fc65f1f4519661cd838f17a918867d4908d05ce4352048c621012201b432c46ab80da016a32cd0352a0e0d5410d442786b21962048c42710061aac4018071084e180424391fb0fee14dc04848038222109a310c07123f6200c9a24427888601c43fb84270c422e5c4be88aa8c4351a4a839382884f4a7c92383590472427c8518b41084e18848f946ab912e2e5c1aa80c884330864355902a91ff0bf49c748fb9e6a0bf487848f58dc60ad2418cbdf130e12dc5ee4495820a20c2224c49511ea112475548f588be111c75044959d46433422a90dc8893112486940919c524d4c81388f5012212543108cb891eb3aa422490d091e723cc8a28401229123ce2068419227922ce31288b318c923c64598b3a91df1bbc95c48ed9d521194877443daa0e48b4a9a8a71087a169429448eb88fe4eec9fb48e59cd63e942278fa891bf56fc1ef48d791ae4c0475548d7889a235a46ecac31596279c572830b1551235e22a8e9c91ab4aec93a82cc90730114023831901922c923e2d411139626e2204d09f2146102484e47bf8f8a508a388c711107229721d1c3a30f7d234e3ac8c37067e2d0232cc84b0472326c852909f0cb2428a153c2a7160d2346797850721bd1e2e14190ca826346b43c58419105d010629b853102620102465c79f0275232640f8f66918727fc5918329166122e60e98798910f2b844438af4864f0c9c59048b598f626a425b8c7c8447088c27e84f9217922ae45590be8f173ec485f90f1212619c43c54091893e02423c6c78d15f61894551484ba3fe428c35790a68fdf258c69589630fde212a459c6230c3e2cf2455d02304323e92453cc7f1686188463e48a38bb2364244cc00924fd225e300950691273cd47d882e52125223e86190d5089e3ab2444cbd917ba151c512475f8ebe225a43bc01d111d17b624a85ec861707241854713835e1c4a40ac01d256111be1c4846e837f0a440df4405aa1610123e4c59310291ec62c287c8860b007418245098a121ec2438c01d2091219600e8ac48bbf17ac2ef40b7816e) (ReplayFast.packedGroup 6 0x302c1928c50891b12346148ac88d13163c7c38c988657050c5e6832b17710b6e16d82f505ba3cf216dcf5b05b6441a31bc63f0d1918ce25981bd10a202e400f462587ee0fe42f193ea8bbf426c74c8463214112a62548ea28ba7155c2aa8a60882f427c84d84171bf1156659c838d16e9040e03d810289f70914036433189f62b044f183311599154e0dd85528a6f14dc59f8389163915462ac85d30aa229322e9c33d066a31822bec891227d15660a18bcf068628aa2a8c3371515151608c81710966007a29bc39707222c4a1c0cb1316520e0459f45118b2a20fa275c6e9256909de3a4855d04ed13a65a38b2f15322d142bf83b08987050c2a88559145512b6903884a80db01b438284ac827f04fc5db44ad803a01b43868207214610946fc44ab8896434a18cce3f0631116e07c82d2887b109471943d78216130a15bd1e108b60adc85a4319a40a26ec18c43d587ae15742a58b6086a3381c6de82831b3108b61168a5e868b372c61f43418c7a478a190c68f0ba61a2217bc01d2af508d63be87d3067508b631d8a6280db01b43aa40ad896222f2036c6bb07562674036801d015907de28b83e0815b0eac05682f7140e153c50085172a9501b635d81f7133a0074056857700da281c2a78a010a2e0d441d8870713f501b62ae85570a962d645b08c4f0d261a6428b850d0a362dd490f8703072e0b4c5b88a7f00da18ec918914683ef1aec0568235045a07ac1908a2b0a9e211c0fb8a26864315742ab854b17de2fd40fbc50d03ed02b6056875483ef487c8cd8530815b1c0c0568321046a0d040f583d5288a188c711806114561c1c0fb4341815a0c8425586fb046a0d14212841b228a049c1a08ebd26ee0a0c8a943459c42388c20c841f081a386470f8e1b007e049c2888e1d087a366c2b6845306ea0a0c1a244ab8c161a6c34b9453254218ec8a984251c490c861d5832083ef00742a7855d144e28b45118699096252a451887df0f0207da1eac3d517f628ac31d855717fe1a645f743d58a9e1574513869907a90cee00e863b0cd10c860568321133a0bdc503893f0a9e150c5008a030d3228343818397141249343fe89dd0afa4c4c50243218216267433e801d06420dd417b8a071412153c2a184b11402280c34c8a0d09d21c1c4ee89fb262628142be88bc85ef1c1c17b43218e0e0bdc50389fb0a9e150c18f83891402280c4fc8a7f0d32144490f42f7866a157459c40ad8d7602b481a8f75003a07ac7d042359b8210947ea40ad8d7608d48b990351eea0bdc0568321067628f4a839227243e481471f886325751286518855d17fd127e05994e881fb03f41b84497918a3f3215bc2f31f4508d635d82351eea007422d42358d760adc10382350d761fcc103449181f20b52119c01d0465116e8f09098889351849fc443fa93652aa1f6c881103e0fb215bc2b70e161c04324828485ef45cc81a8f750ed202b419d82f6887b370470b827f1b350ade15b86bb040d105625784ab13150db61b6836f049e21f21becbc506fa2ffa048d37501210e66616838118c50aee15d839913aa128c65d4399893e12dc4de430986122f2c559839317c50d96187836503790e2e39b849686130c24621839915910c261c58308865f3f1c9c5900c8437292c2a28a50803300649d9804500e200c442b841504361c1c1974427894a2fea197c0710216006419793b2882b086c38280192766012403880d7021600c44338c73057d086e10d801927660124018943b0e1a21ba10dc019006236d420a842706b2086c00c8e1300e2042c9d980450092035c29b8a3b00324ecc02280311b6a1eb2213c07100324ecc02480d700b5105600c93b3008a00c46da841526f21eb41ab83a8882b01c400c93b30092035c8e843d1830605dc0de43a988120e8e42581428627176494c42bb93b233b42508cbe855b109c78242878dae19220f8d2110245069e0f2831110b104c60d384eb0a0e0f42082c7050dfe1a82064c70506b101be45988f08033007400c406d9e9e3f5417290fc803350ec00c406980da0c4a00cc06923b601c4064928d003221043f9818d03e10066034803323b6048c03780490192006435d851d216d0066064806923b6210400c807101b600cc03787f7040e3a648518e9302ea428418b846308ce426c3da90a4819301a4019928d01921c343838286819301a48ed8841003201c406980db006601bc022930702464a341a79439055a36c46d687fb02ea17749c3851e80d301a406481051b461aea082c0c9064e01a49c3933f0bba476c3da82bb287101a6034810500320ea409883a287531c14064435da75e17ac3b3432d97de157451343278e0e0d3a189ca25067e2f2a082c06900320414098c06311d642da082c131020a01a485b91db003201c41f884bb11120c4c08387a68627224c20c88168263041403480190262018c10a88eb008104c6082806923b6032400c807101b6034c0988707064e1da490292270f4e0c4c9534327864e2232098c1050d720322082c0c900d2476c3568131065a018c082432d8a4a14a465a856b115d041608285df0577041c16a413181921aec292852900d21ab400c807101b6034c26a86fb0e0a1c1c2dd834f245a04dc475930700c61fec082406980d203260648807019204c435086ff26a104c63fb801905760ea48d680c900e2))) (q (q (ReplayFast.packedGroup 6 0x42c3738d891c26231235ac10b0c921c0435a41cb8396074451147ef8fde090a32bc15d021652c22f2c15d0b9b042c463457d845a15740734085861e021225ed2a3026e021604281bc84f3252c64e863b193508b60859337021608b20aec24302ba076413c872128ba07940ec8053254a19740598039014a089c05d427982ba0d1c0ec824304f20374166c1bf1ecd09e60ae834703b21c1c06884bd0e1a09e443288310bd509e60ae81d9097a1c3406883470e0e090c9538279059912f61e2815c880f148c62443a58bb21844a368f0c82bb057438288ed01b2090c0f283532a7a08041319525097a029401c865c86e72264206840682bb23b406c80d1048607940ae837306961bec1d280530fb602ec9528227072a029401c8a7e874b036406882430216130440e83a5257609e42e643a5903e21921b9c15d04864404166c38b1ee909e646782cf1196475c2be415d91da0364068824303ca09e402981f3044e0ebc37d88ed01b209e412181f300a603440f28227075e0e941a99101060654f400e82630dc220a4899815d0cad09e647680d901a2090c0f283730bca07f495386fb075e51d413c88610a820b3407d85708bcb036406886fb075e10c40bb953d0e92178c2f286fb1c86500c9e748ed850a23b41a58243284a3d9c0df86fb086123b6121801d1052050c9ac86af0ebd23a637f86fb26a1239638388e38df60eba40bc8bb102d236e1b182ce89c7138c27c91be8cb70dbc04141178cb6045a46bcddf2abd0b2e0d788650f3e11cc165938c8bd7390c23985eb08b5234e8d8921c896f45ac25b917e86d3183cacb4085810a0da447b849091a30fd491648cf86d20b3a25fc267050241c21cac395097d1ff608594188d0f17e434342298ffa08a244cce05081e432232bc8990cad126e24d8c188caf2ae45fb858717b9073e32b81ce89e7195c27981c7133d1d065b88b470c722dd22dec5890b2a2da21f6c5bd07da1fea279c657039e2932137c37907222cb2112c2250e8209bc6ed44d9a08e3ec200bc01709b213ca465d22d11c52316454826c906b2fac51342df85be3c8a29fc53f279919660fd8c04897f196425f4829a20212523cec8350b2220a20e7c1cf0f39214e9eb8852810f3c9c0438fa28657028c01b832a8d3f182c726869e818301ec060433182c60cc2062c0c5177d08a61148e48914f16542c989b4914325544a9859112ad214e01b8122905320d42bd8c5c8ab3156458b436786ce228455347c98f9220a456b8af90b0a2bc241bc837139e229c4d7483790a620da453c58513a922862c98b7490e7229c0a148538b2215ec4e8419f8dc6067a417c01d105d20fe4398468904f4ea441f47c98f92209a416c39d25f506fe0dc81be83d307a445041e783ce236a0acc00f02b1186604c86188d67019c35941b18362214a3b0c38d105905a61c6816882d732840b5876085af0bac0f182d6896f1044715416b896e05aa461c7bd032d0dfe1c4837f072e30ba45cc11b0232007a45bc01d072e42d226fc195029a054c26f48b383ae1c4a454c6312a0a4ba22e6c2cd2b7e2352237c5cd215903f616980fd05a10e0e23783831781210e607881e898707ec9024497898623a2177c8a902850bb62bd8a8685d7125c17582ed116e3c2a176c2ef05da3c5a24bc49710863f6417d8f08915f0c041df489ba44e184a17ac2f511350bae17882eb05e63d6a16dc2db21e922ae33a814285eb0bd479c82ed21690bd617782f51e4d22a63478343141d229e558834313bd226e84c90a705f63c92167c0f9059d209ea938826829f0f941f085b3033102260a78088913327cc2bd8593156d225e6d090d69127234486c4891a31e064a163c023058d06760ce8ebf16f1223e8708f3309ea43b2444d2091d51200e3b683528af315e4401488781ee222a440d2a314e121f6522855d187921b60bf81731d25219e42292bc90c7002477f41df80ee077a42cc6ab091506463ab819090af0dd43e5483f80264f6c26b483b847a006241cc04913a51c3e1e2870e906306dc9a247678ece4ec205dd573017602fc1fc454582fa1512413cc990b0e339a40ec0d12671205e7868242902706dc2ba4803938227542c189ce8ffb08dc1158dcc8fef19445c047efa80a3c32390c3470e410b3695d83df05991916a02864527f51f6e121834b27611efe186934285c30b840438f9e8f5b48dc079cba901e203cc13147a783e6487c9d8478da3ae0c4441d4767a57638fc14a475583f6090a3a7cdb90a751d26121834b1e191cf612183588c8b046408d864484633ebc87482311c051cde2a58c888303060439b8419084a38d239bc1812332106c72247198ac215244f446e98e7a15742a189e88d5702e4409461b8d5e0c821f9c3f30c350b8e171910283031084209841f1c7105d60c081750379166e00393928b331bfc2654399a60a497a185cbcf17762e04515830b17f50c6e3bb831a86fb4d3c5bc43018602166c2cc8b4c86032a9c2cb8a9885870b0c180437786fa0e641c6837718691a5e34b83c28d37129c334435786ae1a4e90f8c4886fb0df45e743018602469427291c4877f1d3c1df421d8d26087234bd25b0cd10b8e171900a8d271f6c80b82df225d1056418841513191a3e5be8b99067a284a195c17d11510c96192832b066e0c7c60e468d968e3d245a143258656) (ReplayFast.packedGroup 6 0x12723d7c11d069d160e46c80188af3160c3da85790e3f007426945838af21c7c30681808af303a438f44a3980a0f5a210c60d27c10916210841f1c09017e02f8244857705ac15d858d0b0615e465784a319c51d5e3ab8f6108323dc23c3c0d70e951d5e3ab8db70f0e39943d780d711491fae06b87bf806a4bd23d7cf65083e3dc23c3c7571b6e3c5c3da82831ee51d5e2128f708e9f00c4a43474b93a64eac0218045030909d626c86af04e9028601b80a08957118425542ed904216441764385824e552a14fc18b0dd5011e4e98047053d0dfe05985cc86f30dfc1c28bd506f22f221c2c38507222f0216cd09505b23eca2bdc57b16ea16145a3457b8af620aa399c11d06b11a3e08e82468cbf04f443546458cde3cb22dec6b90569144606b8838897f007484b41b1908a010c00281b102fa3a4a156c65f10fe0ab21b0c2c106c21cca177c2ef0d1e0cdc19a8a1c84cf06bc322412d84ce04b2225c44b27ae0b52225c8910331099e7f684bf0e96099c140844b20f10d5e2e285c3190501561a9805506b10af64c48b7f17da052e5f8814b17850a963c383dc853f090400c42238eee16f209ac1af026a4792074c0e90cd652c2074c7eb0cd62074074417985664852074c66b297603a40bc866b0c160474456835881d305e4074866b0c1a182c2f085dd091e18d406b80db01a60064281823d0a520074111829f06a62204248830f0f5e0f3a14fc34b0532116c46e8495057a2f345f8885716fd05e6074860b0e6e036c0698503003a0ea2074c66b0c9203a43df85e10fea03a40bc87bf03a61b7c0cb40e990221efc335860b0bc2192406b809b01321cdc07481010df6035c08e82a504c503a63df80d70e6e19ac32486ff02f22044306860b0bc2177429480e9053e054c0a684dd0df60d5a14fc09901360a7c13141798f7e19ac30585e10bb2192437f85b70a2205e406b809b0132098c39b864d023a50c43a745118cd61efc2ed8757016653a428847578cd619243df85b7102e53340e9875701b9205e3df81d30bc206e43f780dc902319aca5d47f5a80a1fbe3d580188fd719ac26547bf8f7e19ac2cc47bf8cd619223d6c0192432090233ac3950ce90ea635d83a888d311a44e9475990c60b4a39bc24700d9130626085d08ce30f5c260c70909890f5e1eb84c0822b19c407581148e4312ecacc470f803201b2320c0650031179600c80e08b9b006407245bd81a206c413142b3821600cc01b940503b25094159406980d2215224dcc3d14ba0cd45ee449982161d6461b83290932042c3ac8329093630822cfc10b18e503be07788948a2309b49188f668a0b14145508b7516c213542de45058a0a16542bf8b6709aa2dba282ca9d154e1354288429180e201b20f6c50508c207b2027c291009d15a671e884f0b3e4ec225bc049257911e620c841b12790b361668e04884f31442b087fe84d309a46f143e5a962132a1a2c3450c7e17921d9d42501ba02cc04142cd827a3cd208ec11d059a06020aec6511021047616680e102ba047416681d30696502c40b85d9024d0b3608e815d0e0a074c3fe811d03a603a401b80d1036202640c49211035e0b1e00f81cba3ae090a08ec15d0e0e03a438281cb0239097e26a87c8823b1bec1ca8a7f035e211409087c7007614643ca811d02ae176462787c907fa12da0e5c8e502b9066e0e58a2b03922f3a0aec25f0216066c45182c703b20d1c0ae42c78336042c324825f058e0b340e994050dba065a166c0e91bea066c1a98755264e0b1c12f826c858f17340cdc19b01d2557432e419b8336097c142419b84be5094a0280e9048607940cd9297084e4d7a0cdc24304be03a416686ff08f20f940cd8755061a207c37087d9003a0b1c47e83b283370d4c0df819a87cb37d41e283530eaa096c2ed83e488f3097c12194050e420d1c1868478859b090c12f9425280a0ebc0ec8347059a06f2213c0af11710e962b0873684bf0e9412f80e9120e02640e98101035e4d5c41f883d11724b943fa8242874b097c0d780e9006e034406c87ad036206f404c87770c9a0d4c386917284bf097c0744383a89a2a221b7cc7f0ac2295a165c1db016a12ec07242c78df615a207ec0fd094e109a07ecbdd09622f7a074c0fd01c203f416382cb0dfe026c0e982110216090c45d93572816039438081e5107a1e7c074836f0eb616dc37d801d048620a424b436f8dfe057c0c783a10f7e007424a888521be224c79786411f550c0e3f5879485970b1c0e980fd0486502c1658817276217641b742cb860603f416381d301ca502c45d810b0c92026c165430381fa0b1c0e9940b0486042c324830306961f6c1d2836f824e38f2181c2c7031e03f408589330e1d0b1e18186fb0fde0c0c07e824311761c04880835306de0e2c1c182c68fdf0c0c37d87ee828b01fc0a247ef848603f445d8721068e0c3423c807f014a007401c93168e430f141a946e7878a0eba181c30301fa0604085864900721ad6052807f10c90c0e07e83af0e0e47f438693570e424d12163c303042200748448dfb1e4e42d41638fa28caf373c09e8f128bcb18f463340fd81fa4c6c35a415da4761fba07ec5e507161ad41a5814301fa195c0ae810b003a1b9c40ec6dd0c911b9ea95852911cd1ad635a815c81fb17940ae810b0c1a202c38f86e7263603f2373c15d0bca)) (q (ReplayFast.packedGroup 6 0xcec38288d682b30bdc37f8b5e81770d740724061821602ec0308a750aba3322030c427017605640308333067e289a0acc1d1039229ca030c0bb084e00741e1877d0fa6018453984b117c252a2030c427003a0f0c3bd874d01760184311855d047607ac5f740bb8216109c05b801d0176285c5d281c9067e00641e182cb0efa2e843e9885a817702ec3828a76817702ec0ac81fd039207943ef86ff0f02116453c41fd803a0f0c3be87d310b6188c2768c6a83cb216c5324159821629d438294b4817712ec0ed837e816f109c2e480b7003a02ea08fc22726bd02ee05d95b32a9502ee2c183e7092611ec0ac40b78b92109c1dc811f0176079405b801d03fa0c7423d825083fb02cc0fe8c050526167c2bc889483fb038441d909f0b3e4aec2bc888c816f047c21385c903fa007405b80bb03ca4a2c0fd811d03fe38fc129909f1bf2102c84e425387721264700840f218907fe0ac9247276a105a0fec11f084e172494580d508f602cc05b806726d6079441d92a50d4e03e40ac82b10659079605b80bb24ba019c0598849143505662fb8a37063e289a05dc0bb03ca02dc25d8159003a042c35d884b06de333c3e685ed19450566059811d100e41bc0aac01d216d02ee05d811d1076128a05dc6bb26a102de059829902b202dc1dc810b03fe02eca058c01100e4fdc1d38155207502ee0fe8159016e02cc1dc825326be089c05d88d5073e2182129c159016e1eac06b81d3016606f40e980b3077213bc1d386e1134d094635d832482b34a2c0e980b309de02dc0f281fb03fa0b3c0ac824f26be047411392e505b602ec51385f7003a5552127c1d30f56035c0c8415983fe502c600880727ee19da05bc1d30166054494581fd02b202dc277880d0acd056634781d3016613bc1d083b904a2094c04c824f24ca22740ac92bb087616a41eb425183a602cc1c7928b03fe1a9c07c80fb254e15e412886110cf617d21c7c06707c5079694583b918560e3c05b81e507120e445f941e583a602cc0f2954f26be03e4353438f871e0e2455a45f7866a0ca45dc45c98b9217dc3828ba28bef157450b45c9974e158450b44ed8c7a1a6a213c4270e0e13b2277c1f1006600dc06e44ed884e1ffc3868cca884f109c2768705189913b62ae87fe897f007431d8dd686d7223c2778f3109da1d5a14bc29727990d7e1b58dd90ead0ac6158835f0eae0b9425f435f85ce1d420a3c14706bd16fe57689f089df223c277850721cd14f629e85570e6914f653e853d14e516d698e84d529fd052e5bf814b131116260e38bf88ab700747d8828121dd127624e8c728a5b04a400c41ab83562892268c0e90c95127e2ca884c888f29842ad8a5c8853034c07f442388fe1892079c0f31e690ff610880191b710fa635c86a083c70074793403b8076078a1e0c5890d821de43e8863b0da50d761ae849f0bc6007406780b5285a0dca1aec0cf0d220344155842310290cbe3a187cf0c890c56057801903ea1a9a17dc8410b36063428f42d3a1de0b4620690ca83f3392c21291c882cf07e47ac8e6302ce3daa135c51d0d4109960858a08842f237c93a41f983f205940b08efa83f33b2c0b1918081db03b446941dd827a37ea0aac6ff18e503d6132900881e703cc20c8f2881e703cc3068f371e0a10342128f2b1b5e0a0c3f58e5481e7107c79740098782142c1f4800700120d7204fc6030f421f8404f40d981ea00ec09140258c6a00949ac40518e06132a012c5c9089a009400e90be804b17242238125004a00e406c8281062a45e4026c07f246500960928025273e00748784025824a1e1c0124001827a0002012c155004a013428080d9024a03cc00e863d04d60a040288fff047e419a028c10b059a438c2858a74809b03640fc852d003a4322012c1550a02036417e802b0072049430181dd0b920f3409392e50bb2142c16881f307fa00f4007804d00a2009418380ed08521c543e7809f8c7e38b2012ce47206e061409e8217013e030c01242d1824a4b94285815501b214ac0fc801d21c507e628082fd0c0603b433784d10f4218fc3f085be82ab0494079801d1e6903ce01c80f2824b1724228801d21d1036606c85c908a2404a06cc5c9089a03647f9410f8b6e16bc5ca40d98b92111c80385c908aa39f406c87871b9d03662e484551cfa00e406c80f38a32062c079812481b31724789805708aa39f49cf86370bb217dc2ee901b0cae14042078ff925ca142c80680ed0cde0364a5f868b0fc61ab439581f90f4214ac19740d9a73e406c972850b201a19bc07685010046015c06c81f90a56487c26887a90e62043c0af82d305a2500c0aa93da83f300e418183f700a201340c293a9059645ca06cd2e50a1640349cf901b004600e4356865f05f63f940c7918f03f20c0c2da80d9275107e660f81f88d171404a5f8fc70d1603ac9db463788aa049c73e45bf89ce38b227ac5cf0db216fa0d8c0d703624af2183c2fd0bfe19bc27a83070f421f8431b47498a164b92089c7430f9e1d1401582fd0cde044c32245c9803a43420f2c1d303c9005e004801689e70d2c00c40b9817255d20e7c4f30b92073a2bcc10b0af11be63a4824682b3001c0ac4545806e151230cc7db048d089e0e9822683cb079430c46a9835e230a0a7c127029d0b861ba82e086db06bc1b643b5876a1aa437c449d8216) (ReplayFast.packedGroup 6 0xfc6b8840f04a2341a011c02f0476170c04f84251a52361c011813d01da0bf469d409f805e148c026809f0f0e340a04fc04d0476133c3d087e10f0e08ec337802f1a0e33cc12682fd19e900be026802d036206a4289809f005e340a0d4d2e50059027e2128020805f08ec337802d0002341c68484e70d5e133c3d087e12b02382c682402d8476027c017802d2b25035601b9486805f00bc016c41b005900be11d80011ace027c6b180791abe023c68980d5005e0f4c0c482a6805f08ec02680011ace027c6b180791abe1b2401685c70b8200bc6ae847f0a52327c37f8ca4805f10446b2402d81aa027c0478001047600b46898d671ac633ec01780790e9e357a03cc4510f6500be016809f054900b611d84fd00f20354009809f000208ec0d48d8d1a0a00b46938d39005e024c6bb808107a606240b8817d0dd6356c3cc86cb05f204645f9402d8002027c6c6804d005a024c6bb808111d60bda0d4c001071e08ec0d48419005e34ea06ac2b101aa01e4129804c8563106c16542a79aae34ba152d593047506a630281a884a7035c00e8cf683531184152958a81ab01340478d1301ae33ea04fc2cb054e01343c3808f073e344a049c2530f1e50fa03cc08f073d013611d804d0a021afc047862d009a024c11d84e70a1e1872026c093011e18b4000862b0476027c352803901aa187426787a30f421e443f092e50a321afc91485e7009a063c32a8079276a189a06ac093011e18b404f87490d49027e04985770476000431585ff011e18b42e181a90b82194c017809f0c3a03541ee87852416094c14086270bce15ac0c7801d15aa32349f3870d0469035604f861d01aa106c3a5869c81ab113431393a50bde178c2b592532b3202d44ac81850836035434e409f805e170c26783c9060e027c35f82e705f2199491a85e681ab11343138081104e033c06a801901f61a9a049c23b000218ac34183e701261a94230958b0f6e1e24304865281271a0c1f380010c5608ec047862d0072024c35f83e30b86049c2ec85db0d0a194c17e82b108a20c1c313861d248a135420684250be24e8c34e42b18d92562c3dc87e50c35024e34183e7000218ac11d86c90126144c30e866f099e1e843f086870d09024e3428425100e1a72047c08f000218ac1418652811f08ec1e1808f005211941e4841d04760f0c210808f005217fc23283dd0f121edc158827104760f0c210808f01261b2c01485ff08ca0f743c487b705620c94205801d1a85102e2e185c10ad609cc63c8c8d0b6612e456a8c8f0832007406f86f70de2170c3398667046a1f5c38387d1192247d45ed4093805217fc23283dd0f121edc15885c30b82024c138856b18f2324c2d88c8c84e310646c540938bfe0c94191408f8786023c165809308b2102c138803f084d09c621083c3047617142e086c908ce0a0c1388d2d07be10cc37f842a88b3002428588071af2109467f4093811e0f0c049840b850634ca049c2cb078617142e0803f08d6102c0498531190a119c22c8427884e35ba22cc5c50b8216b42d58458812700fc99e80928817201c3e08d870816340a049c6ff08420f0c11d85c70b8a024c636863f1959109e2068d8a8127171425c84bb08f2024c4d589cd0c722722049c5c50126322c63b86c90b4a109a049c09315de18e457544798b524802235c5c70b8617142e0846b06ae334c65384b90c7a3352235c03f0a61116666e8ae90c72024c66c810b138d114e2e385c518ee31ac21ec47f0a6110ce64084d5191510ae2158c7a852711fc149408f884208ec1e1808f059510ae2e185c50b82321426a8c8c811f171c04787930e2e133c21582831a6e142c4038d3b084a33d2215c4550b8e023c3c987b72b16109e1418d38884308ec27083e7084213f49f2955d1ac510861e1823b09fa1084ac082831a5d108628082831a39107600e8d46882f17142e08c84881710446b643e789f208ea1e1c0011a7a00046a6438f8832363a158c4672b1509ce2e385c30b8a31b463784d518d500061398001056208ec1c7860509fa0c941cfc4191a350e3e689958f1a5d0cee2068d6484e700041398d5f064710646bc40778b861704229958680030004010c01d1a95000630693872b0600042128cf2800308ec1588273258a138430693870b86170401083230666000469980771a710cce2e185c119fe341403bc4530b41000617e84e12b1a1d1439780771aee058c00040778b861cfc3a187cf2416171c03b84330baa0932191cd151a1a33c4ac6873f241601e42358d0e804308ec158920d0c1a4e1c2fc8edb0042343468c832319e1008621280208647044cac6427384e60cb435283230dfa1082196c4190d0909ce31780e904e500860108d02864b113c216878f11f10bde2008d6e85b7181c08942cf8f72168a158c01d0d7a0ac470980d72a950b2e00e8d40854f007415342b1803a0ac41f286bc856319ac00e86bc854f33dc20e8d4a8527173c1eb4253889a10aa128c0d70e9d08ee00e8d4e846b170461e870510d1084ea888bdf0c7e300a0ffc019063a01b20cac151073a06520fec47903fa103c2068e3883fb10f48c641e589660fe20e8c2a704260a240304159846a545205bc01d101d018605b806102b22d642ae8a0082b3109c05b8061140207240858b5b02b21df43e986ff16be07442538b4283a3)))) (q (q (q (ReplayFast.packedGroup 6 0x430781270047008c2008078804700a4047802300f210641498d70804700bc03c8023083234a2011c02300f2024c2328041011e01dc25c84bb005901de03b802f00f20f642e38c6b04e61482016c02300f2024c232804100ee00a404784c508fe00b404b870506dd00b6011807901261194020870d046a007401785c506ae321c016809115a5025e3868235003a037c2e181ad245a16d452d8c13135a0ca40e04093824a000404780ed005101de017809300f100a60178079005201dc049c4ff09ee349a03bc0230052041404f842d0f261edc03c8023064a17ec0178d8b00ee34a2014c041012e169c2d28577005e01e404f801d083200a427f8d1e8053008c03c844f003a01040478029000219f437b86f10b8e024c6358c810bae12e463e409f864601e204bc02300f202e4020808f00f2037c37b85c70b86068c0d6801d18de12e425d8c8f135a106420d8728808301e42e185c1012e05b42e185c1012e331c2e185c1012e01e40118c8d08c6051c020809e828f023c2e185c10b8e025c657847f0b8a334c03c800105ee14342984041812e010400085c30b8232346d58104813f170c2e085c7012e06c465740978b82025c2e28c8502c2027c2bb8041011e000433e86f102c605a4ace921f186230540cf85ab19320e1c36887f90ed6051c1628bdc833f0004047804109ea027a0b4c50d09e9058e2e080970b8e31c42e28c85013e023c2b5843c812f058404b802282c3027c020808f00f200042e385c50b822b5c5748adf07b62b8c28685310a6a11fc409409f808201e401185c1013e05a456b409f8046007404f81631a91027e00e802f1a3d024601180df0dee058c0b08d6f012219ca020c1a9005e037c2e181a3035a17040208199134e0dd40cf809f191a00740a994b3032629744d781d5046a47e43bf87270b11067e0178041033200042e185c10c161b94325862f258608ea020c00100821b8c31a857700f219f406f86f70de2170c2e0819f191a339c36688010fa6093467184190cc109362e085c30046042c04a89ce833f0004020808f0b5a19ac0cf4041835217040d885ad0e76023c03c8041004506c604780790046170c2e08c8d0083113c2328d7b08fe10046b9402f849a00bc0208251020a00040118079089e11946bd86e30b7206c4970857484a74af41234251805e170439d824d83620104000851b0a2a15b20d8c02f008200042e185c10362146c11dc105191906c62e185c1005e331c03c816d87b63232017c041011e01e400085c3005e146c28a870d020a05b425c8235003a15b452d8357191e487c1288329182505b60208001005e146c08285c70b8a05b42da8c6c82db0104000802f0a3604142e385c318dd041603c8023089e118c6bb402f808201e4011802f0173113c191402f805e0104a9f8120805f170c0174041808206c40828000808301040b6809f0b8e1704638808f08fe01040b6809f082e01e41ec80010b8208ec94180b912024d8c01981fc8477023c23f804102da027c29884168363023c020816d013e000428a81b1049a08ea128c0df0dee068c20c871a849b171c2e1853108fe16d4637423b81be1bdc2e284170e1a0074643835718724dd43829201191234842468476836301040b6809f0b8a17040d88709190906c6384810b002601040b6809f011e01e41ec85c70b8617046388c8d08fe02e441982a110ba21040fe416d811e0004076c62f01d905a6231827081db182c36b866b0c85010604780010a3605b40b4847f008212e407681250dc618bca9c40ed804601e4232808f08a613946b680911b0d0106000851b00f203b4047816908fe0104000416982d206a61eb808e82d3173c0474125871e01e2076c5c50b8232141ed8cc2813f01e4011846508c63632048c40300f1023e196807980020b2c3079207004617041f0938709c2145c047816900f202446838d291a76355409e82f1145502460009207084a10346798cfd007e0cca03cc2cb00021c34903860f270e023c011807907c2145c27088790122027c90f80ed084a3414679833119f103b66c58d2906623552048c2cb00021c34903860f270e023c011807907c2145c27088790b86171401689a70a6a024466b8a7b1aa9023e01182cb00f200043078795000e0f8428b84e1270e21e4903808f01da1bfc01689a70e124ccc29a82b51aa602441ab8441024a363a076c0010c1e4e1c07681698d3a109434240ed80021c3430783e10a2e13849c38879240e449c04fc5c50122341c6c58d29081e1c746b884231af10246212840d19e633f42118332811f01e48b980790596000430783e10a2e21e42e185c10a6a06dc2b895a480f31c0c16580230002183c1f086990a2e21e4903867d0de2170c2e087050e0e01e46738c8d19c6316c5418bf70c7205a203cc5c50b824dd490085b501220ddc574807902c6078a03ccd3904fe356a026c4251ac900be63c855714b500b62d4815303ae064a000c08f0002008e00e8d10800300b401c9589005a00e41f1802d0046142c04f8425047600b4011850b013e1034357802f000203b46914001805a008c285804d000208ec01f81a91a0a33fc03c8d08835300b43f5804c81db0134000823b0b86170467e8d6f1ae6035c36480791a6235a417e88270642057c16787e4813f013401680010476363c6c580791af2) (ReplayFast.packedGroup 6 0x132c3b14077806601e4016802f0e024f34204802b00b254ac03b87fb253a04ac5f68c2b029501de019802d005e1c049e6807908121bfc363815f082a132c041402b806600bc03c802d0e021bfc37586fb07421bf49e68409005601dc3fd889a80ef01e4019802d005e1c0437586fd279a10241d08375253a0dac29182bc805700bc03b86eb074201e40159343048100ae0198079005a00bc38086fd279a102437d86c702be288485090a71f423c9484386070a0e00aa044c6fd2799016699183a126520662019c03300b2010401686fd0dfe131c8ec8894806701643758089006605fc0b9802d0026023c43186aa811f023c0de408980f2091c03b40598dbe00bc02c807900ee00b404480930122003c12940938916121406a91de8123004c1208247276207cc02980cd243d022601686fd0b310166016802f0dfa1bfc02c932307424ca426491d90571016601792e9005a1c0437e93cd0dfe131c8ec846f03121d8a017c0590dfa00ba02cc079145e01da017c079005a1c0437f802f0742016451095790992476400e909e80b301e435d402f805e1bac03c802d0e021bfc37d8a2107ca007484f909923c21052017c6fd013e016492386e10b6e16bc01686ff0d8e057c8ec801d215a3eac15c8281272a4f5c86e802f1016137202cc5af24f2016203cc0910dc2025c04486fb00f201dc3808093015f06d431440938326024ca2b409f8dfa00b4939409781221bec3808353005a1bf49e683a100f21bfc04b84950ff60c3c29a86e1080d025e37d81430dfe3a0a049c23d293d0246048808900f21b740cc408980f200b438086fd01260e840c7809700f6027c3fd8089015e0d7ca4a40af84c2149a044c0930742027c3fd80970112063c37e86fb00f200b437f86c702be02bc09580b1098e1fec0dd84810a723122058c7fb06d600bc1e5816b0fba02fc9c6887708ae22d2057c07b04c1027e04b807b005a098403c801d092a024c0c780890dfa01dc108802d0dfe10542658fab21b23cbc85d81ed21b9025e04986fd0df601e403b802d0e021bfc1e88353026e0c3c29f824a81270224048c6eb29f61bec03c87010dfe0d4c24b838b021e1a4a044c6fd0df601e403b802d0e021bfc04486df0f3602441568f74812314fc1a94089805a1bf403c86ff0d8e057c2d785b727ae202c26e83e5136200740174083a11e437c7978509217501e603c8041050a00b4041886d2579020e37d807901060104142408380f20e8402080770e0205fc1218353293e0c440418f6680f31b7c37d802d2b0601dc0448243096e01e438092bd10c6023c0ba83530dea4014a99922d07da147a047c0452579022603b86fb047a00b4380910106a6527c18888a9065609b203cc02d03760cac36e86df23bd01de38787011739013624a830d081100be7d58f2f112e437a016c02d005e034404c80d703a61c0447480770d3201340c48171242206bc2a0854523ae015427d404d91d201dc34a8699009a00b401780d10132026c0e987011036124403c835306b202240de83d1029a06bc2a082010635022638088e900ee1a6403c835906a600bc01680d72a7901e6016802f01ae01b406b824680ef00b4017870100f2035c03b4079805e00b406b807900d900ae015811480f300bc01680d70d1d013637f802d005e063c2db809b035e026406881850c9a1bec624402f83a6042c0178079074201342db9231100e0ecc7b3404d80f20e8401781d301124d7ca0283b3016202bc0c9804d117236cc7b3404d8112074c03c83a10766042c0264089805e1ed42b7801900ca019c01780790742074c38086ff104a1bec3e380190f6a200c4468a211ece28bc102407983a606bc03c802f0e0216dc4038663240e1cdc03bc6fb0e6500be0e986ff0ffa00bc03b818d035e16dc016801901a6093a03cd1df032e1fbc9af4077803a01dc9af802d0dfe02d41eb4077803201940e986c300ee01e438086df042a223437d876e80f300bc0e9801900ca1b0c0b9802d01a64cac3cc81bd0742042c37f823d07ae301403c85791146202c044843901d217d203ccf671192096405585e30db6256417d407782160a8a017c10b005e0ba4a0282a30fdd01362f785e10cfd00be0e986ff0ffa006403380650dc21c4a016c1d3005e4fcc01681930dc24fea016c1d3005e038c05785e501c2019c9f98e9303d2553c05991fb005a020c3b1404183120a7a017c02f01620104085804d07f6228c1ae404d805e033c71e8e1306b900be02680990082074c2e680e5021600b401786a701f2553c032809b0f060fe492b85db270e016a026c1d30b9a039403280410132026c085802d005e1e0c1fc87ab025201343ad85b707c6016a026c1d30b9a039404c810b005a00bc35380f901f6019404d878302521bfc0c782ab0f6a1b940988527257e20d2020c02d03a6042c05a85cd01ca0104017c5ef0bc24df432380ee805b074c08586ff005a00bc05a85cd01ca46a4020c04d02ee063c03280b50132026c0e986a70f0603ec24485710081013603280b50132026c0e981af02521eac3c1875b091216bc020d2452b32178c9d1402f8dfe167a016c0e3016a167a014c6fd279d008e30a90248043114400e8fad0aca3ed2000c021083200b4011800100524de46ae4029804600a4352802f0a2233ea017c029009900b6200833b0053)) (q (ReplayFast.packedGroup 6 0xe5203ec00300561282010c02102fe01f41a9808d01ae0f14142408d800605fc04680b5019e127444a408d804201f41a981d9003a000c00c806500ce04ec269879526f217742f08f7522e6116c1138179092901f641d800302fe0064033809f00fa008441d800302fe035c06980db0119027e010883b000605fc0e9809f01ae034c046c08d1ecd027e00e801900ce027c24e889500b20c1406781612159027e0e9801908ea45ca046c4bd22e5008600e80211076000c0bf810b011a027c01580e721de107c86e409f8032019c03ec07d093a02d4602841f102a05149ac408d804220ec0bf808d003a00640328083112a0c1415580cf044e210c10482be8107042c041408d8032019c085807d010712c4252855d14bd01f644a93610555008637d883b00060f5c60284f300320d3435c817f01ae0a141d3835b01b6034c7b388db08620ebc464801d091e000c00c806502161d7c063802104260c2c84a854f108e150c046852f21c900863af8285003a125423e8621031a04e423692b30a5e01f4141802080fb3ecc173909480071c34001817f0032019c37f83af0d6a0a12001c1170056006403280672a6a10a403e80ef11661c342188003026e0fc440381548007000c382835280fb1c3400c80650b66045438284292a6a00ac001883b03b605fc1a983a708620d9409b83f1279e210c04f801d2afe038c23382d28007076c00c806500ce07d403e80a50f5603fc0018197116603e42d988bf0376020a001c0a5085201f437f870d074e0d8c07f9535242600640fa80a50f5605fc0338a1b0212000c00e806280070f8c3ca860f0e0a11c491787c70a62044400e875f00060b74458410981fe1c340bf888d0e0a1dba07fc117014b01f400c806726c21c3437f83af02fe0a12041c0b30cb501f637f870d02fe01f404183af0219020e03e801903ea019403380ff01a6020c07785cf02a1020e38681db00fa00640fa87ab2a6a05fc03280670b661c1423880a50d6604240ab87c7010504260bf801900ce10ec1d6808281f306442d98196814b16cc935407d8dfe1c3400c81f503b60194067810900fa16cc2a0811501f24f3a03ec0d702121c1437f870d03b600640338395075e241c052812f00fa29ac0a5867703ca14bc42883130a49052e1d787950c1e052a084c0cf01ae1bfc386817f01de045c1d78108822f035c07f410982160e540f18117021105fe08586490dfe05fa0c2c10b297505fe0bf810b0c9200ac3da85790e3e035c06980db04da140c275417f821622b49a84175803a291453183b714b505ce2d285b482db2a042a18a8c82d709540cc41698e3216fa0b1c01d09d1058604c877707a103062bd8b4501822dba0afc68d02b7162c5ba859716b105460e98824829b00ac324414b8d760e5416b88aa828f0bac33a81428263138c8de84e7238504b613783808257142c40341118f6a04444464125806a1eb2088c0d7008d032e108811107f902c60ea819481530074792405f80561c2c38180b100be0c741d38379003a42d485886b1056e050a02fc1ff0152042c18e805e815307bc381831d0e16032c09281ff145e0bbc01580a9048d0496335815101961c0c0ff831d0e1600ac3368133145e007412082030ede39340928371088a042c5c9876f012a19b400e831d048e04b43da812a825b1dbc0858b930026135c254412b888651d41bd4125a652207c0f3860d0885032e38583ea81630c743858703144207fc0158241048e28bc0f782ef016202a60858b930152015c00e866d0e12123c0e7855101961c8c39287530f861df4145842f049215dc7b3887110ca00c4a4391f928aa1e72058c0b12615046e7838a0d06862cfa08ac1d3215e06bc2a0819902361aa2087c9e50ac2043c2ae89e4821f2b643828ad6820b43043d290b881f700746de80911b3215e413440ef8242074c27740c18b222da2025c04b018103b609691e281d3089429d40e3913e3aa206fc4251b3103569ac80cd883220ba05cc815084a1a42058c6fd1c9902be085805e813f0e94530854914b1025e2e9836e812720dc90088a1114e4f2c4ea4091803a0d42047c037245a083c9528887003d0226880873c810f021410c4083803a08543b791ce80ef27c44f1833713bd00ae380802b00322e74036403387fa14ea016cf051e6e0a040f1402b80561b5c01587010dfe01dc34c86fd003a1b6c016861326a6020c1c48341216500b601586db050a219403b8699005a004c3808017006608cc510922d09e21cda019c077005a004c00b92ab00561b6c43282850d321a54019870106a6487c916928309e21e6c043954f1ede090a043c07f271a07ec9d04083a482086c2a3855f18b101e684a8fb305ca3cda000c001076901de03b8033005601e4041807f0db60662041c083005501e6015807901071b6c432407980f200ac12e86fb0d4501e6019802b0e02553c99183a102b6041c03f86fb0d46096c0578a2f144208ca03bc03300561c042cd80770df61a8c03c825d04b602bc0ad40799ece06244324077805a4efc1294059803a4b9a019c6d9005500be04382e105be3c12015c02f005a1c040448033005601640c68079056d00ce03c803280b300ac37086fd005a01e40178701279a0bd4019c6fb074500ae37e803300f200b40178701279a1024015805925d21bfc03b8e13082a) (ReplayFast.packedGroup 6 0x20d207cc037271203e207ec297002d03e66c28c49006e217a07ac10b10a5037615d821d07fd023600985e90d5608bc046408583660212061c01d1bc102ee28288ae816f007426c4085837604d2037d06d16e61c3400e906d16e61bfc59e8b7b010a2cf40618a0b03922dec06e8b7700de02ec07e406f967a41b45b980c3016e282c0e48b7723f21df43e987790fa22dec07a80dd10f62d2c31c85970f62367c3348b5d16da193c03788c10ae62d4c4b680990a8a1c8207ac0f501f22d7207ec8ef1b3d03e62ab8a0a81eb03d483686ff16e503d61ba80dd167a030c5bb906d16e62dec05b8a0b039247e43be87d301ea2d2c31c8d9f0cd2193c0378b53097625b207ac0c320da2dcc99980b681bb030c06e8b76818741b43848b72816f2dec59e8aa516ee282c05b801d018603762538b4a81874bc43be87d30cd202ee31c8b4a816f2a9481a8b3d16f602dc4b68b770726076c18b84a70c721f2c58680bb09760dfa05dc0b712da2ddc18b84a7072618e43e58b0d0166167400c82a9011605bc19c40b796ee0fbc18b406f8c3e030c81a870d13ae01bc03880ad038e017437f837d0aae152c20c88d716ca16cc0b98b6d062e18e42c28e4b265e38dc1ba860d029d02b60568a0880cf019c4fb40ad8c3e282a054c2af141100060548a5f0002297400e80b701764cec06e8a4514c6043c1c980ac817702dc53180dd148a03d407c80dd148a000452e801d017622f207cc00114ba02dc531858d14ae0bb4989871081bb02dc53180a914be18ec324800114ba007407c8707017603740878a25072e42cc1ce8a41035649645e98a1481f302dc53180a914be18ec324801d13fa28940f58fb281bb0e6c0e285950c7612fc377894e8177000452e80a90962297a04bc0bb01c100060008705012d000605b8a630152297c06e800112921c3452280ff02b10006000870d148900060548a5f01fa12ec52a864f01ba00741dc80f90e0a29842a494ed14b21f7c3e98781077a0c7411c81410986000207fc61f0e0a298207ec0dd00c903e605b8a6301eb0e3451240dd891e1c3452280dd2666043a06ec48f0152297c25a894903b602dc531801d25e20e4c1e08a5b0b4a174205bc6ff01ea037452280a914be2974258802b021e02dc2bf8711100a296a07ac6fb012d037638380dc81df132c00b40e79b5a112a072ca6d090502a63818709088d00060b98a5b003a1bfc53186c125e200040878a35266648b43b492050406080474a4007800e02a4088876f01bb1c343b240a9800e007405484ad048e0eac5a540a9803a091c1d580dc80d31a241df400b891e1274acc89b0800f1aec307920710f24de4ad993870f2a145c003800b0e0a1c1c35d86990cfa02a41238068815302a438885350b6a21743e4810f0612388409e817481bb04fc4fe40db8592527a06cc02b0d3d034e015805f0c91033e07a825705024c62063c6d515260cdc51840b980420d4a052c10b0299027e4f883351599023626491d9002d021e4d8801681071c3404184ca810b0e340a1408380421fca033c6390d02020c3f886610dda019a041c6810de61bbc3f686b680cf499c367402f84864de471f81fc8043020c0108707078a019c1aa40218e1a0084121808303b20d1c0df80dd023a021c1a6801d078a1c046a98f751c86495c017900505660db2041c021030a02e203ec56116ed019e1a380190af20a142bc801d035e0d241a3810b03b20d7403f808501ca019c19c802f0566088a033c01d0ab642c2032c01d002d00d601a87bf244a21ba02cc01d216100ee19784cc802f005c01d90df1b46134a01dc01700b2436c357801900763cbc7d582fd0286181c2808211069613343a181130f9e435c9c287e880b300ec33e83a88077134cac184d300ce3eac86d85fd21ba01f486f86af0076423c2f993850fce1d1c1418eb3081a3a8c700830500b20aac8628601215a01fc094921a8077436c86e84d31f56020c28c8283081a3a8c86280651c02012401d9235022a1efa041c0d909a501f690384d280cf134c03390df09f2139c86c90d713d6143c44a406789c20da2032c42521b5005e86d84251c0100368a08413083e4512001c10b00060034380857d004200340ec83c70e0e0064380801d03ea000c0bf90a51eea4d448b98017062a1a9ca3e81bd026e0194879821905b101961798fb2801b00740bf800300420034032801900ce43bc21f84190d7601d4860406580ca18f443e4065821651c2006c01d0042000c0bf800d00ca428c20f800d02fe000c032801d0042427c06b888c80cb007400c810b0aa21dbc5109413094a18f486e90ef07ae187c32c814305de0e240ae400d803a0084001817f0216027c015800d0afa4292006c09f005605fc010807d011a0e9c00e801903ea000c085800d042603f403283290336006408590dd07ae020c5dd8bfb0cb21fdc6cf40838aba01965158a31144a164414d400d80321eac015801d00ce042c19a831f045a003424783d701ae0f3c03286590eee020c546849b1512286432892631b3e49a43ea81a115061d4c14684370492154a041c8bd0aee0bb421b92b280cb061c51a8819147d0036015822d003a0064032806721ba127405a800d0106061a046c01d0216023204fc07d003a00840bf810b0df60ebc046d099216608b419a821280fb0e241c8807d0df6))) (q (q (ReplayFast.packedGroup 6 0x1e6a588079003a021c1f28079850e01e203ec20307e501e603280030239019603280678e1a0322032c07d00ce132c03c806480fb01e400e866b002d01ee114823080f3019c4d8870b00d71c0c1ac40698e1252c2033c067003215e407d8425016d019e70980190cb901862b0800080a31c24028405583724532028c49d002d012e0a484ab02090056028946f002a012c02a80a900c101562d985b100a9018600c806080ab015455140618e1a1c143e283591c4101565bc8b491632012c4b5870d16760274504405196b6155c504404b84ca01f43828c9504c9005600a8b488083218c95e886d108100ce2c7875d00d10056019802b006615dc020801502b6012c03080510b2e0154384819c80ab28344b7815303ae05ec03883db00a9014600a815b00a22802030c0150e1a056a02ac05d1bf9012e00a804b16be16045b7404b8b2e16145ab4015802a1c34019801500961644020857701822c5c26d81d500aa02c400e80e70c7e125403c86490e061a7a02ac4db12d2004c08c805500164f647734055962e054c41692d7003a18fc04a847d01ca3aaa00ac0550096164401980410182005438193131c51005659c8969039a121c3a08b710582156400a8d9f169e1944584931307750156025858500821c143848055166e05cc03789fb0a9a2cd202ac0550e0a01bc030806700a31c1402840678c7224fc0e189f7039a12bc3b086ef0f2d01865b5817328f10156382820680972414382804b00dd010602080c102be00cc98983d48083042c02080550e0a01842cb88d680c3042c1be405580aa1c14037405580821c3408586ad00aa165c0308b5b14022ccc0e887710ca218e46d24055808215dc386803316be046c2c08b6f02a61ab40e983db02f60d648a240418e0a01bc020804b8ac22832020c70500de042c2c28041015a01540b9861f16c50106382806f0e1a14dc2b0820704ca129c033403380d6012c1b38033154e16140208a9e806701ac025859d0b0e00cc5b7406b80960c0454d859d16bd00ce0258367006601064ee85630a960102019c04b06ce167450685630a9600ca025c04b0dfe281c37d94de80ab187c5b540518ac201ba025c5930aba2772020ca9d02e62a7a019cb6f02e62d9a00fce4f046e08ac6e8400b806e05f40b88189035e002c019804100a208f48eb801f0e0a012ca9e81fb0406069ca92878d117212040478a708097007c382806b06a5007e035803300a205f40b891d7047a01040058189035e00dc03d88b9003e07c49c4805500960d4c60f88cd0c3225e41b9404b82fa05c402891d7031206bc03d8037117200cc1a5804a80ab05f40b8805123ae06240d7807b006e22e4035870300a901ee035803300a205f411e804100165494a9e8875099501ae005870b0312020a02ac04b06a50146020817102fa00dc0288e9300d50146121803280974e2434940418066002c0c481af02e205f401b809904c6035c07882c68067002c0c481af02e200dc019804104c61ddc193827c80830284019c00b006602641ac870d0e16132a019c0990e0a0142005c189035e062c0b8817d006e361400590af00660104025805506b20d3c381808d037a01ec3bb4055801606240d7817102fa020402a8081010a05f4a9e95248103012c0c4817d0316002c85781af02e20202042c04b008200cc0c4817d0316002c85781af02e20d4c042807b0f310216019835300960104042807b8e0601ec03f80fc810b002c0c481af02e205f402ac1cb1171012e0208033031205f40c5800b215e06bc0b880370216045404c879f107e190425980550eee1ebc05386990bd616f4067404180820064025803300820d643818d85136101060c4817d0316002c8578d85035e05c401b8085008202069128798808305f40b881891b0a002c0d781cb117201ec0408040810b42bc0d781150f3e12cc245849c809705f405280968083122424e403380660d341a381890e16002c6c281af0096151404c807f010a26c4020851d030102160058189035e151404c84b6809706240be818b001642bc0d7803710b200843858d8523b20192020c39905c63dd2019c18902fa062c00590af1b0a06bc01b80190066010403d828f0d561e7c2a2804b010a37744ce82e311960f52042c70b23b101060be81711b0a06f4383917d06a900ce0be81710312062c0058d85006e147401981bd0e0e06bc1aa81370eee020403f80d901d900ce0058515031236140d7803700f61514445870722e5002e07c8707001600cc2ec801923aa0602019c00b01ea36140c4818b02e205f401b8033008202149c48534810b06ec06e93cd010d01060d78085178d00ce0b88189006e22fc07c86fb02fa002c07a8d85006619241bf8019041611cc074403382fa05c40058d850082082c0194041808205f40b8800b01ea00dc45f8d850312062c06e80bf23b20b8c05940dd837a50c414c40b38bd203dc07f40418d7203e2005c0f902fa00dc0f8859b0246002c01588e10082218c0059207030101060c481af02e205f429680b30df1002e2cd8189035e002c296811c801700dc9c48123183e062407a88bf1b0a062c084800b079608742e5853c8017042407c8037271206240be81f101ea22fc6c2818b05862c6c02088072402037405f86190015042601b93890246307c0c488bf1b0a062c17180ff8262) (ReplayFast.packedGroup 6 0xc4034801d001e18f42b08a90809f0024340875e80931c1413c40478e1a00d600680708063007400686ff00050096034800e80270034001401183ba078a007c00f1c0e1094877400fa1de003c03c82d0801f430420c90ee801b003c385800d00d5003e007800d0031003e036800d801a003c381829c801f003c0298031009a1444032400d848e19740078009001a0204432400f803a003c008954a801f003c3848047047a0122008c08d0022003c3aa827a8023003c0088090801f003c00e8025001a004c7034025804a00740078013050636f2009c4250025009600e800f01be004a011c6170045003e00e800f00f2004c00680e300ae10343c5400f8e061c2400680630ec90016002800f0441004e01a805b004a0074702804f0056000402e801300b25604166405980560034874805f10f21c24041404f806a009400e805b04860234006810f00ce43a402c87c706e61e9c40a804f26b1019e02d801d1f6200d470282112b0210d479a90f1099a1c2437e87bb00cd009601a805b00a6025c012803f003a0dca02ccf3502ca0164954405b8cba00d604b80530e12016c381801d006a42dc23f80250ec9025e006801d21dd02360238246810715dc046402d803a00b202cc00900b101a6034800d00e300740014063803a23240314009803a0224aa58039004205dc0c7800b030605ec09393790a461764004808300061c0c038886e810700840c181770072063c0bd93790016148c09385d90012021c0818082801312cc181852f189e0022033c42521e20b6c87140038006019a04ac0030249024e00188668123000ca41408f80064ff2020c003008100d60018034811b000c049408980060832043c003098102160018670809f000c0274009801218ca039c00300e5020e00182608103000c11f407d8006501a03dc0090f7901960049362809b000c91240218006028a00fc00312a1005600189da8027000c4da40098026000e00a81d300ca00a40018009012d00560328003002a047400f804c802b0194010801506b1007e9bc801e802b01ec0018065004200740268029120e1bec1ca801480f70084471403b85fa00ea03cc0030f7d01c6a92817b024e016c29185d912b2040a033c9b101dd017e87790f10d9243a200fc01d003d0136001804c80af3e9c2068fb08093301402d40478e06042c03880530e120904023812500ae07843b2800d0091015e085812502a901263ec86fd0e16015c02f83950091015e085800d0e96014c0928ebb052623ca024c70902161c2c381805700be01242a880c51725016e1eb8053801a19b2017c649001b19ac017800d0f6a016a017c029048e00ba006c10b00520a44029866b0019014e0f98078801b00a403383190cb2014c006810b002601f490f9227017a19e403d85f50c5e12240dc837105a901ee01486fd0266196402987030e16042c3058247257a051c982877480cf003408580791c7e4ec43b380bf0c621bf426884890052393410b8759048d0036006806680f300a40574067803200ba006c6df0cd61c2c014810b048e049401483af01a6003201dc6070075013600480e08067002c4834009803a0022010c00300421cda017c02900d90026004801f8006552a00ad0b303c60774116400980ca01e435c8065004200a418e802f07ae000c08e834f173a00241fe801f062200cc00a871104ee021404086e8802b487c3b9801500f500ce05a810b26be52cc00e8101009a084a004c0650042000c08e834f005e0f5c05a83d5026e234439c811f003a002200ac25f00650026032831d004200bc001811d091e01e41ea86fb0a56042c00a802907ae020c0438531015600240334087836e0f5c247847f25b224142dd81630f9218e40fc40838a5614d43b98067817607e403380c2810300bc247810b0c72127c1c1407980ca0084001873300f221e4017876c80f302e40324067802a18e43a083b1167d007e00f936c805f00bc032c0030e6d00be0018067023a01e401781db0e1a12ec0418065086a02040fe4065823a1c1437f806506260fdc1d7816b04d607f2032c11d0d42099c08e8d53005205a4032810d02ce37d412d40838e0a000c38684bb06a6022410f4081a80a079203cc02f03b6000ca2e402f803a000c1b984bb1c7e0ff403c8029005e03440ed870d0216020437f809b0132112420283d1260e04b485940818976000c99a83fb0bb20e1203cc02f000601b2017c003048e12ec001802f023901de123806e80cb042c13c8561045901461e681de809321cc03b833d013d0116411813d012100a6032807900520074024805300a100a60228e1300f20114381870b0f6a0224014404580f202040158e4d003a0114041808705fe042c95e954a810f021c0a1808100563934041801d00f209d408584692a950196040802b14da023c0468065052a0a64318942d09a2016a032c08f00ca01e4085823d012a1c0c06d4095811e0234032823d03f63bf42b4408f80ca196413d8078811b01e4043900500ca042ca41870b293d021e3818078810b05b42ae888280a718c440f94e9091100a6014826c808b011400280650486014c024920d00b501263358078808b01e4384807900920114381934481071ae4985408180f21bf403c866b0102020c1d78395003a1b12041c70b00f10206709860d00f21cb438583af04d9)) (q (ReplayFast.packedGroup 4 0x84634805d096a006c1b085570116334464e85b3003d006e0108015096a017418e833f065201bc613801b198219645da8651034a07bc120401b8042005425a805d038e152c4048ce10e46130c902875300362ed2012c561002d007e00182150052177a00bc01d0056009400f84b5002e0214015870d14a61c14063801d0056009400f84b50002000c3868a53039a1c14549861f0e361a5c32885550a9218d450f8a7915024aec2d9817307be012a01cc0250c7a0002019c245002d00360068212804b00345484021801a33ba005c00b0242002c28e80930cb9002e005802100560fa401493590a3a0332010c029050a1b6c3734003804a00e40108003007e00cc735800311123ab42128d99019604ac023803b1d4900fe141803e808f4e1cac080f2807f117c00b84550042000c019840d1f5200fc7d340398c1e07dc0104003a73e000a019cea905063ec2010c021007201d4001402180423a9c22e801708a23a8401f80e2804318d402340038092003401c800307c61e5401980090bb6177401085b30f3638340eb8523010e06f426f807b07ea0152024c0950d76212c1d58076808f003c233845f2afe43a400b803f0a6500d6006803100d200d400e800f009200340188069003a003c0238345066e014c34090a7009e22da029c061001a) (q (ReplayFast.packedGroup 3 0xbc001800710ca01fc04780070006219403e8037005a007400780050c7e0004008813d050236f2002c0070006219403f808f0012001c00e80130009002600e800f0062001c01680091b7a04f401c4009800e007400780310502004401c4007800e000c0048736800f02240014005850a01cc4324003806200bc14280d5000e001400e8003001e00c40008045001600d4006400580f2001c9ac801d1076008c00c82111ece003c0718041012201341418823007a010c7bb80272742041c7cf80eb10863ea402882890009001e00a801d000d005600e80950065001e00180068027004c015801d0e1a1c1400b8025002a) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29426 : (runProg 6 (evenMask 217) (s29426,get4 s29426 0) p29426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29426 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R (R Z7269 u82 82) u116 116),(R u1 Z5 1)⟩,⟨Z951,(R Z4930 u76 76),Z951,Z951⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5584 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2547 49),(R Z6799 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4252,Z7484,(R u65 Z227 65)⟩,⟨(R u22 Z1094 22),(R Z5046 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2010,(R Z5801 u102 102),Z2010,Z2010⟩,⟨Z2978,(R Z6916 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),(R Z4606 u102 102),Z7577,(R u65 Z452 65)⟩,⟨Z1311,Z5211,Z1311,Z1311⟩,⟨(R u44 Z2152 44),Z6003,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7035 u116 116),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z710,Z4812,Z7728,Z710⟩,⟨Z1507,(R Z5427 u90 90),Z1507,Z1507⟩,⟨Z2353,(R Z6643 u116 116),Z2353,Z2353⟩,⟨Z3619,(R Z7180 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z4038,(R Z7308 u88 88),Z35⟩,⟨Z978,(R (R Z4966 u76 76) u90 90),Z978,Z978⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5647,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2665,Z6825,Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4372 u90 90),(R Z7508 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1186 22),Z5069,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2039,Z5820,Z2039,Z2039⟩,⟨(R Z3014 u90 90),(R Z6951 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4680,Z7611,(R (R Z508 u76 76) u90 90)⟩,⟨Z1396,(R Z5238 u102 102),Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z6131,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3352,Z7080,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4856,Z7758,(R u15 Z728 15)⟩,⟨Z1536,Z5481,Z1536,Z1536⟩,⟨Z2370,Z6723,Z2370,Z2370⟩,⟨Z3697,(R (R Z7203 u82 82) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4106 u76 76),(R Z7401 u88 88),(R u1 Z92 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4993 u76 76) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z1922 u102 102),(R Z5723 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6854,Z2790,Z2790⟩⟩,⟨⟨Z349,(R Z4416 u90 90),(R Z7529 u88 88),Z349⟩,⟨Z1202,Z5116,Z1202,Z1202⟩,⟨(R (R Z2077 u100 100) u102 102),Z5837,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3127 63),Z6982,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4736 u76 76),Z7645,(R u44 Z585 44)⟩,⟨Z1412,(R Z5277 u102 102),Z1412,Z1412⟩,⟨(R u44 Z2246 44),(R Z6363 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3489,Z7098,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),Z4885,Z7828,(R u15 Z760 15)⟩,⟨(R Z1630 u64 64),(R Z5521 u90 90),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3760,(R Z7220 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4176,Z7435,(R u36 Z161 36)⟩,⟨(R u22 Z1078 22),(R (R Z5027 u76 76) u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1941,Z5748,Z1941,Z1941⟩,⟨(R Z2880 u64 64),(R Z6898 u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4518 u102 102),(R Z7553 u88 88),(R Z402 u88 88)⟩,⟨Z1294,Z5169,Z1294,Z1294⟩,⟨Z2136,Z5862,Z2136,Z2136⟩,⟨(R u128 Z3219 128),Z7007,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z688,(R Z4775 u102 102),(R Z7694 u116 116),Z688⟩,⟨Z1471,Z5299,Z1471,Z1471⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6543,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3566,Z7136,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4908 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5557 u90 90) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6777,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3842,(R Z7241 u82 82),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R Z7276 u82 82),(R u65 Z21 65)⟩,⟨Z964,(R Z4934 u76 76),Z964,Z964⟩,⟨(R u36 Z1824 36),Z5600,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2551 49),(R Z6805 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z4326,(R Z7490 u88 88),Z244⟩,⟨Z1129,(R Z5051 u76 76),Z1129,Z1129⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5805 u102 102),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2988,Z6935,Z2988,Z2988⟩⟩,⟨⟨Z472,(R Z4616 u102 102),Z7588,Z472⟩,⟨Z1364,Z5218,Z1364,Z1364⟩,⟨Z2156,Z6023,Z2156,Z2156⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7041 u82 82),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z714,(R Z4819 u90 90),Z7732,Z714⟩,⟨(R u22 Z1511 22),Z5441,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2358,Z6667,Z2358,Z2358⟩,⟨Z3637,(R (R Z7188 u82 82) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4054 u76 76),(R (R Z7317 u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z982,(R (R Z4973 u76 76) u90 90),Z982,Z982⟩,⟨Z1880,(R Z5654 u102 102),Z1880,Z1880⟩,⟨(R u49 Z2706 49),Z6832,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4386 u90 90) u102 102),(R Z7512 u88 88),(R u15 Z308 15)⟩,⟨Z1190,Z5095,Z1190,Z1190⟩,⟨(R u36 Z2043 36),Z5824,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3025 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4696,(R Z7620 u116 116),Z512⟩,⟨Z1400,Z5247,Z1400,Z1400⟩,⟨(R Z2188 u108 108),(R Z6159 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3399,(R Z7085 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),(R Z4869 u102 102),Z7768,(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),Z5496,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2378,Z6730,Z2378,Z2378⟩,⟨Z3706,(R (R Z7207 u82 82) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4114 u76 76),(R Z7409 u88 88),(R u65 Z118 65)⟩,⟨Z1023,(R Z5005 u76 76),Z1023,Z1023⟩,⟨Z1928,Z5729,Z1928,Z1928⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6878 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z377,Z4452,(R (R Z7536 u88 88) u116 116),Z377⟩,⟨Z1260,(R Z5139 u102 102),Z1260,Z1260⟩,⟨(R Z2081 u100 100),Z5847,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3194,(R Z6989 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4742 u76 76) u102 102),(R Z7657 u116 116),(R u15 Z622 15)⟩,⟨Z1427,(R Z5282 u102 102),Z1427,Z1427⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6387 u88 88),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3500,(R Z7104 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z764 15),Z4891,(R Z7849 u116 116),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5531 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,(R Z6756 u82 82),Z2454,Z2454⟩,⟨Z3764,(R Z7225 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4198 u90 90),Z7442,(R Z188 u76 76)⟩,⟨(R u22 Z1082 22),(R Z5031 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1945,Z5752,Z1945,Z1945⟩,⟨(R Z2885 u64 64),(R Z6902 u82 82),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z406,Z4532,(R (R Z7561 u88 88) u116 116),Z406⟩,⟨Z1298,Z5179,Z1298,Z1298⟩,⟨(R u44 Z2140 44),Z5866,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3223,(R Z7013 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z694,Z4780,Z7698,Z694⟩,⟨Z1490,Z5303,Z1490,Z1490⟩,⟨Z2319,Z6571,Z2319,Z2319⟩,⟨Z3579,Z7162,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4915 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5564 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),Z6782,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3854,(R Z7247 u82 82),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R Z7282 u82 82),(R u65 Z25 65)⟩,⟨Z970,(R Z4953 u76 76),Z970,Z970⟩,⟨(R u36 Z1828 36),Z5606,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6814,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u22 Z261 22),Z4346,(R Z7497 u88 88),(R u22 Z261 22)⟩,⟨Z1167,(R Z5055 u76 76),Z1167,Z1167⟩,⟨(R u36 Z2031 36),(R Z5809 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2992,(R Z6943 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z482,Z4640,Z7596,Z482⟩,⟨Z1375,(R Z5222 u90 90),Z1375,Z1375⟩,⟨Z2170,(R Z6047 u88 88),Z2170,Z2170⟩,⟨Z3317,(R Z7046 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z718,Z4827,Z7740,Z718⟩,⟨(R u22 Z1515 22),Z5457,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2362,(R Z6707 u116 116),Z2362,Z2362⟩,⟨Z3665,(R Z7192 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4072 u76 76),(R Z7359 u116 116),(R u65 Z62 65)⟩,⟨Z986,(R (R Z4978 u76 76) u90 90),Z986,Z986⟩,⟨Z1896,(R Z5676 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6838,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4396 u90 90),(R (R Z7519 u88 88) u116 116),(R u79 Z331 79)⟩,⟨(R u22 Z1194 22),(R Z5104 u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u36 Z2047 36),Z5829,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3086,Z6960,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4712,(R Z7631 u116 116),(R u79 Z551 79)⟩,⟨Z1404,Z5260,Z1404,Z1404⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z6199 u82 82),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3420,(R Z7089 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),(R Z4873 u102 102),(R Z7794 u116 116),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5506,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2386,Z6735,Z2386,Z2386⟩,⟨Z3739,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,Z7421,(R u65 Z129 65)⟩,⟨Z1064,(R Z5010 u76 76),Z1064,Z1064⟩,⟨Z1932,Z5736,Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z6883,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z4470,(R (R Z7543 u88 88) u116 116),Z383⟩,⟨(R Z1283 u90 90),(R Z5158 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2107,Z5852,Z2107,Z2107⟩,⟨(R Z3200 u64 64),Z6993,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),Z7671,(R u79 Z647 79)⟩,⟨(R Z1442 u90 90),Z5289,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u44 Z2254 44),Z6423,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3531,Z7116,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z768 15),Z4897,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5539 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z6762 u82 82),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3774,(R Z7229 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4218 u102 102),Z7451,(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R Z5036 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1977,(R Z5792 u102 102),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6906 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4544,(R (R Z7565 u88 88) u116 116),(R u65 Z434 65)⟩,⟨Z1302,Z5183,Z1302,Z1302⟩,⟨Z2144,Z5955,Z2144,Z2144⟩,⟨(R u63 Z3239 63),(R Z7019 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4799 u90 90),Z7706,Z702⟩,⟨(R (R Z1497 u95 95) u125 125),Z5307,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6591 u116 116),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3595,(R Z7171 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z922,(R Z4919 u76 76),Z922,Z922⟩,⟨Z1784,(R Z5569 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2537 113),(R Z6790 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3862,(R Z7253 u82 82),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4014 u102 102),(R (R Z7290 u82 82) u116 116),(R u65 Z29 65)⟩,⟨Z974,(R Z4962 u76 76),Z974,Z974⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5628,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2636 113),Z6819,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z4360,(R Z7501 u88 88),Z275⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z5064 u102 102),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u36 Z2035 36),(R Z5813 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3003,(R Z6947 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z492,Z4664,Z7605,Z492⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5232 u90 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2180,Z6079,Z2180,Z2180⟩,⟨Z3325,(R Z7054 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z722,(R Z4850 u102 102),(R Z7751 u116 116),Z722⟩,⟨Z1519,Z5462,Z1519,Z1519⟩,⟨Z2366,(R Z6717 u88 88),Z2366,Z2366⟩,⟨Z3675,(R Z7198 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4096 u76 76),(R Z7395 u116 116),(R u65 Z68 65)⟩,⟨Z990,(R Z4987 u76 76),Z990,Z990⟩,⟨Z1913,(R Z5719 u102 102),Z1913,Z1913⟩,⟨Z2767,(R Z6845 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z341 79),(R Z4412 u90 90),(R Z7523 u88 88),(R u79 Z341 79)⟩,⟨(R u22 Z1198 22),(R Z5111 u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2064,Z5833,Z2064,Z2064⟩,⟨(R u128 Z3110 128),Z6973,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4722,Z7641,(R Z562 u76 76)⟩,⟨Z1408,Z5264,Z1408,Z1408⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6219 u82 82),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3456,(R Z7094 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),Z4878,(R Z7815 u116 116),(R u79 Z748 79)⟩,⟨Z1606,(R Z5514 u90 90),Z1606,Z1606⟩,⟨(R Z2395 u102 102),(R Z6748 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3747,(R Z7216 u82 82),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4148,(R Z7431 u116 116),(R u36 Z150 36)⟩,⟨(R Z1071 u86 86),(R (R Z5023 u76 76) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,⟨Z2871,Z6890,Z2871,Z2871⟩⟩,⟨⟨Z394,Z4498,(R Z7548 u88 88),Z394⟩,⟨Z1290,(R Z5163 u102 102),Z1290,Z1290⟩,⟨Z2113,Z5857,Z2113,Z2113⟩,⟨(R u128 Z3215 128),Z6999,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4769,Z7689,(R u79 Z658 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5294,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u44 Z2258 44),Z6507,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3560,Z7126,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z792 79),Z4902,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1712,(R (R Z5553 u90 90) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2525 113),Z6767,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3829,(R Z7237 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4244,Z7466,(R u1 Z213 1)⟩,⟨(R u22 Z1090 22),(R Z5041 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1999,(R Z5797 u102 102),Z1999,Z1999⟩,⟨(R u113 Z2958 113),(R Z6910 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4593 u102 102),Z7569,(R u65 Z446 65)⟩,⟨Z1306,Z5189,Z1306,Z1306⟩,⟨(R u44 Z2148 44),Z5983,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7031 u116 116),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z706,Z4807,(R Z7715 u116 116),Z706⟩,⟨(R u22 Z1502 22),Z5311,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2349,(R Z6619 u116 116),Z2349,Z2349⟩,⟨Z3615,(R Z7175 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z941,(R Z4924 u76 76),Z941,Z941⟩,⟨(R Z1813 u100 100),(R Z5579 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6794 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3873,(R (R Z7262 u82 82) u116 116),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R Z7270 u82 82),(R u1 Z18 1)⟩,⟨Z952,(R Z4931 u76 76),Z952,Z952⟩,⟨(R u36 Z1821 36),(R Z5585 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2548 49),(R Z6802 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4314 u90 90),(R Z7486 u116 116),(R u65 Z232 65)⟩,⟨(R u22 Z1095 22),(R Z5047 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2016,(R Z5802 u102 102),Z2016,Z2016⟩,⟨Z2981,(R Z6929 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z455,(R Z4608 u102 102),Z7581,Z455⟩,⟨Z1341,(R Z5213 u102 102),Z1341,Z1341⟩,⟨Z2153,Z6007,Z2153,Z2153⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7036,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z711,(R Z4813 u90 90),Z7729,Z711⟩,⟨(R u22 Z1508 22),(R Z5428 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2354,Z6647,Z2354,Z2354⟩,⟨Z3620,(R Z7181 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,(R Z7310 u88 88),(R u1 Z37 1)⟩,⟨Z979,(R (R Z4968 u76 76) u90 90),Z979,Z979⟩,⟨(R u36 Z1837 36),Z5648,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2666 36),(R Z6826 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4374 u90 90),(R (R Z7509 u88 88) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1187,Z5070,Z1187,Z1187⟩,⟨Z2040,Z5821,Z2040,Z2040⟩,⟨(R Z3015 u90 90),(R Z6952 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4684,Z7612,(R (R Z509 u76 76) u90 90)⟩,⟨Z1397,Z5239,Z1397,Z1397⟩,⟨(R Z2185 u108 108),Z6135,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3392,(R Z7082 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),Z4857,Z7764,(R u15 Z730 15)⟩,⟨Z1542,Z5490,Z1542,Z1542⟩,⟨Z2371,Z6727,Z2371,Z2371⟩,⟨Z3701,(R (R Z7204 u82 82) u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4108 u76 76),(R Z7404 u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5000 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1925,(R Z5724 u102 102),Z1925,Z1925⟩,⟨(R Z2800 u102 102),Z6862,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z353,(R Z4418 u90 90),(R Z7530 u88 88),Z353⟩,⟨Z1235,Z5120,Z1235,Z1235⟩,⟨(R (R Z2078 u100 100) u102 102),Z5839,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3128 63),Z6983,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4737 u76 76) u90 90),Z7646,(R u15 Z619 15)⟩,⟨Z1413,(R Z5278 u102 102),Z1413,Z1413⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6371 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3493,Z7099,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),Z4886,Z7829,(R u15 Z761 15)⟩,⟨(R Z1631 u64 64),(R Z5525 u90 90),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6753 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3761,(R Z7221 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z162,Z4186,Z7436,Z162⟩,⟨(R u22 Z1079 22),(R (R Z5028 u76 76) u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1942,Z5749,Z1942,Z1942⟩,⟨(R Z2881 u64 64),Z6899,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4520 u102 102),(R (R Z7554 u88 88) u116 116),(R Z403 u88 88)⟩,⟨Z1295,Z5174,Z1295,Z1295⟩,⟨(R u44 Z2137 44),Z5863,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3220,Z7008,Z3220,Z3220⟩⟩,⟨⟨Z689,Z4776,Z7695,Z689⟩,⟨Z1478,Z5300,Z1478,Z1478⟩,⟨Z2295,Z6555,Z2295,Z2295⟩,⟨Z3572,Z7144,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5558 u90 90) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6779 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3847,(R Z7244 u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7277 u82 82),(R u65 Z22 65)⟩,⟨Z966,(R Z4935 u76 76),Z966,Z966⟩,⟨(R u36 Z1825 36),Z5601,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2572 113),Z6807,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z247,Z4328,(R Z7491 u88 88),Z247⟩,⟨Z1150,(R Z5052 u76 76),Z1150,Z1150⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z5806 u102 102),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2989,Z6936,Z2989,Z2989⟩⟩,⟨⟨Z475,(R Z4620 u102 102),Z7589,Z475⟩,⟨Z1367,Z5219,Z1367,Z1367⟩,⟨Z2167,Z6031,Z2167,Z2167⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7042 u82 82),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨Z715,(R Z4822 u90 90),Z7734,Z715⟩,⟨Z1512,Z5451,Z1512,Z1512⟩,⟨Z2359,(R Z6691 u116 116),Z2359,Z2359⟩,⟨Z3639,(R Z7189 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4056 u76 76),(R Z7319 u88 88),(R u1 Z43 1)⟩,⟨Z983,(R (R Z4975 u76 76) u90 90),Z983,Z983⟩,⟨Z1892,Z5656,Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z6835,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4388 u90 90) u102 102),(R Z7513 u88 88),(R u15 Z309 15)⟩,⟨Z1191,Z5099,Z1191,Z1191⟩,⟨Z2044,Z5826,Z2044,Z2044⟩,⟨(R u63 Z3037 63),(R Z6957 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4700,Z7622,(R u15 Z518 15)⟩,⟨Z1401,Z5255,Z1401,Z1401⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨Z3412,(R Z7086 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z737 15),(R Z4870 u102 102),Z7774,(R u15 Z737 15)⟩,⟨(R Z1550 u86 86),Z5503,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2380,(R Z6731 u82 82),Z2380,Z2380⟩,⟨Z3733,(R (R Z7208 u82 82) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4116 u76 76),(R Z7410 u88 88),(R u65 Z126 65)⟩,⟨(R u22 Z1025 22),(R Z5006 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1929,Z5730,Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),Z6879,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z378,Z4460,(R Z7537 u88 88),Z378⟩,⟨Z1273,Z5141,Z1273,Z1273⟩,⟨(R (R Z2082 u100 100) u102 102),Z5848,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3195,Z6990,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4747 u76 76),Z7658,(R u15 Z634 15)⟩,⟨Z1429,(R Z5283 u102 102),Z1429,Z1429⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z6391 u88 88) u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3506,Z7106,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z765 15),Z4892,Z7851,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5533 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u44 Z2465 44),(R Z6757 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3765,(R Z7226 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4204,Z7444,(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1083 22),(R Z5032 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1946,(R Z5789 u102 102),Z1946,Z1946⟩,⟨(R u128 Z2899 128),(R (R Z6903 u82 82) u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4536,(R Z7562 u88 88),(R u1 Z414 1)⟩,⟨Z1299,Z5180,Z1299,Z1299⟩,⟨Z2141,Z5869,Z2141,Z2141⟩,⟨(R Z3228 u125 125),Z7014,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z695,Z4781,Z7701,Z695⟩,⟨(R Z1494 u95 95),Z5304,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2326,Z6575,Z2326,Z2326⟩,⟨Z3589,Z7168,Z3589,Z3589⟩⟩,⟨⟨(R u22 Z875 22),(R Z4916 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u36 Z1770 36),(R Z5566 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),Z6783,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3858,(R Z7248 u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R (R Z7287 u82 82) u116 116),(R u65 Z26 65)⟩,⟨Z971,(R Z4955 u76 76),Z971,Z971⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5620 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2594,Z6816,Z2594,Z2594⟩⟩,⟨⟨Z262,Z4348,(R (R Z7498 u88 88) u116 116),Z262⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5056 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2032,(R Z5810 u102 102),Z2032,Z2032⟩,⟨Z2994,Z6944,Z2994,Z2994⟩⟩,⟨⟨Z483,Z4652,Z7599,Z483⟩,⟨Z1381,(R Z5224 u90 90),Z1381,Z1381⟩,⟨Z2171,Z6063,Z2171,Z2171⟩,⟨Z3319,(R (R Z7050 u82 82) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z719,Z4835,Z7741,Z719⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨Z2363,Z6713,Z2363,Z2363⟩,⟨Z3666,(R Z7193 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4080 u76 76),(R Z7374 u116 116),(R u65 Z63 65)⟩,⟨Z987,(R Z4980 u76 76),Z987,Z987⟩,⟨Z1897,Z5694,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6839,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4400 u90 90),(R Z7520 u88 88),(R u79 Z334 79)⟩,⟨(R u22 Z1195 22),(R (R Z5106 u90 90) u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u36 Z2048 36),Z5830,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u44 Z3087 44),Z6970,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4714,Z7632,(R u79 Z555 79)⟩,⟨Z1405,Z5261,Z1405,Z1405⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6203 u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3451,(R Z7091 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4874 u102 102),Z7799,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5507,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2387,Z6737,Z2387,Z2387⟩,⟨Z3742,(R (R Z7213 u82 82) u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4134 u90 90),Z7423,(R u65 Z130 65)⟩,⟨Z1065,(R Z5011 u76 76),Z1065,Z1065⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨(R u63 Z2826 63),(R Z6884 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z386,Z4472,(R Z7544 u88 88),Z386⟩,⟨(R Z1285 u90 90),(R Z5159 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2108,Z5853,Z2108,Z2108⟩,⟨(R Z3201 u64 64),Z6994,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4759 u102 102),(R Z7685 u116 116),(R u79 Z648 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5290,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2255 44),Z6435,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3536,Z7117,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),Z4898,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5540 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6763 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3823,(R Z7231 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4220 u102 102),(R Z7458 u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1087 22),(R Z5038 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1978,(R Z5793 u102 102),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z6907 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4548,(R Z7566 u88 88),(R u65 Z437 65)⟩,⟨Z1303,Z5186,Z1303,Z1303⟩,⟨Z2145,Z5959,Z2145,Z2145⟩,⟨(R u63 Z3241 63),Z7020,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z703,Z4800,Z7708,Z703⟩,⟨(R (R Z1499 u95 95) u125 125),Z5308,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6595,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3596,Z7172,Z3596,Z3596⟩⟩,⟨⟨Z927,(R Z4920 u76 76),Z927,Z927⟩,⟨Z1808,(R Z5571 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2538 113),Z6791,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3864,(R (R Z7254 u82 82) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4028,(R (R Z7291 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z975,(R Z4963 u76 76),Z975,Z975⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5629,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),Z6820,(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩⟩,⟨⟨Z284,Z4362,(R Z7502 u88 88),Z284⟩,⟨(R u22 Z1183 22),Z5066,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u36 Z2036 36),(R Z5814 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3005,(R Z6948 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z503,Z4668,Z7606,Z503⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5233 u90 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2181,(R Z6091 u116 116),Z2181,Z2181⟩,⟨Z3326,Z7055,Z3326,Z3326⟩⟩,⟨⟨Z723,Z4852,Z7752,Z723⟩,⟨(R u22 Z1520 22),Z5463,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2367,Z6719,Z2367,Z2367⟩,⟨Z3680,(R (R Z7199 u82 82) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u76 76),Z7397,(R u65 Z70 65)⟩,⟨Z996,(R Z4988 u76 76),Z996,Z996⟩,⟨(R Z1918 u102 102),(R Z5720 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u22 Z2768 22),Z6846,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4413 u90 90),(R Z7524 u88 88),(R u79 Z343 79)⟩,⟨Z1199,(R Z5112 u90 90),Z1199,Z1199⟩,⟨Z2065,Z5834,Z2065,Z2065⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z6974,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z579,Z4728,Z7642,Z579⟩,⟨Z1409,Z5265,Z1409,Z1409⟩,⟨(R u44 Z2243 44),(R (R Z6223 u82 82) u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3458,Z7095,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z4879,Z7817,(R u79 Z751 79)⟩,⟨Z1617,(R Z5517 u90 90),Z1617,Z1617⟩,⟨(R Z2398 u102 102),(R Z6749 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3756,(R Z7217 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,(R Z4156 u102 102),Z7432,Z158⟩,⟨(R Z1072 u86 86),(R (R Z5024 u76 76) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,Z5743,Z1937,Z1937⟩,⟨Z2872,Z6892,Z2872,Z2872⟩⟩,⟨⟨Z397,Z4502,(R (R Z7549 u88 88) u116 116),Z397⟩,⟨Z1291,(R Z5164 u102 102),Z1291,Z1291⟩,⟨Z2115,Z5858,Z2115,Z2115⟩,⟨(R u128 Z3216 128),Z7000,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u79 Z659 79),Z4771,Z7690,(R u79 Z659 79)⟩,⟨Z1447,Z5295,Z1447,Z1447⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6519,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3561,Z7127,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),Z4903,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1723 36),(R (R Z5554 u90 90) u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2526 113),Z6768,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3830,(R Z7238 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4246,(R Z7471 u116 116),(R u65 Z221 65)⟩,⟨(R u22 Z1091 22),(R Z5042 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2001,(R Z5798 u102 102),Z2001,Z2001⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z6911 u82 82),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4596 u102 102),Z7572,(R u65 Z447 65)⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨(R u44 Z2149 44),Z5991,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7032,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z707,Z4809,Z7716,Z707⟩,⟨Z1503,Z5312,Z1503,Z1503⟩,⟨Z2350,Z6623,Z2350,Z2350⟩,⟨Z3616,(R Z7176 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z948,(R Z4926 u76 76),Z948,Z948⟩,⟨(R Z1814 u100 100),(R Z5581 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6795 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3874,(R Z7263 u82 82),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R Z7274 u82 82),(R u65 Z19 65)⟩,⟨Z960,(R Z4932 u76 76),Z960,Z960⟩,⟨(R u36 Z1822 36),(R Z5586 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2549 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4318,Z7488,(R u65 Z237 65)⟩,⟨(R u22 Z1096 22),(R Z5049 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z5803 u102 102),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2984,(R Z6932 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z459,(R Z4610 u102 102),Z7584,Z459⟩,⟨Z1362,Z5214,Z1362,Z1362⟩,⟨Z2154,Z6015,Z2154,Z2154⟩,⟨(R u128 (R u127 Z3296 127) 128),(R (R Z7039 u82 82) u88 88),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z712,(R Z4815 u90 90),(R Z7730 u116 116),Z712⟩,⟨(R u22 Z1509 22),(R Z5429 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2356,Z6659,Z2356,Z2356⟩,⟨Z3632,(R (R Z7185 u82 82) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R Z7311 u88 88),(R u1 Z38 1)⟩,⟨Z980,(R (R (R Z4970 u76 76) u90 90) u102 102),Z980,Z980⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5650,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2667 36),Z6827,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4378 u90 90),(R Z7510 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1188,Z5071,Z1188,Z1188⟩,⟨(R u36 Z2041 36),Z5822,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z3016 u90 90),(R Z6953 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4688,Z7614,(R Z510 u90 90)⟩,⟨Z1398,Z5244,Z1398,Z1398⟩,⟨(R Z2186 u108 108),Z6143,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3395,(R Z7083 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z4858,Z7765,(R u15 Z731 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5491,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2375,(R Z6728 u116 116),Z2375,Z2375⟩,⟨Z3703,(R (R Z7205 u82 82) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4110 u76 76),(R Z7407 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5003 u76 76) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1926,Z5727,Z1926,Z1926⟩,⟨(R Z2801 u86 86),(R Z6866 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z375,(R Z4420 u90 90),(R Z7532 u88 88),Z375⟩,⟨Z1236,Z5125,Z1236,Z1236⟩,⟨(R (R Z2079 u100 100) u102 102),Z5841,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3140 63),Z6985,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4738 u76 76),(R Z7649 u116 116),(R u15 Z620 15)⟩,⟨Z1414,(R Z5280 u102 102),Z1414,Z1414⟩,⟨(R u44 Z2248 44),(R Z6375 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3495,Z7100,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4888,Z7839,(R u15 Z762 15)⟩,⟨(R u128 Z1645 128),(R Z5528 u90 90),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3762,(R Z7223 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z173,Z4188,Z7437,Z173⟩,⟨(R u22 Z1080 22),(R Z5029 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1943,Z5750,Z1943,Z1943⟩,⟨(R Z2883 u64 64),Z6900,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z404 u88 88),Z4524,(R Z7555 u88 88),(R Z404 u88 88)⟩,⟨Z1296,Z5175,Z1296,Z1296⟩,⟨(R u44 Z2138 44),Z5864,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3221,Z7009,Z3221,Z3221⟩⟩,⟨⟨Z690,Z4777,Z7696,Z690⟩,⟨Z1479,Z5301,Z1479,Z1479⟩,⟨Z2300,(R Z6559 u116 116),Z2300,Z2300⟩,⟨Z3574,Z7157,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4912 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5562 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6780,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3848,(R (R Z7245 u82 82) u116 116),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),(R (R Z7280 u82 82) u116 116),(R u65 Z23 65)⟩,⟨Z967,(R Z4936 u76 76),Z967,Z967⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5604,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2573 113),Z6810,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4334 u102 102),(R Z7493 u88 88),(R u22 Z255 22)⟩,⟨Z1153,(R Z5053 u76 76),Z1153,Z1153⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5807 u102 102),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2990,Z6937,Z2990,Z2990⟩⟩,⟨⟨Z478,Z4624,Z7590,Z478⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨Z2168,(R Z6035 u82 82),Z2168,Z2168⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7043 u82 82),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨Z716,(R Z4823 u90 90),(R Z7738 u116 116),Z716⟩,⟨Z1513,(R Z5455 u102 102),Z1513,Z1513⟩,⟨Z2360,Z6695,Z2360,Z2360⟩,⟨Z3641,(R Z7190 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u76 76),(R Z7340 u116 116),(R u1 Z44 1)⟩,⟨Z984,(R (R Z4976 u76 76) u90 90),Z984,Z984⟩,⟨Z1893,Z5659,Z1893,Z1893⟩,⟨(R u49 Z2719 49),(R Z6836 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4392 u90 90),(R Z7515 u88 88),(R u15 Z320 15)⟩,⟨Z1192,Z5100,Z1192,Z1192⟩,⟨Z2045,Z5827,Z2045,Z2045⟩,⟨Z3071,(R Z6958 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4708,(R Z7627 u116 116),(R u15 Z531 15)⟩,⟨Z1402,Z5257,Z1402,Z1402⟩,⟨(R u44 Z2191 44),(R Z6175 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3417,(R Z7087 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z739 15),(R Z4871 u102 102),(R Z7779 u116 116),(R u15 Z739 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5504,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2381,Z6733,Z2381,Z2381⟩,⟨Z3735,(R (R Z7209 u82 82) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u76 76),Z7412,(R u65 Z127 65)⟩,⟨Z1049,(R Z5008 u76 76),Z1049,Z1049⟩,⟨Z1930,Z5734,Z1930,Z1930⟩,⟨(R (R Z2805 u86 86) u102 102),Z6880,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z379,Z4464,(R Z7539 u88 88),Z379⟩,⟨Z1274,Z5146,Z1274,Z1274⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨(R Z3198 u64 64),Z6991,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4748 u76 76),Z7665,(R u79 Z645 79)⟩,⟨Z1438,(R Z5284 u102 102),Z1438,Z1438⟩,⟨(R u44 Z2252 44),(R Z6395 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3510,Z7107,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),Z4893,(R Z7852 u116 116),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5535 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2478 u64 64),(R Z6760 u82 82),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3771,(R Z7227 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4206,Z7446,(R Z190 u100 100)⟩,⟨(R u22 Z1084 22),(R Z5033 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1948,(R Z5790 u102 102),Z1948,Z1948⟩,⟨(R (R (R Z2908 u88 88) u116 116) u119 119),(R Z6904 u82 82),(R (R (R Z2908 u88 88) u116 116) u119 119),(R (R (R Z2908 u88 88) u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z415 1),Z4540,(R Z7563 u88 88),(R u1 Z415 1)⟩,⟨Z1300,Z5181,Z1300,Z1300⟩,⟨Z2142,Z5870,Z2142,Z2142⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4782,(R Z7702 u116 116),Z696⟩,⟨(R (R Z1495 u95 95) u125 125),Z5305,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6579,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3591,Z7169,Z3591,Z3591⟩⟩,⟨⟨Z888,(R Z4917 u76 76),Z888,Z888⟩,⟨(R u36 Z1773 36),(R Z5567 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2535 113),Z6784,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3859,(R Z7249 u82 82),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3994 u90 90),(R Z7288 u82 82),(R u65 Z27 65)⟩,⟨Z972,(R (R Z4957 u76 76) u102 102),Z972,Z972⟩,⟨(R u36 Z1830 36),(R Z5621 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2597 49),Z6817,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4354,(R Z7499 u88 88),(R u22 Z263 22)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5058,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2033,(R Z5811 u102 102),Z2033,Z2033⟩,⟨Z2997,Z6945,Z2997,Z2997⟩⟩,⟨⟨Z484,Z4656,Z7601,Z484⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5226 u90 90) u102 102),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2172,Z6071,Z2172,Z2172⟩,⟨Z3323,(R Z7051 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z720,Z4836,Z7744,Z720⟩,⟨(R u22 Z1517 22),Z5460,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2364,(R Z6714 u82 82),Z2364,Z2364⟩,⟨Z3668,(R Z7195 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4086 u76 76) u102 102),(R Z7380 u116 116),(R u65 Z65 65)⟩,⟨Z988,(R (R Z4982 u76 76) u102 102),Z988,Z988⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨Z2753,Z6841,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),(R Z4406 u90 90),(R Z7521 u88 88),(R u79 Z335 79)⟩,⟨(R u22 Z1196 22),(R Z5108 u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u36 Z2049 36),Z5831,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u44 Z3091 44),Z6971,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4716,Z7636,(R u79 Z556 79)⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z6207 u82 82),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3452,(R (R Z7092 u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R Z4875 u102 102),Z7801,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5508,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2390,Z6746,Z2390,Z2390⟩,⟨Z3745,(R (R Z7214 u82 82) u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z139,Z4140,Z7425,Z139⟩,⟨Z1069,(R (R Z5021 u76 76) u102 102),Z1069,Z1069⟩,⟨Z1934,Z5739,Z1934,Z1934⟩,⟨Z2859,(R Z6887 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z390,(R Z4478 u102 102),(R Z7545 u88 88),Z390⟩,⟨(R Z1286 u90 90),(R Z5160 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2110,Z5854,Z2110,Z2110⟩,⟨(R Z3203 u64 64),Z6997,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u79 Z656 79),Z4764,Z7687,(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5292,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6483 u116 116),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3538,Z7119,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z787 79),Z4900,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5541 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),Z6764,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3826,(R (R Z7235 u82 82) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4232,Z7459,(R u1 Z200 1)⟩,⟨(R u22 Z1088 22),(R Z5039 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1989,(R Z5794 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z6908 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4550,Z7567,(R u65 Z440 65)⟩,⟨Z1304,Z5187,Z1304,Z1304⟩,⟨Z2146,(R Z5963 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3242 63),Z7025,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z704,Z4801,Z7710,Z704⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨(R (R Z2347 u111 111) u125 125),Z6603,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3613,(R Z7173 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z936,(R Z4922 u76 76),Z936,Z936⟩,⟨Z1809,(R Z5573 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2540 113),Z6792,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3866,(R Z7255 u82 82),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R Z7292 u82 82),(R u65 Z32 65)⟩,⟨Z976,(R Z4964 u76 76),Z976,Z976⟩,⟨(R u36 Z1834 36),Z5636,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2656,Z6821,Z2656,Z2656⟩⟩,⟨⟨(R Z294 u86 86),Z4366,(R Z7503 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1184 22),Z5067,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u36 Z2037 36),(R Z5816 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3012,(R Z6949 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4672,Z7608,(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z5234 u90 90),Z1394,Z1394⟩,⟨Z2182,(R Z6103 u82 82),Z2182,Z2182⟩,⟨Z3327,Z7073,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),Z4853,Z7755,(R u15 Z726 15)⟩,⟨Z1529,(R Z5477 u102 102),Z1529,Z1529⟩,⟨Z2368,Z6721,Z2368,Z2368⟩,⟨Z3684,(R Z7200 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u76 76),(R Z7399 u88 88),Z88⟩,⟨Z1004,(R Z4989 u76 76),Z1004,Z1004⟩,⟨(R Z1919 u102 102),(R Z5721 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u22 Z2769 22),Z6849,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4414 u90 90),(R Z7527 u88 88),(R u79 Z344 79)⟩,⟨Z1200,(R Z5113 u90 90),Z1200,Z1200⟩,⟨Z2066,Z5835,Z2066,Z2066⟩,⟨(R u63 Z3125 63),(R Z6979 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4732,Z7643,(R u44 Z580 44)⟩,⟨Z1410,Z5266,Z1410,Z1410⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6227 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3460,Z7096,Z3460,Z3460⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4882,Z7819,(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1628 u64 64),(R Z5518 u90 90),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2399 u102 102),(R (R Z6750 u82 82) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3758,(R Z7218 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4168,Z7433,(R u36 Z159 36)⟩,⟨(R Z1074 u86 86),(R (R Z5025 u76 76) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1938,Z5746,Z1938,Z1938⟩,⟨Z2875,Z6894,Z2875,Z2875⟩⟩,⟨⟨(R Z400 u88 88),Z4504,(R Z7550 u88 88),(R Z400 u88 88)⟩,⟨Z1292,Z5167,Z1292,Z1292⟩,⟨Z2134,Z5859,Z2134,Z2134⟩,⟨(R u128 Z3217 128),Z7001,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u79 Z660 79),Z4772,Z7691,(R u79 Z660 79)⟩,⟨Z1469,Z5296,Z1469,Z1469⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6535,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3563,Z7131,Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4904 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,(R (R Z5555 u90 90) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2527 113),Z6772,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3831,(R Z7239 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4248,Z7472,(R u65 Z225 65)⟩,⟨(R u22 Z1092 22),(R Z5043 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2002,(R Z5799 u102 102),Z2002,Z2002⟩,⟨Z2965,(R (R Z6914 u82 82) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4600 u102 102),(R Z7575 u116 116),(R u65 Z449 65)⟩,⟨Z1308,(R Z5208 u90 90),Z1308,Z1308⟩,⟨(R u44 Z2150 44),Z5995,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7033,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨Z708,Z4810,Z7717,Z708⟩,⟨Z1504,(R Z5420 u90 90),Z1504,Z1504⟩,⟨Z2351,Z6631,Z2351,Z2351⟩,⟨Z3617,(R Z7177 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z949,(R (R Z4928 u76 76) u102 102),Z949,Z949⟩,⟨(R Z1815 u100 100),(R Z5582 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6796 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3875,(R Z7264 u82 82),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R Z7275 u82 82) u116 116),(R u65 Z20 65)⟩,⟨Z961,(R Z4933 u76 76),Z961,Z961⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5599 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2550 49),(R Z6804 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4322,(R Z7489 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1101 22),(R Z5050 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2025 u111 111),(R Z5804 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2986,Z6934,Z2986,Z2986⟩⟩,⟨⟨Z471,(R Z4612 u102 102),Z7587,Z471⟩,⟨Z1363,Z5215,Z1363,Z1363⟩,⟨Z2155,(R Z6019 u116 116),Z2155,Z2155⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z7040 u82 82),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z713,(R (R Z4817 u90 90) u102 102),(R Z7731 u116 116),Z713⟩,⟨Z1510,Z5440,Z1510,Z1510⟩,⟨Z2357,(R Z6663 u116 116),Z2357,Z2357⟩,⟨Z3635,(R Z7186 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u76 76),(R Z7313 u88 88),(R u1 Z40 1)⟩,⟨Z981,(R (R Z4972 u76 76) u90 90),Z981,Z981⟩,⟨Z1873,Z5652,Z1873,Z1873⟩,⟨Z2700,Z6829,Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4380 u90 90),(R Z7511 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1189,Z5072,Z1189,Z1189⟩,⟨(R u36 Z2042 36),Z5823,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3017 u90 90),(R Z6955 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4692,Z7617,(R (R Z511 u76 76) u90 90)⟩,⟨Z1399,Z5245,Z1399,Z1399⟩,⟨Z2187,Z6155,Z2187,Z2187⟩,⟨Z3397,(R Z7084 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R Z4868 u102 102),(R Z7766 u116 116),(R u15 Z732 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5492,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2377,Z6729,Z2377,Z2377⟩,⟨Z3704,(R (R Z7206 u82 82) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4112 u76 76),(R (R Z7408 u88 88) u116 116),(R u65 Z117 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5004 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1927,Z5728,Z1927,Z1927⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6871 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z376,Z4448,(R Z7535 u88 88),Z376⟩,⟨Z1259,(R Z5129 u102 102),Z1259,Z1259⟩,⟨(R Z2080 u102 102),Z5843,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3177,Z6986,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4740 u76 76),Z7650,(R u15 Z621 15)⟩,⟨Z1425,(R Z5281 u102 102),Z1425,Z1425⟩,⟨(R u44 Z2249 44),(R Z6379 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3496,Z7101,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),Z4890,Z7842,(R u15 Z763 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5530 u90 90),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3763,(R (R Z7224 u82 82) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z179,Z4194,(R Z7441 u116 116),Z179⟩,⟨(R u22 Z1081 22),(R Z5030 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1944,Z5751,Z1944,Z1944⟩,⟨(R Z2884 u64 64),(R Z6901 u82 82),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4528,(R Z7556 u88 88),(R Z405 u88 88)⟩,⟨Z1297,Z5177,Z1297,Z1297⟩,⟨(R u44 Z2139 44),Z5865,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3222,Z7012,Z3222,Z3222⟩⟩,⟨⟨Z691,Z4778,Z7697,Z691⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨Z2317,Z6563,Z2317,Z2317⟩,⟨Z3575,Z7159,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4914 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5563 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),Z6781,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3849,(R Z7246 u82 82),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),(R Z7281 u82 82),(R u65 Z24 65)⟩,⟨Z969,(R (R Z4952 u76 76) u90 90),Z969,Z969⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5605,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2575 113),Z6812,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z256,Z4338,(R Z7494 u88 88),Z256⟩,⟨Z1154,(R Z5054 u76 76),Z1154,Z1154⟩,⟨Z2030,(R Z5808 u102 102),Z2030,Z2030⟩,⟨Z2991,Z6939,Z2991,Z2991⟩⟩,⟨⟨Z481,Z4628,(R Z7594 u116 116),Z481⟩,⟨Z1370,Z5221,Z1370,Z1370⟩,⟨Z2169,Z6043,Z2169,Z2169⟩,⟨(R u128 Z3316 128),(R Z7044 u82 82),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z717,(R Z4824 u90 90),Z7739,Z717⟩,⟨(R u22 Z1514 22),Z5456,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2361,(R Z6703 u116 116),Z2361,Z2361⟩,⟨Z3661,(R Z7191 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4068 u76 76) u90 90),(R Z7350 u116 116),(R u1 Z45 1)⟩,⟨Z985,(R (R Z4977 u76 76) u90 90),Z985,Z985⟩,⟨Z1894,Z5662,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6837,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4393 u90 90),(R Z7518 u88 88),(R u79 Z328 79)⟩,⟨(R u22 Z1193 22),(R Z5103 u90 90),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2046,Z5828,Z2046,Z2046⟩,⟨(R u44 Z3085 44),Z6959,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4710,Z7629,(R u79 Z550 79)⟩,⟨Z1403,(R Z5259 u102 102),Z1403,Z1403⟩,⟨Z2230,(R Z6195 u82 82),Z2230,Z2230⟩,⟨Z3418,(R Z7088 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z741 15),(R Z4872 u102 102),Z7792,(R u15 Z741 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5505,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2384,(R Z6734 u88 88),Z2384,Z2384⟩,⟨Z3738,(R (R Z7211 u82 82) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,Z7413,(R u65 Z128 65)⟩,⟨Z1063,(R Z5009 u76 76),Z1063,Z1063⟩,⟨Z1931,Z5735,Z1931,Z1931⟩,⟨(R u63 Z2814 63),(R Z6881 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z4468,(R Z7542 u88 88),Z380⟩,⟨(R Z1282 u90 90),Z5147,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2104,Z5850,Z2104,Z2104⟩,⟨(R Z3199 u64 64),Z6992,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4749 u76 76),(R Z7670 u116 116),(R u79 Z646 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5288,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6399 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3525,(R Z7115 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5538 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 Z2494 128),(R (R Z6761 u82 82) u116 116),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3773,(R Z7228 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4210,(R Z7450 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1085 22),(R Z5034 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1950,(R Z5791 u102 102),Z1950,Z1950⟩,⟨(R u49 Z2920 49),(R Z6905 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4542,(R (R Z7564 u88 88) u116 116),(R u1 Z426 1)⟩,⟨Z1301,Z5182,Z1301,Z1301⟩,⟨Z2143,Z5872,Z2143,Z2143⟩,⟨(R u63 Z3238 63),Z7018,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,Z4783,Z7703,Z697⟩,⟨(R (R Z1496 u95 95) u125 125),Z5306,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2343 u111 111),Z6587,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3593,(R Z7170 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z917,(R Z4918 u76 76),Z917,Z917⟩,⟨(R u36 Z1774 36),(R Z5568 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2536 113),Z6786,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3861,(R Z7250 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R Z7289 u82 82),(R u65 Z28 65)⟩,⟨Z973,(R Z4959 u76 76),Z973,Z973⟩,⟨(R u36 Z1831 36),(R Z5623 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2598 49),Z6818,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4358,(R Z7500 u88 88),(R u22 Z267 22)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5062,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2034,(R Z5812 u102 102),Z2034,Z2034⟩,⟨Z3002,(R Z6946 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z485,Z4660,Z7604,Z485⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5231 u90 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2179,Z6075,Z2179,Z2179⟩,⟨Z3324,(R Z7052 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z721,Z4846,Z7746,Z721⟩,⟨(R u22 Z1518 22),Z5461,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2365,Z6716,Z2365,Z2365⟩,⟨Z3672,(R Z7196 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4088 u76 76) u102 102),(R Z7385 u116 116),(R u65 Z66 65)⟩,⟨Z989,(R Z4984 u76 76),Z989,Z989⟩,⟨Z1912,(R Z5717 u102 102),Z1912,Z1912⟩,⟨(R u22 Z2762 22),Z6844,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4408 u90 90),(R Z7522 u88 88),(R u79 Z340 79)⟩,⟨(R u22 Z1197 22),(R Z5110 u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2050,Z5832,Z2050,Z2050⟩,⟨(R Z3093 u64 64),Z6972,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z557 79),Z4720,(R Z7640 u116 116),(R u79 Z557 79)⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z6211 u82 82),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3454,(R Z7093 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),Z4876,Z7813,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2393,Z6747,Z2393,Z2393⟩,⟨Z3746,(R Z7215 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z141,Z4146,Z7427,Z141⟩,⟨(R Z1070 u86 86),(R (R Z5022 u76 76) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,Z5740,Z1935,Z1935⟩,⟨Z2860,Z6888,Z2860,Z2860⟩⟩,⟨⟨Z392,Z4492,(R Z7546 u88 88),Z392⟩,⟨Z1289,(R Z5161 u102 102),Z1289,Z1289⟩,⟨Z2112,Z5855,Z2112,Z2112⟩,⟨(R u128 Z3214 128),(R Z6998 u116 116),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u79 Z657 79),Z4767,Z7688,(R u79 Z657 79)⟩,⟨(R Z1445 u76 76),Z5293,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6495,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3553,Z7122,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z788 79),Z4901,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5552 u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6765 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3827,(R Z7236 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4242,Z7460,(R u1 Z201 1)⟩,⟨(R u22 Z1089 22),(R Z5040 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1998,(R Z5796 u102 102),Z1998,Z1998⟩,⟨(R u113 Z2947 113),(R Z6909 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4552,Z7568,(R u65 Z441 65)⟩,⟨Z1305,Z5188,Z1305,Z1305⟩,⟨(R u44 Z2147 44),(R Z5975 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3244 63),Z7026,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z705,Z4802,Z7711,Z705⟩,⟨Z1501,Z5310,Z1501,Z1501⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨Z3614,(R (R Z7174 u82 82) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z940,(R (R Z4923 u76 76) u90 90),Z940,Z940⟩,⟨(R Z1812 u100 100),(R Z5577 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2541,(R Z6793 u88 88),Z2541,Z2541⟩,⟨Z3868,(R Z7256 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4036,(R Z7304 u116 116),(R u65 Z34 65)⟩,⟨Z977,(R Z4965 u76 76),Z977,Z977⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5639,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2664 36),Z6822,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4370 u90 90),(R Z7505 u88 88),(R Z295 u102 102)⟩,⟨(R u22 Z1185 22),Z5068,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R Z3013 u90 90),(R Z6950 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),Z4676,(R Z7609 u116 116),(R Z507 u76 76)⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨(R Z2183 u108 108),(R Z6115 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,Z7076,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4855,Z7757,(R u15 Z727 15)⟩,⟨Z1530,(R Z5478 u102 102),Z1530,Z1530⟩,⟨Z2369,Z6722,Z2369,Z2369⟩,⟨Z3686,(R (R Z7202 u82 82) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4104 u76 76),(R Z7400 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4990 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5722 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2773 22),(R Z6853 u116 116),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4415 u90 90),(R (R Z7528 u88 88) u116 116),(R u79 Z346 79)⟩,⟨Z1201,(R Z5114 u90 90),Z1201,Z1201⟩,⟨Z2076,Z5836,Z2076,Z2076⟩,⟨(R u63 Z3126 63),Z6980,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4734 u76 76),Z7644,(R u44 Z581 44)⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨(R u44 Z2245 44),Z6323,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3488,Z7097,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),Z4884,Z7822,(R u15 Z759 15)⟩,⟨(R Z1629 u64 64),(R Z5519 u90 90),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2400 u102 102),(R Z6751 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3759,(R Z7219 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4172,Z7434,(R u36 Z160 36)⟩,⟨(R u22 Z1077 22),(R (R Z5026 u76 76) u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1940,Z5747,Z1940,Z1940⟩,⟨Z2878,Z6895,Z2878,Z2878⟩⟩,⟨⟨Z401,Z4510,(R Z7551 u88 88),Z401⟩,⟨Z1293,Z5168,Z1293,Z1293⟩,⟨Z2135,Z5860,Z2135,Z2135⟩,⟨(R u128 Z3218 128),(R Z7006 u116 116),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨Z671,Z4773,Z7693,Z671⟩,⟨Z1470,Z5297,Z1470,Z1470⟩,⟨(R u44 Z2261 44),Z6539,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3564,Z7133,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4907 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1758,(R (R Z5556 u90 90) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2528 113),(R Z6776 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3832,(R Z7240 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4250,Z7478,(R u65 Z226 65)⟩,⟨(R u22 Z1093 22),(R Z5045 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2004,(R Z5800 u102 102),Z2004,Z2004⟩,⟨Z2977,(R Z6915 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),(R Z4604 u102 102),Z7576,(R u65 Z450 65)⟩,⟨Z1310,Z5210,Z1310,Z1310⟩,⟨(R u44 Z2151 44),Z5999,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7034 u116 116),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z709,Z4811,(R Z7727 u116 116),Z709⟩,⟨(R u22 Z1505 22),(R Z5424 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2352,Z6639,Z2352,Z2352⟩,⟨Z3618,(R Z7178 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z950,(R Z4929 u76 76),Z950,Z950⟩,⟨(R u36 Z1819 36),(R Z5583 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2546 49),(R Z6797 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3876,(R Z7268 u82 82),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29426 ok29426)
