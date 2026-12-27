import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s16599 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8855392024062220468288) (lf 90119) (lf 90119)) (node (lf 105565801365660) (lf 990893079265738800) (lf 105565801365660) (lf 105565801365660)) (lf 2039929) (lf 119856431841296)) (node (node (lf 6107389979) (lf 115455096930312) (lf 6107389979) (lf 6107389979)) (lf 120410953392339) (lf 3195139) (lf 16912449560)) (node (node (lf 126456052433063) (lf 105015306387506) (lf 126456052433063) (lf 126456052433063)) (lf 139103322218653) (lf 3244363) (lf 1008901980485435436)) (node (node (lf 135802102669479) (lf 103358119936012) (lf 135802102669479) (lf 135802102669479)) (lf 13429734148749317144620) (lf 14227767331) (lf 8265069182209072152622))) (node (node (node (lf 1140973579) (lf 123159530176596) (lf 1140973579) (lf 1140973579)) (node (lf 96718788228421268288241696) (lf 1062952873401057340) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846315739) (lf 85765396856856)) (node (node (lf 120957017759898) (lf 120952655151116) (lf 120957017759898) (lf 120957017759898)) (lf 51132995510293) (lf 3326229) (lf 1117024657037197336)) (node (node (lf 59926403964941) (lf 129757338239044) (lf 59926403964941) (lf 59926403964941)) (lf 6510321697) (lf 3318163) (lf 954865381221548076)) (node (node (lf 66524816023577) (lf 1062940778772611092) (lf 66524816023577) (lf 66524816023577)) (lf 16175194287) (lf 1116971880478343184) (lf 1135012667535654964))) (node (node (node (lf 10035244966473436856328) (lf 136355548954736) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 1892567) (lf 139105067180221) (lf 138546786959384)) (node (node (lf 1826971) (lf 122609103093780) (lf 1826971) (lf 1826971)) (lf 8120868889) (lf 3162411) (lf 1080949679992504348)) (node (node (lf 1071961176664227982) (lf 93461709930504) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7986815079) (lf 3244397) (lf 16107044908)) (node (node (lf 102816351084699) (lf 103358656905236) (lf 102816351084699) (lf 102816351084699)) (lf 1990771) (lf 1008885487811002384) (lf 1008923970718318644))) (node (node (node (lf 5838921751) (lf 122606687084582) (lf 5838921751) (lf 5838921751)) (lf 1958095) (lf 2023647) (lf 1116992771199516696)) (node (node (lf 6510092321) (lf 122606687420454) (lf 6510092321) (lf 6510092321)) (lf 68725718605909) (lf 3506491) (lf 119857237147676)) (node (node (lf 16241836211) (lf 103358119706636) (lf 16241836211) (lf 16241836211)) (lf 7181262891) (lf 3416479) (lf 1117012562409111596)) (node (node (lf 68723570860077) (lf 828755793683021866) (lf 68723570860077) (lf 68723570860077)) (lf 16913416404) (lf 1008885487811067920) (lf 8855301948771138011194)))) (node (node (node (node (lf 13745036271623) (lf 9298167925027583557696) (lf 13745036271623) (lf 13745036271623)) (node (lf 532543) (lf 120952453627952) (lf 532543) (lf 532543)) (lf 13872528070710259417144) (lf 138548129792016)) (node (node (lf 1286173) (lf 6375505932) (lf 1286173) (lf 1286173)) (lf 1089990970954121427) (lf 3293443) (lf 963886874261880856)) (node (node (lf 32438747504683) (lf 122607895085112) (lf 32438747504683) (lf 32438747504683)) (lf 1135030266232520860) (lf 3457359) (lf 100059182432300)) (node (node (lf 9076653869361651826838) (lf 129749620228108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 138554573168874) (lf 783705503086870544) (lf 1008906378532012084))) (node (node (node (lf 5301723147) (lf 119861129461846) (lf 5301723147) (lf 5301723147)) (lf 106115624304824) (lf 16846119099) (lf 1008892084880637976)) (node (node (lf 270351) (lf 129749620613132) (lf 270351) (lf 270351)) (lf 5839151127) (lf 3440925) (lf 864776894657429532)) (node (node (lf 59927477723149) (lf 122609640210514) (lf 59927477723149) (lf 59927477723149)) (lf 876645) (lf 3473761) (lf 954868679756480556)) (node (node (lf 16711688377) (lf 97859890708500) (lf 16711688377) (lf 16711688377)) (lf 16040911023) (lf 702640710196887568) (lf 14630469684))) (node (node (node (lf 5570453523) (lf 8855446074954330406990) (lf 5570453523) (lf 5570453523)) (lf 12175328519692063694914) (lf 139104127525053) (lf 1080959575597105176)) (node (node (lf 1826959) (lf 122610311200788) (lf 1826959) (lf 1826959)) (lf 67626206978075) (lf 3359023) (lf 7084387479601361141788)) (node (node (lf 35737416622097) (lf 101158828245000) (lf 35737416622097) (lf 35737416622097)) (lf 2023655) (lf 3408241) (lf 1080977167783411756)) (node (node (lf 9224227824150620029082) (lf 120952453627924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1990867) (lf 783705503489703952) (lf 8855301946572114755638))) (node (node (node (lf 1677910025) (lf 14965440520) (lf 1677910025) (lf 1677910025)) (lf 16175079631) (lf 1126035162746568894) (lf 954868679756480536)) (node (node (lf 12953329809) (lf 105014769516586) (lf 12953329809) (lf 12953329809)) (lf 53332555767837) (lf 3440961) (lf 138548935098396)) (node (node (lf 33538930286613) (lf 129749619998732) (lf 33538930286613) (lf 33538930286613)) (lf 15906726059) (lf 3539325) (lf 1117024657037197356)) (node (node (lf 68723839311925) (lf 93465468076074) (lf 68723839311925) (lf 68723839311925)) (lf 7986896951) (lf 9150404794865009737744) (lf 136351925076026)))) (node (node (node (node (lf 2885787659) (lf 117661569302606) (lf 2885787659) (lf 2885787659)) (node (lf 1581247) (lf 129749620686896) (lf 1581247) (lf 1581247)) (lf 8389615707) (lf 9150539902853831098384)) (node (node (lf 51131384569877) (lf 14965669900) (lf 51131384569877) (lf 51131384569877)) (lf 1744981) (lf 3326217) (lf 1117009263874179096)) (node (node (lf 128655344124075) (lf 1004418178241675324) (lf 128655344124075) (lf 128655344124075)) (lf 778331) (lf 3227987) (lf 123151745187884)) (node (node (lf 31339772813337) (lf 101162049536012) (lf 31339772813337) (lf 31339772813337)) (lf 1957999) (lf 864770297587499024) (lf 954865381221548084))) (node (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 565315) (lf 14020102025499227553852) (lf 100059182366744)) (node (node (lf 1319067) (lf 12818186260) (lf 1319067) (lf 1319067)) (lf 6510272597) (lf 3408159) (lf 1116978477548273692)) (node (node (lf 91277957943850287122169870) (lf 3221323784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1925351) (lf 3162467) (lf 1080969471201902636)) (node (node (lf 94902964506261946789871642) (lf 111055640854548) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 62129856913457) (lf 9150287701274697891856) (lf 16912449588))) (node (node (node (lf 46732801155093) (lf 8855446078252865290324) (lf 46732801155093) (lf 46732801155093)) (lf 128657491869899) (lf 1007711) (lf 117653515960344)) (node (node (lf 2214830097) (lf 122606686961702) (lf 2214830097) (lf 2214830097)) (lf 8191345281055680184474) (lf 3391797) (lf 105563585773596)) (node (node (lf 62126769446957) (lf 129749620228104) (lf 62126769446957) (lf 62126769446957)) (lf 13282196226605860044900) (lf 3539313) (lf 1080980466318344236)) (node (node (lf 35738222026805) (lf 1062970465587003412) (lf 35738222026805) (lf 35738222026805)) (lf 16309182643) (lf 8264925050528321617936) (lf 131953610063926))) (node (node (node (lf 3825410069) (lf 14965669896) (lf 3825410069) (lf 3825410069)) (lf 131956429406352) (lf 8658067521) (lf 1135012667535654936)) (node (node (lf 319523) (lf 105015708942384) (lf 319523) (lf 319523)) (lf 123709890978005) (lf 3547567) (lf 9150666010240467468316)) (node (node (lf 1387141674337476628) (lf 1062940778772611084) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15772246187) (lf 3473791) (lf 954858784151732270)) (node (node (lf 33538661785629) (lf 846770192997908522) (lf 33538661785629) (lf 33538661785629)) (lf 16712130775) (lf 7822284257551779889168) (lf 113262583201856)))) (node (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581121) (lf 1062950674377506872) (lf 1581121) (lf 1581121)) (lf 16980599027) (lf 9150593946049359642640)) (node (node (lf 85837127663781805736280084) (lf 6375899148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734814781461) (lf 3375377) (lf 1080983764853276696)) (node (node (lf 26941055131661) (lf 120952655151172) (lf 26941055131661) (lf 26941055131661)) (lf 1827035) (lf 3359067) (lf 1008906378532012076)) (node (node (lf 66524279136281) (lf 1062952873400696844) (lf 66524279136281) (lf 66524279136281)) (lf 7449960495) (lf 963849490866044944) (lf 963875879145439284))) (node (node (node (lf 26939175854089) (lf 138553095848026) (lf 26939175854089) (lf 26939175854089)) (lf 178127595151426) (lf 16980599021) (lf 117653515894808)) (node (node (lf 1826977) (lf 122608163454996) (lf 1826977) (lf 1826977)) (lf 6510272537) (lf 3522847) (lf 837755296490618908)) (node (node (lf 131403384971407) (lf 3221389320) (lf 131403384971407) (lf 131403384971407)) (lf 7315726437) (lf 3211625) (lf 14227767340)) (node (node (lf 103916399648939) (lf 846777889042399252) (lf 103916399648939) (lf 103916399648939)) (lf 13577380161132323242032) (lf 9664036880) (lf 1008919572671742004))) (node (node (node (lf 1237015) (lf 9298240000213807661152) (lf 1237015) (lf 1237015)) (lf 12322920488879339945998) (lf 2056431) (lf 864791188308672536)) (node (node (lf 4362346521) (lf 122606687125542) (lf 4362346521) (lf 4362346521)) (lf 1810525) (lf 3424567) (lf 9298023790048298139676)) (node (node (lf 32439284441139) (lf 91262015406092) (lf 32439284441139) (lf 32439284441139)) (lf 1925227) (lf 3187075) (lf 1117010363385823276)) (node (node (lf 33539064504365) (lf 91264028901414) (lf 33539064504365) (lf 33539064504365)) (lf 16980582613) (lf 819734300642934800) (lf 9150666024534118629430))) (node (node (node (lf 3959660571) (lf 122608163454984) (lf 3959660571) (lf 3959660571)) (lf 63228026216531) (lf 8657969249) (lf 14630469656)) (node (node (lf 10847144907794593103878) (lf 122609103093808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 121510733455517) (lf 3260741) (lf 864786790262095916)) (node (node (lf 93696104730989123407757334) (lf 93463052107788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68727060930661) (lf 105557613084696) (lf 113261375242286)) (node (node (lf 106115557187741) (lf 1062947375842476080) (lf 106115557187741) (lf 106115557187741)) (lf 16577781975) (lf 9150449830861283524624) (lf 123158187999296))))) (node (node (node (node (node (lf 155655) (lf 8265105220901695832128) (lf 155655) (lf 155655)) (node (lf 138551351550138) (lf 1062950674377408560) (lf 138551351550138) (lf 138551351550138)) (lf 8121147497) (lf 123154966773776)) (node (node (lf 12550643867) (lf 122609640030216) (lf 12550643867) (lf 12550643867)) (lf 133605092925651) (lf 3219847) (lf 954876376337989656)) (node (node (lf 1515687) (lf 122607492431922) (lf 1515687) (lf 1515687)) (lf 139103053717661) (lf 3359055) (lf 1080959575597105196)) (node (node (lf 135801968418983) (lf 4563795980) (lf 135801968418983) (lf 135801968418983)) (lf 13429788191944845590572) (lf 14227767363) (lf 864791188308672564))) (node (node (node (lf 1140973575) (lf 131955623329876) (lf 1140973575) (lf 1140973575)) (node (lf 96718788228421268288176160) (lf 990907372917112900) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16846315707) (lf 819740897712504856)) (node (node (lf 990895282853224602) (lf 122610311200780) (lf 990895282853224602) (lf 990895282853224602)) (lf 14832804051) (lf 3424537) (lf 783712100156801052)) (node (node (lf 33538393350157) (lf 990902975072010314) (lf 33538393350157) (lf 33538393350157)) (lf 12987084341976450695200) (lf 3375457) (lf 1008908577555300396)) (node (node (lf 12953526455) (lf 93461709930516) (lf 12953526455) (lf 12953526455)) (lf 16040943823) (lf 1134986279256260624) (lf 13825065012))) (node (node (node (lf 10738606222) (lf 138554572243056) (lf 10738606222) (lf 10738606222)) (lf 15436792014) (lf 16980484317) (lf 95661001654296)) (node (node (lf 1237135) (lf 115455096930324) (lf 1237135) (lf 1237135)) (lf 8120967193) (lf 3244331) (lf 1134992876326256668)) (node (node (lf 35737416622125) (lf 828755793682972680) (lf 35737416622125) (lf 35737416622125)) (lf 7047274535) (lf 3342701) (lf 16643981356)) (node (node (lf 138001260109979) (lf 103361072824340) (lf 138001260109979) (lf 138001260109979)) (lf 7718199347) (lf 1080943082922672144) (lf 1080987063388209204))) (node (node (node (lf 14429905047) (lf 122610311200831) (lf 14429905047) (lf 14429905047)) (lf 1843407) (lf 2023615) (lf 864793387331960856)) (node (node (lf 10805813393) (lf 1062954526560845862) (lf 10805813393) (lf 10805813393)) (lf 51133398294557) (lf 3350935) (lf 123155772080156)) (node (node (lf 16241868979) (lf 4563566604) (lf 16241868979) (lf 16241868979)) (lf 16040960235) (lf 3441021) (lf 1080987063388209196)) (node (node (lf 68723570860061) (lf 846770192460939306) (lf 68723570860061) (lf 68723570860061)) (lf 16913465556) (lf 1080943082922737680) (lf 9298023806540972556346)))) (node (node (node (node (lf 145136608681990) (lf 9150666030031676768320) (lf 145136608681990) (lf 145136608681990)) (node (lf 516155) (lf 6979878960) (lf 516155) (lf 516155)) (lf 16712130745) (lf 8265069165716397735952)) (node (node (lf 18143888187405) (lf 14965440524) (lf 18143888187405) (lf 18143888187405)) (lf 133055269994707) (lf 3178761) (lf 981901273039798296)) (node (node (lf 90068884532266470469812234) (lf 105015977476156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1135030266232471708) (lf 3490127) (lf 102258474123308)) (node (node (lf 9076653868811560468630) (lf 846774590507466764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16108069098) (lf 79168327057424) (lf 1080963973643681844))) (node (node (node (lf 5301723143) (lf 123159664394326) (lf 5301723143) (lf 5301723143)) (lf 869299194305118368) (lf 2072701) (lf 1080949679992307736)) (node (node (lf 221207) (lf 105014500835348) (lf 221207) (lf 221207)) (lf 16577650899) (lf 3490077) (lf 10469343260)) (node (node (lf 11068532865974057410602) (lf 122610311299164) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 827459) (lf 3490145) (lf 963875879145439276)) (node (node (lf 136352328261814) (lf 101158828245012) (lf 136352328261814) (lf 136352328261814)) (lf 16040714415) (lf 7084252365015470014480) (lf 15033172020))) (node (node (node (lf 29139004465171) (lf 9150666037728258162766) (lf 29139004465171) (lf 29139004465171)) (lf 12175256455500754599946) (lf 1139548160517701820) (lf 100059182432280)) (node (node (lf 8191210140627507527822) (lf 14966128660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 104576584825608357357961242) (lf 3457327) (lf 102265050841116)) (node (node (lf 62126769446959) (lf 103358119936008) (lf 62126769446959) (lf 62126769446959)) (lf 16577781927) (lf 3457393) (lf 1117005965339246636)) (node (node (lf 9224227824150619963546) (lf 129749620391956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990835) (lf 7084333429808762830864) (lf 9150449851752004452406))) (node (node (node (lf 18143619751945) (lf 105014500835336) (lf 18143619751945) (lf 18143619751945)) (lf 1974497) (lf 8658067577) (lf 1008911876090232856)) (node (node (lf 15100813457) (lf 1004423674591936554) (lf 15100813457) (lf 15100813457)) (lf 68725987057693) (lf 3473729) (lf 8043735265026314502172)) (node (node (lf 11363464596172608782356) (lf 765703198936973324) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040943819) (lf 3359103) (lf 1135039055815114796)) (node (node (lf 35738221912093) (lf 1062942977795948586) (lf 35738221912093) (lf 35738221912093)) (lf 7986667575) (lf 8264979093723850162192) (lf 8855392020763685584954)))) (node (node (node (node (lf 5033271307) (lf 119860592590926) (lf 5033271307) (lf 5033271307)) (node (lf 1564859) (lf 846777889579302968) (lf 1564859) (lf 1564859)) (lf 8389615675) (lf 9150548910053085855760)) (node (node (lf 51131384569869) (lf 122607492284428) (lf 51131384569869) (lf 51131384569869)) (lf 6241820755) (lf 3195149) (lf 1008923970718318616)) (node (node (lf 15704899755) (lf 105015977771068) (lf 15704899755) (lf 15704899755)) (lf 778327) (lf 3277139) (lf 131948911951916)) (node (node (lf 66524279136309) (lf 1062950674377408524) (lf 66524279136309) (lf 66524279136309)) (lf 7584211023) (lf 9663873040) (lf 1135009369000722484))) (node (node (node (lf 13892968591) (lf 123159932829786) (lf 13892968591) (lf 13892968591)) (lf 614467) (lf 14020102025499227422780) (lf 105557411594264)) (node (node (lf 1319063) (lf 6375735316) (lf 1319063) (lf 1319063)) (lf 8120885333) (lf 3440927) (lf 1134992876326191132)) (node (node (lf 91277957943850287122137102) (lf 101158827950088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1990887) (lf 3228003) (lf 1116998268757737516)) (node (node (lf 94905178124558541550665770) (lf 120952453464084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 62129722695729) (lf 783705503087034384) (lf 954876376337989684))) (node (node (node (lf 46732801187861) (lf 9150593983432754987092) (lf 46732801187861) (lf 46732801187861)) (lf 15705161931) (lf 909407) (lf 123151745187864)) (node (node (lf 4362346525) (lf 860285396503117862) (lf 4362346525) (lf 4362346525)) (lf 9224371956933029675162) (lf 3424565) (lf 7822284264148849655836)) (node (node (lf 62125695672337) (lf 846777889042399240) (lf 62125695672337) (lf 62125695672337)) (lf 1621357445551800420) (lf 3252619) (lf 1117009263874179116)) (node (node (lf 35738222026797) (lf 129749620686868) (lf 35738222026797) (lf 35738222026797)) (lf 16980582643) (lf 8855220860888101011472) (lf 136351656640566))) (node (node (node (lf 3825410057) (lf 122607492284424) (lf 3825410057) (lf 3825410057)) (lf 1728595) (lf 8658034801) (lf 13825064984)) (node (node (lf 352291) (lf 105015977410608) (lf 352291) (lf 352291)) (lf 139103322218715) (lf 3178821) (lf 95661001654316)) (node (node (lf 1499191) (lf 93461709930508) (lf 1499191) (lf 1499191)) (lf 9224444023324234301610) (lf 3506559) (lf 7084387489496965791790)) (node (node (lf 68723570810925) (lf 846770195413827626) (lf 68723570810925) (lf 68723570810925)) (lf 16712130743) (lf 7896071233846752313360) (lf 116561118134336)))) (node (node (node (node (lf 1206980094371930122) (lf 138552290541646) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35738222010417) (lf 1062950674377801784) (lf 35738222010417) (lf 35738222010417)) (lf 16980599019) (lf 9298167898639304491024)) (node (node (lf 85837127663781805736280076) (lf 14965833740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6241820741) (lf 3457297) (lf 1080987063388209176)) (node (node (lf 59926672416811) (lf 122610311200836) (lf 59926672416811) (lf 59926672416811)) (lf 1827031) (lf 3391835) (lf 1080963973643681836)) (node (node (lf 35737953542169) (lf 129749620391948) (lf 35737953542169) (lf 35737953542169)) (lf 7449731119) (lf 981863889643962384) (lf 1008911876090232884))) (node (node (node (lf 26939175837705) (lf 131956428636256) (lf 26939175837705) (lf 26939175837705)) (lf 1459221260487139394) (lf 16980599005) (lf 123151745122328)) (node (node (lf 1269911) (lf 6375899156) (lf 1269911) (lf 1269911)) (lf 8120885273) (lf 3162407) (lf 864776894657495068)) (node (node (lf 855780147877691534) (lf 103358119706632) (lf 855780147877691534) (lf 855780147877691534)) (lf 7047258181) (lf 3309929) (lf 14362001452)) (node (node (lf 138001394393267) (lf 101159633616916) (lf 138001394393267) (lf 138001394393267)) (lf 13577380161132323209264) (lf 954842291477250064) (lf 963886874261880884))) (node (node (node (lf 3691192343) (lf 9298276037806919712880) (lf 3691192343) (lf 3691192343)) (lf 1504262754990153742) (lf 2056415) (lf 12214255640)) (node (node (lf 6509830169) (lf 1004418176765280294) (lf 6509830169) (lf 6509830169)) (lf 53332555817045) (lf 3522871) (lf 113260167282716)) (node (node (lf 133603213631667) (lf 93461307097100) (lf 133603213631667) (lf 133603213631667)) (lf 7315742795) (lf 3219847) (lf 1135024762163740716)) (node (node (lf 33539064504349) (lf 91266444820518) (lf 33539064504349) (lf 33539064504349)) (lf 138555110080724) (lf 864770297587728400) (lf 105565599039546))) (node (node (node (lf 6107144219) (lf 6375899144) (lf 6107144219) (lf 6107144219)) (lf 102157552558725185994768402) (lf 8657969217) (lf 15033171992)) (node (node (lf 10847144912192639614982) (lf 122609640030256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 139103053766813) (lf 3293509) (lf 11677319212)) (node (node (lf 101717107957927) (lf 93465468026892) (lf 101717107957927) (lf 101717107957927)) (lf 62129722662957) (lf 116553869975576) (lf 123156980039726)) (node (node (lf 139101174472891) (lf 846777889042399280) (lf 139101174472891) (lf 139101174472891)) (lf 16577781943) (lf 9298023783451228373008) (lf 131954281152576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 8855446067257749012544) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 138551150198940) (lf 990895278289027120) (lf 138551150198940) (lf 138551150198940)) (lf 8658034793) (lf 131951059927056)) (node (node (lf 14698127515) (lf 122610311200776) (lf 14698127515) (lf 14698127515)) (lf 133605361361107) (lf 3227907) (lf 1008919572671741976)) (node (node (lf 1507494) (lf 1004418177570586674) (lf 1507494) (lf 1507494)) (lf 1135030266232520916) (lf 3408207) (lf 1116988373152940076)) (node (node (lf 9076653869361651925158) (lf 120952453464076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 139104396091627) (lf 702640708586242064) (lf 12214255668))) (node (node (node (lf 3154255887) (lf 136353669906516) (lf 3154255887) (lf 3154255887)) (node (lf 96718788228421268019740704) (lf 1062964968028782660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846250203) (lf 864776894657298456)) (node (node (lf 120958896808090) (lf 6980100108) (lf 120958896808090) (lf 120958896808090)) (lf 14765695186) (lf 3375389) (lf 85765396987932)) (node (node (lf 59927477755949) (lf 1004423676739420234) (lf 59927477755949) (lf 59927477755949)) (lf 123709958095008) (lf 3408225) (lf 1116994970222805036)) (node (node (lf 136902151184567) (lf 828755793682972692) (lf 136902151184567) (lf 136902151184567)) (lf 16040943791) (lf 702640709660016656) (lf 14227767348))) (node (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 1663051) (lf 16980484285) (lf 864786790262095896)) (node (node (lf 1826967) (lf 122609640030228) (lf 1826967) (lf 1826967)) (lf 1549291054145634328) (lf 3309867) (lf 7084369465202851627036)) (node (node (lf 26941189365777) (lf 846770192460890120) (lf 26941189365777) (lf 26941189365777)) (lf 1958119) (lf 3285391) (lf 16912449580)) (node (node (lf 7010609527555859234970) (lf 1062952873400696852) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2023667) (lf 1116971880478507024) (lf 105565330604086))) (node (node (node (lf 14362787991) (lf 6375440392) (lf 14362787991) (lf 14362787991)) (lf 1974479) (lf 1958111) (lf 12482723864)) (node (node (lf 12953329821) (lf 1062972118746890278) (lf 12953329821) (lf 12953329821)) (lf 68725718605853) (lf 3375425) (lf 131951865233436)) (node (node (lf 31339638579221) (lf 120952453234700) (lf 31339638579221) (lf 31339638579221)) (lf 16846266603) (lf 3473789) (lf 1117015860944044076)) (node (node (lf 35738221977645) (lf 93463052156970) (lf 35738221977645) (lf 35738221977645)) (lf 8121147507) (lf 7084369458605781860368) (lf 116560715481146)))) (node (node (node (node (lf 145137145552902) (lf 9298239982621621616704) (lf 145137145552902) (lf 145137145552902)) (node (lf 516151) (lf 129749620391984) (lf 516151) (lf 516151)) (lf 16712122552) (lf 9150512881256066826256)) (node (node (lf 33537050976269) (lf 105014500835340) (lf 33537050976269) (lf 33537050976269)) (lf 133055538430163) (lf 3211529) (lf 1008922871206674456)) (node (node (lf 129205167055019) (lf 122608163520572) (lf 129205167055019) (lf 129205167055019)) (lf 1826911) (lf 3539279) (lf 426028)) (node (node (lf 1515577) (lf 846777889042399244) (lf 1515577) (lf 1515577)) (lf 16913375466) (lf 819734300642705424) (lf 1116992771199516724))) (node (node (node (lf 5301985295) (lf 131955757547606) (lf 5301985295) (lf 5301985295)) (lf 106115624304800) (lf 68727732019293) (lf 95660598984728)) (node (node (lf 221199) (lf 122606686879764) (lf 221199) (lf 221199)) (lf 16577650839) (lf 3522845) (lf 1008892084880769052)) (node (node (lf 1433647) (lf 1342275592) (lf 1433647) (lf 1433647)) (lf 876647) (lf 3514795) (lf 981890277923356716)) (node (node (lf 1531963) (lf 103358119936020) (lf 1531963) (lf 1531963)) (lf 8855513644349823500462) (lf 85771570872336) (lf 16107044916))) (node (node (node (lf 29139004497941) (lf 8265105231896812109908) (lf 29139004497941) (lf 29139004497941)) (lf 12175328513094792527882) (lf 1007735) (lf 105557411659800)) (node (node (lf 1318945) (lf 129757338238996) (lf 1318945) (lf 1318945)) (lf 121510733439179) (lf 3506479) (lf 8264979100320919928860)) (node (node (lf 62125695688721) (lf 4563795976) (lf 62125695688721) (lf 62125695688721)) (lf 1892519) (lf 3482023) (lf 963886874261880876)) (node (node (lf 9224227823600260169882) (lf 990907372917112852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577880243) (lf 95667175669776) (lf 116560447045686))) (node (node (node (lf 31337759285257) (lf 122606686879752) (lf 31337759285257) (lf 31337759285257)) (lf 1843345) (lf 8658067569) (lf 1080969471201902616)) (node (node (lf 15101075617) (lf 105015306240048) (lf 15101075617) (lf 15101075617)) (lf 68725718556701) (lf 3506497) (lf 8855392004271011168284)) (node (node (lf 1387141674337476658) (lf 91262686642188) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 16040943787) (lf 3383707) (lf 1135043453861691436)) (node (node (lf 68723839311917) (lf 6936777505910978658346) (lf 68723839311917) (lf 68723839311917)) (lf 16712130803) (lf 9150422809263519252496) (lf 8855446063959214129210)))) (node (node (node (node (lf 5033385995) (lf 123159127523406) (lf 5033385995) (lf 5033385995)) (node (lf 1564855) (lf 8707709980683172020280) (lf 1564855) (lf 1564855)) (lf 8255332443) (lf 9150566924451595370512)) (node (node (lf 85835946946058649289785356) (lf 105015977410572) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 5704933445) (lf 3244301) (lf 1080981565829988376)) (node (node (lf 15704998059) (lf 122609103093828) (lf 15704998059) (lf 15704998059)) (lf 778319) (lf 3178841) (lf 864791188308672556)) (node (node (lf 35737953558553) (lf 103358656905228) (lf 35737953558553) (lf 35737953558553)) (lf 7584210991) (lf 927820693310210064) (lf 12885426228))) (node (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 680003) (lf 114852675792889672121417788) (lf 360472)) (node (node (lf 1319055) (lf 14965669908) (lf 1319055) (lf 1319055)) (lf 5839167513) (lf 3473695) (lf 7084333436405832597532)) (node (node (lf 96218744414351) (lf 103358119641096) (lf 96218744414351) (lf 96218744414351)) (lf 1990891) (lf 3309923) (lf 1135012667535654956)) (node (node (lf 94905178124558541550665754) (lf 6979715092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 70926084153393) (lf 79168327221264) (lf 963883575726948404))) (node (node (node (lf 10182981046451145187346) (lf 9150593984532266614870) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 128657491869899) (lf 115457138689183988937637950) (lf 131948911951896)) (node (node (lf 6509830173) (lf 1004400584578973734) (lf 6509830173) (lf 6509830173)) (lf 9224371956933029609626) (lf 3359031) (lf 8265006121918684200988)) (node (node (lf 62126769446929) (lf 1062950674377408520) (lf 62126769446929) (lf 62126769446929)) (lf 1621361843598311524) (lf 3424633) (lf 1008923970718318636)) (node (node (lf 35738222026781) (lf 765703199339659302) (lf 35738222026781) (lf 35738222026781)) (lf 16712098005) (lf 9150368766067990708240) (lf 8855392018564662329398))) (node (node (node (lf 84626873552489231146975240) (lf 122607894986760) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 50033618231379) (lf 8658034785) (lf 14227767320)) (node (node (lf 417827) (lf 12818350128) (lf 417827) (lf 417827)) (lf 123709890977949) (lf 3195205) (lf 819750793317302316)) (node (node (lf 93694038668630720082395158) (lf 828755793682972684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1941613) (lf 3539327) (lf 105564793733166)) (node (node (lf 68723570810909) (lf 8707709972986590625834) (lf 68723570810909) (lf 68723570810909)) (lf 16577880279) (lf 8265006115321614434320) (lf 117660629778496)))) (node (node (node (node (lf 1206988891270258698) (lf 117661971955796) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 96716463925156082222497824) (lf 103361072889916) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16980599003) (lf 9150666003643397701648)) (node (node (lf 85837127663781805736230924) (lf 115455096930316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 6241820693) (lf 3490065) (lf 1117015860944044056)) (node (node (lf 33538124898317) (lf 14966128708) (lf 33538124898317) (lf 33538124898317)) (lf 1827023) (lf 3539291) (lf 1116992771199516716)) (node (node (lf 66524816023605) (lf 129749620686860) (lf 66524816023605) (lf 66524816023605)) (lf 16175194347) (lf 1008885487810838544) (lf 1080969471201902644))) (node (node (node (lf 10035244966473436872716) (lf 136354475212896) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 1459221260487139394) (lf 16980598973) (lf 131948911886360)) (node (node (lf 1269903) (lf 14965833748) (lf 1269903) (lf 1269903)) (lf 8120967253) (lf 3227943) (lf 10469408796)) (node (node (lf 1071961176664260774) (lf 129749619998728) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315693637) (lf 3342697) (lf 14630469676)) (node (node (lf 103916399583387) (lf 945857082320945172) (lf 103916399583387) (lf 103916399583387)) (lf 16175194349) (lf 963849490866208784) (lf 981901273039798324))) (node (node (node (lf 3691175955) (lf 14965792776) (lf 3691175955) (lf 3691175955)) (lf 1695947) (lf 2056383) (lf 1008906378532012056)) (node (node (lf 4362346513) (lf 1004423674323501094) (lf 4362346513) (lf 4362346513)) (lf 68725987057755) (lf 3359035) (lf 116558702215196)) (node (node (lf 12483739827) (lf 3221389324) (lf 12483739827) (lf 12483739827)) (lf 7315742763) (lf 3375485) (lf 1008926169741606956)) (node (node (lf 68723570860085) (lf 1062940778772693030) (lf 68723570860085) (lf 68723570860085)) (lf 16913465586) (lf 9664102416) (lf 7822284280641524072506))) (node (node (node (lf 6107127827) (lf 14965833736) (lf 6107127827) (lf 6107127827)) (lf 102158438002440724053245970) (lf 8657838145) (lf 16107044888)) (node (node (lf 12282355879) (lf 120959097602096) (lf 12282355879) (lf 12282355879)) (lf 139103322218709) (lf 3342661) (lf 954858784151683116)) (node (node (lf 101717107957911) (lf 1062942977795899404) (lf 101717107957911) (lf 101717107957911)) (lf 68727060930605) (lf 12885426211) (lf 131953073193006)) (node (node (lf 139100906021021) (lf 101159633616944) (lf 139100906021021) (lf 139100906021021)) (lf 16577650871) (lf 116557896908816) (lf 136352327729216))))) (node (node (node (node (node (lf 2617319431) (lf 9150593972437638709312) (lf 2617319431) (lf 2617319431)) (node (lf 138551351550108) (lf 1062952873400696880) (lf 138551351550108) (lf 138551351550108)) (lf 8121032761) (lf 136349106503696)) (node (node (lf 14698373275) (lf 14966128648) (lf 14698373275) (lf 14698373275)) (lf 133605361377491) (lf 3285391) (lf 1080977167783411736)) (node (node (lf 1400875) (lf 1004423675128807474) (lf 1400875) (lf 1400875)) (lf 1008927827197329564) (lf 3440975) (lf 1135002771930857516)) (node (node (lf 9076653869361651925142) (lf 6979715084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 138554573168874) (lf 79167790186512) (lf 963870381587218484))) (node (node (node (lf 5301739535) (lf 138552693194836) (lf 5301739535) (lf 5301739535)) (lf 869299194305118368) (lf 16846250171) (lf 10469212184)) (node (node (lf 120958896832669) (lf 14966128652) (lf 120958896832669) (lf 120958896832669)) (lf 1761367) (lf 3391773) (lf 837755296490553372)) (node (node (lf 59926672416781) (lf 1004423677276291154) (lf 59926672416781) (lf 59926672416781)) (lf 843877) (lf 3440993) (lf 12885426220)) (node (node (lf 16711622839) (lf 846770192460890132) (lf 16711622839) (lf 16711622839)) (lf 16040911055) (lf 6420169578360718196752) (lf 14362001460))) (node (node (node (lf 5570207763) (lf 8855392031758801862734) (lf 5570207763) (lf 5570207763)) (lf 58829979639883) (lf 16980353213) (lf 11677319192)) (node (node (lf 1564815) (lf 120952655151124) (lf 1564815) (lf 1564815)) (lf 51133398278219) (lf 3391789) (lf 100066027552796)) (node (node (lf 62125695688749) (lf 97859890708488) (lf 62125695688749) (lf 62125695688749)) (lf 16040911015) (lf 3375473) (lf 1008919572671741996)) (node (node (lf 9224227824150620029098) (lf 115454224400404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056435) (lf 1134986279256424464) (lf 8265006136212335362102))) (node (node (node (lf 13745439023113) (lf 14965374984) (lf 13745439023113) (lf 13745439023113)) (lf 1695889) (lf 1958079) (lf 12885426200)) (node (node (lf 15100813469) (lf 860290894329774122) (lf 15100813469) (lf 15100813469)) (lf 68725987057749) (lf 3408193) (lf 136349911810076)) (node (node (lf 33538661834773) (lf 6979485708) (lf 33538661834773) (lf 33538661834773)) (lf 15906726091) (lf 3506557) (lf 1135030259721961516)) (node (node (lf 35738221977629) (lf 990885382684278826) (lf 35738221977629) (lf 35738221977629)) (lf 8121147447) (lf 8264961079325340647440) (lf 123157785346106)))) (node (node (node (node (lf 145137145610249) (lf 116562057658446) (lf 145137145610249) (lf 145137145610249)) (node (lf 516143) (lf 1062970465587003440) (lf 516143) (lf 516143)) (lf 2056315) (lf 8855391997673941401616)) (node (node (lf 51129237020685) (lf 122606686879756) (lf 51129237020685) (lf 51129237020685)) (lf 133055538446547) (lf 3293449) (lf 1080980466318344216)) (node (node (lf 12483674283) (lf 1004413780195098684) (lf 12483674283) (lf 12483674283)) (lf 794719) (lf 3162451) (lf 116553870114860)) (node (node (lf 35737953558581) (lf 101159633616908) (lf 35737953558581) (lf 35737953558581)) (lf 16913400045) (lf 837748699420622864) (lf 864793387331960884))) (node (node (node (lf 11745239183) (lf 136353804124246) (lf 11745239183) (lf 11745239183)) (lf 106115624272032) (lf 14020102025499227553884) (lf 3490021400)) (node (node (lf 86441664369572614215221262) (lf 122606955347988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1108007568553951382) (lf 3359007) (lf 1080949679992438812)) (node (node (lf 26941189349415) (lf 93461307031560) (lf 26941189349415) (lf 26941189349415)) (lf 106994141370981130044981282) (lf 3539297) (lf 1008911876090232876)) (node (node (lf 67623924949019) (lf 4563795988) (lf 67623924949019) (lf 67623924949019)) (lf 1974385) (lf 7822122127965194256400) (lf 16643981364))) (node (node (node (lf 46731190542357) (lf 9150548947436481200212) (lf 46731190542357) (lf 46731190542357)) (lf 12175328519691862294538) (lf 1007727) (lf 426008)) (node (node (lf 2214830105) (lf 105014500917286) (lf 2214830105) (lf 2214830105)) (lf 9224371956933029675210) (lf 3375413) (lf 9297996768450533867548)) (node (node (lf 35737416605713) (lf 6979715080) (lf 35737416605713) (lf 35737416605713)) (lf 66528037642343) (lf 3506545) (lf 1008922871206674476)) (node (node (lf 1548349) (lf 1062964968028782612) (lf 1548349) (lf 1548349)) (lf 16846315699) (lf 7822203192758487072784) (lf 123157516910646))) (node (node (node (lf 1677893641) (lf 122606955347976) (lf 1677893641) (lf 1677893641)) (lf 1974417) (lf 8658067553) (lf 1116998268757737496)) (node (node (lf 1008911880453062800) (lf 122607492284464) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12839366271999406669852) (lf 3522881) (lf 8855446047466539712540)) (node (node (lf 11363464596172608782356) (lf 846767993437601804) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16846250155) (lf 3408255) (lf 864786790262145070)) (node (node (lf 68723839311901) (lf 6936804527508742930474) (lf 68723839311901) (lf 68723839311901)) (lf 16712130791) (lf 105562780467216) (lf 9150666026733141884986)))) (node (node (node (node (lf 15944059559947) (lf 131955220676686) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564847) (lf 945857082321043512) (lf 1564847) (lf 1564847)) (lf 8255135803) (lf 8855446040869469945872)) (node (node (lf 85837127537679366701088780) (lf 122608163454988) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 5704933397) (lf 3326221) (lf 1117010363385823256)) (node (node (lf 33538393350187) (lf 122609640030276) (lf 33538393350187) (lf 33538393350187)) (lf 1843423) (lf 3277145) (lf 12214255660)) (node (node (lf 66524816023607) (lf 103361072824332) (lf 66524816023607) (lf 66524816023607)) (lf 7449960527) (lf 954842291477086224) (lf 954868679756480564))) (node (node (node (lf 26939175854093) (lf 136354072559706) (lf 26939175854093) (lf 26939175854093)) (lf 178126521409602) (lf 14020102025498287898684) (lf 116553870049304)) (node (node (lf 1564833) (lf 122607492284436) (lf 1564833) (lf 1564833)) (lf 8120967255) (lf 3490079) (lf 819740897712701468)) (node (node (lf 131403384971431) (lf 129749619933192) (lf 131403384971431) (lf 131403384971431)) (lf 16242262246) (lf 3178857) (lf 13825065004)) (node (node (lf 94905178124558541550600218) (lf 129749620228116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 111225898279995991999184944) (lf 864770297587662864) (lf 981897974504865844))) (node (node (node (lf 10182981059645284720658) (lf 9150666047623862812768) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1504262754990153802) (lf 2056439) (lf 136347495333912)) (node (node (lf 2214797329) (lf 860290894061338662) (lf 2214797329) (lf 2214797329)) (lf 9224371956382669815962) (lf 3408183) (lf 8855301932278463594524)) (node (node (lf 1466419) (lf 1062952873400696840) (lf 1466419) (lf 1466419)) (lf 1621361844068098148) (lf 3449251) (lf 1080981565829988396)) (node (node (lf 68723839311931) (lf 6936741474914936373286) (lf 68723839311931) (lf 68723839311931)) (lf 16980533461) (lf 9297942718657935556624) (lf 8855446061760190873654))) (node (node (node (lf 1269787) (lf 105015977410568) (lf 1269787) (lf 1269787)) (lf 63228026200147) (lf 8658034753) (lf 14362001432)) (node (node (lf 1368103) (lf 14965833776) (lf 1368103) (lf 1368103)) (lf 139103053766869) (lf 3227973) (lf 837765192095219756)) (node (node (lf 93696104730989123407855638) (lf 846770192460890124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 62129722712109) (lf 105557411520536) (lf 8855301942174068244526)) (node (node (lf 68723570745373) (lf 97861098684464) (lf 68723570745373) (lf 68723570745373)) (lf 16577880247) (lf 8855301925681393827856) (lf 119859653066816)))) (node (node (node (node (lf 1171471) (lf 119860995244116) (lf 1171471) (lf 1171471)) (node (lf 96718788228421268288241712) (lf 1062952873400762428) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16980598971) (lf 9298275985030361579536)) (node (node (lf 103364831715482) (lf 122609640030220) (lf 103364831715482) (lf 103364831715482)) (lf 5704818709) (lf 3522833) (lf 1135030259721961496)) (node (node (lf 59927477723179) (lf 129755190755396) (lf 59927477723179) (lf 59927477723179)) (lf 1843297) (lf 3277149) (lf 12482723884)) (node (node (lf 66524279119897) (lf 91262686642196) (lf 66524279119897) (lf 66524279119897)) (lf 16175194343) (lf 1080943082922508304) (lf 1116998268757737524))) (node (node (node (lf 10035244966473436872712) (lf 138553498501216) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1761487) (lf 139105067180253) (lf 136347495268376)) (node (node (lf 1564827) (lf 111057050353684) (lf 1564827) (lf 1564827)) (lf 6510256153) (lf 3309863) (lf 1008892084880834588)) (node (node (lf 1071961176664260750) (lf 91262686642184) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892455) (lf 3178861) (lf 15033172012)) (node (node (lf 138001394393259) (lf 1062950674377408532) (lf 138001394393259) (lf 138001394393259)) (lf 16175186156) (lf 981863889644126224) (lf 1080980466318344244))) (node (node (node (lf 3691175943) (lf 14965792788) (lf 3691175943) (lf 3691175943)) (lf 16040714443) (lf 2023663) (lf 1080963973643681816)) (node (node (lf 6509830161) (lf 105014501376038) (lf 6509830161) (lf 6509830161)) (lf 53332555816989) (lf 3391803) (lf 117658213859356)) (node (node (lf 133053390700723) (lf 101158828015628) (lf 133053390700723) (lf 133053390700723)) (lf 8255266891) (lf 3391869) (lf 1080983764853276716)) (node (node (lf 33539064438813) (lf 8707709970787567370278) (lf 33539064438813) (lf 33539064438813)) (lf 16644980948) (lf 954842291477315600) (lf 8265006138411358617658))) (node (node (node (lf 6107127819) (lf 122609103093768) (lf 6107127819) (lf 6107127819)) (lf 102158438020455122562727954) (lf 3162371) (lf 16643981336)) (node (node (lf 15503581351) (lf 12818645040) (lf 15503581351) (lf 15503581351)) (lf 123709890928797) (lf 3162443) (lf 981880382318559276)) (node (node (lf 135802102669491) (lf 101158828245004) (lf 135802102669491) (lf 135802102669491)) (lf 13429788193594314408036) (lf 12885450816) (lf 136351119769646)) (node (node (lf 139101174472861) (lf 945857082320945200) (lf 139101174472861) (lf 139101174472861)) (lf 9150697582724241866934) (lf 117657408552976) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p16599 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a8e5388a5d01352a8623e8223149b29341914a9f804e09622a8c54b077513be277855081d703ac1924a9d81ce0c920dbc0ad036d153e191852b0a9d2a3e1d0813e950b0eac09f498993120eea243c48709f129d621a8a738a8a1492527c211045d290e26184b68217280c4f089fd021625fa51dc0af0a65289e01e83b91313127c2a8403f804e00fa4a0c93112a204844a04973930e284409089e88cdf0df400c89888aeb152c1dc4573874204f22b8c3d102c515be4a8833d12990fa610983e88adb08c45214561824625ca2afc46d14e915661048a4e8aaf0c5c5474553841e2a122a6c20914e514b6118823c8a4302dc51d422584120892098c20f0261142e06e866e86470c3c1914179841a05e207dc0f101f503e607880f88267083c099424d846609320bac20d02e906ce10581b289e3082451342218412088210fc209043d0876104821c847308c411c427d846a09f213dc23504f5096618a8258896713c425944ef89e213ba26dc4f109b5127e278849e815f14b405744ab8a5a12aa271c52d0a151276296849c892f138c24b449189c61242002c5210009152e2a6854a8a13153428444cb8a9a132a269c55709a515162b0855e8a37158428d44df8ac2137a268c56109a1131e2b084c68a6315b429844898ada122228cc56d0a31140e2b6850289bb15b426e44d58ada135228fc5450a3d145e2a285168a03154c28044958aa6125225cc559097111fe2ac847e8a1f156428744558ae211522b5c57508a914d62b784548a6715cc22a45318ad61152197c533065d12e6298832e896f14d419740af896e02ba25ac4b5015d12ce25c80ae895f12cc0574489895e02ba002c48900091216242800489031204002447f88fe00120d8c20b036106d610581b4836f082c0db42cb86220b2a12bc31504ad096e18a825a849708cc125424f8466093a124c233049109fe11a827e939b0a7c4e6469384261a4a117c0ed045d2a1e1098a8694e3037c5384a4b88fa292a54dc3d1051d29260738a488103082c0404a518632294251cc2171471109e1098426827b085c09e42cf86320b3a0c2c2150309062610a8188831708540c541cd842607320e3c213038d071610981c4855f0c6c1574187842a061a330c2130cc108a61088228844f08441134325862e0c9216bc31905ad0b4e18c82d285a30c6416842d586320b5253bc0e514ed28f618d8a3c9483085452044a38aae128a258c4b1015d2a6619983dc89b3155c26c4a9787420efa54ac0e504592a4e1c2833695230d34121423b846208ea547c2fd0649294e4d98a05011a2612297c0d50a5e0264256c4f109591a4e20f81c6812f294c04b42b385820af41598692951b0e7c1ce83368aab155c2aa4a8b8462015c250823a95130f4414541c9842607221a5c31906360a221a3c34b068e11a2543c41f039114e629d848f8a42123a264c53909912a1601281328397084c0e54a838426107c0e5499986e204524bec46b0865050610b814092ef08440728226823f047c4b98977023626624b9ca29022e25f208fc9731302047c4c449f5824627d2540c33b06a929fe1d483a5066d08de118823682170484085494380e601bc4af479f867608ea3c6c103030e04023c1c9ab00de252232bc94300de2692325c6590c96195c3c181a10f19195e0ca81990f3d192e32c86570c96065c32644fb88ae1032262c213078e0f2c0e644c187c60f24152423d867a08f2085c33d06ba08c407980110216130411e44c38a4213ea25ec44507b9128627e849b89c61282207c053013108ae10880ed04550fa606f8479061e0e541078025035a148c294856d0a9a12bc264856b0936152c53d8133007a00fc1dc83bb020e0d0c003801106ba0ce408584c5098614842a984890a6612f4002832f01f601741f480af08aa01dc20781ca94fb03b41164a7b872a083c0a68025026129e62af85610a9129de0ff822c94eb0e541be83b894e711c41104a71861e11e41914a6f81d208b2536c41b08d129ae18e831b048529a639f837d107d299e03789ae82ef08340bb4a65891a13d2531c2b1057219d2525c20914952986019824294bf15b42644a5d8a4a129e2b084a694b714e4281441b8836296620c833694af08440d2822e94ab08441174a53815a00f2528c421050a0b4a527c30f01c2292c1918a4d89da14ae296852a949703841124081882e02040da4a49862e0bfc192455b87a20582053c02f01d2010a052c0a50162029a29fc32f0a7e0e0a246c55b0919291e20f8468948b11241c7453f8a7e15642984a4384720e0c51fc4f70a83154c2a044c1947e1302520c3fd00c6061a27fc4ff147f15642794a3d87fa018c1574a3b816a02cc0a0845f031128e61d08140946f0dc41294427884e071a289c3550977144c25d413f842e04fa29cc56d0a8d14de2ac84fe8a27156429b4487890e144a241c4830a7128d627f85590a7d04ee10b813a9467156425d4a318a521f2e2a6849a845b0844116466f804a052401f466183f2039411642238412088a32cc6610cde067c0c986588cdf19843e581910cdd19860ce818f033619824fac127023227d23eec2bf057a0ac434b41d983b21f72517c3cb02c1028e05980bb014520be33f883d057220ba516c17b0355273614a829b139928ae118829f046d28a60948125023e25ca513c0e10441) (q (ReplayFast.packedGroup 6 0x2cbc288850116460ca411d88bc96af2d5c5acc8b9024622d25abc0b90182028446088c916ab111428785370522081454d88c5058e2c8c5978361116e06e44574a9b888a0a4422d831b01820c6454d83c9039a22f425e8369067608ec2008337071213d419f83af09060d42453c31b0632229c465cb4f1189229e1ad823305222c8c29b84f3047a22f2443c8a7119601bc4434b4f87920a3a5a2cb1f15c214b2495c317063224a62218308909b0b0c4264307862e02e40608319060e2d1404f425586320c741b88254923b0f2c0b148a7925610ac453831706320c14184829101120a8c48e88cb125228ac02384a0925724ac5a783170d020f64153492b969e0c6433c867504ea2d244944029805200ac23f44df82aa137a453c8cb125602e406088a70142023c3134b5386360c6454d4b5183720802569c18b0355196652a8658906302e406080a0905300b4569455186360c6441482dd10611286250805489bf11ec1c980dd0aa20892242c4950909105e20b84df01012d3e18d86768aa315442754b4d866a0e325a5c2bb0f812d261e4834a95030d4c540800a911f2a444474b4786320c74128c36704a12d1618b831908920c125a1c429010e072a56ecadd06a515ae19d840706a90e6607c80fb07320f9c2b54b2380262c8a59fc27305b22cfa5a0c44916792cfe16782c7103d2cf61b4838c96770da41c54b3986ce094a59bc2c310410c2e182830b010a0b5a59aca3d02c12cce009835b04992cc61a18998890f121c11d4b178426084458b4b2f80920f0c13f4b2d88860f82540c14d01f114ee540853b098608ea595c47704492ca651980f8964f0d741c04b25853208ea591c2c7049d015e03880568eef05140a7877695f70f2414540c79156031a56dc4fd09ea1244241800d03322a02198c33107190e1e1c38ac9866a0f72471ca430475237e1d9835291af0a9c4158afb0ced20be1538677058620aa153c2a7105e0adc15d867a8c33084c10a8b208c27184c2d082b90c31234e58c8354832f16340cb8590919f01bc00648ab842a085c446c34d020121ae56d80988d87097451b46b98426085c56440c7919e1ae44718467018e02dc446812710d6010c46f83bf00760ecc2e146b98426084435c82030d7222344558213016e02fc10888d7013e02340eb8213042a234a35cc8ab0426085436188d70d72234e0b388d316430f2c0af46b9911a22ac36188d7011a02dc05f809f04221ae435d46c3842602dc05f821108921b0a35cc213016e02fc46b8b21013e1ae40e986a49643084c0ea81eb0e151e4e0ea8792963f004400e4b1d88560f8258dc21103551b0e050820083af1aec35c81d70d852c6620081aa962f11141014af7872a2bda2a6c1e90a99082e10584130a610f3e23d80dd02aa2ae21e6c3cf07992c561eb8a7e96270da41c34b1188be0efa578c2dd082211bc06a8acb03ea2bc2587c007001a299411b4b0d810e10a41694aa995520892585c3fb03152c2623782dd06452b6606f8ad8960f0fac0308178960b03a429ac1a914a9137e26f8534906f0b7441b4b0387ce06642044a6994d220ea426c2bb05822132580c37d086d2bee161882e95eb1a04175862695bf03640f484710336088256bc47906fa104416e8434954b2b7c11c4a3186d2044a3e5c0e1154919be0418a86881f01ec171840e895f14c456b44a5959628c401e44898f9600f203ac281055d00e603c820b01a200e404a8037007612bc2518074807312a425284a3091200e403a422f8cde210411787fc9333001c07d4033875600ca117c22f03f208b2168c36f022908be108842b0f5e1fa4168822f071e1d0c0a9837d03461f4c0ac815d13f10b463f48af505b220f416e82e7106e20940428afb0e8604243bf8271150a26641688281105d2bd62158af5107a0e3c3a1815306fa283c17f83e28cdf19bc3034aff813202ac03a4afd809a033c04c466f908210ac1c7866f15f7054c3a14af9882210d2337c6e70cde1d0a57bc14d07712bd62ba874295e720f417586e68a531424294408182b20202577c06115dd2bc6539843295df0c4c10583eb02b215ae0bb84db89b615aa558c46f156100ce0198140944f11b4068837d0032289a576c4b30a192bae0d18a5494eb15a404d457586fa054c2378a7114ea14a4227857495d301ec1654ae581fa04f409d845f15c92b9e07e814115cb030c0c44ae3850228f2542c03315092b8624b84fc95bf0d5456ec48309e92a860708aa095b712ac2764ad9804e00f23e5c7cb09692b5e2a383b895a30e5401285230a52297c3e5854b14f62b4401e4543892e150a56ac41f08950fd61fa8468879b0f342344ad3873604c2568c12107712b3e14082d308ae0aba566c41d05e6112a565c2eb08de0c8a1f4c14d07d12b261b48110958f138c2994493803a0d54241849294eb11e453a8a70958b04ec0a083a502292b0e52f8498958300b412d4abf85d606da55ec42905ad06de06a8153003229c40db8529015a1f2c01e4abb82aa2a8254fc393153d2ae61118aa900792ade1ca814b155a2ad627783b8956714642524569895a15a2558ca7506452a8e55482228abf021416a41b781aa2a8a084c4130abe0e54084854714be13740db8130955f021c21482d4955b034c555c47b04452aa624e84ec954f00bc09f430186022a72552c47d0445) (ReplayFast.packedGroup 6 0x54c2f84b0195b62bb60a881530bf1176657685d90b16064c2c645d98332067c2ec4aed8bd21ebc0c885a08ba7174c3d7878b033219522e9c5d3033e064c32f45d38fb2064435045cb8ba605440a981470b952b863fd81430ef92b761788306845f08bc30e4adb8c3a053c4054ad190460df44134929810e0732428ca65001d1dde00388a689770d0c0dc84bb06a51a3e3bb869b057a1a3a3bbc2c3058221422fbc0bd125204ea117c22f10b5178e0a785e28ba71ddc2fb81430ba52b2e161859e958b162c2f082c30f5d2afe161876895771d4455cc2bf0ec52ade54d8aa50c762ac615b8638954b0b0c15d8754953718fc3b28a8185721d62456c14d115a161a535c587029a18b2523c7271257052c37d4929837a2b1246fc8df0ed12396161870091c30b0c397475785761d5a46fc763058618f246ec19d0e4d1d2e46087af07561d2a46dc0c30085236629c800a91ab03a452a48d186861f72466c3ab04e1232e39988c982aa1712460c5c5029a1c123a5c219039e171431f871d0e96232402d831503fe07ec35888c10e491c1e17f82708b8f1c1c0a685c68b6b1bcc0a685b491931db411785c4918b05542dc45b38b6605340a585b68b671be40aa85b29183013401c48bd80c603f40c448b5834218d212fc25f146d22be2dc81550e4d22b616185c0914f002c5328238911f0df43ff488b805e04ea261c4c30a7d1c0e0a4870290db02c405e804290d3001c0dc827700152186071809e90bf2b7411c485581c6010a417c00709e613f427a8a330922120c54047dd86762a923cfc15315a11bae06e8ab88adb0cf42b646d38672237a34ec46d1601078623d8ab682130784084439785660e5a34bc213148d15ae1a1856a8d1707dc55f468381be2aea1a5c1eb069519a606a8aca8af708c43cf44f188fa13c22acc02911c115061038083039914fe19d82388a670a7c11d4529958a043a27bc2f909ed14461f381768a030c8c294825a89ef0a0425cc08505a512de05d80b30141125618e8031019510561a6841a87cb034c06e80d90b090e8e200882e87330e641d18797009a19a21d1c053009e19321ccc6250d76014436943978fba1a743ee82b510a90dfe1d1833686c311f42ac435186fa11b41dc434b82a22ab2197c0270726096a183c0ed06490a3e06f8b0880ab035404d4049852e0a445a4829f122d00a6014833b06a100a61a8823100520a44197879f09fa126c015828f009201bc02a4049865e00ac014835104620a443cf84fd09360c7418d8a91069613d4241833f0112013418388dd1256012446f839886970a44147806f15150c1e1478055011e0c1a014c02b067e2d241a5823506fe0d443cf84f309fa126c11a828f065e0d8418b831b061a0c6418e806f0d121a34341868b0af6015413c82a9005212e403d80d5048e0e5c288404986360c74024439986360c7454888d086a30c6c18e8500851f011c022828f06960f441a8437f85220a5c1bf428f86360c64023828f0695015e023829700ad0cfe19f8a6a86a30c6c18e835086ff2d241a5436186360c74548886086bf13dc2a0837e86a32a4446a42a780e211842068407062e0c6c153869686970c6c18e8a9111b50cbe18d831d152221b2183c31b063a223a13bca33091508f611e8b4b0ca508f615b82c30ca100ae445802b168e00ac44388cd047a0954457835d0242004419c827711790c161518b48847b0c6c18c88cb119209cc15288cd00560954457835d0242221c3758339117a08f42b683c1163909de2b6842b04ed08f6118835d024203cc19784b90a7e12542798b1f05da08f213bc31706320c1418482910112093611d8ae1003906e61a1800701f1012654888e4805b0da408a402b917a06e44608049063a0c6c54888ad01e208cc44386eb067600ac11c84c3060e23341ad802d096e10ac1e0834b118a09dc1a8402b910e230419d81b9052208ec015842b005a110c466402d89ee150419d835b005a0dfa015c1b9062e02e406083190056027c184402b9182221c19d8291047613d424184f30a6e130c0dc8049063a0c6c54888ad01e2004c11986eb10be0c341af84b7049a10541aa835308e60e4c01543519182221c18e831b152222b407886eb067608ec2618233096e0f0427a8483005a0d4420083dc805b0ecc45a402b89ea120c2798a3306aa0f9429984e304b600ac01680f886bf0d6c1b088af16822332024c01305b2221c18b80b901820c644538089013e073c45e833b00920a44181823b106620e427984fd0a6e125c127801b06b60d7c06f8ab0809322f4443886906760c7418d8a91115a03c400982330dd6217c1868007047213cc27a8b49146614dc23f8483118a03ec127805d00920d541a98adb06be11cc1cc48a7917a221c009831706320cec11c84f30a6e093c1ad892911991bae18d831d06862a44456451195da0962280ca9111b10b1e54888dc837306e41634329862e0c641718328858f2d2405c80c10632232446080a1118a0b1c28082930dd5140646088c916922314163845b167e0c5c18c832985d220ca0dcc8870172030414888c91182028400988a7119a06e445e833b047613cc27e8497003a024c5aa88b88373232446088a7119a221c5ab84f3119202e406080a1114e23344438b59088a0a441028a9b118a0ca445b81b9115e046445a4329858e))) (q (q (ReplayFast.packedGroup 6 0x1dc0a98437031a29fc1d5839108be0b0c2c5858d0b2a0af415b85970b320a0c1578059017602cc11681cf0bb218b405480d50642096c2c2850514ee151434e85a28c5b0c8c16c8a510b362c2416f85a314ee16122ecc4590722149c29184d90a06144412b8159048a163c16b83d70cc2166c2d18af10b0910de1d08077035e2c040d783a100ee05d41618b4a82eb05440a98a4c80ef01dc0ba83d50bb101de21b826f00ed103e0f3840e80ef18b403b8175086e2d5c13587008c5b10dc137807702ea2d5c31682bf0d4d18f60c887148bb32a3421bc4370e81170e5ac85b882eb05d421b86a50c7905d62e18175086e09ac3b445c382ea170c52485d88c7f0ccc19a83ac8b8705d431f826b0b851abe1eb8a8c8b8710dc03b870304da170a353c7290dfa05242dd463f82ea03b42ec85570bb205d453e81cf01da10dc31f86a584d605d231fc6af0ed61c4c067804d064a0b64178875f00f610442b4c0990ad225f22ecc17504d610dc57f428f851e1a940ea870a851f079c0e886a682eb0a3c21b863d04de05d2147c28f02ea10dc1378768851f05d421b82c304de1d8a0bac07702ea1764147862d8c5a161a2eccb650e650a3e161870082eb10dc5b586ff0ed2171431f8765151a05d452a80e5051e1ebc38e863f03221762147cb67150105d63b2863f00ee1c1422c8391031a068c38e87af00b6176453b8a950cc21db40e7872508de104c0ac8aef02ea1d6429184f7051e1d822ecc63f0e3a016c3d78765061e1764358871b0e4a1c640e781fb09461db238cc22d016202cc38c471b83b600e238cc63f08b2117c0e4855b055e2a9237fcb61086e23043b146a985060aba21bc63500ee291c3548b05086d1aa6354826d086d1aa63a186a385861cfa2e3c363071116fe1b1838a886f0ebc03b85b316ae01dc2ea86a9086e01dc1d785b3149e16d453e81cf031a03b45358a490d460c94067804d05b20bf417885c70952026403d86ff029a16fa354c07711590dfe1d3837e886f01dc1d785b314d610dc3548521057e1742351c6a3029a1692354c077086e29ac16085d4886f1bf40a685ba80ef01dc53f84370d520f541d08b6f04da1d8a354c077086e0e843a8826d157218f221bc3a100ee10dc31e83a114fe2dc41d086a90ec6170c1d58749004e29fc3ab83ab07421d2418a839108be102414182af0e3602cc10683e7064a155c178876b0ebe096c2358411158d1aa653f83d507422afa21bc3a100ee170c3a884370c7a01dc1d086a90a421cc453f871307561d24013839107a61dac56f8af909d91aa61d080770c7a0e8403b82c10ed110de1d080770c7a2aec03bc07704da01dc21b8521115d17264e78295139515560fa86a88a4303b429a443780ee09b421b4507850a12e221bc8af0c6a16e41d0807714fa03b40d78a4f031a1d2c1d5873700ee29f4239830705b2073c07681af0a42155c38b832f0a0e14142aa85450e8a10dc1d98b028a430b0439c440981fa018c51e83d1031501de39f863500ee0e941d482bf066e0f5439c4077954a01dc1d283a908be232c0178753066e0a0c15780b300850a1e031818b147a0f4419b407788be216403b8287154a18ea143c077153601dc1618ab0835f068c57580fd0a4101de5ab807708be22f41d08a7f0c7e1d943a98283055e02cc52a822d031a029c3a54077880229fc22f88bd07562d8431d87470e32172403b80a70b8101de1f3805b041a0c5423984590722009c06b832f0a0e1414286850909b215542a284b308aa144403b81af02ae1c8c33081c903f61ab40e7876700f610243ae83b3050e0b4c16c8436917b068c45e4b7187aa1da255dc3a115752dbe1d08abf0c792db615f863496d72dac5b6863f057e1d925b6c2c1057a18ea5b5c6370ea61d3a5b4c33716cf0a0c51e4b658b8a052438247018e0217023b7c76f028a176a5b1c19b0f5d176602685d89477104403d8a3a91c323843194b61858618d25afc2c10be1050e2f781430b992d762c481430b212d6e0a781450ee90bee17d855e96b31c9c0a486fa8c5b18b40a486328e031cbc0a48700890b121400e41b38742191a04ec04d013905d626a84dd02ea04bc0d94b5788be2162460c26b0e7d21660d4840c8f7f018c0c5409d83ea0272360c1f114b917ae3df85eb0d811efe026804f0f7d17ae02886ec8b931d940cc871889b70f9c10683910cc229dc3f6885902b2104c23584db0a21157654a8a7701ca073c117420b8722198453b85eb0c36104c105855c882f083420b452f8a5e0c8a2dac5b5028e054c2e445d59182051c0a985d48ba317440a9814d0e0117462e881470b812d5605882d2969719b40a7859e8b97038c24a45b38b9616ca526c2c30b21232e16188ca891b016c2884481891a1202278c47d149a13c25a3c2f305a92d062e585b30b861c0e3818730967f2cfc0a381510c892cfe33681430c911d4e15f82c30ea51c260cd81950e112396043828c915b230445688e50c592cbe22c81fd08952c8e0a885ee95f3138c12d4aa5954a2a6a13bc277037129d603d8a7515f1176616186b0895311b425484ab0aaa159c4be8437089a176257fc2c10ea129ce16c8306894703441758669013a149c292803b0946129c57f455d8aba10c252ec2eb0cd229cc34e409d85d619a452e809c8bb30ecc20445d38bb2054c2e94b1d82a2) (ReplayFast.packedGroup 6 0x210426dc4db1075149629288528ba318dc3a782b90e99173e15882bf0c710a3e147872685a702ec16945b58fe607ac36e45718ae220ea2cac02f0085153e33382b90fe9149e23c854f07710eb61a28261075907560ea859489df2aac27785268b6704bc43445b1826e06ca2d5c8510471169e0368b3e8b430f4414645958b2a1b522cfc9e30242281a288c11d145227aa17fc51105fd16563ef81df0e5d162616f881e8ae3208c17486e488132d843a142ff88120bfa2b4c1df0fb5157623d82248a4f11ec1dc41d583aa1b340e986ac8a4b213c15c8690856713bc55541d583d60754391409d909a0acc04e868c8a23102406c80d30c511426208807b05ca0b2a055c511015606d217ac2f51539141e16187f88a0302cc19244db858619f2254c1db03ba1b6224dc49b0a790b260fa82c8845f08bc3ff44a385fa112a23ac0d9019e16aa0cbc475032e06840cc85e488eb17e42d081950bd111ae237850088ab15c4152422188f6088221bcaf31089105e23a84771009102607080d501b618921f3c0b311b50e46326862503ea19c21b5c4d109cd0c860e881e703d21b3a17fc66b019e1b5202cc46708b2119402c425386d6094a142c3cb07b906ce1b6811280b30d1c080403980ee016401c82850c8e051c33e409d856e1a2202cc28500b221040d9826d01390be615283c907b90a1613781b3850a01dc0d981450b2506ce01c82850b1201dc0a981b30c910bde5ae8145029e1912142c28500ee0bdc14280390efd0bde0a28606850b02741358077050a051402c8604850b027402c803904d61df2105c07b015d0276105809d058609bc14242c988220b9403d8568850b01dc0a2860284170b0c02c883a82f30b743d4409d8072026202cc03900ee051c3bf809d007209b402c411186da044204ec03900ee051c04cc2c30ef5016603b8153028e0ebc2d985d50586174402c82c1060e0bf42e7405980ee051c0a983af0b660b0c2e88a4f0b6a063453e81cf0bae0b0418385cf05b20bfc17880990b4d00e603b83a100b200e404e81790cda1a6c0a7826d0b3d05e604e803900b201dc0a881530cd609b42c8409d841609b404e805902f1082e1d0809d00ee082c0a7860484170e8401c87fb013b0a1404e8b150415027604e828580ee016401c815104da1fe2141c2c10fe5027604e807702a6054401c80590bea2924105c03900ee05440a98b5f15d9027603b81510072016404e826d041508be17287f684170e842e3845f0daa20240fb8a7f06fa201c3cd8207033e0aec50a8803081206aa04ec3a10b8e01dc0a981510072117c57685fb0b5629fc1be81f70bb6081c0cf8a15057606ac20485f28073027402c803904da19ea04ec3a1013a00e433e409d807201dc0a985928073086402c83a10072027442b8a7d01da073c1058a7704da08ba105c3a100b200e404e8857149e29f407683ab10960c54378820b074201641368856841706340e782190c3a06bc3ec87af045e016c02681fb0e361fba04ec0a700ee054c3038039813a00e41d0805904162924160882284170e841d58849062a082c0d787d684171f0c0728a55031a016c26d4039807209b402c83a1013a20ea01cc039074202743d64039813a01641d083ab035e082c01c8a7d01da155c0fd85eb0506016c14282c10dd90a160cf82c10c1e1fac42383150e350a0e16087d48073067c1d083ab00ee1bbc42486170fae29fc02681f1062a016c01c82830fd9082e0d7809d00b20e841d5839102f20f8c18382f10fa208341f3805b108611ac37280cf102e181441a8315004e28ea0bcc3a1107505d617e8306813b029c03b81af02a601641d5809d02ea292416085fc82eb2a540e78a7708e6182c2f3861b062a0f9c1be820a813b016404e8a7d039e0e8403b81af0ba6054c160830702f205d42d6417981da155c2fe417582a6177416c815307c60bc43048099809a033c0a984a9013201ec300409d80ee054c301405980b202741d0867c815327d408f409d858601641d0884080b301dc0a880590ffa01dc0a882c30cce0166053805880ab035419185270a4a1364253817901560152040c2f90a0d01661d0807700b202040548adb14aa08a40d780e50de2187400c86a10fb2016c0e780df15b60c3c2e987af009a027401c885b03f61fba054c08100b229fc1d0807708be0b0c2cf814f0cda2954059831f056e1a3c35486948103016453f807708be054c0408aed14aa02cc2d0831f057e18443548612810301dc0a9815100b229fc22c839101020b0c2c8858d14aa08a405880e50b0a162c0e783e708f20c3c36085a303f6163c20b82bd0b36165c14282f705a5020603b81af02e9016653f830f074201dc0c684370102016456d861d0fb21a8402d87af01521bc40f8804d0072128c3f7885b050707ec11680b107962a1a054c2190ab9016604083a1159611d4040843714fe0c7c18783a107560e4422f80df0586197c343820d07ce009c15b868f0d2a0a0c157825b0a02016405d850d0a120b64259845514a20b2434c4081886e29fc18f83ab00ee11641c8845f02a611e40548aed0b4218342f48ac501b6184c15f861105060abc05d80b3045a020419182d914a2185458482df0c3e29dc2d84081839e148c29284dd0a06151412b824505ae18540408ad70bda07ec30f40a980ee054c0a88a4d08f2)) (q (ReplayFast.packedGroup 6 0x20fc17088208b9f298c33b82bf10390b6e2e782e705b620e22e7c82705ba207a172c31706320b7e16f883f10660b9437142df85be1ba416e86e08aa3154415c85898d020b7433c42df85be0bac41c417982f21ec2298c0e10dd50ca618c8329094b12941748588894b1b8416d86dc89270cd41c5448f897e123c4674425800e00a2194c3170dc60c5c194882084fb011c14c827c8777021c2148b430392183c2ad842482f305e43d5401189d6152c23683950c522bdc00883ba885b006425244039466120c598817311a50de603d86fc826701344ae401186f20df40a6839501be009423c830f041e13b4272852b093a297c191803d14f604cc2168011068614c420184928a4b17442e7863b056a1d521cbc09d072e1492375c15109dd1b2600c814f0dd5183e1b88112880b111c1e488e5150d09fe023827e876b0bc419280b300e90d5e1da840506ad0d161a2860e864302fc190452f872a1b220f7c21903dd0ab61a482ac8953035429741d183a212a2207c0d3081d132652f855287730e5423c8a7b09920ee237ec2e515f91bde23c839313122b6237ac61b04011bce07085268b1f03742c746f1894e139c10e46ef8dde0a5414b89ba8ddf26f414f8a168ddb013c02886bc8dab07e45a146cf86a608ec1afc32d06bd17261de83c48acf011c250c4a1047502460488a5283c7078c3d0450b8a162b0c2a944818032257221ac48100190ee60a983b884b300bc12c403780f6104418885c9086a159c2b280af0a9600dc1dc46cd939a272414b8a228b1f0e4c2c742938526271a364c47b02960eea360c86b0bf10c86060846883df07bc19042c787e60b1a35cc33d02420e061c08a3f047101060a780408d63037c29346ad81ca14d2113c0e503fe089a0d2c1a507e6061c0598a5686670ccc07c41ef83de075a190c1d706421e4a354c2ed0dc50a3620e83d905191a9e06a82df0a5d1a9648e818a8d430d8c1b284688a231444116428784820ff4143469994fe0cdc1b4813e8d2b17ac31580530ca917ee1b18369154d1026204873e8ac315842fd819503221e72348c3c905191a3e1e983368d1b1ce45b6873e8d0f02d409f45fb8caa063c33645f58bea17ec57688c88c2707d43f145618f16197c0cd87c88a730d241f882428a3309045b44511816a050226fc33b0686217a00ec1230039113e0178140885f0fc415742cb8a3202b416543b7885e29e41db4383839e047c2b0851086b70ff43df4275854609d2166c53906a909d61e482cd0519096607e8140849f09d422786868417009c0698209062a184c26f84ed041613ac2a584ed09c612740aa847b01ba18541c980270672096401e835b0032005c1c18a35049d1a261748360808303740f58019008117261728a74898313041ee41d783ae0c8425486c887eb0c6c1fa458f82aa13ba2c6c06307fa03f40c542ad855a090a2a1c20d00b612ca1e7c027079d077607481fb045902ae0ee80aa89ab0694244c3f3081906760ce8b630cfd06760ce81a10c9d10c633387c503221e52209cad10e710c3639388b50e850b1e0d3840c82370fcc0c340f9951a0efa00ec08d003903ce1098217021e03e448f88f511d203cc08d8215042e1bd410986f70c3224040ac86f281f323d41098217042203e435c88e901e6045c37c86f703a21bca07ccb17121503ce063812f11d1024e2e4829f052e2892048c09312ba02444c0406b8dba209c175882080cf150c58f4015802a00ac48d8291053210c200ac8851236221c19d802b047213cc2098231058e0054492825511d6228c079801108fd0056163891b110e0cec015823909ea120c2798a3308260cfc1188863061a17a40788b0f01f211fc453835300ce01ac0128013002a053424444319692249a163c31b063a001c1634413808e01144838b53124d087e238815106fa10c410f41938b1a163c0ac858a8157064c0ac84130156133c0b640ab89aa1374055468785c62ba21eac3d5066d1a0e10b83a908d119c61f8840c8c6f108431b82d4897303a411343c7878e0f2425c4649810e109454486488cdf0c3c189882a8c9310a40e44639862a0c3c40a4425810e2af2210c421084a0cda31bc367066d092e18a831104951456189830f00de0a5c162827b0a1e1452124c31506220d6c124462d800e233a125c013049509ee1888313008e09ea127c35b049d18a617581ef0d0513c607084f08c3f0f4c1bf42d1842a0fcc23441bf837e0b4230ec3cd02bd0f161e383c508d1026e06881f70032026a30dc41f0399185e20882e1085d0fbe18d8319063a1ed43db82750f650fb61f783ed066d10c622784308c2b0e4c1dc461382aa1572308c2410835076647a88fd11e60a6c0ec460f869211a2306c33507bd182e5a782a48bf3037411145f1955200f2144c3c9051116ee2dd85f902aa053c3a845bb8b7617c22fdc61d029e1da20ecc1d90bf61c3c0e887208bf707940e9879083b31ca40ec87968b77183c0a885ba8bf31ca458e88008beb1ccc576880a80832a8c02045e38bc61e740a985da8bc705442f1438986ca0e222f9c459077d17b627184cc8bd300a4443421f88f62ad410f4093811e024c4d64475867a08e2084c147021111ce06b8474882f11cc20b448d883a2d1a0ccc1990919179e1cd8ac08103108404042fb883a0bea2ecc1fd0cdd175e1a283368bab) (ReplayFast.packedGroup 6 0x11c00582771439072613781c9050904960928123126e26744b8899b04fb0aa40a3827c8393022c227888b005e116453f886d0a520f2c0e4414f85aa053c0a987fa83bf25bc09389de8327275c08c896e82d30ea416640a9928a046449a408b8116077c08189770286040c0b483050152022c4bb81df01fa04dc0c9416985a2022c081897703be05a408c812314620b9415382f685a3022c07b80c701fe086c34c82d107420312168c21b09261a6210dc0bd016a027a045c1030452022c0ef81428117040c114808b015204dc07e8103060a077c0c94197824e00ec4ab4193877e0542045c1030452077c045814282d3077c518810305ca05a449a896100da0bda0b4c1170246086c0b4895a8117077c07b80c701fe03f418c83a106360b4418e811903260e340458197029e00643684193866a0da41b28161054e25140e389ed0076064a18ec3a101fa03fc0ef80f7018e24d44b0806d063a0c9c1c6431d92c20cd41b4836502c2071c4c581650326053c32642d182060b4218dc319074203f407f810301ee031c08b81230636086c18e8385064f022c325431d871a0da44ad892f00da0e4218dc3a101ee031c1728135018a1a6218cc103063203f40ef815085a326344a98a13137200ec168431996760b92182c305024a048c4c942e585ca045c091897482a3158418b815102a617940c885da862f0c5c0a88b4a862f16440a9866c82872d6c0a14305931a049c50a42e5931a04644f741df84de077c18b42a7928a01b44d341df83be09bc1538035020603f405382e512ae288450a8a1f067601cc2d542e5824e265c4c683b30ac1077e18281df05ca040c25c42e5824a048c13789370206049409189930b4e25a20efc30504de048c08b838f071629bc1b4886d02062a0c4ba821b10c20b940a381de862f040c25c828485cb0b9436b41df8ee6077c35a4305805e049402180e3024609bc1538937014e040c0928123054e264c10d899d006a266c18282910af613f40398491001d0c161cc896885cb07dc0ef880d15061f82158c5bf0279011e00382b080070cf414f806f0a66128427e8003008d0b56591860485a301bc4288a2a859b00e41b1868f0b8d0ac600588a709160c9c59442a984fa054c4344255825e10e412a408b87da022a153c5fb07150a5e0bf8232850b2b840a881470ee909fe19d885e84fb001c1a1833b09760d4c0a288d884f313ec163808d02010956046833684a30fb4206416982d21dba123c24704a2162c029858484a3013c02885a8848f165c2ef804d0b5d08f622e82d4846b1e6432881950f0d08ce04e8160839715040e3418985360b120b3c1a9045100160028344825f00142e440f5800a1872065c0050d4103260028682818b00141e240c1800a0b4205cc0050d2d027600283cc811b00141a3408b800a29b202bc00508d100ae00280ca8053034c0f386f1081d007615f87c0802b01ec353400d8ca60ac43284005910e0034015800512120034153802a800b00a41728015060a015c002833b0039015e01482e5002a0c141488005084a06242bd40478922233a002c00510ea220c2b5849b00ad003600283170636221c19f800d0676011c148823d0a75011e1728015060a00ac0818559001a1964443833b046203c419f80c908ca0504002831b0632011c441829907de1ef43dd877104f204bc437825510fe091c471404786761c02006c8f710fa032400280b90086226c01d85dc800b00141728015088e0034443833f0bd20f2c0158305050a0f842008291008e21f4024c33b0a75011e05c80c9008603c4443865904a214f4023833b122d003600680c5000a073c0b684d30ac600ac1728015088e032418b80b90632224c43988ef008601bc01d85a30b361674208846f086500764438425067e0c5c18d802b119e0274166400585ca0054182800d000a241443988870bd2240c19f800d116e0cec14c857b105e23ba002c45b018200dc02480b90182027c443802b067e17a4002889110ce227c44d833b053220bc2bd4005819202e4021802b110e0954002888310fe21c4009801d092e13f443e833b164900162f48887067e00ac12a84250116001447c408b80560234091803b0b490016009823301e20f2c47d80470009012648888b9046a011c024889704aa243c00988790796221c2f4833f084a03c4002c005097e26640b981608093116c060803783962472006c00d02ce00aa006c2e5002a00ac01b8305122221e444385e9000e183c14b800d092213f42bd890c806f02e40648043005617a41728015088e0c14443833f008a03d418b865904a221f442e888310ce012419d83c3047613cc27a850f090609f413f835506ae0d4c15482bb056e0ecc1d885670d3e1674045803684a30c6418e80070a7a0cac19d8339113624844678251091611fc48a453d800e0cfc18b831b0e02226c01d806f119e16742cc8491056e14f41aa4701867e20bc2994659910e21c447b800706761186299818994ca233a062c5e9031a118406280f7031202e420686588dff04845a246fd80e22a2a314c1910f8d183e037887888ff004c23f4551829613ba194c0d90cf50b9616c8831062e154419482e507b220f418b831b074518060ce87fd0cce067c3ca4551862e0c6c18c88d70b9e0f642a845d18c120b7430042e1906e211216dc2db1066)))) (q (q (ReplayFast.packedGroup 6 0x89420b885685272734366829d05250d5e40c8811057619ca1aac05300a2189a18cc0bb06310d4e33e882d057621021a8c49307bd0d1e37f89e0868b0a6c14f89b2868318fc062401d856a007219fc36f06da04920a8c21502a10cd603b8aa6866729f4195c00b08110a664fe89ab053227fa193ca7f02810c762c98607057617fa032c0650b9e20ac15a867a8637102c06583d4863302cc04f431783d61b22008c15500210a3620c828c84fb002c4b941cd839a09f20dec39f03790c16151840485ef002c1a8412b801604aa046c0f701190bae06886c085cb11b41db415382a6289a16ac35d0d71087e0f6821e85a30e4c37941498292142a03bc00b00ed053e067814e8397072c33f413b82760b44329818f0cb90b460ca819b0f11078e0f1878e83a3074430942cd81b6199a164c333077e0e7434742b1863e01ac17382e90dd10aa6549841b07e90a9e5468056852f06845b14135826a015a13ec27d0aaa1cd2145c3ed0872015a142c459089509f60f481e70d6509e621c838c84ef1bd4103408d818e0232123c6350e760ae439f423d8c6a1cec15d8742846702fc11e41d383a607ac36541c78466071a0dfcb17037e04920fec4a51066208417186e283bf081c503411f8706002c2cf811e839b07940f881f30db106fe22081be83971a0433280ab0cb507264f28983024228320d2c33b067228320c9c00b1281060e1e580f882d7002c4f08a03024225fa0adc6670ffa0aec3fa41458f5e193c16187aa80e720841b087f280e301c403989388287064c0c5410181ca295207fc0cb07150266206846304f1016621489288073135c268816a801f04bc1f0400b8016040404c83bf028a00e2005c0990202056c007800b03060efc0a18a8d073a11641e5810500b2044c0d280fe828706a40a141bd873a0f520c1c099020200e41df414f809a0b22080c00b088a02640de800f00160cc41de818314aa041408080b101ca2cf40a78204830702640de8211077a06a40c141bf86ca0e320dec00f02b6050a0b4c2c30ff9056e1378098828f05a4119414587a62a3204cc00f013205140a981470b99051630281450ef90266007815b160a06f4007826d09b6051c04c8646837b1dfc0a38840820304040824183818a0f720a7c21114aa02cc0a7805703060732091c23f0245065e07180a082d3060c0bf810482b7003c14241518326015a0a7c4570376061a07fc20302b6072a032c5cf1041003e007806501fe2a3c2b980b50206295207fc00f152e03fc0078065151e002c1018201089202d409bc0bd014103fe00780650ae603fc54780bd0742085c09b861b152e02745494137826e2a5c007413b8f3618a43354137801e01942b980fd01fe2a3c05e8137039a2d340b0413786ca108c19b413587ea0fe419b412785d61af208ac115023319d408bcb371049045608a82c1057a19ea08ac67f057e20f2077c3350229019600783a1001601941df81bd022d0196007800b02322a5c1b483a1042e110402b83ed032606ac082802d01fe04d40fe806504d609bc0774119801e045e1d08b3d077d024e33385070ff901561328a90801f003c02a81170126077c5278a8504e1024e0078055022e024c572831702a2046208bc02f10a9024e007805502d2040c4458317001617dc09d80b50142222c2f18a850e0e16ec0288297024e09f202ac00f001601540ef810501fe045c29a80b1016a04fc53f8093098a081208bc039048d0156007800b0402081c20f805515ca041407f8093027e02f40e684c502c1024e01c83a50d1d01560058207001e040c154813c801f053c00786ad001607e453b8ac90229003e1538105026e03dc0a782a7149e06bc0b482170016029c0df800f0ce2015c06283ed021a081422383d9022e0a2c15882cd032e024c1d98570801f293c2e982d103920a4402a81271432255450d857b09fa1244037800e80ab002c0e7898f1322264c19d857b076613d424186d3068209dc34d862b0cbe0d5c02a82eb0d9d0b462e9811703910a9e0a78217020606a40198039089e03141ee83df02ea09c213ec2a7059a24f413e89ca852f0a5c153400f8076003a166c967024e274a158c5fd02a6208a14bc92d12c609f44b3414f829e00bc42a8297042e002c100810d0562041407f8137018a0cda158c02f02060504154c03907a629fa153c959024e268214bc02f001621541034277928624ca0e4c95f024e26fa0cbc965024e27420b4c197001607240ef8169048f1a1c52a41df820606a401c813c83932c4c0dec1fb005904660de865700de046449941bd92be04644d241978016085c59d81bd02d22b9409f80bd016a065c52280a0837b2cec08182b0832f080410382330c35064e1fd83f7066d04b6086833680cb085c08681bd066e00ac1fa8064824b102c02b4123860e09c208bc24702a617ac34a8674815321dc47385b31225022e52c838c808f21b4430400b801608a404581a90072011c0928117032602a4091811913e609f44f841258a2228c2023c08b024a09dc0ef8123024e288413e8a1e8017072404581050286011c045812d024a077c13b800b032e048a13bc957024e24d2023c0470285048e4cb827d1329045e08b812312d625ec497827d12f1011e04580470ae60ac2023c21701160da4016838b071a0ef451c80b9017a0a5c543400b800e) (q (ReplayFast.packedGroup 6 0x1aaa0c5c02d044205040d5800b0e8a0d541f141418186088403b8217035204f61968103089d030e10b826f0442001454b402d80ee085c07e8141018608f40c581570442068c0e3832d001618d439380d90e1a0634016874503d2153405cc4e909a605b2016c13d017200b454b423d8442002c0d383fd0479088603b821706560acc110826b048d088600586350e2e0cac03b821707020d1c3a0836b0d562c1422780cf0e4e03dc0ca822109d2136458386710e750cae195800b080b1d0c31a826b0d45100e17a87f687c3034c333403982b2076c01c436b8806073c005836b14fa01521b5c32d06d6002c1f04403839e002c1a3838109720f86355872703ce1c321dac64f031e196a1c0c34706d7038c2ca821684c30984218432b868e09b41954347865a293c123c00b081219c412341cb8396193a196c00b08c9085e0058217065a0c7c1238409066706a4338432d865a002c460432d865a002c1a3432d842e002c19686ab14ee1ab43a287430e1a0ccc0fc871f01561c5c0d18a4f08110cd616186e2865b085c582832d00160cd43a283558c6a1d0c38682c3029e1cfc56e873c866b002c31a8b050e8603a416185570e7d0cb610b800b0c6a1ce4582842285070224027867506aa193a027c04d009e1e9213fc2830ff9085e0e2826f083102360468104842b01141964211911a28f4548403b938200ec4e289ad04fe270a01dc9ad001608442dc893b00762582108c38914de0cd20b2c3f50e7104e61a1836a8227011409c811281e70e8446640c7870211cc25d4045842e031c478861911da0ed4079833b11620594022846e818f031c1da834301e608541088b190fb90f5607b8104876b23fc10bc0c701ee08440e38217042210621d9c3df0bae04921cbc06f129504d606a8134871309bc59d42a781ee031c153435f86720d7a1aeca4b06b9051e22f814684f3115c22e80cb04f10e1e122848c8703033c06880d30b210c9e0178326869b0d3423d847110850d363fd846d0ffd0aa6132826f000a041423483bd069a22ac1544185952206121b7c4f3080613d21b5c51316610b764ee89d512da1bfc4ec415f81ba0874276849d007a009c40d881505ba204a04ec09d02bd0da606780d30c65082610682090e290d961c9853081170d94045435b888a0e1a196c3890b8e04941c3427f87660ce4005827f065a0e021a8c2af11ad0d1e37d8741029a16e219ac26f066a071219bca0312fe0d1c4fe428588be119c07f828482bf057c0b043298ab62c340ae42cd80ee0efc5a042b387e62b9a089c11300ad052e0a582b30a5d038607083290ff1038607082cc850f1fe433d819b0f5509860ca819b0f0908ce51e82af094a2232109c2f105020ed4192845716a907661de82a882fb253c03789b482270dbc089417b81d2155a077c17b02c100ae0be80ef0055075e40a88290ef50746355873905c61cf20e3c26f00ee113c0e2c00b0e4e24ac3a041c18e4e13c439f41bf86b62c2c121415b84ee0712077c1c101de058a093c7b1024e1eaa0a8c79b0e2207ac35f4135819e101205fc36b043902de5078a09130a0b544f3405583521022002c00500aa02dc1a884430872111400281a908160f4c04f84410426076205bc05508721114002837507b202fc09a82630aae29240d585bf07162cec05b8057038e0ff40e9815a826b0014138823f00aa0f6446b40bf80aa0f6421c80050422068c0ba8260813f01dc5a0821700ad01561c78005800a09ac02a809f070a0f4c19b824100c9027e5a683e080ab0f640de833107aa0c6c0df8369017e02dc04f400589260e14132826b077a04d402a800503a20a1c58d40059672090c1cb84390c1608cc0024055882a015209ac3bd092609941c2843f02a22c6c09a81d680ab015445581348883032c2204493969a0f72130c49304c112ee1f28624894b117c09f40c98d1e0fb406440a981762a1a04fc09f0151128651e824289371744301448b8f2a13c43d544838f561e9417387b084ab0e1412a40df8016037a23fc26f071504e61b6813888df0a7c37e446995220412147c3930f010476005811c83a7074c14744658e4e23143a0446380ee04f45a043c38b8205543b1426184e2098411f83c2884f006438641398272044a117c22f0da1071e1b28213084e071c22dc21502fe032a224c2b50c991096037893082b70c741a9815b0b1e0d5a0ddc17f0376015a190ca67129907be16087a483a3184409a40a983a2031c47984250151078e1c9877883af0014121415f82fa05fc0af832100550746108821303c6075c0f781d083c707bc0f181d68387156c152415f8056070c0b140f58892057c31f80f48893071c31f81608883001419b443388420b5a0e9c1d30ad21b42216c00b12fd10a630180190dc5037e06f842c85630ac4354883e884b21dc479803b1129108e16087428833002c2e144178cfe191c333862708ee009418b440f801626dc4d1812112b904764bf89e1023a27ea1afc23906be09fa202c0d10b390ffe33985e70c8d0fee3fc82c30ccd0fe61eb833680e301c43c143f58dba00642fe43ef803226021e6c26b071d0e461c885c0837306e426184be878b0cf43bb43c380ae00141ff43b7911e1fea1d8c61514b60cba1d4c0d90ab90e462e283838586161a10fc00b1496139c2a2821e86c700bc089435d8aba) (ReplayFast.packedGroup 6 0x280c1be86aa817f189c1ec82b50db9027e04f826b0dc9027e13186db013e1b44313839306fa00b406c81ed09dd02e617b81f314f21a7204fc6ab08da0df405f80b90aca152c04f40bf83e61af205cca730d39027e016861504c61b6a04ec20113f502361c48aa6806f0d1414e89ae806306f41df402b8b420c1200ec3cb003a107c0b1401d806a29bc13783cb003a00ac0d58a2d02fe0c9c027836d075900ae00e83cb07b205dc022401d803a02c401a8036803b00d413783cb011a007421c8389006203d422d847e803b00d4537802b00061aac1b4818d02ae0072015c3cb011a00d4537811f00560d8c0bb81ab02fe044a015c02b145d0236077832680630dfc018809c803b1aac393870d03ce007201ac08d088e070c0468447006a07ec22a4035800608040d68b51011a0f641488447088a073c1e58157013e09bc075803505fe02fc0c6817b00ee051404980b9043902fe0e280c8813f04f404683cb088a03e40018201035a2d441ec8291087a043c04f8b15017e0326300810a817f031c5a881cf02ae063400e840f032601bc20b8592811b0f2c0b08057858e0f7a00ec02d0d5618d43868727009a02fc0b7400d803a0032001c00308861114052400381920f64046805714ee0c04052810f0442032407983d914ee02243008a03135627f40018948844306ac1fe88d68313062425741978312150a0c1c189096105560c484b482330624259410f887a013a079c0f301920f640cb8a770602002c2fa88df023205541c1810e823329dc06483d9001603cc0cb85f506022382087c00b078503ce02b83be819303cc04680570602029421e80c5009e0f7c20580c881e7023402b800b014a10f4062804f07be102c1f8807115f60a4c33a40c98ce21492046c0570876013c062830306020f7c1f8806480af032402b83cb06fd015e07980c9074e187c1d5845f14ee023402b8ad281e70c6422384b6811b03241d583a708be023408284470632015a064c10f01e6023603b845908be29dc0448b2f096e023408285b1123a061c02b83a5019229fc32583c905320cda087c45f14ee03cc597810f07b206ac08184b70d49043e0798301021e094c17d410f8d2212dc1498119085e0192079c301032e111c181868d01e609c408f810f0306176210bc7090c5d07be1a1836e832f07bc436819683df111c0234189831207bc13a831504ba085c461888100de19ca10bc22d031209740f78217062a0a5411e82f1101d07be0f78189045a0c541898263101e088440841ef846e085a0c4c21703de062411bc29f0536231a0c4c1890476092c29b84f3046e085a11dc1ef042e0624188830f124622fc11d808f05de147c27c8a2a83df08b411e82f305e20b6410b81890492092c016853709e614fc0f7829f116507be10b802d045a114c228831503de203c41382e504d2208a124c22d047a0bc418a823b048f098c407423d845a0c541888263102508ee10b829f117d08b631c8313061e08fc4154221862a0c4412e82131025085e110823f061e085c18a88bb0d0a01bc43d42178312088410b83150622098c17a8812842f22ec18a8311045a098c36d8813011e2464178880f00a6085a116c315061e08fc40a42218cde0c5418982631021085e18a87a28313222410b84f90a2e08b4450889906260c3c1108188842f226410b8291047508b644c8217052208b211dc57b114908b615188a5113a0cec243827a842f085c4508313061e0a7444c88a5067608ec27c8517058a08860378864842f226414f886511320c4c187851500de227416283c90a2e13e4299833d165a22a20f7c24909fe14b20ecc3bd0b7d071e0328671022906ee06e85f082830e140a041b78cea066c3d241b585061b72069c6ab01a603442db4045808a0eca0ccc0450b95062e02281d880570114015409d808a02720bdc045037503d602280f482ef011419f415d808a0d0207fc04501fd051e022831a801f01140074141808a0a2a09ec045028d049602281248267011412a412f808a04ba065c0450195031602280c48247011424a4057808a1e32027c04500ad010e03a828105a500e60b08692806b29fc553401f805a068c0d4804f006a03a411681fb003e18d433e865b0c9e19940ac835b164227e44a3837b0b5627da00fc04f01d208b40fd81cf14ee048c00f81a3035203a401c8a77008602be16085570db9010e0d181a901d200e4021817b03dd010e0c681a3035203a401c822d03f60b0409985570fc900e611681fb14ee00b43d786e70fd201340ac815d1351007e02d820d01d206a40c680db027a1ebc37387e9107a013403c8159061e00e40bb844d036a1384057801f0085036e06d80cf0dc504f60c6833505861eac3f38133809a056401c8198824706a40d187d304da0b0c3e7404f94ee013c3278593035219f409e8627003207c409981750cf606dc16c812311ad04ce016828312b9013e0d4813d005a013c30387af14ee1b9c00c8132809f05040d481450bba06a409e802d01da0c042ab86bd009e12020a0c1a9027a0b040a080ed0602155c01686dd07ea04ca0a0c1a9027a0b0c0168a770dc610a4099413d828218d2016c00b044218d4016813d035205063a182c305821cfc0ba8738827b030c1108077027a085a016c00b0e1a002c0a087430e8a00b438b8221015606ac38f818b0cc2))) (q (q (ReplayFast.packedGroup 6 0xb404787cb0b1e004403c8672811f00cc34080e5011e199a042c58905b2021405040e58c6a04b433d80330d02020433e81410b261a2c02181090c8e039407a41098c6a04b433d80330d02020433e81410b261a2c021837d005a0e541dc81090d62041c33286d50b1105060198681010219f431a837d071e04b433d802d160a04f4021864f03e6281c0fc8665039604240d78646827b07dc52e411d823a010a096c26d0b26020413180330d0219f404f80430ce60e4c01381530c6904060198681010219f4075c37d0c69027e073809f0cce03d4136864701d6164a07ac033035e14d433081ca81d700cc34080810cfa098c3398393013e199c31a82f70a9215142a38a5f06fa292433a846d021229ec33281070daa185c33c409f810219f401986810c6a0df40f6826d0b26163c1318672811f07a43274079950a191a019c64f0066027c33380810cfa00b431a81e50602010c55684eb0a9611ec136859304c6051c339403380f2027c327867b0cfe180404781ab00660af433a40338cf6027c333802d0cfe0adc33b80810cfa18d40f287cb09da138c11f851902820ffc1d282590065023e33d809f0cfe00b430086670c9e0adc33b863503ca1f2c27684e309d2134c0b681571482196c0ac8665022a0f5c11f8241011e04b41ff40bf81d6010a04fc08101be027c2c980790cfe19f40168635003e089c021801901ea19ec37b80bf0ce503d6040801f149d037e00f88d4813f000c021859300f219fc040802d0c6a007c00c840712fd01e6001802d008601e4332809f04da19ec1ec864f0cea0ba40ee866703ce2a8204fc04307b2193c141809f027a00ea04fc04307b20a0c33a81cf088e037a03cc09f00f1037e2c98043010218d400c896505d219ec183826301e901e600180810cfa19ec23c804300f20f6432782830cea076c17484a8813f09b42c9804300f2020433e802d07b2193c33a828303b600ec223830704c60c943338673016211ec2fc82eb09da0b8c2718679070e2a7a040c26f0102037c08081ff0086164c31a8019005a260c2238985013e257415086748203193c0408a950086040409ec1f10c6904060408a9504de010c2c9802d07de18d206fc08101be2a5453e86810c9e010c0fa802d0cf62bd4502830904de08a4002816703462a5c1dd81ca81bf037c135867a81bf1a0431a808104de164c1328673004e037c02180e503f204f408081ca827b14d4040c0810c020b1c09e408184d619ec333802d149613b4295847d04de164c06e808111ae04540aa832305b216245718281161a072a0aac26b010204ce04f8114810309ac33d8667005a292c276852b0266173c1ec826b0cf6199c0168a4b09da14ac09985cf02aa0b6457a8589010202140de83bf066218da0aac4ed0a56199c135867b08fa09bc2c980dd064504ce333826b0cf611f4137859301ba0554099832282ab0fc430883d3151a013a099c68105ce19d4120858902662bd20a3c393004e0bdc18b86810602010a019c59301fa051c01380330ce5051e2c983af0cfe11dc01681bb0c6a00641be80430d020c0405f827080d70ac403540eb850603b2052c02d0006111407540918122029402141418cfa18d4339866706ca19ea09ec43104c20ed2046c26f01190476141803a813300b44a4408f813210b40b5800b140203b4047811d071e04be0018042823b04740b5800f825e003a04cc16b08860e3c5a6811d001f12f4082800f013104060d181008267108427b411382aa132c098410b873203b207ac6670cfa164c1e7867281e70bf415285570482032c20d84a3006a0fe4058817506020aac027836d04ed023613381d901ea023407940f58a721032079c0cb04ce0e3c46a800308120dd402180e10baa024c0f581e103c61baa065c26d000a032c00183cc819709ac1c780cb04da293c222844304d62cec23180eb8122010a065c3cd02662cec2df838b019603ac19280b5027e098c08280ef95220aac10840eb88860e3a062c02d03a62812007c3a1152e003c07583a1152e03bc20680c50d320fc453040ef81d6051c54b40eb952e0e840758330801f03ac007406780ce2c9a076c02d135503ae0a082c881b729041218349030903260c78630817f08fc1d140af88560ebc1c7863506fa010c01681f703bd027e15486af077d010e3138043066a189c05f86ab015e027c37440af808603b405740bf84d600b436880bf07ca010c23b86270342089427684e30b5a098c36d832f0dc902fe3138043058609b437140438dce02fc31382b90dbe0fc415f86dd0192063418f802d03521b441ec804306c1032607586d10c4e032437280bf005a03bc3638195075213b4295831f01b611e437382b9057e1b7c36e83f107b20c8c021c2d905be010c120842081d723542d686ab0dce189c52a8229016202cc0e780f30dba0f6407540f3817e0afc31340eb81921b9405f831f0dd215d415c82d901d60b7a077c0bf063e189c06d80c90dca1b9c15c82bf0dbe1b7451e8ae3047e0f6413986e10db61ba416f841107262c2423582cb0a4503ae56786de81931b9c05f862705720afc36f86dd07e206f40278279077d02fe371826b0dc609b437386e30c4e1b9429086d1005a02fc0c683a909da138c2d68263065e1b6a05fc6e70dca189c29086d1005a19c424486df0d8e065405f86e9071e) (ReplayFast.packedGroup 6 0x94015800d00820afc35f87c30f7202b419980570f3604ec3c4805b0415010601283d300462a340158a7f05b2000c31080a70caa194c32180cf14e211e43cf862e805700442238a7d0006010c01d82b50056009401cc1eb0e1900ae179802a804b00ec012812f03ce00e41798011056a00ae011845f088e0f4c00181d30fea00ac1578b35015100e609781db03e2079c0018025018e0f4c0118a8d14fe111c16c8039008219b201cc3d9004a000c1e98023088e00ec15f81d500ae00e41b685d6808319ac04386450aee15e4331847901c500965ab8023888e10ec092822907b210ec02783f1088e00941f680c107a600e41b886490512008c092803b00061bbc0208235089207ac10b40258006074a011c00301be10ec02783ed07e204940608443088e00ec1e983d90006074c01c810706e2043432480d3004607c4020810a80471aac37c8209012a034438a872b0e5a0094030807b0306008c28d824e81c70fa419140d9801e17ca065c15f0195019e0908066803f016400f408d80861d0c00c808c814b00a422180a48063003c01840d5801e2a5a024c32102fa01241a1893f00de267a00ec01d0721034e00e82cc80f3007403c4033803a00ca068c01d01a5031e00e80c6819f007409a40cb803a126a05ec01d063902b600e85e0814f00742c5409d803a170204bc01d0b0d025600e85b6811b0074303408b803a16f2043c01d0b21020e00e85ee8103025c00240758462290c23a405980b2003c54b8003077e0e7c1ce83f901f20f240d9811f081e111c14981b480cb003c1644059801e0b24202402f801e0ebc13e810305ba137c017404b801e2c42023c00f077d00be00581c88053003c1c74023841e044a007c265001e03ac234400f8482062c0758671169a0f6c0258023047e09040458b4d151a03ac00781050436013c54780ee804703ac011867101960c2417c4023848203ac140804b071a0d9c21980bb017a08cc082400f81d6003a00ec02f00ca0f64053826d0022001400e82bf050d007601780650006010c1ec8005008e00b4053826d017e1a2400e840b0f5601d4014811d106610f42238201021e008c12f805880cb020c137802d04da011c03280a701c2020427284dd09da138c2048267005e023446b8145022a07940438815072609041fc841b0bce095c3bd8245162a09641b980030356043404e408780220d8416182d910320e4c12083f90836179c12b825b0efe09140568b1506e6041c08684550fd216340d881590fa5020e136826f0ba901d606f815080cb0674023c0a704da1fe400880a702d200bc15f803b87b20012017c02d014e09b4017803b050e029c0c686010ce2153a01dc02f014e09b41438011005e066c14b818d057219c43d3402f80ea029c01781cf008e0732017c0a700760194101808304da029c070826f07ce21540cc802f010e025406781c0812b00bc04a80cf85b2038a043c7f9107629a4043409584da029c070826f09e20edc3fd80950a4d00ee0088075014e081c021804d007501d638680a704da00443d580cf024e05e424182c305b21ebc15c80750f4d033e245879503da1ec2051c7350336190203ac0a707e201d414080a3161a080a053c8d501d20f9c4368123014e2c14137801f02ba0f7204bc6ed002102561ca8774810f039414784ee80e70044026804280cb00ec1cb801080970aa459e404180821aec31081950d6d01060208625031e188a020c19b03221b12011caaf0abe0802010c2bb0021001639c8097000a208c068804301b2208409e88270042033c046801100e6045c16c81fd00ca10741f886710896013c0d382010652187c5578087146e056a010c00510461ce4068804301b2208409e8827012e00b42fe816501ea00843f9801f12fd0086412882101aa11e42c08583069607ac18b8041058613b40568021004610d4255809500961e9207ac0f50fe616d41e7880f047e173a07ac02d035225fa06cc0d100860014411873901b209b40b280f50a421fca07ac26d0bfa07ac07a40d984da034439c8097000a0f8c06c85b50fe6208c2fe816501eb0f3c12340d9803e02fa068c00510461ce401680d10fe603fc04f830101b2209c20981ed01ea13ba07fc0d10fe6001441180970e722084001821f104d034635681150d5a0c041f14005812e0344002826b1042004435680fe800b09bc001826b00e60b6416d81c7000a0f1c07c40d184de17f404b8739005a010c0b280d102021fcc2da821d09da127401e802704ca203a080c02d04d62084008897f035203fe1618824812f06dc3f980ff104a13543e680970f4903fe008819f0f4903d61c98246806f0d1401b8a0881c7038c09b40eb800a0236046826704de03fc15680eb087211142218285024a29bc00e81ab030206fa075c26f042903961ca8550806700cc02140df83ce079435540cf84de037a057c1f506f100ae151802a8143033c1f0409783220042047c00b0032034404b4073805a01ca042c02d03ad020610c835c80f30064302837d0c1100ce21385dc8023020433e80330d02039405780330d02020433e80eb011e04b433d8011020e0394333802d0f96139c263812b0c690046096867b006600440718085020204b407280e10cce19ec040867d005a0b443398527072a01e2008c12d0102164c08080e50cce19ec33e80330d02)) (q (ReplayFast.packedGroup 6 0x2400680010006002c0d1801f060e1d0c38b801101560b0438f800503f20bc4355814f0e79003e0018a4f000100360018a7d0001002600185210001001e00480038016000c00e80010016000c01481a9013a19c415c808a80070044005800f001a000c0168b6b05220b0c08180488007004c000800b001e11e40068007003e0b0c55b8b6b0eda000c11486ab14aa073c223804d016202cc00a8acf0ec1003e005800d000e029431d8767156e2dac016801706420904019856c801b002c003800f001a1902007c0010016003c0d48007057219c4006875a801f002c003800d0ecd001e000800b00aa002c20480010026002c21586ad045214d43558205016a001c334852b004e003c03b8037005e0942007c0710021001e005873e800300b400d810301d6005c010801f003603ac00b8339005606ac0b981030016003c00c802500460d3c00089d9129a001c2478b30800308e42798a3300220a7c005806f009a24fc126800101f50086505894f136a276c19e802080571004011c01f0036004408180eb002e0c84024833d00a2006200dc01b0062004200dc01f020a03dc005800f061a2374011800d02e600d4051839500e200a4319814903d2006a011c0230055006649c89b5135e006423a402f821a00ba01bc13f005d00d607e802e806300c4076403386b20fe2018c06f013100be00586fa805718f431940298016025a013c14d072a13341ea8552803f002c386401b872a037423d822301ca052c272833902721322004c009001a006c115801f0c0203b200fc301007a009a00dc447004d0026013844700360c0408e8029003e0022014c04301be00e2013c0a5004e006c1808acd15aa29f400581d10189009e0138103001a0c1c013801b03560c94059860d006a050a013c00d004e006c18080bf149e192a013c501004e00d40c3402787e60fdc1ef801b801a05d43008557019a05d40798263001a0c0421580430012006c276849d002200b41ab80bd005e00fc034820a803700b4595855d0055004e007800b806e00cc005895d0052005c20789af067a08e427984fd0a6e125c4da80310112004a00cc10303de267a009c00b1272048400886c300e226c408180131666267c00d8027003206e2018c031008500de019801100de029400580170076040c190817d0ade24fc01b80f1068623441bb807508020f041ee403b801601c2019c03b000600cc005803b12ba1094327403d85fa020201dc03b000601ca01dc00b12ba003401d80ed000600440cf808c8077002c0758017031a10ac01d89b512ba04840b88939135e040c267835f133e297c1e28a7b037100ee00580170252257201bc4df127d003e00787408063003c03c402f801e0d4a015c00f10810096212801080471c240644021800e118200bca11034a28344db823909fa12444a880170c5a277200bc103136e2544501806d0021003e06a800f04ca094c023400f875e030c0078021002e00940118a0d09be040c4ee402580b209ac010802504ca012c06c811505462a64250802b06120b5c05d835080570a4401080c304d602240d580470cc21024088802e804b036402381bd00ca0e7418583c90089008e061826b004a008c0e78090804b019409940238042008c0d484c080470ebc0618265001e005c0d28021031a09ac00480e1043a139452f8023016e0d84083808480470384004826501b20ebc0118031004a0b7c21b82cf05020e8a012c21d09ca297c00880890abe032c033808505860b82011c06b0abe0b6a010c04b04ca041406c888d0422036c1e882a680330e6c2f385ed0261005e06a800f005a261c5088a0b075e0b544f481b3008d002600b87fd001200843fa401780121fd401582c70f8a0fac1068083005a09ac3fd872700a61fc40138393001a1ffc1a683b702a606240218411080500260088009000a006402b4009801200ac51e8273002e010c041821301e61fdc11787ff00f6142428e84ad006d0066004802b147a09cc00b804300220064002821301e61e543fb87ff015e2acc28440198056008c00bc00900c600ac00b8a49085e0bd42d081a70235005e008803b04fd0026015826b009e1fec3e2857d0afe020c016801900821fdc13187f1004e2a7c1c9850d0a06151c00b80430602027c3ff80d7032e0bdc01f803d00fe01f40048484802f020c013820d0afa15fc01680a100f600fc01e8119032e005c02f8024808300ac02082f500850106008802b0426001404482c100810066015826b00a600b402d80430106013c05087f1004e00f400c872680b7014c041802b013e035c13583010ffe039c044804f0ff61f142be857f005a1fc4013803f072600f4004801305ea0c943fb82d90f2a02e419784850a1a01f40cb405785821ff2029c2630055013e3fd84990a0600ac0418263065e1fc2020c0230ff900ee524802a806f026c393402b80561fe41fd87fd00220afc01880048057024c39387f90a9e004415f800507b21fec1db87f908f2020c01683b1047e1fc2012c05d0869008e135804300461e5402982630ff61fc40418043065e141428684a7093e023c393402385da1ffc006c00d00760f6401283f100450096012800d0076043c03b8036804b003401d80a508960a34149402395f60a4a006c00d07b2000c223811c801b0f4c0118a8d06fe00ec1ec80030856) (ReplayFast.packedGroup 0 0x10016001c3a24001801e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16599 : (runProg 6 (evenMask 217) (s16599,get4 s16599 0) p16599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h122 h128
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u99 := (R (R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108) u116 116)
  have u104 := (R (R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108) u116 116)
  have u40 := (R u104 Z2030 104)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s16599 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7508 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z3071,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u15 Z634 15),(R Z6007 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2110,Z3319,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z6410 u98 98),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,Z2390,Z3665,(R Z5323 u86 86)⟩,⟨⟨Z1376,(R (R Z6948 u70 70) u88 88),Z1376,Z1376⟩,(R Z2776 u38 38),(R (R Z4593 u38 38) u102 102),Z5484⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z5798 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1629,(R Z7730 u116 116),Z1629,Z1629⟩,(R u127 Z3162 127),(R (R Z4907 u76 76) u90 90)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z6087 u70 70),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,Z2154,Z3420,(R Z5054 u76 76)⟩,⟨⟨Z1086,(R Z6564 u98 98),Z1086,Z1086⟩,(R u44 Z2467 44),Z3756,(R Z5356 u86 86)⟩,⟨⟨Z1413,(R Z7066 u74 74),Z1413,Z1413⟩,(R u127 Z2841 127),(R Z4749 u76 76),(R Z5541 u90 90)⟩⟩,⟨⟨⟨(R Z379 u40 40),(R (R Z5814 u38 38) u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,(R u100 (R u99 Z1799 99) 100),Z3212,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z6140 u74 74),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u44 Z2258 44),Z3517,(R Z5112 u90 90)⟩,⟨⟨(R Z1180 u88 88),(R (R Z6779 u68 68) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2596 49),Z3813,(R (R (R Z5387 u38 38) u86 86) u102 102)⟩,⟨⟨Z1490,(R (R Z7118 u74 74) u98 98),Z1490,Z1490⟩,Z2912,(R Z4795 u86 86),(R Z5573 u90 90)⟩⟩,⟨⟨⟨(R u15 Z531 15),Z5890,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u104 (R u99 Z2009 99) 104),(R u127 Z3258 127),(R Z4989 u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z6284 u116 116),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2354,Z3595,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R Z6890 u70 70) u74 74),(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,(R u49 Z2719 49),Z3875,(R Z5410 u86 86)⟩,⟨⟨Z1509,(R Z7399 u88 88),Z1509,Z1509⟩,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R Z4822 u90 90),Z5660⟩⟩⟩,⟨⟨⟨⟨Z146,Z5749,Z146,Z146⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7527 u88 88) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3093 u58 58),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨Z671,(R (R Z6031 u70 70) u74 74),Z671,Z671⟩,(R Z2130 u97 97),Z3325,(R Z5036 u76 76)⟩,⟨⟨Z1025,(R Z6456 u98 98),Z1025,Z1025⟩,(R Z2398 u102 102),Z3684,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨Z1392,(R (R Z6957 u70 70) u88 88),Z1392,Z1392⟩,(R (R Z2801 u86 86) u114 114),(R Z4736 u76 76),(R Z5517 u90 90)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5802 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1654 u88 88) u128 128),(R u127 Z3166 127),(R Z4917 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z6095 u70 70),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u44 Z2193 44),Z3454,(R Z5077 u86 86)⟩,⟨⟨Z1096,(R Z6664 u116 116),Z1096,Z1096⟩,(R u49 Z2510 49),Z3761,(R Z5366 u86 86)⟩,⟨⟨(R u84 Z1438 84),(R (R Z7082 u74 74) u88 88),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u127 Z2850 127),(R Z4754 u90 90),(R (R (R Z5554 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5832,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1892 u38 38),Z3223,(R Z4963 u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z6156 u74 74),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2305,Z3536,Z5127⟩,⟨⟨Z1190,(R (R Z6794 u68 68) u88 88),Z1190,Z1190⟩,(R u113 (R u99 Z2634 99) 113),Z3827,(R Z5394 u86 86)⟩,⟨⟨Z1496,(R (R Z7133 u74 74) u98 98),Z1496,Z1496⟩,(R u122 (R u113 Z2946 113) 122),(R Z4799 u90 90),Z5605⟩⟩,⟨⟨⟨(R u44 Z574 44),(R (R Z5960 u68 68) u74 74),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u104 Z2064 104),(R (R u127 Z3263 127) u128 128),(R Z5005 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6310 u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2361,Z3616,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨Z1300,(R (R Z6899 u70 70) u74 74),Z1300,Z1300⟩,(R u113 Z2733 113),Z3879,(R Z5415 u86 86)⟩,⟨⟨Z1513,(R (R Z7408 u88 88) u116 116),Z1513,Z1513⟩,(R u63 Z3031 63),Z4836,(R (R Z5678 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z5790 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7564 u88 88) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3127 63),Z4887⟩,⟨⟨Z690,(R (R Z6048 u70 70) u88 88),Z690,Z690⟩,Z2136,Z3359,(R Z5040 u76 76)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6512,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u63 (R u15 Z2417 15) 63),Z3701,(R (R Z5336 u86 86) u90 90)⟩,⟨⟨Z1397,(R (R Z6979 u70 70) u116 116),Z1397,Z1397⟩,Z2806,(R Z4740 u76 76),(R Z5525 u90 90)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z5806 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u49 (R u1 Z1669 1) 49),(R Z3199 u58 58),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z6114 u74 74) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u44 Z2243 44),Z3462,(R Z5086 u86 86)⟩,⟨⟨Z1153,(R (R (R Z6717 u68 68) u70 70) u88 88),Z1153,Z1153⟩,(R u113 Z2530 113),Z3765,(R Z5370 u86 86)⟩,⟨⟨Z1468,(R (R Z7087 u74 74) u88 88),Z1468,Z1468⟩,Z2866,Z4766,(R (R (R Z5558 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z475,Z5847,Z475,Z475⟩,(R (R Z1918 u97 97) u102 102),(R u63 Z3239 63),(R (R Z4973 u76 76) u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z6240 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2343,Z3564,(R (R Z5139 u38 38) u102 102)⟩,⟨⟨Z1197,(R (R Z6804 u68 68) u88 88),Z1197,Z1197⟩,(R Z2668 u36 36),Z3832,(R Z5400 u86 86)⟩,⟨⟨Z1501,(R Z7168 u74 74),Z1501,Z1501⟩,(R u113 Z2958 113),Z4809,(R (R Z5622 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u44 Z581 44),(R (R Z5976 u68 68) u88 88),(R u44 Z581 44),(R u44 Z581 44)⟩,(R u104 (R Z2080 u102 102) 104),(R u63 Z3268 63),(R Z5011 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2375,Z3620,Z5190⟩,⟨⟨(R (R Z1314 u18 18) u58 58),(R Z6930 u70 70),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,(R u113 Z2745 113),Z3884,(R Z5424 u90 90)⟩,⟨⟨Z1517,(R Z7434 u98 98),Z1517,Z1517⟩,(R u127 Z3050 127),Z4852,(R (R Z5717 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z5794 u38 38) u102 102),Z261,Z261⟩,⟨Z1606,(R Z7650 u98 98),Z1606,Z1606⟩,(R u127 Z3151 127),Z4899⟩,⟨⟨Z694,(R (R Z6063 u70 70) u98 98),Z694,Z694⟩,Z2145,Z3392,(R Z5048 u76 76)⟩,⟨⟨Z1079,(R Z6555 u98 98),Z1079,Z1079⟩,(R u127 (R u79 Z2443 79) 127),Z3733,(R Z5348 u86 86)⟩,⟨⟨Z1404,(R Z6990 u70 70),Z1404,Z1404⟩,(R u63 Z2821 63),(R Z4745 u76 76),(R Z5536 u90 90)⟩⟩,⟨⟨⟨Z359,(R (R Z5810 u38 38) u102 102),Z359,Z359⟩,(R (R (R Z1735 u2 2) u36 36) u38 38),(R u122 Z3208 122),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R u79 Z746 79),(R Z6128 u74 74),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u44 Z2249 44),Z3467,(R Z5103 u90 90)⟩,⟨⟨Z1171,(R (R (R Z6734 u68 68) u74 74) u88 88),Z1171,Z1171⟩,(R u49 Z2542 49),Z3794,(R (R (R Z5383 u38 38) u86 86) u102 102)⟩,⟨⟨Z1478,(R Z7107 u74 74),Z1478,Z1478⟩,(R Z2883 u40 40),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z5562 u90 90)⟩⟩,⟨⟨⟨Z512,Z5870,Z512,Z512⟩,(R Z2001 u40 40),(R u127 Z3254 127),(R Z4980 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z6256 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2348,Z3575,Z5147⟩,⟨⟨Z1236,(R (R Z6885 u70 70) u74 74),Z1236,Z1236⟩,Z2700,Z3866,(R Z5406 u86 86)⟩,⟨⟨Z1505,(R (R Z7310 u88 88) u98 98),Z1505,Z1505⟩,(R u122 Z3003 122),(R Z4813 u90 90),Z5650⟩⟩,⟨⟨⟨(R u15 Z621 15),(R Z5988 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2095,(R u63 Z3272 63),(R (R (R Z5024 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z940 u20 20),(R Z6372 u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2381,Z3637,(R Z5316 u86 86)⟩,⟨⟨Z1366,(R (R Z6936 u70 70) u98 98),Z1366,Z1366⟩,Z2764,(R Z4079 u76 76),(R (R Z5473 u38 38) u102 102)⟩,⟨⟨Z1529,(R Z7499 u88 88),Z1529,Z1529⟩,(R u127 Z3061 127),Z4857,(R (R Z5721 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7510 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u44 Z3079 44),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R u79 Z647 79),(R Z6008 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2112,Z3320,(R Z5029 u76 76)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R Z6412 u98 98),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,Z2393,Z3680,(R Z5324 u86 86)⟩,⟨⟨Z1382,(R (R (R Z6949 u70 70) u88 88) u98 98),Z1382,Z1382⟩,(R Z2778 u38 38),(R (R Z4595 u38 38) u102 102),(R Z5510 u90 90)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5799 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1630,(R Z7755 u98 98),Z1630,Z1630⟩,(R u127 Z3163 127),(R Z4908 u76 76)⟩,⟨⟨(R Z721 u70 70),(R Z6088 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,(R u122 Z2168 122),Z3434,(R Z5073 u86 86)⟩,⟨⟨Z1090,Z6615,Z1090,Z1090⟩,(R Z2478 u40 40),Z3758,(R Z5359 u86 86)⟩,⟨⟨(R u84 Z1425 84),(R (R Z7068 u74 74) u88 88),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u127 Z2846 127),(R Z4750 u76 76),(R (R (R Z5551 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R Z5815 u38 38) u102 102),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u122 Z3220 122),(R (R Z4952 u76 76) u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6147 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u44 Z2261 44),Z3521,(R Z5114 u90 90)⟩,⟨⟨Z1184,(R Z6781 u68 68),Z1184,Z1184⟩,(R u49 Z2598 49),Z3817,(R (R (R Z5388 u38 38) u86 86) u102 102)⟩,⟨⟨Z1492,(R (R Z7125 u74 74) u116 116),Z1492,Z1492⟩,(R u49 Z2932 49),(R Z4796 u86 86),(R Z5581 u90 90)⟩⟩,⟨⟨⟨(R u79 Z557 79),Z5938,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u104 (R u100 Z2061 100) 104),(R u127 Z3259 127),(R Z4991 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6286,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2355,Z3613,(R (R Z5161 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z6891 u70 70) u74 74) u98 98),(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,(R u113 Z2727 113),Z3876,(R Z5412 u86 86)⟩,⟨⟨Z1510,(R Z7400 u88 88),Z1510,Z1510⟩,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R Z4823 u90 90),Z5662⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),Z5750,(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u122 Z3101 122),Z4879⟩,⟨⟨Z682,(R (R Z6032 u70 70) u74 74),Z682,Z682⟩,(R (R Z2133 u73 73) u97 97),Z3351,(R Z5037 u76 76)⟩,⟨⟨Z1048,(R Z6494 u98 98),Z1048,Z1048⟩,(R Z2400 u102 102),Z3686,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨Z1393,(R Z6960 u70 70),Z1393,Z1393⟩,(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R Z4737 u76 76) u90 90),(R Z5518 u90 90)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z5803 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1655 u128 128),Z3177,(R Z4918 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z6106 u74 74),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u99 Z2229 99),Z3456,(R (R (R Z5079 u38 38) u86 86) u102 102)⟩,⟨⟨(R Z1098 u18 18),(R Z6692 u116 116),(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u49 Z2512 49),Z3762,(R Z5367 u86 86)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z7083 u74 74) u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u127 Z2852 127),Z4757,(R (R (R Z5555 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z465,Z5835,Z465,Z465⟩,(R Z1893 u38 38),(R Z3227 u128 128),(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R u79 Z757 79),(R (R Z6160 u74 74) u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2318,Z3540,(R (R Z5129 u38 38) u102 102)⟩,⟨⟨Z1191,(R (R Z6795 u68 68) u88 88),Z1191,Z1191⟩,(R u113 Z2635 113),Z3829,(R Z5395 u86 86)⟩,⟨⟨Z1497,(R (R Z7135 u74 74) u98 98),Z1497,Z1497⟩,(R u122 (R u113 Z2947 113) 122),Z4802,Z5606⟩⟩,⟨⟨⟨Z576,(R Z5966 u68 68),Z576,Z576⟩,(R u104 (R u100 Z2073 100) 104),(R u63 Z3265 63),(R Z5008 u76 76)⟩,⟨⟨(R u79 Z793 79),Z6336,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2364,Z3617,Z5173⟩,⟨⟨(R Z1309 u18 18),(R Z6917 u70 70),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u113 Z2738 113),Z3880,(R Z5416 u86 86)⟩,⟨⟨Z1514,(R Z7409 u88 88),Z1514,Z1514⟩,(R u63 Z3037 63),Z4845,Z5690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z5791 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7633 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3128 63),Z4892⟩,⟨⟨Z691,(R Z6052 u70 70),Z691,Z691⟩,(R u44 Z2137 44),Z3373,(R Z5043 u76 76)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z6522 u116 116),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,(R u63 (R u15 Z2420 15) 63),Z3703,(R (R Z5337 u86 86) u90 90)⟩,⟨⟨Z1398,(R Z6980 u70 70),Z1398,Z1398⟩,(R u63 Z2814 63),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z5531 u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z5807 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u49 (R u1 Z1678 1) 49),(R Z3200 u58 58),(R (R Z4941 u76 76) u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R Z6115 u74 74) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u44 Z2245 44),Z3463,(R Z5087 u86 86)⟩,⟨⟨Z1154,(R (R Z6719 u68 68) u70 70),Z1154,Z1154⟩,(R u113 Z2531 113),Z3769,(R Z5371 u86 86)⟩,⟨⟨Z1469,(R (R Z7091 u74 74) u88 88),Z1469,Z1469⟩,Z2872,(R Z4784 u86 86),(R Z5559 u90 90)⟩⟩,⟨⟨⟨Z478,Z5848,Z478,Z478⟩,(R (R (R Z1920 u69 69) u97 97) u102 102),(R u63 Z3244 63),(R (R Z4975 u76 76) u90 90)⟩,⟨⟨(R u15 Z761 15),Z6242,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2344,Z3566,Z5141⟩,⟨⟨Z1198,(R Z6818 u68 68),Z1198,Z1198⟩,(R (R Z2670 u20 20) u36 36),Z3854,(R Z5401 u86 86)⟩,⟨⟨Z1502,(R (R Z7170 u74 74) u116 116),Z1502,Z1502⟩,(R u122 Z2992 122),Z4810,(R (R Z5623 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u44 Z585 44),(R Z5980 u68 68),(R u44 Z585 44),(R u44 Z585 44)⟩,Z2083,(R u63 Z3269 63),(R (R (R Z5021 u38 38) u76 76) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6358 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2377,Z3632,(R (R Z5313 u86 86) u90 90)⟩,⟨⟨Z1341,(R (R Z6932 u70 70) u88 88),Z1341,Z1341⟩,Z2750,Z3885,Z5443⟩,⟨⟨Z1518,(R Z7441 u116 116),Z1518,Z1518⟩,(R u127 Z3051 127),Z4853,(R (R Z5718 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u38 38),(R (R Z5795 u38 38) u102 102),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1617,(R Z7685 u116 116),Z1617,Z1617⟩,(R u127 Z3152 127),Z4900⟩,⟨⟨Z695,(R (R Z6064 u70 70) u98 98),Z695,Z695⟩,(R u44 Z2147 44),Z3395,(R Z5051 u76 76)⟩,⟨⟨Z1080,(R Z6556 u98 98),Z1080,Z1080⟩,(R u127 (R u79 Z2446 79) 127),Z3735,(R Z5349 u86 86)⟩,⟨⟨Z1406,(R (R Z6999 u70 70) u98 98),Z1406,Z1406⟩,(R u63 Z2826 63),(R Z4746 u76 76),(R Z5538 u90 90)⟩⟩,⟨⟨⟨Z365,(R (R Z5811 u38 38) u102 102),Z365,Z365⟩,(R (R Z1736 u2 2) u36 36),(R u122 Z3209 122),(R (R Z4948 u76 76) u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z6131 u74 74) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u44 Z2252 44),Z3498,(R Z5104 u90 90)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6737 u68 68) u74 74),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2544 49),Z3799,(R (R (R Z5384 u38 38) u86 86) u102 102)⟩,⟨⟨Z1480,(R (R Z7108 u74 74) u98 98),Z1480,Z1480⟩,(R Z2884 u40 40),(R Z4792 u86 86),(R Z5566 u90 90)⟩⟩,⟨⟨⟨(R u15 Z518 15),Z5872,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z2002 u35 35) u40 40),(R u127 Z3255 127),(R (R (R Z4982 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z765 15),Z6272,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2349,Z3579,(R (R Z5157 u38 38) u102 102)⟩,⟨⟨Z1274,(R (R Z6886 u70 70) u74 74),Z1274,Z1274⟩,(R u49 Z2706 49),Z3868,(R Z5407 u86 86)⟩,⟨⟨Z1506,(R (R Z7317 u88 88) u116 116),Z1506,Z1506⟩,(R u122 (R Z3012 u114 114) 122),(R Z4815 u90 90),(R (R Z5654 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u15 Z622 15),(R (R Z5991 u68 68) u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2105,(R u63 Z3273 63),(R (R (R Z5025 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z941 u20 20),(R Z6380 u88 88),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2384,Z3639,(R (R (R Z5318 u38 38) u86 86) u102 102)⟩,⟨⟨Z1369,(R (R Z6943 u70 70) u116 116),Z1369,Z1369⟩,Z2766,(R Z4093 u76 76),(R (R Z5477 u38 38) u102 102)⟩,⟨⟨Z1530,(R Z7501 u88 88),Z1530,Z1530⟩,(R u127 Z3062 127),Z4858,(R (R Z5722 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5747,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7518 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u44 Z3088 44),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u79 Z648 79),(R Z6016 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2115,Z3321,(R Z5032 u76 76)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),Z6428,(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,(R Z2395 u102 102),Z3682,(R Z5325 u86 86)⟩,⟨⟨Z1389,(R (R Z6955 u70 70) u88 88),Z1389,Z1389⟩,Z2781,(R Z4733 u76 76),(R (R (R Z5512 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5800 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1631,(R Z7757 u98 98),Z1631,Z1631⟩,(R u127 Z3164 127),(R Z4910 u76 76)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z6091 u70 70) u116 116),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R (R (R Z2184 u74 74) u98 98) u108 108),Z3451,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z1091,Z6616,Z1091,Z1091⟩,(R (R Z2503 u108 108) u128 128),Z3759,(R Z5361 u86 86)⟩,⟨⟨Z1427,(R Z7070 u74 74),Z1427,Z1427⟩,(R u127 Z2847 127),(R Z4752 u86 86),(R (R (R Z5552 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5816 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1871,(R u122 Z3221 122),(R Z4955 u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z6148 u74 74),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u44 (R Z2264 u36 36) 44),Z3524,Z5116⟩,⟨⟨Z1185,(R Z6782 u68 68),Z1185,Z1185⟩,(R u113 (R u99 Z2632 99) 113),Z3823,(R (R (R Z5389 u38 38) u86 86) u102 102)⟩,⟨⟨Z1494,(R Z7126 u74 74),Z1494,Z1494⟩,(R u122 (R u113 Z2940 113) 122),(R Z4797 u86 86),(R (R Z5599 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z5955 u68 68) u70 70),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,(R u104 (R u100 Z2062 100) 104),(R u127 Z3260 127),(R (R (R Z4993 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z787 79),Z6288,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2358,Z3614,(R (R Z5162 u38 38) u102 102)⟩,⟨⟨Z1291,(R (R Z6897 u70 70) u74 74),Z1291,Z1291⟩,(R u113 Z2731 113),Z3877,(R Z5413 u86 86)⟩,⟨⟨Z1511,(R (R Z7401 u88 88) u98 98),Z1511,Z1511⟩,(R u63 Z3019 63),Z4827,(R (R Z5673 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),Z5751,(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7529 u88 88) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R (R Z3122 u108 108) u116 116) u128 128),Z4881⟩,⟨⟨Z688,(R Z6038 u70 70),Z688,Z688⟩,(R (R Z2134 u73 73) u97 97),Z3352,(R Z5038 u76 76)⟩,⟨⟨Z1064,(R Z6496 u98 98),Z1064,Z1064⟩,Z2401,Z3688,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102)⟩,⟨⟨Z1394,(R Z6971 u70 70),Z1394,Z1394⟩,(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z4738 u76 76),(R Z5519 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5804 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1656 u88 88) u128 128),Z3185,(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R u15 Z732 15),(R Z6108 u74 74),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u99 Z2235 99),Z3458,(R Z5084 u86 86)⟩,⟨⟨Z1129,(R (R (R Z6713 u68 68) u70 70) u74 74),Z1129,Z1129⟩,(R u49 Z2514 49),Z3763,(R Z5368 u86 86)⟩,⟨⟨Z1447,(R (R Z7084 u74 74) u88 88),Z1447,Z1447⟩,Z2855,(R (R Z4759 u38 38) u102 102),(R (R (R Z5556 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z471,Z5839,Z471,Z471⟩,(R Z1894 u38 38),(R u63 Z3237 63),(R (R Z4968 u76 76) u90 90)⟩,⟨⟨Z758,(R Z6164 u74 74),Z758,Z758⟩,Z2326,Z3542,Z5134⟩,⟨⟨Z1192,(R (R (R Z6796 u68 68) u88 88) u98 98),Z1192,Z1192⟩,(R u113 (R u99 Z2636 99) 113),Z3830,(R Z5397 u86 86)⟩,⟨⟨Z1499,(R Z7159 u74 74),Z1499,Z1499⟩,(R u113 Z2953 113),(R (R Z4804 u38 38) u102 102),(R (R Z5618 u38 38) u102 102)⟩⟩,⟨⟨⟨Z579,(R Z5968 u68 68),Z579,Z579⟩,(R u104 (R u100 Z2074 100) 104),(R u63 Z3266 63),(R Z5009 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z6350 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2367,Z3618,Z5175⟩,⟨⟨(R (R Z1310 u18 18) u58 58),(R (R Z6918 u70 70) u88 88),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,(R u113 Z2739 113),Z3881,(R Z5417 u86 86)⟩,⟨⟨Z1515,Z7412,Z1515,Z1515⟩,(R u127 Z3045 127),Z4847,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R (R Z5792 u38 38) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7641,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3136 63),Z4896⟩,⟨⟨Z692,(R Z6058 u70 70),Z692,Z692⟩,(R u44 Z2138 44),Z3375,(R Z5044 u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z6540 u98 98),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,(R u63 (R u15 Z2421 15) 63),Z3725,(R Z5341 u86 86)⟩,⟨⟨Z1400,(R (R Z6982 u70 70) u98 98),Z1400,Z1400⟩,(R u63 Z2815 63),(R Z4743 u76 76),(R (R (R Z5533 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z353,(R (R Z5808 u38 38) u102 102),Z353,Z353⟩,(R u49 (R u1 Z1679 1) 49),Z3201,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102)⟩,⟨⟨(R u79 Z744 79),(R (R Z6116 u74 74) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u44 Z2246 44),Z3464,Z5091⟩,⟨⟨Z1167,(R (R Z6720 u68 68) u70 70),Z1167,Z1167⟩,(R u113 Z2534 113),Z3773,(R Z5372 u86 86)⟩,⟨⟨Z1470,(R (R (R Z7092 u74 74) u88 88) u116 116),Z1470,Z1470⟩,Z2877,(R (R Z4785 u86 86) u90 90),(R Z5560 u90 90)⟩⟩,⟨⟨⟨(R Z481 u2 2),Z5858,(R Z481 u2 2),(R Z481 u2 2)⟩,(R (R Z1923 u69 69) u97 97),(R u63 Z3247 63),(R (R Z4976 u76 76) u90 90)⟩,⟨⟨(R u15 Z762 15),Z6244,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2345,Z3572,Z5144⟩,⟨⟨Z1202,(R Z6827 u68 68),Z1202,Z1202⟩,(R (R Z2671 u20 20) u36 36),Z3860,(R Z5404 u86 86)⟩,⟨⟨Z1503,(R Z7293 u88 88),Z1503,Z1503⟩,(R u122 Z2994 122),Z4811,Z5635⟩⟩,⟨⟨⟨Z586,(R Z5984 u68 68),Z586,Z586⟩,Z2084,(R u63 Z3270 63),(R (R (R Z5022 u38 38) u76 76) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6362 u88 88) u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2378,Z3633,(R Z5314 u86 86)⟩,⟨⟨Z1362,(R Z6934 u70 70),Z1362,Z1362⟩,Z2753,Z3886,(R (R Z5455 u38 38) u102 102)⟩,⟨⟨Z1519,Z7442,Z1519,Z1519⟩,(R u127 Z3056 127),Z4855,(R (R Z5719 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z5796 u38 38) u102 102),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1627,(R (R Z7694 u98 98) u116 116),Z1627,Z1627⟩,(R u127 Z3153 127),Z4901⟩,⟨⟨Z697,(R Z6079 u70 70),Z697,Z697⟩,(R u44 Z2149 44),Z3397,(R Z5052 u76 76)⟩,⟨⟨Z1084,(R (R Z6560 u98 98) u116 116),Z1084,Z1084⟩,(R u127 (R u79 Z2447 79) 127),Z3741,(R Z5350 u86 86)⟩,⟨⟨Z1407,(R (R Z7034 u70 70) u116 116),Z1407,Z1407⟩,(R u127 Z2834 127),(R Z4747 u76 76),(R Z5539 u90 90)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R (R Z5812 u38 38) u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,(R (R Z1737 u2 2) u38 38),(R u122 Z3210 122),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z6132 u74 74) u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u44 Z2254 44),Z3501,(R (R (R Z5106 u38 38) u90 90) u102 102)⟩,⟨⟨(R Z1177 u88 88),(R (R Z6746 u68 68) u74 74),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2547 49),Z3800,(R (R (R Z5385 u38 38) u86 86) u102 102)⟩,⟨⟨Z1481,(R Z7112 u74 74),Z1481,Z1481⟩,(R u104 Z2888 104),(R Z4793 u86 86),(R Z5567 u90 90)⟩⟩,⟨⟨⟨(R u15 Z524 15),(R Z5874 u68 68),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u104 (R u99 Z2004 99) 104),(R u127 Z3256 127),(R Z4987 u76 76)⟩,⟨⟨(R u15 Z766 15),Z6280,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2351,Z3589,(R (R Z5158 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z6887 u70 70) u74 74) u88 88),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,(R u49 Z2707 49),Z3873,(R Z5408 u86 86)⟩,⟨⟨Z1507,(R Z7318 u88 88),Z1507,Z1507⟩,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R (R (R Z4817 u38 38) u90 90) u102 102),Z5656⟩⟩,⟨⟨⟨(R u15 Z631 15),(R (R Z5992 u68 68) u98 98),(R u15 Z631 15),(R u15 Z631 15)⟩,Z2107,(R u63 Z3274 63),(R (R (R Z5026 u38 38) u76 76) u102 102)⟩,⟨⟨(R u84 Z948 84),(R Z6386 u88 88),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2386,Z3641,(R Z5320 u86 86)⟩,⟨⟨Z1370,(R Z6944 u70 70),Z1370,Z1370⟩,Z2768,(R (R Z4517 u38 38) u102 102),(R (R Z5478 u38 38) u102 102)⟩,⟨⟨Z1536,(R (R Z7502 u88 88) u98 98),Z1536,Z1536⟩,(R u127 Z3063 127),(R (R Z4869 u38 38) u102 102),(R (R Z5723 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5748,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7520 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u44 Z3091 44),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R Z6020 u68 68) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2121,Z3324,(R Z5033 u76 76)⟩,⟨⟨Z1023,Z6436,Z1023,Z1023⟩,(R Z2396 u102 102),Z3683,(R Z5326 u86 86)⟩,⟨⟨Z1390,(R (R (R Z6956 u70 70) u88 88) u116 116),Z1390,Z1390⟩,(R (R Z2800 u102 102) u114 114),(R (R Z4735 u76 76) u86 86),(R Z5515 u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5801 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1653 u88 88),(R u127 Z3165 127),(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6092 u70 70) u116 116),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,Z2189,Z3452,(R Z5076 u86 86)⟩,⟨⟨Z1092,Z6660,Z1092,Z1092⟩,(R u49 Z2509 49),Z3760,(R (R (R Z5364 u38 38) u86 86) u102 102)⟩,⟨⟨(R u84 Z1429 84),(R Z7071 u74 74),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u127 Z2849 127),Z4753,(R (R (R Z5553 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5820,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1885,(R u122 Z3222 122),(R (R (R Z4957 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z754 79),(R Z6155 u74 74),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2300,Z3528,(R (R Z5118 u38 38) u102 102)⟩,⟨⟨Z1186,(R (R Z6793 u68 68) u88 88),Z1186,Z1186⟩,(R u113 Z2633 113),Z3826,(R Z5393 u86 86)⟩,⟨⟨Z1495,(R (R Z7131 u74 74) u98 98),Z1495,Z1495⟩,(R u122 (R u113 Z2943 113) 122),(R Z4798 u86 86),Z5604⟩⟩,⟨⟨⟨Z567,(R (R Z5956 u68 68) u70 70),Z567,Z567⟩,(R u104 (R u100 Z2063 100) 104),(R u127 Z3261 127),(R (R (R Z5003 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z788 79),Z6306,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2360,Z3615,(R (R Z5163 u38 38) u102 102)⟩,⟨⟨Z1294,(R (R (R Z6898 u70 70) u74 74) u116 116),Z1294,Z1294⟩,(R u113 Z2732 113),Z3878,(R Z5414 u86 86)⟩,⟨⟨Z1512,(R Z7407 u88 88),Z1512,Z1512⟩,(R u63 Z3025 63),Z4834,(R (R Z5676 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),(R (R Z5789 u38 38) u102 102),(R (R (R Z167 u2 2) u20 20) u36 36),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7562 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3124,Z4886⟩,⟨⟨Z689,(R Z6040 u70 70),Z689,Z689⟩,(R (R Z2135 u73 73) u97 97),Z3357,(R Z5039 u76 76)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z6504,(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,(R u63 (R u15 Z2411 15) 63),Z3697,(R (R Z5333 u86 86) u90 90)⟩,⟨⟨Z1395,(R (R Z6972 u70 70) u98 98),Z1395,Z1395⟩,(R (R (R Z2805 u86 86) u102 102) u114 114),(R Z4739 u76 76),(R Z5521 u90 90)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z5805 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1657 u88 88) u128 128),(R Z3198 u58 58),(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨(R u15 Z741 15),(R Z6112 u74 74),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2238 u108 108),Z3460,(R Z5085 u86 86)⟩,⟨⟨Z1130,(R (R Z6716 u68 68) u70 70),Z1130,Z1130⟩,(R u49 Z2524 49),Z3764,(R Z5369 u86 86)⟩,⟨⟨Z1466,(R (R (R Z7085 u74 74) u88 88) u98 98),Z1466,Z1466⟩,Z2859,Z4761,(R (R (R Z5557 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z472,Z5841,Z472,Z472⟩,(R Z1896 u38 38),(R u63 Z3238 63),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z6238 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2342,Z3563,Z5137⟩,⟨⟨Z1196,(R (R (R Z6803 u68 68) u88 88) u116 116),Z1196,Z1196⟩,Z2652,Z3831,(R Z5399 u86 86)⟩,⟨⟨Z1500,(R Z7161 u74 74),Z1500,Z1500⟩,(R u113 Z2956 113),Z4806,(R (R Z5621 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u44 Z580 44),(R Z5972 u68 68),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u104 (R u100 Z2075 100) 104),(R u63 Z3267 63),(R Z5010 u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z6352 u88 88),(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z2370 u38 38),Z3619,Z5187⟩,⟨⟨(R Z1311 u58 58),(R Z6921 u70 70),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u113 Z2744 113),Z3882,(R Z5420 u90 90)⟩,⟨⟨Z1516,Z7423,Z1516,Z1516⟩,(R u127 Z3049 127),(R (R Z4850 u38 38) u102 102),Z5705⟩⟩⟩,⟨⟨⟨⟨Z249,(R (R Z5793 u38 38) u102 102),Z249,Z249⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7646 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3140 63),Z4898⟩,⟨⟨Z693,(R Z6060 u70 70),Z693,Z693⟩,(R u44 Z2140 44),Z3380,(R Z5045 u76 76)⟩,⟨⟨Z1078,(R Z6548 u98 98),Z1078,Z1078⟩,(R u127 (R u79 Z2437 79) 127),Z3729,(R (R (R Z5343 u38 38) u86 86) u102 102)⟩,⟨⟨Z1401,(R (R Z6989 u70 70) u116 116),Z1401,Z1401⟩,(R u63 Z2820 63),(R Z4744 u76 76),(R Z5535 u90 90)⟩⟩,⟨⟨⟨Z356,(R (R Z5809 u38 38) u102 102),Z356,Z356⟩,(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z3203 u58 58),(R (R Z4945 u76 76) u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6120 u74 74),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u44 Z2248 44),Z3465,(R Z5102 u90 90)⟩,⟨⟨Z1168,(R (R Z6729 u68 68) u70 70),Z1168,Z1168⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3793,(R (R (R Z5382 u38 38) u86 86) u102 102)⟩,⟨⟨Z1471,(R (R Z7093 u74 74) u88 88),Z1471,Z1471⟩,Z2881,(R Z4788 u86 86),(R Z5561 u90 90)⟩⟩,⟨⟨⟨(R Z483 u2 2),Z5869,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1998 u35 35) u40 40),(R u127 Z3253 127),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨(R u15 Z763 15),Z6250,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2347,Z3574,Z5145⟩,⟨⟨Z1235,(R Z6837 u68 68),Z1235,Z1235⟩,(R (R Z2673 u20 20) u36 36),Z3861,(R Z5405 u86 86)⟩,⟨⟨Z1504,Z7296,Z1504,Z1504⟩,(R u122 Z2997 122),Z4812,Z5647⟩⟩,⟨⟨⟨Z618,(R Z5986 u68 68),Z618,Z618⟩,Z2089,(R u63 Z3271 63),(R (R (R Z5023 u38 38) u76 76) u102 102)⟩,⟨⟨Z917,(R (R Z6364 u88 88) u98 98),Z917,Z917⟩,Z2380,Z3635,(R Z5315 u86 86)⟩,⟨⟨Z1364,(R Z6935 u70 70),Z1364,Z1364⟩,Z2757,(R Z4077 u76 76),Z5461⟩,⟨⟨Z1520,(R (R Z7491 u88 88) u98 98),Z1520,Z1520⟩,(R u127 Z3057 127),Z4856,(R (R Z5720 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z5797 u38 38) u102 102),Z300,Z300⟩,⟨Z1628,(R Z7695 u98 98),Z1628,Z1628⟩,(R u127 Z3154 127),Z4903⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z6080 u70 70),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R u44 Z2151 44),Z3399,(R Z5053 u76 76)⟩,⟨⟨Z1085,(R Z6562 u98 98),Z1085,Z1085⟩,Z2454,Z3746,(R (R (R Z5354 u38 38) u86 86) u102 102)⟩,⟨⟨Z1410,(R (R Z7054 u74 74) u88 88),Z1410,Z1410⟩,(R u127 Z2837 127),(R Z4748 u76 76),(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R Z378 u40 40),(R (R Z5813 u38 38) u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u100 (R u99 Z1796 99) 100),Z3211,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z6139 u74 74),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u44 Z2255 44),Z3505,(R Z5111 u90 90)⟩,⟨⟨(R Z1179 u88 88),(R (R Z6765 u68 68) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2594,Z3810,(R (R (R Z5386 u38 38) u86 86) u102 102)⟩,⟨⟨Z1482,(R Z7116 u74 74),Z1482,Z1482⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z4794 u86 86),(R Z5569 u90 90)⟩⟩,⟨⟨⟨(R u15 Z529 15),(R Z5882 u74 74),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u104 Z2006 104),(R u127 Z3257 127),(R Z4988 u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z6282 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2352,Z3591,(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z6889 u70 70) u74 74),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u49 Z2717 49),Z3874,(R Z5409 u86 86)⟩,⟨⟨Z1508,Z7351,Z1508,Z1508⟩,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R Z4819 u90 90),Z5659⟩⟩,⟨⟨⟨(R u15 Z633 15),(R Z6000 u68 68),(R u15 Z633 15),(R u15 Z633 15)⟩,Z2108,Z3317,(R (R (R Z5027 u38 38) u76 76) u102 102)⟩,⟨⟨(R u84 Z950 84),(R (R Z6390 u88 88) u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2387,Z3661,(R Z5322 u86 86)⟩,⟨⟨Z1371,(R (R Z6947 u70 70) u88 88),Z1371,Z1371⟩,(R Z2774 u38 38),(R (R Z4519 u38 38) u102 102),(R (R Z5479 u38 38) u102 102)⟩,⟨⟨Z1542,(R Z7506 u88 88),Z1542,Z1542⟩,Z3068,(R (R Z4870 u38 38) u102 102),(R (R Z5724 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16599 ok16599)
