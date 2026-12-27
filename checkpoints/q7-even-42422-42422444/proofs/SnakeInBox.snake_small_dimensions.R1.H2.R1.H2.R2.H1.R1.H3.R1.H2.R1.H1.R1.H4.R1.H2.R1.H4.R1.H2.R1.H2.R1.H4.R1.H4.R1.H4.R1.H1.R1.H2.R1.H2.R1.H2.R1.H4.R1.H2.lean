import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s38383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 10805829785) (lf 1116976278525018136) (lf 10805829785) (lf 10805829785)) (node (lf 48933166964745) (lf 9371927874227233570870) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 675616916899020812) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 100060390408220) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1117019159478976584) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 6272631656766815633428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940557) (lf 128652189450284) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1144006672785145896) (lf 16040583343) (lf 16040583343)) (node (lf 14564253847) (lf 9150666049822886068324) (lf 14564253847) (lf 14564253847)) (node (lf 16712130743) (lf 8781397861293667696666) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959257) (lf 1026943869671735392) (lf 5972959257) (lf 5972959257)) (node (lf 11732696719070564040734) (lf 1026932871938015276) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 936842187961401386) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 918817891968155672) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485861384) (lf 9150666024534118629430) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731273498665) (lf 7674566187574735667212) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 981868290979348504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92919941079177) (lf 1026943867054456860) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298454544) (lf 9150611993433217990732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735759) (lf 7969903248337021779988) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 1035927976698888203) (lf 12013723795) (lf 12013723795)) (node (lf 450611) (lf 9150566937645734903848) (lf 450611) (lf 450611)) (node (lf 53332287332425) (lf 7231754255613330292744) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 8191327230915257237530) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 972865490711117960) (lf 1053968765970890854) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4765294659) (lf 1117012562409111596) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 92370051022980) (lf 8855419023669752184856) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634004080183119200394) (lf 1144050653250650170) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 891789699013197836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647199) (lf 100064618266652) (lf 647199) (lf 647199)) (node (lf 1053937981793255562) (lf 1008898681950535720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933395) (lf 9150621005030519259220) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913489) (lf 7969714098252183502870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116558232961156) (lf 123151745351687) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841239) (lf 9150638995239772962856) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 6272568599774962565128) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 7969759141945038684196) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635348) (lf 83566776254488) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 1144042956669141036) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709555343520) (lf 7674755336560062316552) (lf 123709555343520) (lf 123709555343520)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 9372026936926361485336) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260748) (lf 1026940568519524424) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 6272586620770541846548) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 1035920282600914984) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 9150404808059149271080) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 8855464099248444571744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 7969930271034297679894) (lf 2023635) (lf 2023635))) (node (node (lf 12282224791) (lf 1117004867103031372) (lf 12282224791) (lf 12282224791)) (node (lf 991273) (lf 4832313388) (lf 991273) (lf 991273)) (node (lf 122610245066907) (lf 7674539163777948139528) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 8781623046772594769956) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 8486258962213521129496) (lf 12819112095) (lf 12819112095)) (node (lf 12027628456416746422278) (lf 1116992771199664182) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (lf 3277119)))) (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 7527091320773662916632) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120437257) (lf 9150593966940080570422) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 7010456379322219577356) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1138699) (lf 126452897726475) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 1080963973643681820) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 1117024657037197384) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 738671709728833556) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 136347495268363) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 8633995053186144632872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14161600663) (lf 9150639029324633423974) (lf 14161600663) (lf 14161600663)) (node (lf 2023655) (lf 7305703371390492999706) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 1117015861950873696) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325175) (lf 1117004865827602476) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 747672311913824264) (lf 17114603743) (lf 17114603743)) (node (lf 3178785) (lf 882802290967740464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1035911484024619032) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 125351037042746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 7969732107153134878732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112709673787525) (lf 1008889888743620632) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768366002340) (lf 1144039658134208540) (lf 96768366002340) (lf 96768366002340)) (node (lf 132506252353741) (lf 9150639015030982262860) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994799) (lf 1071938082557460500) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8634085125178692206632) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 8190984947447971807240) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884026638398) (lf 882793494874718240) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 1080987063388209196) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7969849198544423469064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 8781623064364780814404) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 8855446045267516456984) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1026932871938015304) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 936825695286984716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187975) (lf 125353654517788) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 1080956277062205480) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 9372062998708729348180) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488242360368) (lf 8781388851895389683734) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84022336846697872777953286) (lf 126452897726536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 100059450884140) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711884953) (lf 7674521149379438624776) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 1026904284635299864) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 100060390441014) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 936823496263729160) (lf 7181492323) (lf 7181492323)) (lf 3178809))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 92363808899100) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 1035951066443415624) (lf 5436465227) (lf 5436465227)) (node (lf 876645) (lf 7453178241490100633620) (lf 876645) (lf 876645))) (node (node (lf 2214731789) (lf 1116985075893731368) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1035920280117526568) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 9150621011627589025888) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 6272613645666841002010) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1035944469373550603) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115739) (lf 116553870278700) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060489244826) (lf 7969714090555602108424) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 7969786164642314584102) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 9371702677753190219800) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 8412634131997808754742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369781412) (lf 7969660049559096819724) (lf 15369781412) (lf 15369781412)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8412535036313332006936) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 9150611981338590085174) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 7674539165976971395084) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 756688309341978648) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 116553870278684) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 8634031101774372962380) (lf 1712209) (lf 1712209)) (node (lf 110621361574202983892762670) (lf 792714905257377812) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1204243) (lf 100064886734902) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 8412670153098246389800) (lf 132503030849705) (lf 132503030849705)) (node (lf 16577519767) (lf 9372026982006338224234) (lf 16577519767) (lf 16577519767)) (node (lf 8121032793) (lf 855768598575562778) (lf 8121032793) (lf 8121032793))) (node (node (lf 119307817394325) (lf 1035953267949748324) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551833759) (lf 1053958868151468076) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 7453250292487068925960) (lf 14967070927) (lf 14967070927)) (node (lf 3293473) (lf 1071953475720249392) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 8855355973274968883224) (lf 3020234789) (lf 3020234789)) (node (lf 120410416455883) (lf 1117012562409111610) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454227529) (lf 7453250294686092181516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112159649513604) (lf 1035911486507892760) (lf 112159649513604) (lf 112159649513604)) (node (lf 96768365985928) (lf 1117024657037197340) (lf 96768365985928) (lf 96768365985928)) (node (lf 1080987069898670284) (lf 8634085149367948017748) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773452463) (lf 6272586621870053474326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704458261) (lf 125353654517818) (lf 5704458261) (lf 5704458261)) (node (lf 169328146415636) (lf 8634103139577201721384) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769369) (lf 5903624711100845686792) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271902) (lf 936836690403262496) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 981871590588432522) (lf 1117021359777448042) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 1117018059967332396) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 7969876220142187741192) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 972886378143219782) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 9150611964845915668504) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996941) (lf 1117004865827602504) (lf 5167996941) (lf 5167996941)) (node (lf 7449960491) (lf 5903633724897170210836) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302667) (lf 136348770959388) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 7527091329569755938856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 9150612001129799385178) (lf 1728707) (lf 1728707)) (node (lf 132507124760752) (lf 7305703369191469744150) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632915856606773254) (lf 131950724382792) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161174) (lf 981884780365135916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454554264) (lf 5903651732698609958920) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260681) (lf 8781442902787499622436) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 756688303235072024) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 1080963973643714614) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 5534689831825006821388) (lf 15369789603) (lf 15369789603)) (lf 3309881))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 1116985074618007580) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302214727) (lf 1144037459110920264) (lf 5302214727) (lf 5302214727)) (node (lf 925773) (lf 6272613642368306118676) (lf 925773) (lf 925773))) (node (node (lf 3288473609) (lf 9328721964) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 954855485617012776) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 9372026976508780085344) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 7453205266386399789082) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910025) (lf 1117009265149542484) (lf 1677910025) (lf 1677910025)) (node (lf 1414164371814563866) (lf 126450682888236) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 7010501413119470108680) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1071947978162110502) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 918817891967926296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 8412670160794827784246) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 5682272791614206427148) (lf 1892455) (lf 1892455)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 9150404799263056248856) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 9150620988537844842550) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 819738704393715736) (lf 1663115) (lf 1663115)) (node (lf 7046832169) (lf 1026932871938015260) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192777) (lf 9150566957436944203852) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 7969876226739257507860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 981884783385329718) (lf 10403094675) (lf 10403094675)) (node (lf 132503030800529) (lf 9371900844932887904296) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108004269683425430) (lf 5534653800828964536328) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712122584) (lf 8191246166121964421146) (lf 16712122584) (lf 16712122584))) (node (node (lf 7969714099905612644488) (lf 1080989264223535204) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819243169) (lf 1026940568519524396) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612319) (lf 8781415865796572561416) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 7969885260326791331908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 6778298373) (lf 8855392002071987912728) (lf 6778298373) (lf 6778298373)) (node (lf 129207314784459) (lf 1080990361923141690) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731139051561) (lf 7969786150348663422988) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647185) (lf 1116976279532273688) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 92363808931880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898653840) (lf 9150611997831264501844) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9372026984762365821102) (lf 7969687076654419230742) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83572884127876) (lf 139647305891898) (lf 83572884127876) (lf 83572884127876)) (node (lf 3691307031) (lf 8855473075661373751336) (lf 3691307031) (lf 3691307031)) (node (lf 12691900403601361141784) (lf 7674512142180183867400) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1148553160883421374) (lf 7305658340891777351716) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888236565) (lf 1144050653854679160) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1117019159478976556) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 7969885227341442498568) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326257) (lf 8781623070961850581072) (lf 3326257) (lf 3326257)))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 9371981900930087698456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 1053958868151468104) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 7969669061156398088212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 92368305455144) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8412535045109425029160) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9150639022727563657306) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 7453367393773962166294) (lf 811091) (lf 811091))) (node (node (lf 10671562903) (lf 1026932874555457612) (lf 10671562903) (lf 10671562903)) (node (lf 450601) (lf 1053942375476805676) (lf 450601) (lf 450601)) (node (lf 1558297154224275482) (lf 6493947543058389352456) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 909817291662245924) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 7527028270378879615000) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 1008906378532159542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442819) (lf 6124985642184786214924) (lf 15772442819) (lf 15772442819)) (lf 3440955))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782949) (lf 125351036813340) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 1117018059967332424) (lf 7449731143) (lf 7449731143)) (node (lf 630829) (lf 7453205263087864905748) (lf 630829) (lf 630829))) (node (node (lf 5436219409) (lf 119856096297004) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 1035920280117641256) (lf 12819226795) (lf 12819226795)) (node (lf 14564352151) (lf 9371981942711529554020) (lf 14564352151) (lf 14564352151)) (node (lf 7986798647) (lf 6493992588950267789338) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893641) (lf 1035947767908483083) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705583) (lf 139646433034284) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756454942) (lf 738665112659066888) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8781442906086034505770) (lf 3195163) (lf 3195163))) (node (node (lf 10625473221738958618640) (lf 1026904284635430936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852103) (lf 8412697182392592056374) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 7231799293808627335180) (lf 61029808136231) (lf 61029808136231)) (lf 3375433))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 1143997876691894296) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 8412724203990356328502) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 6051225687487578062860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128487) (lf 1008906378532012060) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 1144040757645852744) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 6493992585651732906004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 131950724382764) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 7822338313941447966760) (lf 1450033) (lf 1450033)) (node (lf 16577667223) (lf 9372026978707803340900) (lf 16577667223) (lf 16577667223)) (node (lf 17114783975) (lf 7010528444612839030810) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893705) (lf 1035951068658057312) (lf 5972893705) (lf 5972893705)) (node (lf 96114251522628260181950494) (lf 1035940071326973996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862875) (lf 7453232278088559411208) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440925) (lf 999892582744703018) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 954846689523990552) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7969714092754625363980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 1008889885857349639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824393) (lf 1117015860944044060) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 9371972922318135263308) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735727) (lf 7969930269934786052116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 9371927866530652176424) (lf 483379) (lf 483379)) (node (lf 66526963769429) (lf 7453115184498247565320) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 972862188887408666) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1080990361923141643) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1144034160575987756) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 792708308187611144) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 936856481612562500) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 125355601207458) (lf 9150566928849641881624) (lf 125355601207458) (lf 125355601207458)) (node (lf 8634058124478226456714) (lf 954875276826345544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 108807751488355205487820872) (lf 7674755338759085572108) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 647215) (lf 9328721948) (lf 647215) (lf 647215)) (node (lf 128654538793098) (lf 1026913080728453160) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107586627) (lf 8855491114249139077204) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913457) (lf 6272631657866327261206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116558434312324) (lf 123151745351691) (lf 116558434312324) (lf 116558434312324)) (node (lf 100617327796375) (lf 9371999924124690235432) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 6493929528659879837704) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 8191120070829955956772) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 83567715778584) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681079912863791333380) (lf 1117024657037197356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 7969903241739952013320) (lf 1859683) (lf 1859683)) (lf 3506485))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 9372062965723380514840) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713499443340) (lf 1080983764853276744) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 7010456383720266088468) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7600842271574581133446) (lf 1080956277062172679) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 9371765736944066543656) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 9150612004428334268512) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 936831192845123606) (lf 2023603) (lf 2023603))) (node (node (lf 6715326495144419672198) (lf 1008922873824018516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 991257) (lf 136347495383084) (lf 991257) (lf 991257)) (node (lf 122610245001371) (lf 7969687068957837836296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 1071946878650482724) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 8633832914803465977880) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 1144014369366540342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134550210374361710628) (lf 7305577262904345001996) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309887)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 7822239225953552613400) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745221) (lf 8486529194683838267446) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 136348770959367) (lf 106507) (lf 106507)) (node (lf 3288670245) (lf 1116992771199516700) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 1144046255204073544) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 7010510426915794632724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 136348770959404) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 8855355982071061905448) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577716423) (lf 9150666050922397696102) (lf 16577716423) (lf 16577716423)) (node (lf 16577781943) (lf 7969786158045244817434) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394327) (lf 1117015862219309152) (lf 119307817394327) (lf 119307817394327)) (node (lf 17114325167) (lf 1144026463994478636) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 6494019600652427411464) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 7674737344151785357360) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1080947480969412632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 131948912115770) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500754985) (lf 8191093036038052151308) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 79174300680324) (lf 1026904287253135384) (lf 79174300680324) (lf 79174300680324)) (node (lf 792726454291169416) (lf 1117019159478976540) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085556881) (lf 9150666036628746534988) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 5903651740395191353366) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 1220629) (lf 1220629)) (node (lf 100067571941522) (lf 8855446054063609479208) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865689) (lf 630578721601978376) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388959) (lf 7674755349754201849888) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 1144040757645852683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1117015860944044076) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7305793433487435923464) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 1071964470836527172) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 125355601207428) (lf 9150593950447406153752) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388921925) (lf 1035940071326974024) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 972854492306014220) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1302673) (lf 126450682527755) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 1116985074618040360) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 6494019608349008805910) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256524826167014998022) (lf 126450682888203) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135801968320663) (lf 100060390408236) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 7969669054559328321544) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 7453277329477995986980) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1053925882802176024) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1008906378532044854) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 972852293282758664) (lf 15504023779) (lf 15504023779)) (lf 3211577))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 1026913080728420380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 1053965465221333064) (lf 5436465223) (lf 5436465223)) (node (lf 876621) (lf 7674539170375017906196) (lf 876621) (lf 876621))) (node (node (lf 3288473613) (lf 100064886702124) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1053934678895444008) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 8855491120846208843872) (lf 118761551708356) (lf 118761551708356)) (node (lf 135255098540210) (lf 7010483408616565243930) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 1035944471856726100) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 119852807815212) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 6125057697579801018376) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 792724800862027814) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 819738698689380376) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 8855355989767643299894) (lf 15503777987) (lf 15503777987)) (node (lf 125909249589412) (lf 8191020978444014092300) (lf 125909249589412) (lf 125909249589412)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8486322012608304431128) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 9371972910223507357750) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 7969687071156861091852) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 756688309610414104) (lf 1155211) (lf 1155211)) (node (lf 7046766629) (lf 125351037042716) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412361) (lf 8855392030659290234956) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090855) (lf 7305793440084505690132) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 100064618414134) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 8486457129393218813992) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568621060294) (lf 9372063010803357253738) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988264484952) (lf 8191237158922709663770) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 119307280490633) (lf 1053967666190827620) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019320927797406) (lf 1080980466318344236) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587355) (lf 7969759126551875895304) (lf 17114587355) (lf 17114587355)) (node (lf 3326241) (lf 7969876249829001691198) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 9150503878454858579992) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509478091) (lf 1117015860944044090) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227497) (lf 7969759128750899150860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 139275) (lf 1053925885017407512) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 1144050653250650140) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 8855446078252865290324) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372026984762366017742) (lf 6493947550754970746902) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704491029) (lf 126450682773515) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 8855464068462118993960) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 6272559592575707807752) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204243271870) (lf 1071944679627227168) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 119857371897994) (lf 1144042957541720170) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235342531) (lf 1144039658134208556) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 882780300735184904) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 7969930299621600002122) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 9371972893730832941080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1008922871206674504) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 139647305891868) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 7822239234749645635624) (lf 3288703013) (lf 3288703013)) (node (lf 1728659) (lf 8855473103149164445786) (lf 1728659) (lf 1728659)) (node (lf 132507124760752) (lf 7969786155846221561878) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615582834835) (lf 136348502523976) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 1008906378532012076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 6051225685288554807304) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 7969849213937586257956) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 6715371531134182948888) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 1116992771199549494) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619)) (lf 3326265))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 100059182366748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1035953265466703944) (lf 6375989323) (lf 6375989323)) (node (lf 925741) (lf 7010483405318030360596) (lf 925741) (lf 925741))) (node (node (lf 5435957257) (lf 112159246352428) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 981877083783888936) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 9372063005305799114848) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346057) (lf 1144030862913814612) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414162721943142426) (lf 128649974579244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 7305649318299359805448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7305703380186586021930) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 954846689523761176) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 8634031089679745056822) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 6051207673089068548108) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 1008889885857628184) (lf 11476967587) (lf 11476967587)) (node (lf 99135164195684672269221896) (lf 8855491097756464660534) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 83572212318232) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 1080980466318344220) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553310987325458780586000) (lf 8412724216084984234060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203907735783) (lf 882786897804951572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 8412697174696010661928) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568620961942) (lf 5682227753418909384712) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16712122584) (lf 891797395594592282) (lf 16712122584) (lf 16712122584))) (node (node (lf 972865490711134356) (lf 1117018061242564708) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1450145) (lf 1035947767908483116) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 7231916385199915925512) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 891820485338775620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 1117019159478976570) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 792710507210866700) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385035) (lf 1116976279800709144) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 918826688060948520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 9371972926716181774420) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 693636812966674454) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954846693886673028) (lf 112159514787912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 9150620980841263448104) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987383320) (lf 7969660047360073564168) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162371) (lf 747687705076613156) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 1144050654123114616) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 1144040757645852716) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062240) (lf 8191246156226359771144) (lf 123709958062240) (lf 123709958062240)) (lf 3375413))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8855491081263790243864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1080980466318344264) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 675621314945531924) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 1008898684568207400) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8486322021404397453352) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 9150666044325327929434) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987))) (node (node (lf 12282175639) (lf 1035940071326973963) (lf 12282175639) (lf 12282175639)) (node (lf 450585) (lf 1080963973643681836) (lf 450585) (lf 450585)) (node (lf 1558297154224209946) (lf 7010456377123196321800) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 936838889426518052) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 7822176175558769311768) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1026920777310076982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 6272559594774731063308) (lf 15772442787) (lf 15772442787)) (lf 3506491))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 22542605918217) (lf 128649974349852) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1144039658134208584) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 125353654517804) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1053934678895558696) (lf 16040452267) (lf 16040452267)) (node (lf 14967054535) (lf 8855491123045232099428) (lf 14967054535) (lf 14967054535)) (node (lf 17114800375) (lf 7305649328194964455450) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 1053962168901124186) (lf 5972893717) (lf 5972893717)) (node (lf 11732412989545260630046) (lf 954875276826345516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913288357932668928030) (lf 8781388844198808289288) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 882798992432857130) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164884652048) (lf 1035911484024389656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874311) (lf 8634058111277509328950) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 7453160222693544607756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 819738698957897752) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852101) (lf 8634085132875273601078) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 6272586616372495335436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 756688309476966532) (lf 3506559) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2751782921) (lf 1026920777309929500) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 1080992560946430024) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 7010501419716539875348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 136347495268359) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 8412634124301227360296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005383) (lf 9372063007504822370404) (lf 14967005383) (lf 14967005383)) (node (lf 2089207) (lf 7305676349792728727578) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929301) (lf 1035951066443415563) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292335) (lf 1053954470104891436) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195679) (lf 7969741112153366380552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1008889885857742872) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9372062982216054931510) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 720652913172807692) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 1008889888475185176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 1080989262411497500) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595533) (lf 9150621000632472748108) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485287) (lf 936830093333495828) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013756563) (lf 1053942377691824182) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 8412724196293774934056) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 7674476113383164837896) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640382) (lf 738678306798600224) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1026943867054456876) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 8781442887394336833544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 8191327254005001420868) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 1026913085091496068) (lf 9371927857734559154200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058123378647646346) (lf 981896874993221704) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807751488355205487820840) (lf 909804097522712588) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81605370723245044590002182) (lf 123154362794012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128654337392778) (lf 1035920280117411880) (lf 128654337392778) (lf 128654337392778)) (node (lf 6107586579) (lf 9150639019429028773972) (lf 6107586579) (lf 6107586579)) (node (lf 62129856716849) (lf 6493992586751244533782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 123154631229512) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9150666016837537234984) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 7231799291609604079624) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 765702103586127908) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 918817891967795224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 1144046255204073516) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 8191264170624869285896) (lf 6913040483) (lf 6913040483)) (lf 3522869))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 92361929850908) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968211596) (lf 1117012562409111624) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 7231817312605183361044) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 1080956277062172683) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 92363809046568) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 9371972933313251541088) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 1071939182069088278) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1008922874092453972) (lf 1253401) (lf 1253401)) (node (lf 8120508441) (lf 139646432919596) (lf 8120508441) (lf 8120508441)) (node (lf 120410684874907) (lf 8191047997842755108872) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 8781415882289246978086) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8855193843688383250456) (lf 10671579287) (lf 10671579287)) (node (lf 12027736542807803314182) (lf 8043699250522946633782) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469)) (lf 3326271)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 8043600154838469885976) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 8634103147273783115830) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 7305604284502109274124) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 83571943637016) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 136347495383068) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1144050653250650184) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 7969759133148945661972) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027202705) (lf 139647305891884) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 9150503887250951602216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14966907031) (lf 9372063008604333998182) (lf 14966907031) (lf 14966907031)) (node (lf 2023607) (lf 7305766421785276301338) (lf 2023607) (lf 2023607))) (node (node (lf 119307280507017) (lf 1144037459715145824) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 1008922871206674476) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 7010528434717234380808) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 7674755358550294872112) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3293535) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1116976278525247512) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 136347495497786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273269289) (lf 738667311682322444) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 918813498284261508) (lf 1035911486239457304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92919873962120) (lf 1080992560946429980) (lf 92919873962120) (lf 92919873962120)) (node (lf 132505178579089) (lf 9372062994310682837068) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 6051225692985136201750) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946361877) (lf 1144014369970962486) (lf 1946361877) (lf 1946361877)) (node (lf 417829) (lf 9150593959243499175976) (lf 417829) (lf 417829)) (node (lf 66526963769417) (lf 5534689829625983565832) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 909815092638990368) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194820755) (lf 1080992562489983082) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 1053967664244621356) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 7453367386077380771848) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 7969930297422576746566) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 8486529178191163850776) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1053954470104891464) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 999876090070286348) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1433745) (lf 128652189450268) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 1144006672784916520) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 9150593986731289870426) (lf 14295916691) (lf 14295916691)) (node (lf 16175186128) (lf 7969759134248457289750) (lf 16175186128) (lf 16175186128))) (node (node (lf 10256632912558071889926) (lf 126453166161992) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855784546461073558) (lf 918834384642424876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762026649) (lf 8191029983444245594120) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1080947480969052184) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 1026920777309962294) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 8781623031379431981064) (lf 15772459235) (lf 15772459235)) (lf 3227961))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 1035920280117379100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 1080987063388209224) (lf 6376005711) (lf 6376005711)) (node (lf 876589) (lf 7969687075554907602964) (lf 876589) (lf 876589))) (node (node (lf 5435957261) (lf 9328607276) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1116985074618155048) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 9150639026026098540640) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023543) (lf 7231844337501482516506) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1053958870366240852) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371814629418) (lf 123151745351724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 6272631650169745866760) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 7969930279830390702118) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 83566776385560) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 9150503894947532996662) (lf 15503843527) (lf 15503843527)) (node (lf 125909249589412) (lf 666609717644263436) (lf 125909249589412) (lf 125909249589412)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 8633895965198249279512) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 8634112154473037873206) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108012517094375590) (lf 6051252709085342334988) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 83572212203544) (lf 1269899) (lf 1269899)) (node (lf 57727112224777) (lf 131948912115740) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7453367392674450538516) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1812127763) (lf 100064886849590) (lf 1812127763) (lf 1812127763)) (node (lf 11879653521) (lf 8634031081983163662376) (lf 11879653521) (lf 11879653521)) (node (lf 999917878626533526) (lf 9372063014101892137072) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16712122584) (lf 7674737332057157451802) (lf 16712122584) (lf 16712122584))) (node (node (lf 119307817394313) (lf 1053967666459263076) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564849) (lf 1117009263874179116) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 8191120055436793167880) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 7969930293024530235454) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 6778331173) (lf 8265096191712208519192) (lf 6778331173) (lf 6778331173)) (node (lf 120410282221763) (lf 1117018059967332410) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738633) (lf 765688909446594572) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 1080947482513244184) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 819747494782402600) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080978823360118928) (lf 9150593983432754987092) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762366017710) (lf 7305604289999667413014) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 128652189450298) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309031) (lf 9150611973642008690728) (lf 4228309031) (lf 4228309031)) (node (lf 12691792317210304249880) (lf 7231790284410349322248) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204243140798) (lf 6272640672762163413028) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119857170497674) (lf 1117024658043895920) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161633475) (lf 1053968763756265516) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7453376393276635529224) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 8191291228506517274698) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 8855473066865280729112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12248998395249496195084) (lf 1026937269984591944) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411962059) (lf 6272568606372032331796) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 92368305225768) (lf 1695883) (lf 1695883)) (node (lf 3288702989) (lf 8043600163634562908200) (lf 3288702989) (lf 3288702989)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 16174940336) (lf 792716004769005590) (lf 16174940336) (lf 16174940336))) (node (node (lf 10268893331) (lf 136348770959432) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220062870) (lf 1026920777309929516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 6125012661583527231496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 8191237164420267802660) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 756688304174596120) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 918834384642572342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (lf 3359035))) (node (node (node (lf 79791760605869320014209030) (lf 3539321) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 112155286667292) (lf 1384489) (lf 1384489)) (node (lf 7449731147) (lf 1053967664244621384) (lf 7449731147) (lf 7449731147)) (node (lf 827469) (lf 7231844334202947633172) (lf 827469) (lf 827469))) (node (node (lf 3288604689) (lf 112159514787884) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1008898681950765096) (lf 16040468655) (lf 16040468655)) (node (lf 14967054547) (lf 8855473108646722584676) (lf 14967054547) (lf 14967054547)) (node (lf 8523800679) (lf 7969714100451206758426) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1008926172358901850) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 131948912115756) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 7453223270889304653832) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7969786166841337839658) (lf 3326231) (lf 3326231))) (node (node (lf 18143888220177) (lf 981868287690637336) (lf 18143888220177) (lf 18143888220177)) (node (lf 57729259987013) (lf 8855392018564662329398) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 6272568601973985820684) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 1080947480969297944) (lf 12013838499) (lf 12013838499)) (node (lf 99135754491495030974873608) (lf 9150639002936354357302) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 24740957888517) (lf 83572212432920) (lf 24740957888517) (lf 24740957888517)) (node (lf 7046766601) (lf 1117009263874179100) (lf 7046766601) (lf 7046766601)) (node (lf 101553901283135817486237712) (lf 8634103159368411021388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 7969885233938512265236) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 8486484150990983086120) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108007568218308758) (lf 5903588682303826657288) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2040024) (lf 7674755346455666966554) (lf 2040024) (lf 2040024))) (node (node (lf 972861642219094152) (lf 1144039659006836836) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12752126112) (lf 1053962166686400556) (lf 12752126112) (lf 12752126112)) (node (lf 17114587295) (lf 7305703361494888349704) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 7969903274725300846660) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130211) (lf 8412697165899917639704) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314768067) (lf 1117021358502264890) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642281) (lf 7969876222341210996748) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647179) (lf 1143997877296545816) (lf 647179) (lf 647179)) (node (lf 129204361715875) (lf 954855485616783400) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 8634112170965712289876) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 8781343815899115896854) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116558434312338) (lf 116557561364552) (lf 116558434312338) (lf 116558434312338)) (node (lf 93696104730988573316399126) (lf 9371981909726180720680) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297449857048) (lf 5682272789415183171592) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 756688302966538264) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 1080992560946429996) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 891787499989942280) (lf 123709957996704) (lf 123709957996704)) (lf 3391797))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 9150638986443679940632) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260804) (lf 1117009263874179144) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139978) (lf 5903651739295679725588) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 1026913083346157608) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 8633895973994342301736) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 9372063002007264231514) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 882787997316579350) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985488019) (lf 1053954472319729740) (lf 100615985488019) (lf 100615985488019)) (node (lf 991287) (lf 1116992771199516716) (lf 991287) (lf 991287)) (node (lf 1558295504352788506) (lf 7305604282303086018568) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 8191327236412815376420) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 8264898033328603856920) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276964839556) (lf 1053942375476953142) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (lf 3162431))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 131948911886364) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 1053968763756265544) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 7969714097152671875092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 126450682658827) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 1080956277062434856) (lf 12819226791) (lf 12819226791)) (node (lf 14967054487) (lf 9150639028225121796196) (lf 14967054487) (lf 14967054487)) (node (lf 16712130791) (lf 7969732114849716273178) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797321) (lf 1117012563684425818) (lf 2214797321) (lf 2214797321)) (node (lf 11732696719070832541726) (lf 981896874993221676) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12913288357382577569822) (lf 6272640657369000624136) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 8781541985277836836906) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884619280) (lf 1053925882802307096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535120453641) (lf 8855419040162426601526) (lf 44535120453641) (lf 44535120453641)) (node (lf 108202919607636519910162470) (lf 7674521151578461880332) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3457353))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 819738699897421848) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874309) (lf 8855446061760190873654) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 6493947545257412608012) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 756688309946753158) (lf 9060286475) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7046766631) (lf 1053942375476805660) (lf 7046766631) (lf 7046766631)) (node (lf 14966972619) (lf 1117021358502264904) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833839) (lf 7969732111551181389844) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940553) (lf 136348502523948) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126824) (lf 8486421100596199784488) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967005335) (lf 8855491124144743727206) (lf 14967005335) (lf 14967005335)) (node (lf 17114783927) (lf 7969759136447480545306) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122774184073) (lf 1080987064931844192) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 1080976068271767596) (lf 12819292319) (lf 12819292319)) (node (lf 15101321423) (lf 8191102041038283653128) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 7674728336952530599984) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1026904284635660312) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 112155286896698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 7453223273088327909388) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017453136398098442) (lf 1008889885857349643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792726454291169416) (lf 1117018059967332380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 8855491109851092566092) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411994831) (lf 972858890352525332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 1080963975187660854) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8486511172588747358248) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 7969624018563054534664) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563509310) (lf 792721502327144480) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738740763) (lf 1117019159478976523) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 1053965465221333036) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7305766411889671651336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 972885278631592004) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (node (lf 1026913085091496068) (lf 8412724187497681911832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 1008918473160097864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807456308923179341512744) (lf 7969930265536739541004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187979) (lf 123154631229468) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 1053934678895329320) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 9150666041026793046100) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 738672809240461334) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 30238650343447) (lf 125353654517832) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 9372062974519473537064) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 7453160220494521352200) (lf 15101272217) (lf 15101272217)) (node (lf 3482023) (lf 8781415881189735350308) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 981868287690506264) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1144050653250650156) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 7969930263337716285448) (lf 7181475939) (lf 7181475939)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 819747494782369820) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1026943867054456904) (lf 1695823) (lf 1695823)) (node (lf 925803) (lf 7305604288900155785236) (lf 925803) (lf 925803))) (node (node (lf 1140957193) (lf 1116985075625295912) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1026913080728567848) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 8855473106447699329120) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 6051252716781923729434) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 1026937272601968724) (lf 18143619768341) (lf 18143619768341)) (node (lf 1405189058061467672) (lf 112155286896684) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122060489244874) (lf 693629116385280008) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 7305703377987562766374) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 9150341748868272947224) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 8265060179407863906358) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369781444) (lf 7674512144379207122956) (lf 15369781444) (lf 15369781444)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 8264961083723387158552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259970569) (lf 8855464076158700388406) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 7453178237092054122508) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 352267) (lf 83572212072472) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 112155286896668) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 8412670172889455689804) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 7969786154746709934100) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7674638256168252833928) (lf 100064618299446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702697) (lf 8265096200508301541416) (lf 11879702697) (lf 11879702697)) (node (lf 16577716375) (lf 9150666053121420951658) (lf 16577716375) (lf 16577716375)) (node (lf 2039929) (lf 7969849208440028119066) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1035953265466703883) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833775) (lf 1026937269984591916) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 7305676339897124077576) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 972874283515314224) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 6778298403) (lf 8412634115505134338072) (lf 6778298403) (lf 6778298403)) (node (lf 113813212455107) (lf 1117009263874179130) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642341) (lf 8781388846397831544844) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112159850864778) (lf 1035911484024225803) (lf 112159850864778) (lf 112159850864778)) (node (lf 96768366002312) (lf 1117021358502264860) (lf 96768366002312) (lf 96768366002312)) (node (lf 132506252353681) (lf 8412724220483030745172) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 6125012669280108625942) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 9328721978) (lf 46731190542357) (lf 46731190542357)) (node (lf 303125) (lf 8486529186987256873000) (lf 303125) (lf 303125)) (node (lf 53332287234073) (lf 5682263782215928414216) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203773386943) (lf 7969930276531855818784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86871821664394) (lf 1080992562758418538) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624729795) (lf 1080989262411497516) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 7674728314962298044424) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 936857581124190278) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 8855464059666025971736) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 1080976068271767624) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1071933684510949388) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 136348502523932) (lf 1695889) (lf 1695889)) (node (lf 3020251149) (lf 819747495990444072) (lf 3020251149) (lf 3020251149)) (node (lf 1794259) (lf 8634103167064992415834) (lf 1794259) (lf 1794259)) (node (lf 16175186096) (lf 765694407004733462) (lf 16175186096) (lf 16175186096))) (node (node (lf 10256632915856673923078) (lf 128652189450312) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1107989974220161190) (lf 954863182198259756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930329) (lf 675614717875765256) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227913) (lf 792723701350400036) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1116976278524887064) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 1053942375476838454) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1071931485487693832) (lf 15369789635) (lf 15369789635)) (lf 3277113))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 1053934678895296540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449747535) (lf 1117015860944044104) (lf 7449747535) (lf 7449747535)) (node (lf 925797) (lf 6051252713483388846100) (lf 925797) (lf 925797))) (node (node (lf 2214731785) (lf 9060286508) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 918826688061177896) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 9150666047623862812768) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 7305631313796454940698) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233367) (lf 1117009264881107028) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814629402) (lf 125351037042732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999919527894007962) (lf 6493992579054663139336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 972868785957175334) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 83567715909656) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 8265096208204882935862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369535652) (lf 8781316788803793485836) (lf 15369535652) (lf 15369535652)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8855256894083166552088) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 8855473083357955145782) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 6272613637970259607564) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1400971) (lf 819738704125280280) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 136347495497756) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418185) (lf 8634058123372137234508) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 7674728321559367811092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 16174686377) (lf 9150539916047970631720) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621060246) (lf 5460866824533992112136) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2040054) (lf 7969885237237047148570) (lf 2040054) (lf 2040054))) (node (node (lf 720660063086346376) (lf 1080989263955099748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564833) (lf 1144030862041055276) (lf 1564833) (lf 1564833)) (node (lf 140202699612367) (lf 765686710423339016) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 7674737355146901635140) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 6778363941) (lf 8412670144302153367576) (lf 6778363941) (lf 6778363941)) (node (lf 129206375243971) (lf 1144039658134208570) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738601) (lf 8781415867995595816972) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385041) (lf 1080947482781679640) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 92362869407784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670224) (lf 9371954912317672259668) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 7453178242589612261398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108257235077) (lf 136348770959418) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309015) (lf 9371972902526925963304) (lf 4228309015) (lf 4228309015)) (node (lf 12691900407449987481624) (lf 7305577260705321746440) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 140203706269886) (lf 6494001601647080685604) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 981871590588432522) (lf 1117024658312331376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1080990361923141676) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 7674737322161552801800) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 972891875701358672) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 9150620972045170425880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 1035944469373550664) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 7674521155976508391444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 819747500218302504) (lf 1302663) (lf 1302663)) (node (lf 3020201997) (lf 8264961092519480180776) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 8855491117547673960538) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 7305766419586253045782) (lf 974931) (lf 974931))) (node (node (lf 100615985504407) (lf 139647305891912) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 1035927976698888236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 6272586614173472079880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 8781532974780047196196) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 756688305114120216) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 954863182198407222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663461) (lf 116553870049308) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 1080989262411497544) (lf 6375989319) (lf 6375989319)) (node (lf 827437) (lf 7305631310497920057364) (lf 827437) (lf 827437))) (node (node (lf 5436088337) (lf 116557561364524) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 1026913080728682536) (lf 11745452199) (lf 11745452199)) (node (lf 14564352199) (lf 9150621013826612281444) (lf 14564352199) (lf 14564352199)) (node (lf 8523800631) (lf 6272631660065350516762) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 1026940571136852058) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 136347495497772) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 8191093033839028895752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 792726999885283370) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777241) (lf 1008889885857513496) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 9150539923744552026166) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 6493929530858903093260) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1116976278525132824) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527523827993837576) (lf 9371999931821271629878) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 7453205258689818394636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 918817896196046872) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824421) (lf 1035947767908483100) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298487312) (lf 8855464088253328293964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192058031) (lf 7674755343157132083220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8634058103580927934504) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 6272523563778688778248) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711134344) (lf 1053968763756265483) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1597507) (lf 1080983764853276716) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161129118) (lf 7453277314084833198088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 909834883848290372) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 8486484142194890063896) (lf 125905424130181) (lf 125905424130181)) (node (lf 8043708269824413548682) (lf 1117024657037197370) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 882782499758440460) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 385055) (lf 9328492572) (lf 385055) (lf 385055)) (node (lf 95668988559498) (lf 981877083783659560) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 8855473099850629562452) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 7674566193072293806102) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 119856096297032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 8855491090059883266088) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 5903633718300100444168) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 83565836730392) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1117021358502264876) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 8781541966586139164680) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424565))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 9150666008041444212760) (lf 127004935774371) (lf 127004935774371)) (node (lf 936861435992506508) (lf 1144030862041055304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139946) (lf 6051225691885624573972) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 1035920280117379083) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8855256902879259574312) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 8634103170363527299168) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 1080976068271767559) (lf 12282159251) (lf 12282159251)) (node (lf 335897) (lf 1144014369366392876) (lf 335897) (lf 335897)) (node (lf 122610245066955) (lf 7453178234893030866952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 972867686445547556) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 8412471985918548705304) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 1080963973643829302) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 7010429357724455305228) (lf 7047258149) (lf 7047258149)) (lf 3244351))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670247) (lf 136347495268380) (lf 3288670247) (lf 3288670247)) (node (lf 14027448519) (lf 1080990361923141704) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574827) (lf 720657311219318804) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456909) (lf 126453166161964) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 1116985074618269736) (lf 16040452263) (lf 16040452263)) (node (lf 16577667271) (lf 9371999957110039068772) (lf 16577667271) (lf 16577667271)) (node (lf 2040055) (lf 7453232287984164061210) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233353) (lf 1144034161448697946) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719070832476190) (lf 1008918473160097836) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321435) (lf 6494001586253917896712) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 7969930282029413957674) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164750401552) (lf 1080947480969183256) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57730333745223) (lf 9150566945342316298294) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214755541699262988326) (lf 7969669056758351577100) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p38383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c0405137821a44d623f80e2a2670434898c48101c544be04790b6a25b41f43a550dba1b607f2895c3a52209422684480c4a2530b8c8335127821a448a892c7ef0fff21e43ff5123812e0bbc07144438132110a847c33504b51d7e02c80c50ebe21dc3a58071000e41a2804c7210af91fc6062908f02951d8e062875f0ec621dc433874b0fe201bc00483e08fdb40243f65121868a0e4a88fc53f07a9111e04c8446a23b019417880e2a23701d485c81fca22f074c0469116a2330cec3d05117822a445619d90b6a22716842bd510181e211c4880510f88d201641d2910ea2230164887c3fd07c5442e88580c4a21b201c24e510b8ec61d3c03847698ed20312884c7210705441e02c816b02954416329842ca207169c7f051018536100c39fc0590e7d43fe3af80c4a1fb03143af8877216941a68348254a1f705c43d0486190f6218436e50f980b209ec01d806ca1ef0dac1bd50f58e9e1eca879c16b01de0a0416e87a0a1e3016401e840f00dd43be2d384a0a0e7071c87647a180b2427c41787a104a600440039072a13f01643a98773213d42268448258a1db1c841c047e190aa1f8283bc0c520ee07f23d6c82f0f5943ae17a86bc8fef1f9c3fb50e9843609023b0c76101893f8606284a11fc21d7a873c2f50d99439685c81f8a1c7014c870c2190481437e08a8148856f0dac15b505980ca416286ec8810faf21ec3eb50dba1221e3286cc6ef0ae64082853c09301fe429a86bc20b0b811d0e3a1880ca1ab0bc413547498e92205a82cc2f120b1434e25c85ac904b21ec412486d90de21b23b3c7670189204643d88108f4b1e948048304a1a312a436950cf83ce0e4a866c3631429432e192837706dd421e07e908690fb21fc43e903aa193062404250c78906038a862c48f0b3d430e02380848e8b03ec3a2505f8196034482f5079818a41e43d350c190ee1e9285fc5b10a3142f610b85f904b542ee433879ca1731e343a7c8670e9d42de02d80c5211e054285ac7af06151f5643f87d4a1671e9c84c8308a1631b0c2fa8d068eb321e43ac50afa0c60c2241fcfbf107d429e02780aaa11b21e43d35089a11a1e723ccc05d214d1d16049804501551d0e06287450ed11cf63cc87a10e7a1d0c3a587f5211142b63b180c48e7f03143af87630e7a1cfc3a587f12113422403850ab90ce1fc2854c7a1105e1fd2853c21704a942961d283e8a147016c01b80e7214305c48305001808e40023b7c05b01e20a5c0b880c50ebe1d8c39e873f0e961dbc84fc06d000a052284ec0a1060a426e3ac909990f21ec284bc099212b11f40715093a11e0312845d08b01894246433876ea11f1dbc846c8670ec5422e3b28ffd02911ede3a187b6a11300241f150878126417a3b5c8770ed5421602d803b01de05ac830c06d018a41843a5477b90aa1dea837d06f0f31420e0e88148a1030184040507f90ee1e6203fc06100fd1de643c8778a0fb21dc3f6507b818a1de483cc8790ec141de8308788836702540d95075822e058a3b8c77110aa1e7a839c14900da41c63b5906f90ee1d2a125c09704953fde04c8ff6a0db1d0c3d0506b85fa0d4a834c7a1018a1d0c3b3424b85f20b0a121c243003e092a0dbc095036d419e10b8252836f047c0db5065860a418e06287af20c321dc3af505f809a02aa82ec0cb019a0e4a82dc06505fa416610c826a810b0184042485b80ca0bf410c826c8e8f1d1c42d50578dde1c947e0cfc10e25415601080310481414e0258fd4a0a3041418e504f812a06da826c6d509061af2825c69b0e654126386815b064e0d42810c52d093218ec81045418a821c62823c223044a1baa3a4c74910e5411603e819ea08707dc2d6504182b60d4a81fc6f10c521c4a81ec1a5038140ee37787268f7b21ec3de5039864e00ca81bcff9006540d637b8726a06716ac408887b106940c643e887f0f75218e43186dca05f12b436947838f06204e4378812a05b049437546fd8dfa1c5a411c87f104540ae2ac86dd104e21bc43147bf90de1efa814c31b0626038a813c2f9057d409617b82c0a04710e422e50218e26407e2d584b990da21bc41b44b18962033c25c501d803a00bc1ea501b84360afa80cc50d0a0a04a280bc061020a0a9403f5015823604e27efc3af1fbd404e04c8485075e111a808c1170271403e8078dc707f636e2807d0051b920ffc6db500d8612402e3cc900990ee1eba3eec8770fb9401e06780df041d401620883f91b793fee7fd8518a007019c38483eea0030184081818f01013ffe3f98ffd90aa1dc27fdc1e30e0a167a06dc0d501b600ca7fcc21d043e1baa28ac7090a2a019c24283ee9fef121c22347158dfe1c527f5c06102163faa7fac6cd0daa0bd47f9c48f01c53fc636f86e50a2d3fbe08181df0312083a7f6c10300c23fae0ca80809fd316d424084b69fcf1bf438c4fe580c2041415280829fc71fb47f0c877100d3f7e04c8485087d146e28d86e10a293f7628b85150e123f6a7e5c09907523f2a7edc47f1fb3019c1d383ee9faf11fc25b4fd580c2041c0414fd383c616d47e8c4810b3d3f3e030847f07dd3f36030810701013f2e22b847d087d3f2617d82c29f8f088415f484190f621027e2c6e90dc209941a94fc38c163eea7e0c8691f7f21fc43e454f8a9e1c620d8c12703613ef626584cd00653eee11082f704e5) (ReplayFast.packedGroup 6 0x282901c03d01e20a6c2078070a403174c32e51ff807a0fdc1f191fda25a01ba056c045015947ee08f8e78a3f316448fbc4cf0acd15860f2811f035d06c62b081b0a3eb174c35c51f38d8217cc34551f18e0a1cca8f7c337029147b63758ff90066173c12451eb899e15fc2b351e982c613f40d051e7823207740d751e588221c4432551e3835e06cc0938566a1670b1c10a90b2a2230b8c10b836b067644428aac5db22a9181e30086070dd5478619d915aa3bf16242dc51dd87660ec437551db8fee0f8283cc08f05ca0dac83c506fa0de095286fc33b21be1dc412951d9a2ba0f528ebc47f07dd475626384eaa223444415d51d38d421cc28d0c1c92341474624683eea39f018c0f580e2a39b41fc89f51cb8e0a162439a51c98eaa203425051c783da058a8e2c6ab0e61470e3658dc0a383006c04151bf8b9a179a8dec6950cc140460239010a3771e7c8dccffd029d44fe19a91288eef018c89f41a986d60b943bb90c10352004415d41a986d6074c0d451b785e607bc8994ff383de3fca8dac6bb0d7246ce2e98662a363041484051af87420f828d6c69701c546ae02b83d4a1cb07ac03190e4a35317c41f751a78092020a8d2d15d07b1468e00e9080a34300dc0dd9074a33f095400a83e2a327123c8c9519d866609628cdc2dd0bea1b0c3454ff386023fca8ccc5cd0cc5465e2e98614a32b1dc412c5011830e40428c9c72f2301464619c9082a31f11fc259518d874e0f528c5c03107ad461641e87690e961fdc8c25189a2fe1d4a8c3c41300e94616038800907c1403616e85f50d86403412a518384aa1e8c3fb83e4a21b20f4886518186021aea8bfc7b7061545f633185cd0bb609228bdcff9049145e63a78070a2ef12347ec5111a2221ea28bac3a107c545ce3828730a2e3045c0b1516f822a052a8b6c30122d7123407150b385b642cc15c5169867244a43b89082a2cf03ec041509d8e9e01d23d2c2c905b6023c84e80070f494596235883ca2c701243b2516186c622528afd07100d945761d683ab0dd5454e03690712105451e38285890e6144de081818f008e01fa895c83b0b55446e08584b2a22f01248405111a17644a2882c16b2105440608080aaa1ff013c8a943558e1a0d3a1a6c34d0dc60d52879c25921520f8a877c71106cd42f602c911a8f4b0b6c3d2509d81164272834c05d20d1422602e9088a14b011c84050a38122440239ec05f0e7942160e59084a013022c85145158a2a145a802c05d228d0ade04782b690ff11b4877487b85be0c2a43cc091220921de048912a90df11ec804486785d2445a432c05f2179218e23990a482cf072c0b3485f80ce44da42ec1cb220d21660e590f290af11ac888485588264012038c05900e101b602c806c80e70164039406f80b201ba03ac05900e906a604681a884a7017412940a58116029215cc08f057106ae04681aa87cb017c1f243e380be0f8a050c08b014110a6048842887c3017c1f043e980be0fa21f3c05f07cd095e02e825684b7017412d425580ba095212cc05d04b1054602d81508297016c0a5414d80b605320a7c05b029d052602d8148884f0244213442b812210aa051c08b0145029e04580a68577023c15d442d812210b2428c86f10c51f1e43787c6900b21ec402478190f61e02425c8671095206e433881a8f9b219c3e6479790ce1e5a41ec87721fd1cee43b873a8fd321dc42847c58fd21f123c3c7e90f0d20ee41e883a905320f44144817907a205a3c2c83d0f09211e42e88468ffb21743fe484390ba210a3a0c87f0e81211643f88448fcf1f9c42c484f8fce213a418c7e7106120863f38820901b1f9c406482f905e215a426c82f10991f4641787d090572154415481d90aa20723e7c8550f9d1e3e42a878e8fd721e43f5479590f21e5236ec8650db91d0642f86dc802f1d0400b473b8e76005a83ac0ef00b241d28adc36b03a60b941bd512980ba44a2841c11500b6420a86ac06521a9150637f8540a04b025c8125027812e409a80ac0532029406e04b901a9faf041c7eb4fe982163fa221fc099087d02c604980b09f8701947e1426b80ca09aa220c0990881111604c844484e70194139426f80ca09ba136c06504d909c60328270857f025c15f42c1812e0b02161c09705853f1e04b8fc6858b025c16243ef80ce0fba0b1c06302c5021e0308086815b024c05640af812602ba0d8c095036106be04a81ae836b02540da515980963fb27ddc0651f75455e02280fb2101439618090c6a0eb4394036418583be018c0c29074a23716a4209911aa2ab1764019515381fa02ae04980aa9cf3018c0ef818902c5387e70f81bb0372379270fce1f037a39e28a8c2df229f03d418247a58f4a0ae284cc3350f391e9e84c87a6a1bf074c02e833b21bd4536011802f07dd452e2db84b68b67078c2d9820ea0cf0a0483350fb8b3e43de267856c8fc720bc3f1506781e243ea3cec2e900ba074c87b879d20cd452619c87a0a28f0ba40e9836b20ce0e0c3cec79d10ce1f7a401c7e71005405e02490168eef21dc3bb5145890611828a1c08b01d60b4402080a082cf044c0b38148a28302540f49132810701840414fe580923f9289fc1df01c544f60a98128a27708641225079a0f20aea7e4c0971f9144e60258fcca11f0174847476582064202040c061010103163b280c48103)) (q (ReplayFast.packedGroup 6 0x24c04b8095256e2344495832525763c0c704836f0fb21f6c3df87c71052039c0958e1992160b2c19845398ae21cd2073c0951256009c068816302ca051470c8e63031639e47878d5b01ce0cf436b86ed0dee26ec95c873512fa15c42ac40e78126025470480e7007e025c78180d500560b8c142821700da1d2c3a8907f103a09542f881330a7210041f78f0ca577069487b897c9dd30dd44928911004e03440b192bb09fa152428187351dd14aee488892506ea1c54495837713761c1439992bb259326dc961c67312154aee34a89b10cda242a908c63112a93ba64958377137539860498097012a381477481bf1cc12576238921092b325748cc8958a573026404a84cf0b2615ba4d0c9a10cda23fa4d7c099012e46f2481c903135e19cc48049038cce19b44814eeb9dd619bc33489ae9dd7265433389989c33024c04a8e191dd539ce10592bc9c334ae473981bd1c313bae95d8eea924b0d744758099012e19b433b92c312494b1e25b8460a58b15cc2ac50f78132025487b52c3a3322472960c74909bd38460df81b91c214afe04c809308c14af62c485ba92232444068802702c64adc1ae8936a577398c0df8e08a57306e40dd8dde9c4706f471152b78dfe152438c52b585ee088413652b3a1e24ac68388148a55f0bc410c829f04d94ab65888b03077a2bc2955c15b098e13ac28b851909163f62954c22704521baa953c08f05b61d9a952c471074a0fa4892842c8e770174109873aa54711d41d285f907d14a862fc83e6a53f04543f8529d9266111a94dc09108e620f294cc2e903b642b20b9c173029d4a5e2d1857aa52b1bd4392529382124a460f080e2a51f04240f180e2a51b0bbc80d5289a512368c1428f6aa517040c024807ea5130a6413f82971b114a1e31a862f18fd4a1631186290c3a31da43ec87d10d14a0e268850b07661baa93dc06324f54a06226844b1bc149fe3a38870a3fb47f41f0527d9bd205cc6e8527b80ce146a93cc48d0e6149de08580fd1bcd49d623583fd241a0f9a934c4fb07661cc430083eea4c7194c859525187fa0f9a925c60b04e5424e0209092a47f194c346523d812e0be407152358cbe404a089c113022a374a3f8c05b0fe148a602b8032a44b1c2c37542b985b6085416382b8a13711e42f983e2a127113416880a521360c224d5c0e1019e269e13689a3803e020a4cfc6c506150f7624283dc931f072c849814e930b011c04149798b5a25a641d888492b71c0438b4933899e15a20a1c119035d04f60a1801d0279070e0e189a711fb1bfc38b48df8f0220d2465c4c909d5222617d901a87bb0ebc1f743d387a600841ee455b87520f5222ac5730b590dc626484ec83874894444886b104a11544c2923512b621a47df878106e226ac377808d0122022c47e88cb0ce619b40e189a3133e07cc25485bd0ae21c8c2ad867b12f210e44c74805899213c222ac455077248fa22ac091111221ac412808d1266201446f8969244225e429188691f7e20441b889ab09ba12ec22a895b2496252e37785cd0872159c934865c924319ec3914455911221ac4028091011648a422a48df8122022c91e84f107720f2c4a5895b092a1152457c3cb09e122264a5837113561bbc93189850a5a1c4c32088df0c76268c18b926b0daa120c93a823d247e015c24883b906c622bc44480890122022c490896907963ef44ad925108aa201441a492186e226ac3779263130a252c29687130c76268c32088df062e1b54248923f077249dc407883309ba16ac25d8571124149de1b889ab0dde498c4c2894b0a5a1c4c31d89a30c82237c935867b011a02447df88230e4648842b88979099e248293ac5e924e70aa42e682ff0d7924861b889ab0dde498c4c2894b0a5a1c4c32088df0c76268c91f8363115e0c5c36a835d1fb62484938c15b24df1c3428e526d8e1a0d42935c3170d9d48fe2f3923f0b9a267a277c4c709dd49a633d85710e45498e931923512b5499e37285e90bce015c1d583d4a4cb131c27652639266498c28f894b0a4e25a41e584f2a4c70dc44d586ef0e26252c31d86411346237c930c4a924bf0c5c36a525d887215b292dc571207549661e585eca48b12a42e0522b8e1a056c1a84933825602340478933248a48ac3bf498f8cee19b44c7899f24af173432e52558872159a929c5cf0bcd49462d5835d0ae22484927c70d02b6150c28b524d8ba200ca922c08d0116491291ec08d012212ec264923ca49748fc4cf478790321e1c0e25249897a491e413881309bd49160e288caa48717442e78032a48313242b3523f8cda23f291ec55d12f148ee0f381aea47312bc2de52378d46038a91ac67911f948ce0f391e2a46304940d7437186e248964c7867711f90dc649988fd244a0234048808f0cf219b4339895b133e268c2e686950cba1cc4399857106ea10e41b889790fb620a42ad522f85f2406a916c5cd0bd148ae19187d506e548a624a894aa44f0c8c1b952258df6269c383835d1241488e24084af01c5488625e855ca19f0be4867521f80ba1fd4855906d215a48760068254a437024423a883ca433024c07e80e2a42f0074120438386d60e0a90ac443088e0ea42325213853648461d28403241f0f8c906d12d00e1482e0f1810b2261482602d88631ffe0542903c03f00b603a490281670eaf1dac3ab5205837e) (q (ReplayFast.packedGroup 6 0x1fdc0a780c107cd03ee10982e904a502b607d80aca73b13242b4539b83d2050a9ccc6eb22ba4e5e2eb80329f831bbc7e08722a04b0884812537185d20cd48444f399e720a049b853958206021a9c9c17d01de01b29c8c043080e17841e1538f890e158c2cf538d8bb210dc32e538ba71608c411a8a78a717299411b8a6aa713073483a46b5843209ca359c6b301c21ad27f0c2df01f21b1c7f0538780a202aa72ccd3b02e239629c2c04b21014c562fc9314a70712f426e53818976147213bc21304ed4dfe2b1904ea6fb072c07a87f0a6f73ffc1f45379837e06e4709537783b2052a9bac4571f960dc41ea5373a6e610242078faea6e73e5c20a8f9aa6e309ec7a4536f837e03a4051536d81ae008c0d7536b8dca13c29b4c5f705060b7407a921f07d2003c00a931aa6cf15449b2c4c709e14d8e03380650e1218529a3c3fb268d4d8601180190282152c09c535f867621629aec2d1014949fe93f86c88e8720c43ba449f8e86127a9adc0f105020b749acc83d0fe21d2c002806ca6af10041fe84031f6d4d5610b90688f330b8c3cc52ab8e1a4aaa9a9c01307d109de13b931aa6a305bc0e581fca69f0b241688d6ca69b0b2c6c54d259b82113c692534ba696104c20a8fb0a6973eb420b8faea6931fcc8558ffd215a002c0a5534787ea36ba9a2c5cb0bd14d0e37286df0a31368e6d18d888c2f0ba488c46138c2e1b7c3094eef9baa38760e58dd09c1b383477781bd1c3938360df81b91c194d063b58148a67f131c457533d8dde1c8a997c4390cb94a7e19d82e9131d4496381932e9aa344942134d3183a24a7a697c141032d347668e8d311a2e06ec6974d1da67a34740de8d50a67b06fc0dc8d1aa41f0cbc2f14e93802a001c90746fb8df61c5a69bc7150a92229269ac0671a6a0ff42048e929a6b019c0308d3707e234d299bc06300c24cda8ffc74b20fa0f827b3c3a123fd3ce679c828d1ecd4cee0338063098e14628fac61523ea185a69fc1751a7d4cde728933702ee4ce60b68d2ca66f018c7288061266b34fc0b48d309ca305f40bc81711ca14cce12d877102a14cc61c9839ca2571c9c89588849b4709dc6d1532f80ce019434d8616a06740cc26e532d80ce0194995c5cb0c294ca60329329052e0a4479b532980ca01846bf828b1ad54c9e032806307120d32992c2130fea41b4426825706ba1922991c01f04d54c863a887f307fa0f84004806ea63f196432d860ea63b09fc185531b85ba41a28a4c17122911cf639e8254a6330e841f983e0a62f084c98ac2eb04a945e68bc8808a627012c042531181b60fba987c5d30cc9448617e9120a61b033c066872f0d794c2e1d4843ea6131c1c3995307a08e09aa982c29906154c0e2aa81aaa213076c1769108a603074408a8150a5ff016c0ec8766a5fb13441db86eaa5f7046c00f8138a5f30b8c12d52f780aa0f5a6b0c553034a06cc6b052f583ae0542979c43123f14bc61e880530bd94b9e10692e6a5df0e248e552ed891219541db8440a577158428b46018b12451c8e5853f1cc24af495d85b9030a0d04263851309d63f6c30086eaa5d71f6c4148558a5d3485423052e7895616f2972c06504da00a4071502b864a069481552e38d364b863818730a5bf1bc438952dd898e4b6e38686eaa5b3056c38692d4a5af1c1c1c48734a5ab133c2b383dd0a394b4e0f0923ca5a31bbc38948898b9a4664444865ca59f10e4231455b8bd2179c02b855aa59b1c3428951b38ae6155a837c05101611c6604c8097236515362a687189e0741bc0384edb8132025c7814925924a23f476d890aa59719b44d8504b8e06412a76dc099012e19b44d891990cee266a6fec099012a15aa6fccedb1bfa112c6fc4edb889a113c76d4eab9d5605f469e45458a8a1c5295dc4c70b121c1428b4f0d9f7e1c9236ec6dd102e1372466c099012e19b433b88cd23322322488c67912213c0e36f86629df319ec3924ef78d261b3a475c35d11d53ba604c80970cea19ac47d91991201398e04f84251c4d398629f92649c3339bc0dd8dd69c2f026404984a908c1382615a89589c0f026404a85830ad5256604b8e6112b206ec0de8e7092b3398404980971bb606e470b49118132025c336867712b11f1e25e84de867b026404a833c8df31f1440c44c58126025c04a8e031dee0b2477c433d899215b2073c0d301a224444928ee901ce0e4c01392b90e0a058c95b88d1125625f419281a506de1f6c414833d0dae1be42ac89a90ae21cc4352869b1362199c4db433d92223ba449280d1004e058c95b88d101a6039c1c992b912fa069419e8395012a025c0498e050132006c703890b058e0ad4701917d13610cf6488892501a2009c0b192b712560c9477488d101a6039c1c992b912fa06941b787db0f0a0cf40e0812b026625c4261c4c70a8613b219ec911124a03440138163256e24ac1928ee911a2034c0738393257225f40d2836f0fb21efc0f981bf067a3864730433d924a03440138163256e23440df891112560c9477480d301ce0e4c95c897d034a0dbc3ec87bf012e02540c3833d1c32355a19ec0e9124a23440df891112560c940a28ee901a2009c06980e707264ae44be81a506de1f643e3833d0f7e1c140b181650112006c0148037050a01b43a583310656050426386eb0b86214426184c50e75039e01380d102c6) (ReplayFast.packedGroup 6 0x3e847ce844d1c7952fe2f394bd80ae0902a5dc52f18b952e606f84b2a96f0bec8f84443890e110aa5ac4d10dd5209e4138813270552ce95b8a2aa963213432454af890e1102a56c4910ae216aaa16c5cb0bd54fb62e193ec992350b45ca4b91992219e43358b90992332443368b7aa95712f42ac54a9803e00c41ea54a78a0e1baa912c5cb24494b1625e92c496272c4c314862b15e1529611f85eea93f527ca4a4cc38a46149c2958a2498af330c333866d17252c4e62b86411625528e2e8823d0bd952861ae8bd6a93f14942948c6e996f0d8457a4c5f996e14b462f549d981214845f0549b86ba2b4aa4cc35d15ad3f760c28fdca92f2fbc2938bd8a92b292c516852114754b1e0498099018e0354963549386ba225aa48c4ad08c1523e03180610339246e1ae891aa91b018403282aea9170dd41ce548986060e727e0c67f1f81521e2639412a80b404c22194050a39502ea058462925b0d74496548586b622e2a41c35d219952061e5947f87521102a39c35d28e52ef65de866d0cce2f12501c36314052e165c2866b0cda199c5c34cd7a8fe335c3368b9ea8ff199c3398b9c994f329c3368667178532a6654866b0cda2e22654cbbf0cf232a2a3ec66d0cce2d6aa3dc70b04ca172c3084bfd86ba2ff2a3cc483096d51de333866d175130061ae8c00a8eb3fe4120547386c6283a688c3b70bcd329e6878673177d2ef6688867317812e165c28ca70cf22ef25c2c6710ce62e1267dccfb0c5e18ec63a4cfb99f618d46424bada8e619cc3378baca8e733ec33b8bbca8e307dc0e0546f86220a9a875d0eb0d9951b611b8235158151ae38585d70dd5518e37286e128c551a61b18a10a8cf0d741b08ad8a8cb12542d5546384ce1862a30c41108160ffc7cb545f86b62fb2a2ec361156951562649454a8b7174411e85e8a10f421c23254598b96179aa2bc7090dd55156275837107524bdaa29c54314a151463859398a89f132402b805309e1407e80f92d0a89b0d74609544b8d0a512637a8722a88f0d745a84acd86c22b32a0bd0e7282d511642687f4a887007c86a54418dc21cd2a1fc84510d149362f785e9079e4932873d0e70da943ae87586d4a87b1c2c1a9543b899e4b329f7d3ef066150e6386815b0a2d50de18b86d2a86b12a42de543389521b32a18c3190622038aa17c04f016150b61ae8b4ea857082c2dd54298cf649aaa13c35d1699508633494209df33be4366542589221b52a11c3210661327664e86770cea2e1264ecbad0cf23272a10c66d0cd62e02a0fc3d50bd9507693792cd02b615429ecc47d27b1506e23e8440a8330ebc2428440a82f122435e54158dde1bd467b53bfa77e146aa09c7050dd54ffe06680cf27fd2cbe3208629165d50461ae836115bd503e1ae940d86c22b72a05c44708fa11929e2c099006604e49e244b98b5a12e438954098c5e18c4643540786ba303a8f3d1e70b75501606f8162961f0d845875403876e111aa00c3b70752179a9ffc2c10062111a638c5230a4e31c29fec5230a4e31aa5a1c36116854fee31192dea7f3148c2938c6ca7ef40c439253f58c761c4a9f9c6810c46415a9f8c1e5036d4fbe36d84dea7db08b41dc85eca7d7042c25b53e9a5fa111a9f3c52124924f829f2c6f50d021c8a9f1c2e922914f8625e91b2a01f134c3754855a01e21529efc4d302be49ba886c0f922194f763df8826a7b712949ecc4890da54f5e29184e293c70d8c1b089e2a7ab2ac40998cc6a7a70d74601498f80b6263a9e8c6671a014f3e290852318f1274e1ae836306c2274a9e6c1f307394f2e09993c992de0d7448b49ada1ba1c924cbcd0f0cde33f24c9c9930cce19a44cb4993932619bc4d6526989fe49a2909c471242547a60f691e8a0f3074c83c50bd81e642f29c4c17d27114c860799320a63b0b7c98e5149850a4522982c2df26094d7607c899ea533017494c529788da4a5a93ac0f324e94aae2a192aaa4130764904438385ca0e0a8f9c47923e5437e17490dea01b0a0c80647a581d61e92833c2dd20cd18f6248863ca68f01049ae530388064d1a950c1d526054a4e23c92a0a50f1874943520585e64a4a739c5471ce500fe01f9204a3df075c8f742b785ca0ada43fc0f710fd21ee07a887aa78f11d443c487788e221da437c1db10dd2196173886490c7017c43150e1854243829c7c19527294dfe0f4938ea6df07a49bf524b807e4dba300c7050c0144860f59120a2cf0bfc925416780b6059a774c6791dd101160229166836307a40d84fc785ee3f1a9e2c3a909e14f0e1eb84eaa78317e439e53bfa59a06129dec38926114eee17882708ec71d8c001800f23f94ee641e800f07c13a4e7498256a76f1b9c30a53b582d6185a93fd27f0e254ece19c8912a7631ba41a950e18092438282cc29f20b14ebe1d083e4a75b0b1c8a8473d9d261cf29d4c21304f2094a9bcc48f03de1cbc2cf52f9842e4be277ac5931265388e029814099872e443398cc29a5b4de47118ef482f705ec69653578c624ea29a5c6310c4a18ec67b463d87fa4dca313c6270c4618f457c462795fe189c640500fa696403a42ad34b1b9221546e5534ba6ae4d2a9d5d3a918f218f457b53a98c7e18ec59a53a787820efc57753a58c3618c43178c80a50b31e49428c72a747030c06093a1a376094a9cfc3ff0bee095c3cf87a31ffa)))) (q (q (ReplayFast.packedGroup 6 0xd741b1891f112e150c0cf927b03e615c448988c58a5a434c81f488580c2008c00c88c481b3036444288cf0e1a018c030802300322314a4948cf86c6221606c870d0dfe24a4ac2948f2909036638287090e1a1bfc37688a50046006428f88db125226944b7895301b205041ad88b900ca018c0308197119e04cc7298337072e3a2a06cc92906b622e406c80d700ce018c19c8335110a0e4c76b488592de26e40318061004600642fc872511022214408883b1a5e07cc2d788cf07e2245e09984e291b7229428f87090e1a0d741b1891f112e244c81f886b10e6204441d891700c601840118019028223040cb813303e64f5c2d783b91a69229647e8989114a1c3448d48a591fa262445286e900ca018c1a9891a918b05040ce48a591fa262446d89871326260c03380630a32147428f88a50ae24fec4b1886b10d220447df93e5131a34dc4ba84bd09be04cc4624d378e0a019c03184cf26c5229647e88a51311236e69b88db00ca0184996558b8ae221f29b1c5930a39264e69b88db00ca01844c98987265b0c5c15748a58a8622924c9c6bf0e124d8c99685d31325562603280632b0f1b9c36f83528e830c8c3a048a586c62292ac2c02300320502960d2c10e2534de1b0835f1a6e2622ac1c2fb2b034aa4160557f8c1652ea9aec2e126b90e0e0e98382a0cf0ce4833534781d64d1a01fc0e9007d153e380854ea0e70bb4839529f80ba4a7a992c2932649422e02d908aa693016c9a4557d866a03ea982c2df0ece1edc9825531a03654c412482fb24ad55ee204803d00dd4c863cf875100da001c12a51fd82d64c841fe8ffd10ba004c00291fc9a630234698557989521a4c2205577809240daabad01d02751ac638186b10e6555ce81486d2aae3163c2de556f8216431aab6c20d2acd55ae2a584eca46f1a8491b4783897a04bc26f8783207955a617a928eaacf0e341c580e2a7fb152ca154cb18b0616f262cc57f27fa31642968cb090fb21f496849db86c60d844ed55658ae640d2ab1c0cd019e1ae2ab0c65f1f8e1862aafc0930132118aaaec3dd23ae1172aadd081056155660af85192a3a145aaabc70b04ca057c1a95555aa02543a6fec0950132034487d8dfcaaa7054c1a9555182b650e4aa7c6e924d9553617f86ceaa971b843718128aa930f2c2f354a5879e5292aa3c5cf0792179aaa2c5ef0bd2173c1ea554387a25292454c8a90a5a14c444e48a9915214cc4a255298dce1b7c1a855278c121baa270c4bd09c152760c982ae9e7f17342ad8f3ea31b4d142e58265292e08fc8c654978e1618527b0c07d055d3d76a4b949c9ea73d4c7ae8f60a96b50743749522a83f1744a0f53e18e1a52d2413c82727c1403e120821920813e9634c953b0da53e4e2bf89329eeb014c1204f4d8d26197a7a5c709201d3d067e394e69e7f3e2ca934e279c4e3d2c1648f3e9c733e947c94e33813254a2714ce291eea38e41658f4c9c5338a416382d11c6538a671482c91e813d763908f5caa83540496d4fa98882173c2ad4fa59f4a1c847d4553f8c8218a459e52db899e4b6aa9ed401088154ee17782f50cbd54e62e693450d264a3432f553785de0afaa5cc0cb297154d6a829502aa1717342f4950b2a67015c2f34c699626148c2938c690c562bd2a98c21b058954be373821d297d396672c817902d2352aa96c19f02b607ac1c9552b83ca047c0b15217805a485aa94c3a90065549e92b85cd2a1a507e00f8031283d1f963f387e4aa4b052c005883caa330d841b189e8876b0ed421f5497a92e14b4a8c54f78e4e40d4a7b552382b64104936952185fa09b2a8fc3010d79547624583ee9f17173492b8663043654324eac36b13a93e1e19d90049b4336847c383f71f15546e8eb91d10da154665eb8bd90a462f82a8bc62b16e1540e36a95030d9d545638595010dd5320e641862b1601544e1d39310aa230b14a86925696470d4c09186ea96332c649c18b22aa1f1c34807550d8cc61a6415f4b6996da148c5b4550b8b9a198c87485e8aa030c9ca805039a7be40e496e550996ee2eac2908b94aa0f05540cb5505819a033c35e5503890612caa80c329006553e624084b2a9770bfc1364c53a976288c2988c52a97714ac2918a24a6b701749ad549f892a16baa4ad49f292a52ec65a4c718e1a134c19486ea98bf53e46388c5ea9ff056c1a652cda59a53f638686e9069d53ee9388550a93b52745fb54f9991a33242908cf2a9ef1bd460c476380be1d8aa7ac555254953ce0b0926ea5134a2414e8299050e35faa78c11b023a1baaa77c329069d53b610b9078a9d7162c0b0851ca9d31354220442f88c248542178ff6a9cf1c2430854e586b2538e1ad89e6a9c31bbc3798c22a9bf08dc5dc54dd846e08d456554db855e445c15454d98c3e342aa6bc6350c6e18bc57e4ef98dde220477c54d38782534aa6ac2371785534e1df8c50895712ac25180e2a8d30d74a344bf986ba2fe2a02c4432809534636390aea72f1c2437585d5272d533e1e284f0a99b1b6c2ac4793901a1e4a571c35d15c5214619086f710a141063869040a99719dc3348bbea9931a6c97186cf236e1b32a63c59b0e61531607c86c505c242ba4bcc9790e4d530e36b8558975b2eb4333866d0cd22eba9f4c48927d15306033916aa843209ca554c9da84232727cec5170a32122c2cf4e3d8776) (q (ReplayFast.packedGroup 6 0x1e3c3db81fd017e3bf229ad39b00aa06ec07481f3033e14d409c802d0222409c477803711b63c2c783829705920b6c0368a21a1ea0c1246dc535082e3aec08880e90396236c9a848ef8a6a03a469e8d631ab2355c2289351270a0b6c3c887b706b20c1229aca211ac605ac75c40a5813a3adc0dd80e9030e07cc2d0839d021a398402a84e90b7612049cd858b1ab6073440f88ef027200b401380230222045c29a885f20520c3c25a8241089202940b68eaa814b03a40fe878d0f1642443ac814b014a3ab2477c1f3033e14344774d5ba736356c78784171e2123be78b8d5d082e3c6a29ad39b0376044408b853502da23ba6b3d09123dd23be0e580e903fa236e3c690910295207e40f840107fe359a40fcd6308063c8a2a7c28d00d914d669e8eb908023ad21a4c78f03f902760f98e6109d216ec02a80e9030e16849cd809d0376059409c81171442236a04ec0e9030e07cc73084e90b764e6c2d084d9013a44443a8881d0a6a06ec99c409d813a03a40c381bb03e6398427485bb2736139c02a85a109b2358c1a481cd03fa1e3440d85348a7b0dd49e643499ab60e546ac938513de23bc478835d026a067c1b08b4b15720d141a0834923da0a9a04ec0e9030e06ec0f98e6109d216ec9cd85a109b202740b293390a7a207c40d881d0f6e1e343a881fd017e07348888d5b072a35649c28b77060a153c1ac8b4aa70b0b241688d57245e354a99cc0e91ac600dc03787510ea61e3c3db81fd017e073478783951e160a5c77ec30505920b44783922f1df9444601b806e813b13a402a81bb01d204e4016811711b60274510c17f02de34f204ec4d9144227bc29e83cb013a2074ac98a270ea208dc0378d5291b703a46b18eb9006e072c0b588db03f9436e339866f16dd42c606580df09692886510809f13dd418e23e947e9d6f07cc75b4eaf835e00747574f01864a0dba77fc36314553b3e0f481ae9d9b05dc0f98e5126713af61a2839c830f07cc0c381071d6f14fc2e04eb38bca564a758c2e120c64d72757c02f07ad2a966ef8dd11ba637648888dda8eb700c4017832b22b911460e590db0291061e0f993850a9616ec0c38561273656aa0c3c1f3270a059477f854b0b82168426c9265030e3c0422881c903fa1e3440d875b1bfe14dc3888e008eb707cc9c281650b4211440e481fd0f221edc3c587590f1a206c2a585c10b7649940c3858b1dfe414c26c81bb0eb6112425483cb014e19cc33b8aa48eb7059413a848100c212d435f8317073a48f43ad8ed30a9a3b323adc5370e223b3c76a854d85b60c2a228c1f3270a152c2e08f010b7615fc7e59265030e162c0b28eff20a609d424080610b42136475c8eb71be21d6c25a86bf062e0e74759923d1d620b6c164830b0f66206c29b84510a991d6e0f993850a9649940c381651dfe17047808df10b7615fc7e58eb720a63ae42c584c70902012c03085a109b2112425483cb0eb63ab41508fe52b263aec757839d1d6600a410d8ff91fe63ac48be87091d7a194c858475b80c202943ad881b0a6e1c4475d534784260952780c45b015902969a380411d66029489182cb1d613bfe0f981cb0b4207f43c687892122053c9c281450a96170482995ab0b76120403083332b5a0e74492939b1a6a3fcc16c82fd1dfe115c93584b49dff016c0a581151dfe486c19c8f009dff0ce477f55ad8666414c2408061061e24942c580e2ab57152c0cd55a9820e021a7e8c1ed1fa1569e73c801d2191569611082f704d5568e08682a3010556862fa93170f46213c32353258bee4c941f1559fa43e0f8cacec00f002a41a2acdc6230bfd2dfe23d869091e7160c2b446ff85fe09c22a6c4810ae215341ae8b4d0dfe509c1ba838910fa2e2a37fc361073a2aec18a8317096915362a694af16f515362a6851f11e623d45b3852d16fe082c2dd85c10b0e0e742c5810d205212d22a6c6ff0c02153237fc4c70a3e23d41cb835d16ce2d34296838528722dfca968d350b8115365bf8b670a5a14845c48b7b0dfe1532accc15b033d563e1b08abaa84f23f45c4958f0e1a509aac7d58f157623f45c488f311ea2d9c31a862917022e0c9a2823f06ba2d341b1826513e2565eac6950120815656234849cab27015c124558f91fa563aac8c26301c5563e5c4864116cd56362ea83eb0c2952be2938b66876f1b942b4856d076e52baac2c487087d53e637486e30a2d524e132834ca91f179ca8684571e7d52162e98610a72319ec82b536384024cb61c3839ca4f7133c4a55273862e4d1436a86cf0bd2120c939524b89a614628fbc35d15b5419607c846d20c944c602b8e32a217164c8fb509583ba02540859094a1a7016488550b985420864135503f88964e4276bcfbb219e18343984e8b88ee4c62729c46b263134d6083806103de44c2697c09705ee038a4dcc471074a0f82114c2c3057e08a432e49a5823e4dba3abc1d902a1059e925875702cd264e08385b129f126362e6865e93131a5436749878d2a197a29cc1f3073214e42d6498390221fea155c249055525d6078807092df0d6c4944963833e04e24a9c4230cb9247e03280630699225e1ae8363112d246e191836e92330d7448c48dba17201ba467c3f71f450366032806300c21bfc38680d9119e24a41ac835b11ce22e42a1819f07360aba467c0d90e121c34452806300c2) (ReplayFast.packedGroup 6 0x493e19c8450a3db169c0e781fca3bf10cc32e51a186ba302a8cbc48d0eed462e2448566a2fb51b45d2823116492b4e1b08ad2a2df0d844eb514386c2277a888d1cb228e477c95e838b071a55ba87ad12d00e543ce101858b0b7542a60998a969ee7166c8e94f6b99724f3c6714f4d8a4e3d327b4cc67279e31527a6c52d195d3d2611b8a50953b04c454e4f3d82c600b41394f398d461b3a791c31104c20aba78dce670d993c5e34f956e9e231a7c3674eb181f23ac2787c70b06ad3c2e2e9865e9e131bfc9dd86ce9e0f174c352865e9e0b15bc2b0851c9dfb0bf49834efba9e200ca776c4c909da3b4e2b6939b0acd3b46352860e9d77007c8c54eb9809a02c275bc6a527793ad6081820e9d5b0f2c2754eabaaaa00ca733c48f2ad1389e382859d0e69386e38186a50c21260e26783b4883310644c193829b47386c6d18d789c37386c140827b1e9d386e79d828d1ed5382e078829b0d8e15326e6c187051a28826e1d36307124c241ce8207246d36ee2638da98e1a056c28c4d978ae64cf26c9c4c7249d3616730853f1aeb0154275436d86ee0c941b64d73863209b46b1c5d31e99356e254845c9ab31a4c9004d4f866a352e17482589a8709644e5d0a9275d27262fb959e938f17dc17490f2938b11e49e049c38a3e1c4438e8b0c93831acc35b848f0e69258e17d82c091df23bc14c8293050e3cda477c8ef04f20a2c7b548ef9e9e09fc79d48cd84ca0aa2446c5731f7e208ca6187228f17559c39a475b8bee17e475447598eb206f40dc8e1a8eb3382c0df8eec8a6f14dc6f1473b8d72465c35d468785463af22a7cde91cda06ec73e45379cee06ec73342bd809251d20ffc6391a0106a64cd82371215061e01d854e81d30a6c03a40a3807601ba000c0e9030e398427481a900820002050c3010d7102763c787b4808305b40be81811a9500060f980e9030e027473081a90b4207fc3c6878b0eb21d6c466853709d217042dd84810f121d3c9cd80410146015409582bd000209d40cf89c1137e0c8c477833122fa1eec4e587d5056a489c8d0868680030af40f980e9030e027473081a90b4207fc3c6878b0eb21d6c466853709d217042dd84810f121d3c9cd804101461cec16c888d11de028401b80010392354a477c09b1c5223bc6b784011e9123be164934f08023cf2446c4e900aa07cc90b89628e770af40f980e9030e027473081a90b4207fc3c6878b0eb21d6c466853709d217042dd84810f121d3c9cd80410146139c2b6809b0e760e7240dc28126411cee02a81ef033e271c09c888f111a26fc01792170956389c4e283d7084a46644e546879b26363c1ff8d96857b07cc0748187013a39840d485a103fe1e2c3ac84e90146015415e40018116000401b883d1ae611c46ba42bd833e0e7409c80a7805a409a051c4e90b8204342dd8481057a029c22480a309690af627480a3033e19cc4e640a3862e067c38e89cf06c226f2020c0410142028c22482bd021a12d418b819f046226f215ec0410142450c0458687057a23bc6ac8d9f1b3a3f1c08a83a50e7635fa15ec2cb045a026c15e8fc71c5210047b946879da6350c2008ed08a6f14dc1d381f31cc213a42e085bb0902400c7ed805501d202742d081ff0f161d6401b80a308920f5c2e594f10d0e04e229bc1f31cc213a404e80e90352061c29b819f111d14de0f98e6109d216ec2e0857f0b163f6c1d38481200623342d0809d01d207fc3c6881b212206a4273818709b2270c6ad85371ac6044409a811b1392072c0a549c98dd6172c6a786351391358e0f983a700ce01540198fdb0902400c9cc819f25f5356e6a58d63039645ba4e1c119209d233607481a903e639842748187033e02744e1475b813a07cc73084e90b76170427380550132115c7e583a920c616142c18687111a0f5c240875b0dc604e401681fb073a409c4c68ff3060212bc1c99225230107ee2e681fa8eb71734a7881388d0f07cc73084e901d206a40c3819e857b0104888806d21f23ce42008f68836f1aa415e865e835307cc73084e90b761704273809d01d2061c2d081a903fe1e343c590ab0e9e1d640db857f1f9507eea9d9132836f13a42e085bb03da045c03184e700aa07ec1ce8139036e0bd489988cd117d06de1ce81b7021a07b428680630902143c0ad80e70eb644cc88e8033061e3fe425a84490796028c9c580370d0d06de0f68063090206dc81441fb89d216ec08b850d00c6139c02a809b072a04e428788db036e07ec1c2830105fa1d6c0198ff91ab600dc0368f39222202842008e289ab723bc343c6871ae923be0209143269a0282343cd6b1af64a8c6b941fba57a54b20dbc15b124906a60c081f30b8216ec08b81ed02ca15fc7e592bd238e1c3428680e9011606dc0be81f30b8216ec24085a11b72370c02f83a508e2358c0e481a903f6193c3c68789215620f41f482d90be21a1c35e8dcc835316840e481fb0f1220f416c81a91b26207e95482be835306a41718da92242361229acdbb0aaa36d2182c4872615027604e8e60814b0eb41eb409d813a03a40c381bb014a07cc27485bb072a01542d0939b0a6a143408b813902ca0c1440f8d5c91b74aa48134305837603a401b88db08023c2414b806d0ea21d4c3c787b703fa02fc18282c905a23c149178efa91b700dc0dd80e91e160a5c03687510ea6))) (q (ReplayFast.packedGroup 6 0x23441eb93391362109478e8fb31c86105c0dd8dc1031e3caa6a0c6f512411cee063918e8c37222c11a833d0112035406880c700564afc30d859f07de12dc825869b1375186e11a808901aa00ac80184c70a86364c0738516846b34cc11a861b0e763504445808901aa00ac1f792e3258d35064d8866b12c11cee39d8d33046a186c4d8871f12e2222c4c5808901aa031c04b80951a82182c34d872f136e255425b85210c7e126428684fb1dc23dfc78f8f951f0e3db26a0cd41136e262c06a80c70132025c4aa84b70a42126427d8f7f1f72194c7d94d41a09626ee1ca86ce8c3734cc99c89af133626dc30d89a90d4a0f6a11ac089137600ac013801b005208d42e99310937734cc44589bb1a7b03546fe49bb936225c44be84bd131626ec2b98099012619ac4b084612abe12441dc89550a4240ca699c0890056009c00d80290dfa4c424d9c097136634ca694c2cb05923a0a445c5450e764b244858e1712c2025c6b189b101260254468809f126e0ad470281a512fa02547c9473b811200ac00d8029004e4c421edc099012e4c3a155c6e30dce183a044c3db011201a406a80d3124a222c3858265055636fc309831707121cea445c08907b6222c4858069003600a469483170562092499c92ca9a53222c69e4d1f84ca0aba155c01b00521c2c132932b0555346e201937287b7222c1ed49b3812e25647388e5502d6223a49cce191cbd23be70a8ee7037a39ba445c95b12491d0e144829b052a3cda1edc089053a23a2044c0d30052249468d8d29011209b44ad88e9124623ba044c92512b60222076c939056a26ca044c0ed1a52242c68d89a9267226c4445892501aa034c04c80930112025c04a8937056a35043a18d571a3e36446c78d8b01d617cc2388d990d7a1adc1ed86bf03a64c126a0c0ed1a52242c99c89b1124a24dc15a8d1b135203540698093012e35041508d450d6e26dc33e8f791c6e0b447a34d45a4e617a42f786d50e0e0e243739139073a06241a84d4181da34a448593391362249449b82b51a3603540698d4124d61b5435e92d707120e741a685b51fdd350668d89a901da4ce44d880d501a6025c35b89b70cfa35047be4d299a362494076933901aa034c04b8d2912b60c5c4d889a9126e1adc4db890b056a19f46cc8f7d054635062fb8f649a7b26a44db862512a934a6492895b1a3603b499c89b10052034c136893712160ad448588e90036025c014824104620a1c79a4d1b81da24942e5949704ca24ae9a28923803600a412047439b1e17dc6be45379c1a14da076c0ed1249109e37193b68783375c2f08de081db256c07687431336109c49189b70c3626a438582650781248e4cd80971256358c491492b936203b43a1842713760354069801b012e00a418b893712160ad40d48249119a26a435e86851e8d248e6d389a88e871bec4cd8edb1352109c1328d5d0c25109e06391c087b71c7c1998099012e36446c68d9908e20d143978d411b2a04540e885550afa1d0c3ab40ed924a03b41ed84270a6b256c4cd4427924a187c4ad895487b7256c4d442358132025c33140ed81a60344495823501da1c2c1c943c181aa034c8fa40ed884e0f04076814507b61b9428e43db8c2a08d449580d301a20f6a213c92b046a034c0688099012a15b437086e50c2a0f6e1c982650e2e36d44cd40ed8be214d404c80930056006c07684271a32351c1e08553067a0f6c1ec8d4487b70e9423883f5089e35441f143c1884e24ac29a80d501a200ac00d859f1aa61c2449183c10b620f6498189548783266c1ed83c09247131c29f8518884f24ac06a80d10056006c28384fd21ee167c6a9899b07b64f0c1e043db9c2e248a1e0c971133614d4015801b07b625841e0895507fe36c2076c2351256026404b809501da355c6c88d411b2a15546a640ed846a24ac04c8093012a109c6a680ed1a46346c2aa8d2881db24ac11a853501a6034404c80951a7a357c6e2847703aa0e4c2f880d501a6026404483330e160d14309873b1b060a1c171908901d603b48e18d9e9a7b24ac11a85351a7a353606980d10726026404a870b068a525c372856f0e2e25f269ec3a508e217c406980d1012a0fa43fa906d07260ccc1a292f91aaa15546c344278be214d404c80951a7a35346a3855508ee0e946b88427100242ac1f44d718132351c0498d190056006c224844f07ae351211ac6fd046935b685583e29aa7035406885450b3d08d64cd801b012e00a404a89250e1636fc49b88e9048e08d46b88d5306d635b26dfc2650c2a1b9c1a74db591d218e44aa492b8df6266c6da892b1aba4ef26dac33312491c0638185d31da114d638086fd1336025c6c780991b6a1c644d886531b7e14d46aec69b124748444db4535812e363c04c8db50ca636fc4cd80d501a614d48da8e1712c235744aa83bd1b551c0649187011db7266c6d3c61f12a93576015801b12c20f6c212833d12f914d606a80d10132025487d80951aba026429a897d1b03133c2b747018df61c5c06a80d300523b6c38086bd04e636fc2fa8d80924726a4069802912b609cc4918d8101a6034437d8393066a369a9cdc3dd23ae11829c2c031005e0caa9b5c13502aa150c0ce535187964dac92c534f805e13549a6c56d1d9e159a2c0c4310b02159a99cc0970132466297dc59322e54af639290dd1235) (q (ReplayFast.packedGroup 6 0x73c71b4d7d875e121403386c30bea19ec141808905ba48f46ed82170f3240343cf87a320fe0b1c7fe87e70e96375c345864f2832115c6f092031a2e445c6be9003099e05946e89577067204440a64e0f8182379c6e08de31c3e39447078dde9ca3076c0e98e379bd6158c6e94e1f875e12143618fdf088e1124327849d233620bc4054e0f9bce37046f18e0f1ba607440ea8e199ba238562868dea9c1f158c6f581d91ba2047c91d4e0d800600347814e09812211a43af4e05a0ce37426fec0f91fd2379a6fbcdd124fa44624d2c3971bbe074c0eb8dd3134a37426f9cfc71bb537161468dd69b83370414c935c9b8317cc1fd846b0f6636d685583e69b4f377417086c504ea03e41fe8ded22fe368e3fa8753213600240384d9fa31201c26ccd0bb1b2b1ecc1854d9183d636440b184fd003a37a41fc84011bce3f3468b4d919b1a345c6c7c18d1bd20ffc6f64d8d8802362e27e8de89b133f946c3c2791bad360e176846f07de143428085f11bd637a439081db1aff1a3c94b882b10a535f66f78fcf0a1a14042f88deb1bd211ec6be8ddf05da1c840ed868f10a620ac2bd85a10b4a37547f39265031226126becdef03d6041c23f8063247a376c173850d1bd611ec2808de91f9e17c428490031bda022407182fd05e63764a738ddd042e174c14182550f461f9c34586531bca4a74a0c811f08ae55dc6f08dd70782102cad04d7181121b043618de71bba0bcc42f4d6b8bf20e8423c83e89ad30d147dd90250e024482661c0e3246e474c24086d298a70c6436a8107056128d651a8db107fa3e8251ac3f107ee371a4c2d49518a6330c299852d14690ece4c2860b05fe12341ee83ef00620ecc139866307221af26afc9f9145f19e45174d5d8cee2e2e33a8b8a9aaf19d44f849858c160f744c24d5589fe13dc3754d538a0a142c8234d4d9a9a09c269fcd3f1ad205c47604d3f830634fa6a8cd5105960b1c6fb4d519be60b247624d4d8d6a0ac26a3d4f924d9351628886ea9a6754049364d2d82c21c3428b4a779a5a04b40988a769a5b27cc09989be937b4a0474b499993323a7c2278de69333114c2258de4931703cc8bc8934930b182c17f848d1c4e1af433186e7044a09cc0b0926c92f705ac0a7496d930a066a4b5c1cb029d256623585a907f212824a8c02107dd253602a8140926b112caca490d85d60a243af490395e2148c57a48ff826626f247cc04b010523b623d908491c30b9c91f48d98d265212469c8d31e760a746b548d385220a4c6c448bfaa5e090a2abc4bd248e155a45bc59f1a7a038a3a1cda3117e1d0c45b8da3117e1d0c6b748bf9b460a3c14a827d1afd22de1418d6a913f54ec34c86ce913b19d45b3489b9ca23b3499a489587fa0fc46d94235880e3eb209dc55b07a503b61cd85bc811304ec07682350112006c0148241268a0d844704235811218ac076862911b104fe263945681db249444e813b113e49ac99c808901da1a6c4d0866d0c52253a076c89f02762274935867b062e1b5409f93391136154c04480d501a6034400d86bd0be25164132870b07720abc0ad94ff1f8a0dd411a859f1f3a364c28f949d1fd603b43778725110220449c1866d112903b6076895911a508d644f8e17046922ce105839c913b227c09d8089027e226c935892511662434377889c9167227c044869b11fe18a4478489d91da49ac33d933901aa034c48686bd04ca53fc45f8375034a4af209dc89f011204ec30e80970cd219dc4808d6311fd04ee459889f0112006c0148317049204ec466889c916702241b088dc913f227c450d339120504ee044813b128e18a44c8489ba1ee226a44fc89f011218d431d8998913f02244a8862f128d22761ae891c9137226c4bb933912f619b447c489b811218d449f4895812e25b46b1896a911f12f409784de8e770ad404c8093012e025404f8e311c0a10940d289348a9f34b42a7413f916e1cec0448027003604fc19e888f02722254699889b111622ac31a889c9137022404b88a1113e109445993391315225604c8093012a387c4a68ef1037e383a447c08906c6223a09fc027003604fc44d88b70e76022404b8363112a262e4558d630c3a22c244dc73b0036009c09f8089267222561b1888f11662254704889a929b026404980951c3e39a245bc73b011222dc31d894d0036009c09c88c3267225641b188b311360ad444a47198e323baa445c3cb2abd1cee044873b11160224317863b131622ac699c3630111262e99c8667129d2536044888b011218bc4a648b78112222e1b188b68e770344063820f11161cec00d8029049202244c58d330c8218d446e4d338112251c31b88d89317031c00d955a91171cec0448317111618dc4a6c3631155222e1b188928e77009c00d8139124a1cec1cd93391c2e0354069802b00361b3c35e94591cc20f5239dd2d70b6a186e1cd86d4846b244477494268277022431a861d1299022606880c70112222c699898b046a186c4be873b041e22ec19e89710a4a04ec6a281f711a104ee19e8027003604ea6a2ce7d025e234239dc099012a13dc27d856e8c3734cc4688d33046a22ec445898b03ee0344063820f0c3622ec013801b012a04e40968e5c8c37069449b42359a66186c4b08235067a25f4445898b01120264049802b0036025439d8955092a131c2a1926509d6) (ReplayFast.packedGroup 6 0x1fd47fe906d029648fe00882549b0f09d408391a71b0d48be404880721225492914c0c7010548462fb8deca3eb018408280e29de30ccc1a28ef11ba1470e1fe84011bce16c46f451c1839a0b7c41e512d88060a741f1912d00e9466e0e6808f05ca03143f0915b231306bc6e951798cb20b028aec08f05ca42b2893c2dd05c637748938ddaa2a339741808deea2774574914511980ca061c0368dd7006a086401e803322ba37826c5c1831b1543ee1f1909b0be217dc6f78dd9054652ec00f807ea1ef065408185b29d9b072c7665067868a3762831d0ab137140fe1fd8dec9fdf06346f44f379ef2377407c828d007601c43a5907d1e6e376474f903e9e6f3de46ee80f9051a00ec03887530f6e1d2c83e8f370be23fbc81fcdef206712244dc8de49fdf377414680f905c2369c36292b506120b1c6ed4f37a21e37942448f371bdd3fa614a8fe1807625727e6c2191bae3e544d14fb99bb6375c6ee82c71f713e5611282231aaa040c08381051f2a37727dcc28f15853e561108ddb058e37a46f38dd50b52354c2df8ded051e2b027b2c219054209b27a3c28b1e8d397623b8e5d1bd53d1e7b28dd902ea3f347dc80b7017e030c16d82e1029e376c6f78ffd0ea2061c68b8f951bce0fe44dc8f471bc93f3603287f30fee3ff43aa930112d605340a78dd31baa001405a81d703b202540368ddf1bd6345c17e81031a6a3fcc6f686431bcd3ee67b28dd902ea3ee468b80f10802061c3a5876b029a053c00980c107c13ee60ba8fb908d60fe407c83e1001e263c6ea853b1bd93ee603281751bce3e54060847908e211dc0a78def1bca37ac3b982ff013239743db920b1bbe375443d867322a13e5628f93191bc2012c6f683ff13720f846f2839f26e93d960ba82dd06723d9410993a91bde4e8c3cf87a320fe3ff43fb874b260225ac0a6814f1ba637540098005016a075c0ec809507c201b46ef8deb1ef2345c1808d351bcd3df600882529ecb0b8423c8ed10bf20ce412c879f0f463ff43fb9353029920861d08f7908d60f842f0804307421fbc3f5903f1bca1fdc3aa87f5109a3de47298d170c8620742448ddd0d8e20843234e5381e601c2410c5f31bde17dc6ec82ff00ca1fdc3aa90ab011211ac02f80f924063d9468b810301c6071c0f090ad05be377a40ec6430a7637a48ac8de1074206540818f7908d6405c6eb83c105264c946ec82a300fe007ca5d85f1285a0f8c4ef87f506c652c2321c53b1bd245646f083a1032a37bc6e086c11bba405c4108dd68a77040c030853b1bc20e8472986431bba01246eb881d1bde1b04410c2931e5520766eb8de107420f7c28f80891ef211ac17a8e6707c21fbc3f5903f1bca12243bb851a8a7702240818f7900c211ac02f804b0c86003c1d28de51efa20742448fb90bee376417f877701c637440e381e303c237ac6ef85a31fc237747ca87750e2205d4410853a9f733de423583e69efb012c7bc846b1bde17cc1f38dc11bba1b042f986430026040c3f987f51ffa21348f28275050e0a4c03f90c91bb2375c0b28dd120b20ccc0a646439ef23df46f785f321361b043fa884d23ca1c4413a82870526190c6ec8dd70bba44ea7becf7908d60f8440ec08902063de4030846b0fe61fd48558ffd20da202440e8f951bba3df47bf4f958206018417a8e67240a038c3bb8deb1bbe07746e88113066e1d5a40ed0ab10121fd483687f3103a040c7bc846b091e37ac2d18f7f1bba1c4429d8165202e01fc6eb827505463764abe8f878732377a7bfc0f90d8e1282729cdc11bde1b1c7bc80f91ca612246f289351fc626e2729cdc11bde1b1c04481031ef2018407c846b1ca61fd4855906d101212847bec5a31bd6078c07182d905f60bfc6ed8dd9042e17dc14182549ef30ff41fc83f11a2e3db66f491591bc13d960488de5011e376c6e085f71bde37647a3c65920493cee14b854c9e6f0ff423c83e69e6b4c8c0414f2b8be637841e083f5213651143234f1f8546510c0414f1d853a01ca781c5f30ca64a92778c16d21053bae1d188f91bc13b9e02e876920d2200c00a842c9db7023c9aa4ecd89fa3742762c08f0122376c6f2847d2479365676882eb0bf211e433d824d07be01240838ded0c26070c6ca83f507fe42046f08de922b206346ea8dd101ea072c19c90889b2b37b436180491da217e423c8d9501ea37547f58de90e22192c424907d20fe3b126cacded0d860bac7688ecd1b293b461418dec9d9b17e423c90ab21763b161f1801526293b066e08dec9d3f03e4175828107fa271274bcde11d07115c83142c381ea073c1614e7180c2041c737cff31cd302246f64e5d88e211ac6f28de7013234d272ac4571bc137f633d83031caa0b0c07a8dd50d9e37f272ac6c30bea0a0c16e8e371ba60744728c50d1ba138de71b8ddb0f321e8c3f3868b0c9e194c6f28563202538de24581ef00c248f40818dd5039615846e84d7d816a17d414187990f461f9c6cc864f0ca637946be90129b3f084410b8ddb05f20b026ccc6c30506022416e919b08de11ec6f38deb1b32001c10b8ddb05f234d46cf8d169b331b0c2fa828305ba366412a42c38d8617d414182dd1c3e023c0068ddb04aa0be43d182c30fce193c3454e1f85ba41a413b82171bae383e9178dda921b17d4706890c9afb071c0608e0f092235f493b8dd50392))))) (q (q (q (ReplayFast.packedGroup 6 0x37b4141938f1bd20b7429d85f707fe379c8298de1230606246e883391a85460e6f68283271e37a429d8de720a637841d083ff0bee0b749458dd70426460a9ffc10327fe065404353ff85ea37646f680890206509c1cc834d232e4ffaa13cde91bda1c741cc8ddf066a0a1c3888ae0a7ff01841a690c90036399c9664f6d8042020a321c103284e020ca1382fd03c2040c030827505420a8c6eb8ddd1bda02249ff80e31bc6190c2418de71043208429d8f6c8c8737bc32185f30d86379c7f5847d1bd2379438883ff13725114325542785fa0784030801b0092012c6eb8de1284e09d41518ddd1bda4ffc6f183a11042379ca21d56f1bde1b0c79554279bda0bf400f826d009637840248dd727fe0f04149942d1bc60fd457b53ff80c2040c0f0808905fa038c23f8de7091a37bc36084851bca122c6f5846707323774368829901f24ffc6f491591bc2117c9408407189d4ffe38884110b461284404884b0c9a47942ee85f11eca0f041d3804b07b239846365195a32a053a3cbc6c123c903ee7c38195202e37b46eb82930f2e03ec6f14797832a37b48ac8de108ee0e8440e83f51bce271cad482a31bb103ee6f690171bae0a4c0828797010e1dcc151906d01f637629e7c3dd1bc94f0e20787df87de0e9c6f0468383ae0b7c3ef8d1701e245240b882971bb2427c3f187b707020c2c38f86bf1f8e376c047876f08ce1a0c6f782ff0c161aea3efc2df0606075c081819521ee445c84080871bd6006c01093cf0fbe4f0c1c080df0e420fbc6f7860b05514f3e848879780ce075c02d9301029e4bd46e9816502da05c4088800b000a00446ea8d1721ee45640ee81031bd6445c0438dd704ea4f3c3ef87e30f2e42ec07d8dd9054637b46ee83c105be08ec1638ddb1a5e119c23f876701f2379a9e7c1711a2e05b46ea810302ca021c8408021003e445c0ee809503ae05141ba93c31bba0a8c6ec834d05d20e043908def209e0cac8e884cf0c0d4f0e033830305be0e043908def091a4744071826305514f060ba814ea75312340818061012e4b4c17d8ddf01c61ddc17481dd1ba2374c19d93010ee641b49d4901b1bad45b604485f70bea378c8b68deea347374473c818923453c2e07a8dd504fe03e46f380b701ca01843cc825904aa376c10980971bae0cd419c8ddf1ba24b4c872847f1bde36546f14d839bde1b1423780f90be20b640708d831ba2016c0eb93471bb20bdc3028ddb254e20bc345868f0ca61c846f28deb246a13ec785534783ae016c19d9333215a42dc85d801104b54cce005800d2665360e1f58d82a21b023c10b82772636375c13a8281234e345a785c2b30d1214342bf8dd10be2158c6e98dfd1bba074408983710aa637a404782d91fce26140b2937d029637543b6877903560dac1cb8dde9bfb0b6417882f31bb2377c10b833b18bf096c3b8930098b31b1488646899bde11e423d84751bc637ac6f284fb1bd23c2c27d901324ca15fc2c98fe718be1a2462c8c8719da1484662427b8be2376410b8de91ba209ec6ef83010e1207646f58d7d0dca141430c4d7d9ba207646f580c10be2085c6f4827b1bbe0bcc6ee83011bde1c2428c8ded1bfa35f420b8d1684f70b6406681d70676096c3cf8ffd029e05cc0b290811a2d028e2f88de905b2012c02b8d171bae49f4079841301461d2c83f93c11bb60bdc6ec827b268d4f066eb85f12782376417882631bba0b1c1468ab8a18312dc6f3474d839607341d4cdd1068a377a15cc08f0c16378c02f8ded01ca033c06580cd018e0ae468b8107020647d46f38dd51bba11ac36382db058e0a3c8578309039e1ee46f5880d1d9a25646f442b9842a08b43058de31bda17c407280cf0076100c14a807112ba1d2c3a687531bca43049e187950f6e377416d82c7057208ec184864f07821b1c1d48de708ae11029e1c10d1bce4f0c235846f1bc6182c6f753c3821a379c01d85f1278649d46f153c3821237540728059011e182c6f782e7210a20f46e881cf1c294f0610a82e304f609529dbc10d1bce11ac2368e151bc54ebe0828d17007604246ea810d1bce039406681cb02d64ebc6ec93c1276e09b41398275066625ee036907112f54f0607281051a2e04246ea93af1bb205ac0e5803b019a4f0c6f193c104da09cc13a833300da1d2c3b5814ea78704246ea81051a2e04346f380e523f94f0601880cf07dd4ede235846d1bc6354c6f553af83960b8c8a453a382ca05ac986c1631ba145ae16d82c71b993cde0ec81d5039e37446e98dd523f63cdc68b4d7385fa00b40928d730dd6543c38482729ae70444017802d028a079c04a82fd00ca1b7c301826d04e609d419993a31bb645ac0a687730f6e47449ef8ff323264c3407286bf1ae615346ee516b9ba205d40b681711bd2375468b90f7020645ac28e53a383ce0cfc17e82210582195c96d950f209d4dd683e876b26aa0ccc1a28dd126e705c40a753559f863eec6f185f107ce4c962018deca20737a438d81830e22279a816c46d220506c603381b08a1745246ec41b18362122c0f7923d264a37942b193ff0a16413c32d902ca64b122c0f7923d264a4d4e27d8de8a66b193c160532581ca016c2348091018a1e3c0b785a903f94c8e98792c9263317d46f6530f8f3e3ff4965c339029d4b26175833904b14af6009801502961dc412a52478fe6) (ReplayFast.packedGroup 6 0x378c1d08ded07ea0f04030827b1042379c0448261241637ac23b86431bbe076c19982a31bba0b7c081864b1bd20f842db87ef0fe61fac3f083c30702112439084b3090637ba183cded01f6378c13d938f1bd20ffc07c86431bbe0c1cad38dd1066e2b3a183cded04f64e3c6f4871101f6378c29d8de720a6378407c86431bbe02240308333060e375c1e0864b1ba243241a5801f0e362cd4a1694bb167617cc6f7464b83ae4f047a387751bba1fdc1788e8b241637aa183c33301f6378c6f6827b271e37a429d8de720a637841d083ff01f2190c6ef8049043243241238dd10bba075c9e087730eea21343fb8d43213617c4a5d8dee81f703ec13dc2751bda040c1498215a34e375a07dc0f91bda022408180fb03be06246cf8de1042a377415182f1223a4e3c42f84851bd2117c4cc89c2842b040c6f6808901f203ec3258def0312367c3218ddf0d860c1c10a827a860f37b46f786c305be0c0c6f08467091611fc2428deb1bce1b446f2845f1332076c203809112be316210ac0f90542375c3218ddf05be077c6f68089020601840718d2f04c2376c8fd82c7042a374c18387a7056d192e17f919684f703ec0c4939481f703e43218ddf1bda374407d8deb21ee37a413d83370f2d09ee07c90f71bd2190c6ef87c90ed6075c19b93c081f703e43218ddf1ba2075c07d8def05da1c8413d86830f920cdc3ee838084f7374407d864b0be203e43218ddf1bde1c842b881d702064e3c6f4827b0d1a20b494b8de70fcb3db47e7468d81f24ad46ed80fb1bde11ec3218ddf0e4237b4417868d08fe12146f38de50d822382346c82f0fc603e495a8ddb011e03ec6f7847b0c86377c39082ed03ae016c6f6808902063f3488e826f1bba0ccc36191090d1a238415a8de5298a0ebc7e78de681f703e407d87730fa21a0c7e6957e8d0703e43218ddf1bda0a8c6ee83370d0637a43cbc17521dd192e07c86431bbe37440eb8ded1bde0bb4390847b0c960a8c6ee83370d860e043f2868e8c9737bc23d80f90c86377c39082ed0ae237440eb8ded271e37a413d864b08fe379c3608d7e8c9711ec07c86431bbe1c841768ded0112040c030911d1a5e3774361868f10a620ac94b8de720a6469c1e085ef1f7109ee9c780f90c8603747e68d4704d503ee07c86431bbe37b4044810300c20bfc24680e303ba374c19b930081f337b40818dd90f2e09d4325827b1bd206548ac90f71bd603e46f193a91fda445c6ed8021006a375c1e0821723a217c428087991ba21e6c3ca823b058e377419c80fa81f309ec6f490f71bd645646f0864b0f2e09d46ec8ded0112040c03085f707ea0e8423b83e30fea42ac83688090f32376c17d89c71ba2077c3bb956f0912379c6f2881d1bba03e43638934938f37643cb82751bda17dc13d8de922b237841fa83a121ee37ac23b83e30fea41b43f98ffd0672095c008875684f7192c3cb82751bb237b4044810300c209ec6f0840b154a379c2418d991bc60e844e58ddb25a60bec6ef920b0eee37ac6e884770676271a4e5cdd91bda36646f185f704f63784205879704ea272c3cc4aa58c961e5c13a8dd91bda022408180610a76378c24693a91bb60b8c10b8f0b01c61ddc0f081dd1ba2377c6e98aa50676317c802864f0be21c7c35e4f0b8c961e5c13a8dd91bda0c0417a8ddf1bba03e43638335263a402c8944d998c9612343cb8ded0112040c6cc8dd103121ddc88b82f5055136663258ded04f6378420581031b32445c84083c100424744a168175144d36666ec864b2752376c246879704ea37b40448165230637748b482f51ba607748fa427b8a3e192c6ec8ded1b3e06246e883390e2209ec6f3853b0822378c9d483a71bb647448c18fe71bba2f84424c39929fd09ee6f68d9f0e2237640c48dd10672147c38e827b1bc617dc1ff8c8117c2109c820427b8c96367c0c48dd10f2e0594025851f04ea37646f6808927523f6c6ed85f123061e649878ddd038e09ec42f464b8f2e09d46ec8ded011201846f785f51b3245640258de91b3e05940c48dd10672192c964841107fe1e7c6f38de31ffa3f6c38494e70dca1b9c0a681112731192e6f68d9922b237a46cf87111bb206246e883390f2e05940258def0bea09d44248dd704264c5c3d1884f273e192c3248de30d7e1b042ee83a71bce0f647308fd69b3f012c3b248499b3245646f48ded1bb237bc2fa82eb0f2e09d41528ddd0d8621226cccded1bb237bc2fa82eb0f2e09d46f090fb27fe37a4205928b054a3774424c7110c96212483f87e91a9e09547858ddf1b3e193c6cc53ff9bde43ec6f08ded1bb217d43cb8275032a4ffc6eb83c125164c5c20387a31bce213c2db86450e1e4d9a9ffc19522c543ee6f08ded1bb217d43cb827502061afc36086c31bce37741528dd707824c5c3d187f7109e350c6f4819521ee16dc6f58fd708f6378c1fa83a121f5350e20587110c911e5e6ec81031a8637bc04393ff1bba37b42fa82eb032a06246f48dd1050e1c4419c82590f46213ca1390530f2e379aa13c5f51bc2102c3248fe507814ffe6f685f505d60a0c361938f1bd24e540c48dd10e220ce412c87a3109e47943258de70816414c6f0528b9bae0f04ad04d439bb2040c9ff8ddd271e37a46a18de32752376c0439183842e0b746f6828302ca06246e8833904a61e7c3e790ee9a87)) (q (ReplayFast.packedGroup 6 0x78c6e8897b1ba93d1e6f6807f26260124a1683c113bd3cae06e826b02ae37446f6833304da17c40e3814f0eea3ff43fb87511e56345c201807300120f92795c0dd04d6055c3f593628767345c0e382191bae00ec3d383b31bbe07840f581e71baa374408980ef00da2756838814a8767345c10c87a70442376c1d98dd503ba27546e943b38442376c17283751a2e08643d3808f1bae00ec02c81c701de41841d98deb1bda07b44bd8dd0876711dc1d98de29e17077c0c08dd49d2720ac3f94e8b9bd249f40bf81df1ba939e60be8dd503be38260b88dd09aff11e423d895f9bc60e0e27d8dea816709d405981e103ce07bc6ea8dd31bd6257c046816b1386345a059c275038e377c17680b300860a8c6ea8ded1bba05b436180f5066e0c2c3d987af21221f7484183811ba61c846bf40b39bbe09d468b8383011a000c00580b31ba607746ea816b00da271e3a5876b23dd0e0e68b81711a2e377c1768d691baa07740f18dd31bd611ec1c1803b1bae0a7c4e380f11bb90e0e0f18deb0e4211ec0ee81131ba60bb413a805b038e41840788ddd066e47bc3b987e30706376c11095369ad325ec6f6495f83ce07bc6e98deb011a257c4e1c47b054637b46ee82e10d8603d48bf92fe92bf07bc6f5847b03ce374c68b80ef1a6223b64e18dec84e30ccc06580dd04d6569413882191bb6375c04782e71a8e23b44af8d169a8f0cdc6ef4aa5a692263c047800f1bb60fa42f892b492f7345c14e8ddf066e345c07781c7154a375c01d897a954b2a946f78d1701de377c6b48de30806351c03a8deb0e9607a43b58d99a20a374a6bfc1e91bd5272e68b829b1bbe0b7c07789cb1bae00ec6e682c71bb608847e18fbb0582378c2f8865912ba3792552cd1701de2a946e981e913860a746ef83371bbe37ac39080ef038e427c3f183809ad307cc30592af0739351e07781c70196037420184770ec647f417682df1bce37bc6ee86cb053e0c72552cddf13862a946f18479138d2a960f98145034607c46a981151bbe270c68b89c708de11d46f38de5154a375c01d8295066e454a62fc6c306152a961d781c701ae022468b89cb06664acc6f080571fb638cca8086052a1d272e0f990590739271e08a808d038e0cdc84549c381be032c06b8d17016e0b9c17682e11bb6377c6ee92d303d6079c6ea8dd1022605ac9468dd700760a54036874b0ed621722bbc2eb0512119c245847f090a1a3c6f58de71bca10540798e090aee12824b5c5f3080643d41f348ed83c207bc6ea88ed1bd5257e12f89a291c3020c68b482d85ce37bc16d8ddd05724eba410c403018602dc16c83a5104217c437f86b504ea375c01d91ff00e1208605b88211bba41647f48dd69043100c1d280c307c61fdc3aa83df016e0b6c0748ddb02e235a46e845eb811220846ef882d1bb6030c05b82d9021a447442f848308fa378c6f78de50be60e942f58d1710a6569482c82751fc2375a429c3451ba205c489645eb84420a8cad285eb0fd5208616f82ed104120b616d82e7104337746f7810d0906447240ec403051217dc74947eb820a0a8c178826d010637b4024804b285a012c6f080490782375c6e880431baa1d3415182f101120ccc0b6829313be066c57b840707ea379c6f1860b10be18146f784fb1aaa053c6f5833f0ee6377c38dc7e320e517ae1519053021a0bc46f6834b0bd609b4ad180491bae0f04a16829312b62cd438883631bd206344ef45eb9bda007c112821900fe375c1e085eb031a0a4c6f4871b0e222cd23d3c2911bad1dde08487768f2f00ec3cb8def0be649d23cbc03b082a394c3a5907d20651a36079817d23d91a0e23483a30851190e3608dec8bc337841d08f2a8a770a8c7608ddc87870fec7bf437da422084c12b83c30f3d03ee18380fb1bbe010c6ea816d03960df46ec91bb0426484412b437d808637540b681cb06fa0a8c6ee8ded01ea053c3b987750f6e1f443fb83670bc2188c29d45e187ce18ec29dc2d306190df617e8107008637540e590530106378400f83a104da17c49bd814e81f703ec6f381f9060f0a4c6f641f980be010c6ea81cb02da11ac07b83071bb20cdc1ef83c30fe614ec3b990910fc61f443c6915d06ce07f40fc8ddb0b4e088417b837b011a031416f82ed1bba37bc15194bb0c120b042f8931f1bda37941fd83a507c50dee0e2877f1f7e1f54913837b06fa0bb499e453b808625ac6ea43c3808637540b681cb23710c1e19b821304f20ba4129879f21763ff4856800b029103ee19b80431baa05b40e580fb1bb2084c13c82e9274103ee021837501f6378413d905281f7041c1ba814501f654a41dc804306ea08b46f685eb05260fd42f08af704f70a8c1ce40fb80863c7c1ce40439bda03e43218ddf01f6378c13d83070542375c4108de700860f0c6f083c107ea14ec6f48feb003a17bc73c8bdb0c970cdc6e8453b81f20c1c1508dd70786378407d8de3008609ec6f688211bce190c6ef8089020601848d183370c950f0e07c8307054637741508dd701f6378c3218ddf22b2367c6f481891ba20cdc7a3404381f6378c13d8ded01f20c1c1508dd71042379c321808900c20984905804322b255446cf404381f20c1c13080fb1bc609ec6f682a11bae20846f382a31bba02240308de10742010c6e881df2885010e07c83070542375c6f0804301f6) (q (ReplayFast.packedGroup 6 0x71c065911702ca0c2c3d987b5212242ec3c781fd02e637ac2d28de9031a374419c8f7d029105ce0f781731bbd0ece0598dd905ba37b414180d71a2e071c0659053010e020c8d38de1078205940108dd7042617bc57b83f50816378c6f4818d1f9e37442f8930f04a9035e6f680b31bb20a2406b80ef1baa077c0ee81e11ba2374c6ef833b1cf20ecc86f87731ffa001c836875113d217c46a5413b8d9612da06bc0d70166376414481c70276378c2fb84032b3e0ba46ef82591a8625ee8388074827739e409d425983c207ac6ea816b1ba104ee09d8de5012202cc6ec828912f637ac06b81c704b243c487c806d1bc2375c0038fdb0be241a498d82e31fd5096604880b31bb21d2c3a7876b2532377c0f581e71ba246446e9413b875e02cc6ec828901be03741ee90030be204ec6f0803d081e01c43a5907f0f32376c12c9013099e560212cc5d30cb2184209dc3dd08ae52e4a0c8e610ba604ea06bc0b31bb20a2406f80cb017209646f7897b1bd611dc2398de31bca0ebc06b840f07ba378422b94b92af212d206bc2591bde02e44bd8deb08ee378c06b874b08e637941d7807500e23a2c01a803d1bc2115c88f94b892f702cc6ec81c703da07bc0f18dd112f6377a12cc0b9018602cc6ec81c708f635fc6f581ed03de37dc6ef40d7a0fe1dac06180b31bb2035c2f8879904aa09646ed821100222a946e8833b1bbe078442e8dd4954b03740f68deb08e623b68bc8de481af1dac05c80b31bb2071c4768ddf01ae37ac0f681e31ba225ee9da8dd491db07840f581e71baa3744089885c81af11cc9e740b38166035c6ea804303be382468b415d881e100c6f08de30c163f6a06bc0b301ae07cc0ae8d17054605b46e881eb073905760be80b381ae071c552876b02ba37741518ded1a2e317c7b680590166377c6f587510e9e1e3c6f98dd501de07f44bd868d0b4237446f381e51ba6023479586cb1bde23b423d90ac9e57037c06584b69be7077c32583b282bb05746e6c0f501e236666ea80431a2d317e552876b1a850576552876b02ba1ecc3a780b31a2e010c1818d4307390c1e35f84b682e707b40f48dd1022647ba0aec30302ba035c1838c5f02e6378c158821922ce35a66f6871b1bdd05ce62f8d1701661d3c02c8aa50ed605740e380dd1a86377c16f81730d6a37b42f88f6d1bd611dc856800f225905ce68b81731bad317e552876b02ba035c18380dd00860a846ea8ded1bae1c6c6f78c5f1bb608847e18de300be350c6ef82c10cb2379404884712381350e0e381eb03ce3fb46e84aa582ba035c18381c70e961e243d780b31a2e010c15182a11baa37746eb80f503fa16845528fbb1bb6317e16d82c7229d2a9618380d71bda0a8c6ee80431baa03d438d8def01ba17c412f860b0c12378c552887b0a9a377c6ed81e703de0b0498f8dd31bd6193ca7a8de4954b037c06586bf0d8e43024d1cde10782350a38dc2e118bd02ce6f680d7060e1c6c6ee829f1bae00ec4f4939300e6375420181df1bc6374430580b31bdd1c6e0ae80d701ba03c40748187082e100c6eb8de91bc61ad43058def0a0202cc6e8415d81ae09940ae8d170e360a7c6ee8ded01e22a943a5920301d2378420a84031346379a552c0d70e360a7c199876b07664cb238dc15d1a2e035c1328333060e375c01d8ded13d21d2c3b582cd0e3527a6036807301e6103c2018de7134f37844d1cfdb1bc51c6e0ae8ded06661dac1d98dd512f605846e843b383be07746e890831ba50b360f081eb03ce37546cc8dd082e703c416f8dcd058e37ca0aec0d700860a8c99640d782e6035c68b89a702ae0572138c72113d10576065808681af05cc0ef8dd502fa035c0b981df1baa03bc02c81ed1bd607ac6ef8307038e032c06e806d0ea61d3c3db815d04d6569410c8ddb1bae4eb48ae8ddd08f611b418e8def0d96379a0aec16102e5035e0b980dd01ae034401d803d1bae378410c826d04d61c2c1a1815d227505ce1838dd1076637bc166827102e50b364d18de30e360b324d1cded134e0ccc0218dd5076637bc6e88307038e3f343f58ddd01ea0b84361816d029e0c2c3db8772859b269c19980431baa0ecc6f78dd1038e11e416687eb1bba03d41708aa4859b032c4d141739ba20c1c0e38d171cf20b340778d691bd205cc7fe875100ea105c6f643b39ba20c1c1d98f2b0e36359e0b88d168e373744021816d1ba90ece065801f0106374468b871b1a2e37440f9816b1ad206641d9471b82e20b366ea81e11bbe078c6f581dd1ba60c1c06e82cd04d63cac1998def21061c6c3b942cd9baa07846ef81dd0226374c10882190442375c6ed82cd056e359c3d44d699a2e0c1c077816b1e6a37bc79582191bae00ec036874b0ed635a40e381e71fdb044c0a54f359a2e05ac0778307038e35fc1388f350006001401d908b1bae0b841738feb9bba4a346ed4f3582d60c1c13880ef038e3cd4036800b25613cd673c8059060e071c077827122a641846e982ed03ce377a4d3c0cb01ba3cd2183c0dd1e8e269c85c8306934f09d47a389a71ba2032c0ab807f00920c1e1838dd6934f3fac4d38f469fd709d406e826b003e032c0418f46934f269c13381451bda1fac7f4c2991bb9269e13a80cb01ba269a7a3cded053a345a795c0dd04da37b4abf8de301963cac7a38d170806275a7b6c1ed03de) (ReplayFast.packedGroup 6 0x7942408107036237a42d884b706061b3a0f2c0610902041c059808901c606c46f480431baa3b3405d8de305fe0bec6ec8ddb01f217dc3cc84fd261e37420d8c107090202ec6f180431baa01840598ded01120ffc07181b11bba03d40f28e7105fe0bec6ef8dd91bb6073407c85f70f321e7c85d878f0f6607f42a685a1060d07966ee8ded020e378c6f786c303ca414c8d38dd7051e17820f2cded1bc637bc2f98ddd00c2041c059808901c6079469782a104c6376c6eb82c716e107966f18def1bba37646ca82a8836301842408107016637b404480e31bc6447417a8dd90eb6184c07c830f15f105ce17e839c817737b405d83af074e37840b9845f133213ec6f38407008637546f485a90b82311a0b9ce5101760e9c1d78173020e00848408043028a066a0b9c463132502ee24580431baa0184059951d09f614346f48dd1017637643058def1bda02240ee81731bce041cac881b082e711bc0b941dd81660b6417081dc836337b404480610166041c82991a71a5e4474a1683c11f7105ce0e5805b01e616a43608411245e128205dcded02e602ec6f3848b00863754059808901f206c416c82dd03bb47d46ee41b1aa3a17c42868dd10396053c6ef80f31db634c46ed81b11ba505ce0218dd50a1a37440e5951d0be2030c6f680f9067246520a7c33b2376352a07cc27d0506375c7f28ddc8177010c6ea848b0a1a37440e5951d0be201840598107017637bc7388ded1bbe022419d80e3029e0bec3b98ddb01af41b497c40bb808637546e881cb1b0e4c8a059c1c70166376406b8de701e602ec0ee8d170086375407c8deb03da07bc0f48dd11bbe374c08982e9067602340b9908b092611420b9c0f91bd607b46e881dd1a2e010c6ea81731bc605bc9a940f983ba345c05d80d71bce032c07c81652102012c6f084071bd903e606b8de703ba345c0218dd50b4e11b407980b31bb201740e380f91ba207ac0f28ddf1ba60ba4046907681f3035c6f3846d03ba345c0218dd501e605cc6f180b31bb208ec0f38ddf05d20cec07c85f107ba3794048898e847702cc6ec81dd1a2e08ec16e8ddd1fca375c1098dd301ae379c0218dd50b4e11b40b98de3038e0ce48c882790ee61dd4836883104ae17c41ee8de50aaa15e211dcdd3011a044c06b8de708da03cc0598dd9038e0ce484541dd8176035c6f380f7882a37b205dc0d71bce02ec2368deb02e6378c9a980b31bb2035c6f380bb08da37ac0f78ddf03da374419d81e31baa07a408980f30b5205bc22840bb81ae379c07980f71baa02ec6ef81eb1ba205b40f78deb0b4e079c08980b3249e376205dc0d71bce03cc0ee80bb01ee37540b98de30166376402e81c705d203143c780f91ba207b46f585a703fa14047858de881f302cc6ec80d71bce03cc17493468177035c6f380f30166376404680bb1ba607940f38dd1268e377a07bc0d71bce03cc0598dd9038e03e40ef81e11a2e37449f18dde81e703cc07b8d9883bb17c40ee8d17008637540b98de301ae379c0598dd901be032c1f783dd00420e9c1d88de508be4204048928102ca05646e8929f1bbe079c0f78dd30ade37ac2aa8c4483bb17c40b98de3016637640e380df03ba0fbc1ee83a71bca3784048803d050a434a0eec0b31bb20ba4128824f1bbe09644bd82cc82e702cc6ec81731ba207ac6ef82e901ae379c0ef8dd501ee077468b83fd08d608ec1a4c2850e7908ee05992111bb107760598dd900ba035c6f381731ba2077c6ea80f708d607946e9808d038e07ac6ef82e9215a42ac06581dd031a42040258de107e246ba0eec0d71bce05cc6e881df1baa07b46f585a71bd216fc0ee83f902b228920eecde902e63c2c6e8417381ae379c0b98dd501ee11ac0ee8ddf03ce374c11d816d1a6108ee0598dd905ba377406b8de702e6375423580f723fa345c0598dd91fca375c13c833906f9077606b8de702e6375423580f7016637641749211268d05ce06b8de708d602cc6ec80f903ba078468b8dd31bbe03cc43340d7816637646f68287047605cc6ee80d71a2e02cc6ec83491ba207ac6ef957d1fca375a1a4c34901ae345c021823b02e637746f680b31bb2032c0a283390336405c6eb821304ae0ecc0109080869308ec0b98ddd1bda035c68b80b31bb2037c0658fe51bae55f41098ddf03d6374419c825304ae0bac1d98def00421b2c04084b68477035c68b80431baa02cc6ec81c70f3e3ff411d8dd102da4b2a11dcded01ae345c0598dd9019607ac6ef83491bd208ec1d9802102b242021a4c0b31bb207ac6ef81e51ba6035c68b80cb01ba06348409099003e0afc6ed423b8f3e1f3c3d18ded01ae345c0598dd9047644e40b2833521dd08ee06b8d1702e637747f2884f134637b20b9c0d71a2e010c6ea80f51bda02cc6ec8283038e037c06589e9096e168411d816502e60d243ca8ddf03fa1e343e683351a9e188c1b3479582ca16840218dd501ea02cc6ec81eb03ce3744089924e869305940218dd501ea071c1a4879e8477032c4f490b10166376416e8ded0506035c68b80dd2272420488b83c10bde007c01080351bae084c1d982550f361e5411d82c71bb60b0423186590cb637bca7386c319e90ece2f885f7076527a635f817287673f3c6f141738166376406b8d171bda0a0c0b983b306060aa20b9c0431baa03d40598dd905ba)))) (q (q (ReplayFast.packedGroup 6 0x29c088802f003a00b437585d30b960b046ed821706d61d8415b82bb0ca637943d580c51db61dec13a81ab048a154c6eb8ff7046637ac39c8721186d1eae090811f08f611e46f590191bc51d8604680a702221eac846877b0ec206ac23c84750aa6378c8098de49a971d9c3f1915a8fdf11e413a853b1a2e0ff439f824f8be637b207dc15f02460484016827301f6378c08ac6050c1a1baa07dc123024200b41398a251bde17c4135811f1ba6029c1ef80fb049e345c3f7811503aa37ac24384811bca379c6a58da68fdf11e401680f31bce11f42408de51bd637b41d2855508060f8c78187ef1bb61ffc62fd33508590456512824f1a2e37bc23c82750be2023408a424f9bde11e402f83df04ea0234021824f1baa37746f681c901ea1d9c172c7b70e3503ee0918121005a09cc5128def04d6008c01380b301c603ec68b853b020e379a07dc027004602cc07180e5024604840168273144a37bc23c826b04ea17c408f8dd3011a029c07d8115a64a1cfa07dc027004602cc07181d5039237ac6ea9277251e369a053c02d05b2029c62f8def01f609cc08a8dd10242048c5124115804e0b6401180b3022a317c6f7802d014e03ec13986a701c637b4349826b05ca378c05f81111be6394468b81710295394602182a3020e01f46ea8ddd1bce05b436383fb145537ce01382d9004602cc08a8c5f1bde00b405380fb04e61a9c0718ded0be20b946f180c3016e1dd47fe87f70ea2363c1fd83e69b1f379c93b810d020e37546ee8d1702d6100c07440fb98be37bc053832901f6180ca8740fb86520ccc62f8def05ca378c08a864f014e030c05f80b705b20444017801d0046009c016826d04ea363c6ee82db05be376c6ef86570cb20d141a386eb1bca37447de8127074a374c6f98d1700860a846ea8dd7245a3bc43b687ff01f60f6421492811bcd37ce0b881491ffa1d446ccd32500e9363e05992af0546375c68b8ded100e17ac6f34c5f85ca378c08a80a7018602dc16c802d0cf60bb41708ddf1bba317c6f283a51a960d146e8920104da0a8c68b8ded02e217cc8964d4b9bc609cc13590590be209d41278dd71a2e3f846f64c5f85c237741738ddb05da377c33d82e51bc6045405382d9004e00b40598c5f04e609ac82c8275049e375c68b8ded0e024c7c2f590cf2a96379c18a8797239d0b9608a80a705ca37946c38d4b1bdd361e01691670caa31c26a5c02705b2008c05982e51bca121407180a7005a0b846ee8d4b062a09aa6a5c2e51bca317e08a82e71bb6196c63842e5822a029c05f80b705b20444016842318be0ccc19482e51bbe0d146e88d4b1bde0b9c1708ddb1bba4a346eb920104da1fac13a8d1702e200ec8af81489a9737442698d7302510b96194811505da0b946f78ddb0cae543a6a1c023004e041c89a4c5f8846045405382d9005a09cc8b39200822b029c08a8def05ce0d2e8128dda85730d2c0a84115814e0b64088802d0572120c246848f0912379c6f18deb1bca317c1398333207e04546e8875706973ffc4dc4115805a029c16c8c5f04e6048c1a583451bbe560c08a4c5f85721abc2f884891bca123c6f5848d1bc6029c16c8111005a02cc1608ddb05ca377c1c991210666311e9048dd08573029c06180b705b200bc00e8023004e00b405980e30582376c16d82e51bba377c8fa81091a2e375455285f10c06182c15c8ded1bc6375c82c83332a2a0d14429817d053a049c6e8800922a6374a552c6b7063209b2512c6032a4d029e6ec82e91bbe0b8c0538dda93d30bac6f780b30906449a4d1c4890caa4a722bbc5f505d60a2412a87a3101a1f9c2bb49938bae19ec2848709208e539a4c7c32728c651aa4bdc05b00ba419c6e8497588de11e423a8de71bc6379404c885e82bb37540728ddd00d2043c0b581cb066602cc14b883102923ff43a8807502ba37b2418c111035e044a403c275016637b40448975062a447208ac2e51bb5004e0eb874f00b603cc8ae8ddb012e1d2c83e81450166002c0098005022a20f417482df1bb237744038d1710624ad49578fbb04ea375c6f68975066644741bd81091ba925d624687971bc50dee3a887cf0f1e1d2c3ee81d702d64e24346837b06cd20c62f8860b10ae378a403c22105461facad247cd81e61e5607b806e8eb7075c02d80f300060024002803b0292375c3ba9091255e1fdc2f888571bc6182c6f7849388de0bb48564451850225d21ffc0431baa37a42d48491076637742b881cf0b7e11b407983ff07ba17c43058ded1bb210444a1827687ff12442468de507fe376430583ef074e378422f9281080a311a1ffc09108da03cc02e82dd04ee4a6c2f8880707de0e9c6f09281080a126a1d9c48d01660bd473491f487630b7407a81cb042609543cf906d105613ec6f5846d25fe169c76d80911bb6379432c90130aa615e2166cdd90426378c98a879f0f4641b47fe87f705990df60798dd91bc6084c98a87a3101a010c6ea864312b10b3623c82eb0bf2059402e80431baa0fa41f3800f00260b346f581b11bce03cc1fc87671d9a37a2166c16526ee363c6e8427d85ea431a12cc0ef02fe01ba128c7a320fe1fdc3a583e3001201ca127c2a30c2508ee6f687971bad07b62f883e683cb023c16390ae8363120408381b11bd216c425b8061016637b404480e303ca0c4c6ee41e59bda) (q (ReplayFast.packedGroup 6 0x9dc6f191a91b9a3b6c6ed82f926e2377a13bcdcd0bf209dc6eb8ec11b2a379a2b7c0fb00ba047c6e9808d014e42b4855876720da15bc6f185f9262a00541f4456f81f6047c6e9808d014e03d407082b71bda14041d1c4171bd10ade3af90d30be208ce01e87de83a7074c23c8c3683a701746e680fb01ea047c6e9808d014e1d9c83681d31bbe03ec08f8dd3011a14346f185f926e1074e17c8ddb042e4c5461b40fb81ea0384066811f1ba6029c0118027016a07540e481d31bd637546ef8ff30086481417e8def1a2e37746ec82810a1a378c6c689c481eb047c6e9856f1bc603d40ea8e1481eb009c01180b301ea038c2be8dd524ee0adc6f787771bba11bc1d180e50466377c07d8dd9023e374c04686071c3d15f615b8def0f56047c6e981c90c0e0adc6f783a3004e008c05980f501c6039407d8dd900ba0234053802d0ece20bc2be8edb10ad181e2b78de301ea00bc8d4457d823e374c0e480f50ade378c017871f235203ec6ec811f1ba602340538027004602cc07a80e301ca0e8c119857d1bbd15be2b78de5056e37bc1d18027004602cc07a80e301ca08cc6ef80fb1bb2017408f8dd3011a048c053802f0bf211e43da8dd503921d9c3039089105e3a2c199864f0d221c7c1c9456f856e37bc1d18027004602cc07a80e301ca03ec6ec805d023e374c04680a7005a11d43b0871f0ade378c2fc87b51baa07243b38edb105e215e6ed93350d211ed6072804324ee1eb67bc89c51a2d15be3b0871f056e37bc23a8027004602cc07a80e301ca03ec6ec805d023e374c0468121014e40646f581d50add1d8605982330ec2377a15bc0b30466377c15b876182be0e4a303c08d2112567c1998d908afb42241998392856f009c01180b301ea038c07282331bbe03ec6ec805d023e374c04681230242029c017871f0e5a1cbc3758deb03aa0adc6f284730adf1554062882b0af90e8e01380f501f63764166cd451bd90ade32a8e8a81eb03ec6ec834901f6376407a82b71bb6085c233811f1ba6023405382cd1bc6122c2468deb1bde075498c9068859b0b346f380fb1bb203d415b8ddb08ce017408f8dd3011a029c1d18def091e12246f58de503aa40fc83190ac8747085c233811f1ba6029c00e93150bf21e8c76d87f703aa181c6f583a5090e3792166c0f5056e376c23380cf0466377c07d8dd9023e374c053802708fe43942408de31bde37ac2fc81d51db503d61198ddf01f6376408f812301e61ce46f3848108fa15bc1a480f51a2e03c40778ddd03eb0e646ea40f59ba603cc6f3847d1bca12046f5855508fe37bc30980431baa03d46ee8dd901e6379c23f8de30bf22a7c58e81f5054a28fc1668dd686933b446ee82851b12345a15bc46701f6376408f8dd3014e0adc0ea81c91bd63754247848b0902010c6f78de31bce345c2fc8f7906910ade23380fb1bb2017408f8dd3011a029c3b38769105e200c15b8def0746121423e8de31bce1d8432791f31bd91d8601682c08c0f119c06783e310ae0fe468b8fef21010e8e08f8dd3011a029c23380fb1bb201743b48803056e00b41608de51bde119c04680a700ba1da440190ad21561d9c417864f24ae0e8c2aa8deb091612046f18de70bf20e9434583e3092e10a21d1c467005e0074216842b074611241eb8de0856f119c016848d091e12246f18deb1bca15541d28c5e846703ec6ec805d023e374c04680a7022200b40e982330e721ed43bd82b708ce123424784890ed2378c6f58de51006155495083a506d61d8421642b78f6a1dec1198739023e374c0e980fb1bb202340918121014e009c01682b70be2181c6f18ded1a8a37cc6ed82c10f5a193c32c8deb1bca11dc2aa8ee69be7074c0538111005e085c1b58edb0f3206ac238879b0aa6379484684470c9e0aea6a2c0b305060a246ee91f51a2d1eb616086571be50ade01782331cf21ce408f8dd3011a029c0e980fb1bb201740908123004e008c05980e31a8a1d9c3d6802d1ce20b046ed8217056e19b483c4e7180ba193c28786eb0cae39c273cc2330e72047c6e9808d014e074c07d8dd900ba00bc0908123004e008c05980e31a8a1da440187b50ef604440168deb1cf237942aa92a106d6376c16086570c9e1bac21683a50a22378a73ccdd31cf23a2e2b484469cf3017432786591ce353b46ed4d459ce237ac23b84731bc637944d1c9a31a8939c62868de308d6379c73884711bc939c673884ad25da37ce28786ea8f6b08cc39c811f1ba6074c07d8dd900ba02340918121014e00bc0628df31bd61ed42358c378a1a378a3dac02f0242048c119811f1ba6074c04680a701f6376402e8739018a009c01180b308ce038c6f98deb0f6a1e7c0168de72266041c6ee8d1705020c2c35f8c371bc611c46f28e710be21e648bc8dda9ce31adc35d86550e561baa6f9c4771bc630de30391d08e73008c01380b301ca03cc07184831bcd08ce08f8dd301f637640118027016637bc11980e501e6038c6f3847f090211f46f18deb1bca155439c47618c9e0b046ed4739a5463a4c43742339bde047c6e981d301f6376402e808d014e08cc3d58767018a42b4836882b21561ce46f185f907d200548474739823e374c0e9802f0a1a14046f58de90e424a5c8eb8de6848b3f9468b42338e1217c46f7811f1ba6074c1ba80fb1bb2017404681230242) (ReplayFast.packedGroup 6 0xbdc17e8ddb1bbe0cdc1bf41e5811a03d46e881d1014e03140a58111005a09cc19990b6829701bc6f180f51ba2008c013802d0166119c23c847708d637bc6f58de705fe55bc899827301c6041c0ae8d16818b068c07a802d03ca0bf4062826b0652134c09440c5834603d4037814b018a379c0d181e505fa1df407a8dd103a201bc6f181110046009c05984832ade37b40718dd51b1e041c3a58d170ed6441a062c275018a37740d181e505fa1df407a8dd103a202340378de300b6029c23587670f6e37b4363830a818b068c0f282fd0efa03d46e881d1011a01bc6f180a7005a1eac6f380c521aa41643f782a31bae37bc4038d16818b023407a8dd103a2029c0d181e505fa1df402d806f1bc61eac6f3846b018a3ff477881f48f57068c03780f50046009c059810d04fa052a3bec06f01ea1ce40a541e583ca37b23bdc1d1014e023408890b686ff03d46e8808d03a2029c02d8d4a83cb377c0d1806f1bc603d46e88023004e02cc0a582ff0e720794233846b01c6379c93b8d8f021a041c6ea874b1bba345c3b5910502d60ccc4e541e581ea01bc0d1814b05fe1ce46e881d1011a016c0538111018a3ff40e981508297552c155860f0dca04a2037c06f0296074c6ef414b81ea374402d814b06fe1dec6ec87791ba60744053808d1bda182c6f781e504c618342f8806f0666008c01380b31ae21df23cac47f1bcd1df61c9871f0e621a3c24587e701c603943b44779824a049c08a426f81ea0ce46e841e580de03d46e881e504dd1dde17982f91bba376c6e682811db507960f28d1702960dfc037833301ea374402d802d0c164354ad2826b1bde37b46ee8ddb05fa1b0c6e6829b1bbe075c95387b70a99079603780f51ba2351c07a8dd1008637540e5814b06fe01bc199805b014e02cc3bb82750ef2350c6f380f30ef6376430582a1054637bc0b68dd71bba190c05d81e51d62376c0468ed71ba51dee07a8dd1067201ba3bcc5f1019a0bcc13182f91bba37646ed8dcd22191dde037833301ea374400e802d01060334135826e829701bc07a8dd10eee351c0a58d1708ce0dfc011802701661de4071923d06021a223bcc1070176379c2368dea8eef052c68b80431baa03d40b68dd0829703d46e8877702e2052a3bbc46700de0ccc013802d01661ddc0668ded05360a246ee911d1bb11dde13a826b1bb20e8e1448dec82971ddc05c80c106fe17c407a8dd1014e044403a814b1ffa4c846ec860b1bde37b46bf83a28eef044406080f513aa37423b0cddf247a376a3afc0f51ba2008c01380b30ebd0dfe017837f07dd1d7e8db810d1bbe447419d8dd88afb1afc36291931bdd0dfe037833301ea374401680e104e609be19c8dd880df01bc2458deb01ea374423381d908fe379c0798111014e12146f2809121160594067801d2102359a037c0f51ba2029c017801d01660fbc2f8806f1bce09bc68b80431a86041c6ea80832102072c13a826302ca46546ec426f84de377401784d307de03d46e8811106fe13ec6f581d902a23ff40b88dcd0be203d46e880a71036376408a860b024a37bc6e9847b1a610dfe1378ddd1b9a00bc269900301ea37a428b927d0afa3ff43a88ded082e03a2137c06f1bce00bc1f78023004e02cc1bf810d04fa448c344406f805e0fbc2f880f51ba2029c079875f1bd613ec6f487711a2e1d842be927d082637743b98ffd04de41b43a88dd900de001c12d4771808602ec0b78dd48ec31d7c6f584fb1bd203d42be8ffd24fa104c3a886908ebf03cc01783ef0be2134c07a8dd1014e04440ec846d216e02349998dd31bb2049408a46919b9a03a46f6426f804e00b4059837f05e2447442f897504de379a303c60700e1192e14084510c0f001c129457d81ea374408884fb24fa05322b7c2891c1a42221bfc0f51ba20444017837f05e20bcc1778dd91bbe376c1f785f125ea11a63b892f886ff03d46e880a70222008c01380b301c6217c8fa80e50212379c68b8dd502d6072c0a4908b1ffa000c3a8879484df11a46f78de50c16361c55241d381ea192a091c11507dd047e1398333260103ee3be87e323c103d60538111005e047c09081231ba6023407a80fb03a637bc17a830105f60bfc6ee8ddf1bb637646e6836b00ba09bc6f1850d1bd6268c6f292a108e641ea137c0f503a637bc17a8ddd05fe376413f83011bbe0bec6ed913f01ea074c6f782ff1bb2017408f8dd30602377c17d8ddb06d6085c17a8ddd1b9a03ec070808d014e0444017879b217642343bc90ad057606ac238864f04dd074e07a81d31bba0bcc17782f11bbe376c6ec837f0f3615bc2f8833525f115be1bf879b01ea074c6ee82f11bb20bcc6ef82ef1bb615bc6f1833510c915be07a80e122990dfe08f8dd301ea074c6ee82f31bbe0bbc6ed836b05e2376410b80fb01c2029c088802f211a1de415d81ab0c9e194c137c553088e37920e9c123024200b40e98dd906fe378c2b7811502be09ba2b7c37f1bc6074c6ec80f501c200bc13183ee86ff044408f8dd301ea074c6ec82fd1bbe0bdc6ed836b01f6373404680a70ade345c02c8479018a1dec0d585530fc20a5c181837f1d621c7c3908de7073a3f4c6f5456f81ea074c6ec82fd008652220e9c0f5019a00740e98275050223820e9cdcd01f603d4070811f1ba60234053802f03a637ac23d856f1a2e))) (q (ReplayFast.packedGroup 6 0x1bc6f18f7902a237bc07d8deb0356010c68b80f51ba2029c02d80d7029609148c289b9134a37920d5c1511bde05346ec80fb1bd6008c0138275035637540218e671a2e0a046ee41ab81ae05446f7824501f637ac0a5806f1bc603d46e880a7022200740e591fd03561fc20a8c0fb1bd6035c0a5806b1ba601bc6f180f51ba2029c088801d0046009c05981511bba45046f3823b04ea093c6ea81cb23fa345c8fa8105090e01fc6f2816501221fc2127c0d701f637ac0a88ddd01ea37440a68dd90296029c0378de30bf24d1c7c3423b81ae03ec6f5802300d6374c0a88ddd2282379c0378de3029a37642fc814b01ea374405380c50396375402187ac82a301bc6f1814d1bb217e407d8deb01ae052c07a8dd1014e008c0138ed1018a072c6ea80432416345c74f8de681af05346ec806f1bc603d46e880a70476035c1278def0bf24d1c6ef82f305f237746ed8ed11d821e646f387a30fee4a8c6b58de51f96378206bc0e1029a376407d8deb00de378c07a8dd1022202d40798dcd1bce37743af82f505de05446f78ddb0ee617e406b424f829a376407a8dd1014e044418082fb1bbe376c0eb833b225d08ee0a68dd901f637ac0358dd301ea374405381110ac63794048823b049e37bc1808ddf03ae4452127c23b00d6374c07d8deb0ac637942a9814d1bb201bc6f180f51ba2029c2fc9347254a377c32982f91bb508ee07080fb1bd603d46e88111016a03cc6e68de71bba1d7c17a82ef02a237bc6ed876d0ffe08ea0d5c165010a345a0a6c14d05ee376c04780a705e237746e680f51ba20bf46ef81d7022206ac12d8dd4847701ac6e9806f1bc6154c2b188771bc906ae0218d17029a0bc46ee8dcd01ea374417e8ddf03ae0bdc6ed808f019a03ec6f580a702221fc40b285b324f9053607d8deb00d6374c093812501ea37440538111005a052c0a68def144a09141398333216e075c6b98dde829b06ac07d8deb029601bc6f180f51ba20444016824f1a2e47f41fe8dd5047617c41f387f30fee3ff43aa827704d60ccc0b8814c84ef01bc6f183fd01ea374413a826f82e201d211dc24f1a2e01bc6f18023004e00b413682751b4e4abc11d928e849f01bc6f180f5005a14ec1358ded0fd637046ee41ab81f637ac0a580f51ba2008c01380b31bce482c2408dd501c6072c0838d1702d603ec6f5806b1ba601bc6f180f51ba2029c08887f10ec602441fb8de51bc2158c7e5414b8046009c05980e501e6038c2408de681f701ac6e98127024a01bc6f180f51ba200b407d8dd903560bf40a5833304e609ac51282751bde093c6e68ddd20b20a8c6eb8ded1a2e00ec0b8896a849f01ac6e985710356052c199802d01f6376417e8273024e049451281d31bb6023c6f785f104d603d46e881d900de378c02d80a70222008c3f887690fde1fdc6f388631bca05b484a8dd483a74b84867414b81f637640d582fd01ea37440ec806f1bc601ac6e98127024a029c088802d0eae1dd43fb814b216e023c048800f1bb637941f485f1204a09cc32d83470dd5052e0378de30e72052a0d5c0fb1bb201bc6f18023004e02cc6ef81d3035603940798dcd1bce377413e82f1029737bc127814a8357377c0378de3022203d46e881d30eae1dd43fb909101f637640ec806b1ba6049402d80a7005a42dc8ae800f1bb60fa417b85f124da09ca07dc26f01f637740378de3035637bc2fc827701ea37440ec80a70222052c99990b684ef03d46e8811105de0bcc6ed8ddf067611a43ab41ab81f6377407a8dd103b2029c08882f50e72091485b81ab06763e1c6ea4245805a023c04888ed1bb506ae07d8ddd05ea1ce407a8dd103b2029c088825a81f703d46e881d9014e04446e680fb1a2e010c6ea81ab1bde091412dc16d0fe10916016808f0122376c6f281e58cb2258a0d5cdcd01ea37440ec806f1bc6029c2fc8ed1018903ee6e680f51ba2029c0ec9148818b487cace83e880d703ec0358def018a376407a8dd103a2029c01380b305ea1ce40d591f52292345a0d5c06b1bde03d46e881d1011a01bc6f1805b014e119c24484830ed237946f387f7074a40fc1f040fb81ea37440628dd90672377407d80c51bb201bc6f180f51ba2008c01380b30356377c0f2846708d6397407192771a2e21646ea41e59bba373407a877b1ba106ae07d8dcd018a376407a8dd110ce01bc6f180f51ba2008c01380b308ce11ac0718de7020e49dc68b935f1ba903ee6e6806b1bde03146ec80f50346552c6e881d100de378c088802f0166038418082fb1bbe376c19d836b01f60dfc0d5847708e211ac2a98deb1bca379c22386ad218a134c85f406b818a376407a8dd103a202340378de3014e17e423c81e5048a37746e6827700d6345c19d87771bbd09160f2806f1bc603146ec85f901ea37441778dfd1bb507960378de3018a37642fc80f51ba2079419c814a83cb03d46e880c51bb20ce4035c06f1bc611e407a8dd103a2029c046805b0ed21fdc3b3906d018a37642fc81112116422412d8ed1002a084c6ee83e31bae01ac122414b80de378c07a8dd10222008c01380b301ca03cc0718de7090211f46f592091bc903160378de301ea37440888023004e00b405980c5029603940798dcd1bce3774178911d04fa44cc139847d1bde37ac1998de51bda17cc904414b818a052c07a8dd103ca) (q (ReplayFast.packedGroup 6 0x42b485583e089ff0ea479b44a19bba1b1c6e6848d090a37bc6f284a1043208846eb8ddb051e498a250c4851bca02442458deb091a37bc6e6806b04e609b413a83a90942345c0218dd513861a1c6e844a1882a12821d4c1d903b60ea2250c05901220b842338c5921a64a0401a83a701b5124e08f8deb08da03cc9578dd70076124c2468def1bda105414a86c100e21d2c3aa876b101a12842d18de90a0213dc27f8dd1208e0764139833326e5047e245811f092739a42fc411f89f637a4209848b00ca01640598ddd0a1a354c6e8927d0d221d2c3a7876b0926047c6e9809501c611a46f6449381e60bf417b82ff1bbe376c6f781d7011e124a2fcc0b306f64472077c17d0e9a03bc199805900d602cc2fc8ddd2336190c6f38647217a11ac236895f1bd1191e14e8dec8c87043405984671cd244722fcc3030a7915f66ee93cd02fa1d340f98dcd00d201ac1a28347067e15f46e881970bf244644498265116117e619980b30e961dac41881488afb0a5c0be874d03e60ccc6e6806900d60d141a3833f1ba2065c84f87b70fa20d9c2be89b3223216ce3a5876b2106044a2becdcd0a9a188c6f6437b821237540be92af1bae00ec0848dd5021a379c03480e500d60dec9dd8fbb04ea201c6ed806d1bda37bc9d78755082a190c6e8880d10fe47a46f5437b9bda04346f381091baa0ccc9578dd701ca0a5420a80750ea21e3c3e7837b1ba243bc34685659bd214ee27e8dea86f703940868de7082a4abc6eb829500ea1d2c3b581091baa0ccc01d93af2106376c1bd84ab8442409c6ef449da2d6376a234cddd053611a43a887cf00d203340c18d4d066643ba234c0e504b2375c9578ddd030603a21bfc74d03f9096601d80e504b201c46ea828d0212377213ec223068609ca13bc28105ba373403580b30e9e42ec03a864b02ca49f4138c33302c5096e7bf8dec84a3378401e8413050215f44c593ce849f37440eb8df6848f100420689a6848b3f6c6f0423b8b9a17b20c5ce051a2d052e8768dde8173018c0348dcd1bba03cc6f380b9016e03940598089029e09f442f814d1bde378c3fa85f3080641b4426814b1bd20a74388896b0c9200d4003803b0bba09546eb8dd904320a7c123414b81de37540c5814a82a338246e880891b9a37740798de7016601a40a7885f1bc6100c05c80b5016e05446f59133090201946ec8d450bee4af492383e282a338246e880891b9a37740798de7016601a40a7885f1bc6100c05c8151029a0f9c03285f71bb1054620187f30fee3ff43aa9377000a3c720a5c0891b9a37740798de7016601a40a7885f1bc603bc6ea80b901ca0e646ef829d02a23764032814b04fa44cc6f78deb0e6e09c20a8c29d080617dc1288d4e829f345c6e68ddd05ea0bc41778def1bb2376c2fa82890f321e8c3fb814f1bc6100c949414f9a2e37346ee82f11bb20a2417a8def0bea0bbc6ed879920fe1d2c3d1884f0f3e20ac1798ddf01de37540798de7029e06ac0b2818b1bd2057438884170c9201cc2ee8239006a00f46eb824702a237820d5c06b0166058c28683331bd61c8443790050aa604420a7cdd11b9a37741788dd905120bd46f785f505e6377c05a8171029d057668b814b1bb202246e68ddd01e6379c07282750166018c13e8def0bea353c3d187f7061e05320a8c9931fb5053605980e501e6379c0448dcd1bba09f46f7885f01c6378c23e80fb074a37920a5c0891b9a37740798de7016e0394059806505e20a8c88e827d2266217c68b847d1bde37ac6f18de50e4217cc1d280fb0fea20bc5bf864f0ca6376c11082c0828b0bc413583451ba205c40a28de304da17c405983a1029637bc4ba8f6701de07d20a5c5f100ca02cc6f6814b0112035c6f3414b81e611ac429414585e209ac1a28dd1067e09b438583330be2019403580b32afe477408a8def1bda1fac4ba80891ae2345c42f803302e20a746f3803501e610543e691530ea61d546e9884d101a4794323849d1bd2177422481451bc226642428565087d051627283d2824f48048124113a476374a088d04f1ba503ee201909a81eb02cc03287530f6e0224071911d05fe37746f78dcd05361c6a06bc10d04f9029e68b80b90182030c06b8e690166029c17a913281af019428540a79baa345c6ee806f08ce02cc07180a71bb2035c0ae8d1700de05ac4e58dec81af375468b80a71bb201bc0a2872f01ae4de407a937f1bca11c46f1860b09f6354c1398de903320dc44ad898481eb02cc397806f02d602e4035811310ba0e4c7fe833f068e1d4414b911881af051423380b30b6212ac91191930c1618246f184711bca260c28c40a781720304061914880df0bfc1808dd926be377a035c0b3004e008c01780f51ba201bc6f1806b1ba6049409380a708ce11e423b847108d637bc6f58de51bce158c223843f0caa1bac3958fd326fe37542d884ab1bd20bfc17a830102de37646ee8ddf03624d7c68b40a780d6374c07a8dd1014e04440118027016603ec6f580d702a237bc122848f01c6052c6f392772282041c6ea8ddd1a2e05ac9be414b81ae03ec6f581511bde09140a580f51ba2029c088814d1baa072c12d414d8356035c0a88def048a03ec6f5814b029a37640378de301ea374402d80a70046009c0218e671ef2345c6ee918504761fd43fb906d0eaa192c0a380748477) (ReplayFast.packedGroup 6 0x2cc1618ddd05e647d205acded011207740218dd5016602d406081cd0392377c6e98d711c6d02d66f6808903ba02d46ee8dcd0d86074c05bc05d1bda0224030806b0f661ebc85d921b04aa4c5c6f282111bae0ebc0248032816b37b404480610166041489191f51bb60bcc6ef83350f321e6c3ff8105013a01ac059879d1ba6413c2a985631bca11d47758878813b37b404480431baa01840598275013a377415281050546375c6ec80bb016e02d40798de701ae37bc2fa93170f3e1f8405e847f10be0bcc18884b71bbe0cd41c087211bd606c42d88180817b02746ee80b31bda022405e830f23e902f66f18275013a37741528dd7054637640598ded0112018405d80f31bce035c6f785f5262e1e8c3fb847d2546379205dc09d1bba0a946eb82a31bb2084c08282751bda02240218dd500c202cc05d91f508ce02f405f89e905d60ba41718de71bde377c6ed83b30cb2123c8b68de31bca37ac1fd83a50b4e0f8c3f987f5105641b412b83330af615e438f8555219e374a05ecded011202cc04e8ddd017647d423382a31bb209d40218dd500c202f46f780d70766123c6f38de31bd60fec2fb81cf2b3d02f66f68089016602746ee80bb23ea119c1518dd900ba0a946eb8275008637542fa9317217602f485681cf1bd61204766848b1bce0df46f440bd9bda37642fa867b0122070c6f284850c2502ee04e8ddd0546376413a8ded0086375416c82f505e60bbc6f78ddf1bb617d40e68edb08de11ec6bf8de70cb637aa04ec2751bda022403080b31b9a02f46f38107013a11fc07182d9031a37bc0fc82a1222e37640b2805d0bea1a1c05d871b1bd61ecc3db847b217648743b341f99bda06346f7808900c202f46f381070166027423f80e3060609d40218dd703f205cc6ec41f99bda1b0c16c8dcd008637542fa821304aa403485d82c70f66376c43d82f91bbd06366f6808900c202f46f381070166027423f80e30602377c17f8dd905f6376c13a806b2132462204ec0bd1bce041c6e682751bda02240218dd500c201ac0598de303f202746f7848301c60bfc17d83011bb2376c6ef808f042e073498d847108ee37946f5936f2132374a04ec18d1bc602f46f382751bda010c6ea86c305c20c1c2f0913902ca06c46f581cf03a602743464307817a379c1508d951bb1063605e8de71bc607e46e682751bda16840c68165227237841fa83a1060e37bc38d87ed21350c1e6f685a103f2041c6e6808900c202cc24180e305b20bfc17d8dd91bb61e6485d87b3060e0c2a0fcc1071bda022403080b30bee17cc6ec8def05fe431a0c6cde3031a374405e8de7020e09d46f6808900c202cc18681f9011e02440e18ddb1bca11f40718d2f05f6184a186c477036237aa0fcc0431baa07e46ef82df00be041c6e68ded23821ebc0e9871b0d7e51e46f741f980be041c6e68ded0112010c6ea806101663b148728def0be61b0c170847903a61ec43d787ff0fd220f434781cf03921c7c6f58dd31fa212049bf8553247a379443b8dda831b0c0c021839d008637540e580bd1bce041c6e6830304ea37b403080b31d8a06346ec82a913d217dc19c8d9522a242220c6c0b300c2041c76282751bda02240218dd505fa34d40718deb0906270c6f740bd84ea010c6ea80bd1bb206346e881cb02da0c340fc8de2861b37b43638dcd0086375418681fd0f221edc2a6887b0956376a186c0431baa169c05d8dea83f302f46ec80431baa06346e8816d03960a846eb8dcd04ea37b404480611b8207e46f78ddf061a169c6f58ff318a63942186c3fb08d607f43c98f7e831b010c6ea80bd1bb237b4363827500d602cc2b2818d02c61d341a28ddf05be21ec32487b91bc6203423583c2831b15940218dd5017a37641508dd71bda1b1c6e6827502ca06346f484110e220ec46f189591012202c42587b70c9a08dc18643b19bda37a420884910086375405d8deb0b7e11b40e783ff128625041c1ceb11bdd02f66f686c704ea010c6ea82dd017a37442b2816f1bc6074c3dc880d0a0237a4208887f1c29074e6e6830a82df0b7423583fb0bee3dfc40490ab2176467a05ec2dd1b9a09d46f680431baa072c05e8de308d60fec4e440bd8b52010c6ea81cb05ba01746f686c71b9a09d405e816f1bd243f4236838282df02f40218dd503960b7402e8ded0d8e3734208902d0ee237aa05ec0431baa072c16e805d1b9a37b405e81d31bd210440b7922f1efd074e0488de5090a0ebc0468dd3011e376c05e80431baa072c16e8dcd1bda0224030806b09f60f7480184f70be255dc99993471bae0ccc6ef83b103a516a60218dd5039637b42d385a91bd637a434880bd09f64da46f14691808637542d38deb03960b7402e8ded0d8e373413a816d01760c2c6f191650f5d1a366e681fc8d0f010c6ea81cf1bd63b3432dc1b1030306046f4465989120bd48fa46499baa03cc24885010a1a37a46f585bf030211b445388a320ed15960218dd50b4e16a42b2460788d60fc48ba43e180863754235848f1bd640fc2d3825a84e3378c6ec82dd00be03cc2338ec11bde12242478de51bd602441d2903f07c201ac05981cf03b237546e880431a2e26e43fa87f720da1d5403a860702ca09c2321c1cf1ba913fe1818def091237942478deb207e0e94048805f01e6119c10c82211bae376c16d84ff07c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c6f340b98086345c05981510172059479e8183068a1c346f48ddf09f2057407cd04704d902de0218d17007625746f2847d016b1e5c6f3409d80ba37bc04480431a2e02cc175807f2246038c6ed814f0f3241fc3a5809d1bc611e4043409d8086345c9e180431a2e08cc038407f85d602240218d1701660384233807f010e378c42f8de70d8215dc10b8ddb251a084c6eb408788061cf203fc0431a2e01ac0598151029a02e43fa816520da46740b1405d8112010c68b80b301ae0bd46f380e301e6119c2468489091e378c6f28deb221e02443fa90ab20da017402f895d0076375c9578dd925321e647078dde80bf010c68b8289052a37649578dd680bb02cc04480d71bce010c68b84891bca12346f1910f0fee1d543fa906d215602442478deb08ce1054079805d1bb2182402f864700e1017e0218d1700d6001401e803b1bc2375c82c821922760ccc1a18c4680bb010c68b806b01660a2494c881d00ea377c19993a303e9010e05a85f10086017403f8ddc80bb02d42f8805d1bc602746f6805f016e379a02fc043016a17c402e8de3010e37bc6f6808900c202cc23583fb0d8e060417f80e309120f846f28809074a35b2021cded020a377414c80b51bda04146ee81071bce01746f183fb08d617c40218dd10aca017a021cded020a37740838de700ba378c1fd846b016a17c4021805f9efe36d44044043816a021c6f780f91bb2180c0838de7020a377407285f100ba378c04e8ded008637542d085a71bd6017c16d82df1bb6377cad2937902df0cfc96d405f83960fec235805f02de41f441e800f07c505be36390b481f301746f18ded020e379c1fd846b020a377407280cf019a02d42f88089008637546a282dd031a05ba05ac05d1bc637b404480431baa02d46ec85f701f2033406780e5020a041c6a28ddd1bce05bc16e846b07f606362b28e1d2b3d03e602e8de31bda02d46ec85f7010e37bc04480431baa018405980f90302377406b82f50cb2379c0718de508d60fec24783a51bd60f8c7f1887e8303376402e80871bde37b4044806101660a0c0c080e3090609c46f341819bda0a0c02e8de30bee021c6f780431baa0bec1808ddb1bbe1e64805887a81f301746f18ded016a37642fb80871bde02240218061016601fc6ee86c71bce120c0718301073901fe02e8de3010e37bc04e8ded0112010c6ea80610166035c17a86591bce038c6f280f308d60fec24783a51bd60f8c0e785a70fe642ac3c7880903fa126c0b29281009601fa05ac0871bde02740218dd505fe1bfc95a94bb1eca1d346ed801f1bae020c047805d1bc6017c6f680e5020a041c6ee8de705b60b1c147846b29a101760438def013a017405a81811bae03e46ec8f95297503e66f680871bde0ecc6ee805d020e379c36380f8830302d46f680871bde0ecc6ee805d020e379c36380cd1eca376407cc2dd050603e440587b703a503e605a8ded010e37bc1d98ddd00ba041c6f386c71b9a123407c83ee816b37b40438def0766377402e81071bce1b1c6e6808900c201ac2f8860b1bb20b7414180b50f661ee485d880d04aa08441098dd7009200cc07cc3a7075e37846f28407126902d60438def076637746f6860b1bb20a0c16e805d020e379c36381d280bb021c6f783b31bba123404e8ded0112010c6ea80610166038c16c82ff05f60c046ec8ddb1bbe0a0c10b805d0be2095485d87b3275a085202ec0431baa021c6f783011bbe073417d8ddb011e0ecc6ee8ded05fe3764141805d05b2373404e80b51bce1b1c43d87b30f5e42ec41e912908da0cec70c4087813a37b404385f10bea17cc6ec8de301f2375c7b280cd017503e66f680870be6378c2fa8dd90be2027407c80cd1f2a09b207ccded013a021c2f885f31bc617d405d8dd8817b0b1c18440bb810626ac4a840b5820e1f92043c0b51bce37b40438de3013a02de8298de107ea027482981071bda469c6eb83c105262bdca168af8816b021c6f18ded1b82377408286c1013a3f9447c8dd705261782043c09d1bda021c067847f090a379c6f280b51bba02dc7f288f91bc2117c940942d0782101c62440b7810e37b405a8ddd016e027407c89ab1bb102de0218dd5091637ac23f8de70b4e027405b85bd164d02de2428de508fe379c067809d1bda3f9447c83c108be4a04a168b04816b021c2428de50122010c6ea848b1bd6073c23f8de70b4e37b436080f308ce033c33d809d06060b8436880b511c6127c47c9280816b033c04e8ded051e0852043cded010e3fa40438ded011202cc082911d01f23762043cded011202cc05a8dd9010e3774082911c810f027405a8dd91f9a010c6ea80b71bd602ec6ef81cd010e379c23780bc810f0274083808702ca06c205ecded0d860c0c33d809d1bce1b4447288e31d6102ee6f686c3060619ec04e80890086375417e8d3504d6379c368874d12f611bc05d40b79bda1b0c181808903ba19ec04e80431baa0184059847b039e02dc6ef82fd01c609ac083897b1bce1b4405dc8e51d6102de23d872110f61a3c3f487ae816b37b404481dd0086375405a8deb039e02ec6ef80bd1bba373436180b710f502f605a8deb0176377c39080431baa073c23d8ded0112077403080b3020a448c6ed87991db61e7c3d180f310561f9c6f3868f0d7e444c25b40bb88f637b404480431baa) (ReplayFast.packedGroup 6 0x12d4224842b0aa6069c0884007816a379404880871bc611fc037806700ba01c46ec82dd0086345c1408dcd016603cc76d80070ec103ce02e80711bb20b746e680b51bca02440218d1700b201bc3b488031bde486c3d780871bc611fc14082b70be23f6c1f782471bc20e7c6f4803d0a0241846e8816b01e63752003c06f00ba01c46ec82dd0086345c1408dcd00b201ac05990692112001c199833b20c2052c6e840fb9bbe03160eb81db1c3102d60438de307ba17c403880871bc601746f780b51bbe01bc6ec82dd0086345c1408dcd268e3744280850d1bd237ac0ed8ded082e243205bc0430306345a05ac0871bc611fc03780670086345c02e80711bb20a046e680b3247a376c1ee85f1016a1e648868de120fe00f43a58451081a37a428084fb1ba207646f5406f810e378c062806f1bde11d49e7406f8166021c6f18067018a119c02e80711bb20b746e680431a2e0a0405b806f049e377c91e8688818b03146f5805d00e2376416e8dcd0086345c14080b700de093c6ef80871bc6019c73740c580ba01c46ec82dd1b9a010c68b8281016e01bc1278ddf010e378c03380b308da11ec2398de71bde3794180909680df02dc6e88467010e378c033805d0086345c0598d7f1bde03146f5846d08e6379c6f2909707ba01bc34f914b1ba9031604384fb1bc502de0438de300ce010c68b805d00e23764140806b016602dc0b183330a1214042868de91bd611b423d84731bce37bc6f28ded1cd20ebc84b841705f6376c894907f0e96114490180351bc25404a288fda816f021c6f180670086345c02e80711bb20a046e680b302ca14042868de91bd611b423d84731bce37bc6f28ded1cd2425c20b80e921ca0bec3a58ddf239a376a043c087018202da05cc33300d602cc0b281472619021e0218d1700ba37340388dd905ba0a0490880871bd902de05c8063018a11c423b8de5016e37aa062c05d00e2376416e80431a2e0a046e680bda422031205bc0b71bce12040218d170166425c05e83f72386395425940bd80ba01c46ec82dd0086345c1408dcd138a37bc6f682fb0bee376c3cc87a320fe1fdc3a583e50012114205cc05d00e23764021818a816f0f7c02e80711bb20b740218d17050237340598e9f04e20ff42358def016e376c04b82fb01c6018c6e880bd110e02e205ec1d701f6377a05bc0711bb2010c68b805d05020b742358dcd07fa1cf42f88e9f1bde0f7c1388217016e377c18080bd01f637448e780950132374c6f281d5074a37ac39784fd2a3e09dc32787a910020aec0d3842c81f70c0405981d11ba602549b680e2817b01c46ec808f08d6010c68b83fd00ba0b741408dcd017301648c240b780e2376410b846b0086345c1fe805d00e2376416e8281016e094c3d1907f0e96114400491da816f01c419a8dd880e3017405c82ff1bde02dc6f380711d82378a038c0b905fe37bc02e80b71bce1b1417b8ddb05b2373418180431a2e37b4368829b082a2bf403882631bae0f7405e40f5823e37aa038c03b051a0b1c5108070816f02e417b8ddb05fe37bc02e8dcd0086345c6f6829b0d8603d46eb90b3016e193c32987b31bca1d3c74192031bc103d602e80b905fe37bc6f686c30086345c14d82f71bb601940358219017a03ec8988de1081e03d457e8d6307ba2be42f98de281f7010c68b829b05fe37bc6e6826307ba378c38d84030f6e368a07ac0431a2e37347418de124061d4c3db8f3a817b086402e80431a2e0a6c05c82f71bb60bfc6f780e101a601940358de50ca603d49018de100ae00cc1d383ad1bc6199420185f315f6098c63e40b5816a358c74140b980ba010c68b80b91bc60a5c05e40b98172379c03280b308fe39a407140bd8086345c99280bc81e70b842db830b0d7e19f42588449085102f605c8de700ca37b402e8dcd0086345c059808901c6120c6f782e51b4502e6032805d1b9a0c0c0218d1700b202cc6f6808905361b1c20a80e308ce02e42508de31b8237bc27f848f091209cc6f58de506660ea404880bd1ba20d149828dde817b0ae44dc80050fee1d5404e40b99bda02e41f68de2817317c40218d1700ba37046f784890d4e379488787f50f6e382c1a540b785b602f202ecddd00ba37b205ac457096902761fe8e5280ff07540884073a746375202fc4130b464724729405d8086345c059808900ba17c402f80731bb201942fc92af1bae01fc6f185f31bde035c05a407f85e2010c68b84930f2901ce02e8089016617d42fb8def1bc60bd4a60405d80ba010c68b80671bc6100c4a4805d00ce01940318427287a017403380650086345c6f184031bb2018c9d98dd080bb010c68b829d00ba37bc04480431a2e02cc04e80731bb2184c175807f2246038c6ed814f05e6023c3cc8ddf0f3e42ec83f882b0e9602dc03a81650356374493e81d7067635fc2b740b78086345c20b8de909f635fc94c8dea80e7027402e8def0112010c68b806b0166447423383ed1bc60aac20180b91bce11f424085eb1bca37ac1d280fb0fee1d5407990591bae00ec05b807302a2052e0b2816281e7010c68b83a501f61fcc3f0809108060ccc1d4873f02a20d140a540b98086345c201808900d603cc05b8dd720b20864385913b1bc2181c01e87f70eaa394a04ec0890086345c059809d1bb217e417892af1bae02e405b8de310be)) (q (ReplayFast.packedGroup 6 0x379400a8dd7043644c46f0805f00ba1d2c3b5817123dd01be19d825280bf001c06680431a2e09d4140826b1bb1017600380e50086345c03580b300fe01b493b8072802b377c0218d17001237440b880431a2e002c0048dd103ae001c0728337002900360068dde802b05248388186801b00340468dd300d602cc0d7400d801237440eb80431a2e0ccc006876f1bb9003e10c913a801b001c07280431a2e01640048dd103ae42b4848833300d602cc0848dd5220a4622004c0070086345c00481091baa05f400a8dd90086345c14280151bb2003483f800f066644a46ed870d000e00240848dd5021a379c06680431a2e54dc40f821109f2094c6f480bf217900560218d17000e00240848dd5001e0d146ef80ef1bb60dec1339536801f002400380431a2e003c6ec837b0e120052007c0b300d6058c00380090212010c007800d20fa001c004810d1bce010c68b83fd08d648441f34015816601ac0b1800d20fa001c004810d1bce03340218d1706f641642f88dd70076005498385091bc64edc9284015800e010c68b800906f617c40868de7021209d493a800f834214046f1400d800e00240848dd5021a379c07280431a2e01ac059874b001a37641bd8709001e37a428084f91bc6411c1fe801521aa4e8c13a8074802b001c004810d1bce04246ea800f1bd213f46f585a7001a37643c480e50086345c0be837e801f001c0218d17001200346ec837b0e121d2c0848dd5021a379c07280c9018e01ac209817f04b255ec6eb8de120b208641a1913a801b1d2c0218d17050a001c00481091baa04346f380e50086345c0068de90a02378c1fe817d00e90036209817f00e900260048de30a0237a46ee800d1bb20b740218d170502001c07280150826379c93b800f1baa091c3c7817f0be24c8200ac0091bc614346f585011bd2010c68b8ddd001a376413b878d1012003c6f3846d0b46096a007c0091bc614346f585011bd237740218d17000e042c6ea817f039e169434640099bba00346ec82dd0086345c14080090e9641f483f800f2422095400a83e4801f00243a58ddd001a376416e80431a2e10046f4921109fa003c6f540098086345c6ee800d1bb20a0400380e500d602cc004816302ca3662004c0431a2e37740068dd90502001c0728333001237ac27e8de9080202dc03a400985ba010c68b8281000e11dc02e81cf1baa49dc7bc809d0c9600248ed87a280bb001c07280bc801b377400380e5018e010c68b805900d602cc00681630e1a0d141a18ddf05be0a5c02e8de300be1d2c88c8d8b02fa37ac6ea8477075249dc7bc91850006027202fc05d1bc6010c68b8ddd016601ac0068163052e0d146ef82df000e039402c907d1bda100c02f84691bd213f46f5847707524ee202fc0b300d6058c38680431a2e17c4132800f0a76440a02ec0b300d600340b183430e1a001c067850923ba048a006cddd000e039406680c9018e010c68b806b02b601746f185010a1214442868de9208e4c1c6f5827322ce09d41f58def006637b423d80350d86017c006405d82b605946ee800701ca03340218d1700ba1d2c0c38dd7043209ac13a8d9880bb41f40ad8ddd0086345c02e8deb08ee01bc17082db1bde4d546ed406f8086001c066800f0be23532007c47720fa001c07280431a2e01641f383e907fa003c93b86431079017600380cd008601ac283850f23d2411c93b8f7904e611ac0f6400da4ee0682003c00d010e378c003848b1bd607640378dd0800f001c6f380871bc6019c0218d1700ba01c46ec82811b9a02cc05a8ddf247a376c05c85f10f3241fc3a580a30a0237a40c191868147010c68b805d00e2376414080071bce02cc0438de300ce02d46ef923d1bb602e42f8879920fe1d2c03f8de1001a37440e881d91ba637ac04a850509f6038c0518d7c817302d46ef800d000e379c0438de30086345c02e80711bb201bc6e881d91bd613ec6f48fd904a101be0038de700de021c6f180711bb201740218d170a0214346f48deb0826168c13b880904b502d60068087018a378a006c0071bce01bc0438de300ce01740388dd905ba010c68b82811b9a02cc05a8ddb0172378401e840900fe434c3a58091001a41fc6f28253090a48f419a8dde8173021c6f183a7016a376c04b80071bce021c6f1806700ba02cc05c83ef247a038c6ef82fb1b0502e60218d1700b201746e680711bb20b740438de3090a3794140848b1bd64a6c3d780071bce12344cf8dee816b001c6f3806f010e378c02e80711bb20b740218d170502373402c808f1db642b42f8874f00fe37841d391d1070501fe01e84091ca5001e03780871bc6019c02e80711bb20b740218d170502373402c80b308fe001c6f6808901c60bec6ed808f00fe42b476d874f0be2480c122407f800e021c6f1806708fe02cc6f6808901c60c0407d4007810e378c23f80670086345c02e80711bb20a046e680b3000e03ec91e8ddb01e617c47ed8de1007a01fc400874f217601b405c912880ff021c6f1847f01e617c41f7839f016a37946f780b300ce001c07d923d1bb6194c037806b278e10a42a98449231e044403f8dea822314342da8eee81e702d46f28def010e378c23f80b300ce001c07d923d1bb6194c0388dd9042e01bc02e82dd0086345c140806b0f321e6c3d1908d0ffe1f9c15d868b0d7e) (q (ReplayFast.packedGroup 6 0x28e2ee934b29b1027601882bf058a0bec9c6408f80920212046c6950e65021e6ac8d631fbe4c7a03fc3111e7101d634c91ac80e717541f5860e80e3014c024819c80df00bc010813880db04c40968a9a8017002c71d8e2d058e38d2035c06b1cae05e46a4406b82d205c469c405f946a10246dc405da4ae029432e400f80ca003a02cc0411a7d010e2638eac807b0ad41b6403b8872198a00ac0ab019a040481182c080271b9c36f834e802339640ba818302f5003618092908017002c7bb82cb1e9d002e16882c91e89002610c92af053e090ca5e9458800f4a1494393a51911001635986bb0912198a001c0091ba2004c6a38013066600446ec80091ba2000c003800520b2375c4168ddb062a5692002c013066600446ec800b001237440218d17000a37540b580030186001c0728ddd021e0b8416d800d1bde376c6f18ded1f7620842f886091bca3d9c98f8e968027002c0048dd10086345c0028dd502d6000c00380e500d6004c6ee82df001a377c6f18ded080616cc07440138022376400180091ba2001c06480c70086345c035837b0026377c01d8ddb105a0b9c6eb8def20b2086414f8609067e005201dc0131bbe00446ec800b001237440218d17000a37540b5800701ca01ac110923b1ba6454c01a803b1bae0a7c1204013800e04346f380111bb2002c0048dd10086345c0028dd502d6000c06180bf01ca0bb43ad8def00da1d2c00993408023000c03582e91bbe044c0048dd10006001c06489e91bce002c0218d17000a37540b580e523223ff43a880f700e9002e0218f46800b000c00380431a2e04246ee82dd05be37646ef800500220a340058dd6800b000c00381091bba0b7c6ef82db1bb60b846f782dd1bb2030c05f80431a2e001400392770086345c0848ddd001a378c1fe80091ba20394137400d80060b7c6ef82db1bb60b846f782dd1bb2030c05f80091ba2001c07280c70086345c0358fc3067e0d1c0b89119000b4dd43a540038012374400380e50086345c00180c1001a00140389276801b01cc6ee80431a2e0a040068dd8800b000c0218073000e043c01e8de51baa01646f180091ba2345c0378dd9000a1d2c3b5907f07ba17c491f885c807b00246e8804308ea11cc01e40059baa01bc6ec80091ba2010c68b816b00e6001c0878ddd00be000c02c8de301ca01b402e80051bc23f6c2f8881b1ffa2172037c0091ba2010c68b816b00e6377402f800300b2378c00380e500fe375c10c91671bda37bc6bf806f1bd21ecc20b909c80ff00246e880431a2e05ac0398ddd000e03940c3849d0ea61edc0398ddd00be000c02c8de3000e03947e18d68801b01cc6ee80030086345c0068dc480e7000c06080091ba2001c07280431a2e04346f3807180e2142a02fc003018200246e8800701ca033c06680c70086345c199805f1bb201cc0848dd502d60b343d0407380060ccc02f8dd900e611b46f580591bc603040048dd1000e03940218d171bba0a043d084fb24f901ce0048dd1000e010c68b8de724ee04346ea88591bb9017e00380431a2e017c6eb80711bce49dc0868dd51bba0a342be407180b2378c0218d1708da11bc6f58def0c16047a02fc0591bc6001c0218d17001a017c14f826500e2375493b846d01e901c6021857d1a2d01be00380e50e35017e00380cd00b2378c6f6800d043200240218d1704da182c6f7846f1afe49dc6f4927d0332105c4eb405980123744003804308d611e423b8de724ee00f66f780a71bd5003610c8007019a010c68b827504da00346ee829b1bd9003600380cd016604344ba8de71bde11ac3058de28017001c066821904ea09b438580c9018e010c68b806b067e44ec14b8de1028a3772001c0070192031c0218d1700d6002c0018dd9001a09d4008833f068e0a5c1488ddd1bae086400ac00f028a3782008c2750086345c82d87a6801b00246e880431a2e05c400680091ba207446e9800b00d648ea006c00b00063764008800d1bba00246e8800701ca010c68b805920c200d4002803d0076422c6f08dd7066601ca008c06b011a044a001c0431a2e00246e881710016000c02f874a80070d2400380e50086345c03680150006004202fc76b0012374403591910225005600380091ba2072c6ea927703b237ac07280431a2e01d47bc841326a6378a008c0111bba00246e8804326b6345a008c0091ba2001c07280431a2e04246ea81cb229100360048dd1000e04246ea81cb01ca010c68b805926b1002e0048dd1000e03940218d171bbe075c0088ddd021237540b5800b1bb20e8c30b400b801237440218d17000e00446ee81091baa05ac0068ddf01ca41646eb803b002a4214036800b138d00560218d1720b2375c01d8007001237440848dd502d604346f381d701ca016413a95a51bb645743a787cc802300340218d1700220a34140805f1bae08646ec4011800e03940218d1700b200246e88ddf03ae005485690bb212201c46ec833b00de004497a4071801a00246e88ddf03ae010c68b8059000e039400a883d0e9601746f08071006a00ec6eb80738432001c06680c9018e010c68b806b04e617c40198e33074e37946f190a31bd901c60048dd11bbe075c0218d1700b2001c0728015214101760218d17007a017200ac00d1bbe00246e880070192010c68b806b011e0244001800b1bb6) (ReplayFast.packedGroup 6 0x21489c908122ae031c067900307de181412f847107ea13ec0c943f5a4ca0f5a0c9c3a707de00cc26986050c160fd40c98fc70cbd0fd63bc856887af4d141ec424d8e620e4a0c9c3a707de064c9a283d68327111c230412980960fd4840806100960fd4041825d074e09949888329004e34cc15184e90b860dd4269951b07de547438683b907be438412680692872364c28f81930a92151c8d291d9025248b497981a30a7614542a6841b0ff61ff44088871083e199c65e441fa706335426e86d727e9106e20f841b0c761264674454d997e334c9c1880f0faa246c61c45158a2a153431486f1083e17fc42287f88a9b331c66d9383101e1f5448d8c3e8a2b1454312841f0ff61fe440888450bfa17fc33e86d709ba331229dc53b18fe199c63e453b8a76318c6448c5b097a1bc436e8323185514ee28a8667190d145637893fb287e566a1fac3a70096018406380cf2a020fbc133860509d108d61fa82348a1f3e9c7d883f11f6d0b9e48b813305cd142e9f484608a0f157c24383b489ff1b0c3628f30816f02dc79644e9a7c23aaa07dcdf901f637ec2298ede823b047471144ab8b82078c2dc437d8b9a0df40d844a19c4625342f6449f830230ca24ec4af0da5126e5618abd077e2ae2249c5d90bb60b0a23cd023295a495223bcfab1ef6194c7cf437f86fe3fc2239c5270a462db2238c061008e3bea0d6c1ad0b2a24ca236c4cf0a2d0b260018e8d05923a3a235c06d02662732234cd290005119e5ae835b140107663998e670e69075e0ec81d688a312a436a846101fe10d2226c6e30dce184221ac461270e1172216c42d194219e45d8442d8cee19d45c4442ba99610a65d883ff8cda33f21f4cead0dca49621f3c32922790f962ed822a87c715c493843e18772245a1e1c6f50ae61c9a1e0c6f90f8d0ece0fb85250f050ec60f481b283bb1f643ed88130f0a20a43e381dd0b4a52aa1d4c4c704de0ea21d7c5ab111a20ca1d6c705074e0b1c1f74337866e21aa1d4c4c70986150c15082c3074e13aa1d2c5230f8d0e8ea8080330bb64b721d0c6f10db90e7e2b981448707162c696438182be04a21bfd51d26850df6354920086f7069425e92eb1e0105160d2814486db04cc2ab434baa9e0bf412a433981a6540419c43498a8e43ca19dd01d12990ce6386906b1a650cde40887c686230c440968a9c862328ec09989ce85b314fc16c8e60861b455c98995a908c90c2e25486d486132b9c3348aea860f133c2c992fb1dea0b9417b856709121584934926e834f133c0d3856685ef133c2c98ef50e0a4aea177c1a30ae2432c86e903485db303c3348c1a85d7036499d41a7899e069c49942e989c61be40c042e78df20cc2172c4cf0b263bd4382873528260b8e0f3923085bf4b5416ec4fd0ac224ca16dd4071a010b667c9857f23cd0b36267859325f63bd438292410ac2147496a86a528310b2e34a92fa858f166c93c42c3826a04dc019400d821600320e7c6f5039d0b061fd8894857710d49a742818502412a15cc44b0d0504ee086813a8193018406440738e1201ca15bc1051e3d0aae2e98e1a836f175c0db42a5843e3aca150c5431b750a66384958c852f1c147b94291898e3612144d03b29ed0a1e1948b2281d703ac8494283843654c2140d125299109ee1c594b681e303c490942778e1a53aa138c35d29c909be193946a84b718d4597411587ba13dc08a94e684b3014c81b425784020e7212ac6e12761017e02f8a3508020fe41f98dae80bf017c12a840d080a36da12acf97082636aa02fc05f1f31094e13692af0ba217a2128c69b2779093e2cb91d2848f1cbc1a7424584ce08aa119c26104ca1ada110c54728550036241800c842f472c0069146831b0634275421587a63a62109d18d28b108462a3851a83fb0e6c36941f9899601bca6741f5879651620f6c0ff085d017e02f8fac83bb04cc0e041db87a601461ec805108c107660ec8d0b0d0a343a0ecc67f0d0234220ebcd0d1a2a19f4689413b890604ea0eac7090a3102ee23f810700c20bc415195a301763c7c00d8709240a482caa78516839f172434285fa839b073c0e6887c83a7478c2b541d183a2038c2cc878a83a3165c8e241c98d4a48020e1c121065506c6331865d05f61aea0d5cf1b0da9026e04d8d511be9069e2b085148333485c711418d8b723f742dd418b8b96515a0c3c05509d255d20c0c323066105fe1c4835081f30d441a982fd01f105ee82394ba82d70ddc5b1415d82b641540389501201d05462c9814f899e49520a6c0130c2102967448f251c5a3b1c7ac8f5b089a059a051c0a30149052e21c8ed2802b173401d823b259e086c02780148293559c7139236828f1c0c2c686af0e61051681d812391021f5c41294cd06dd047e0d781b503d2159a089cdaf089a36b207dcdf91db103de07b80fb1609026e04d8d511d860b447654111805a00c4a54924d07b10426229844f1f1903ee95680f707762bda07bd3a7255903d607e80ae81e701448d240ef8d2a4ef2074c1890699032608192d2818b1c0c39a40c3a41a26e2060c27b069902fe1039044817b09841c294fe8173179c8df85cf281502de712844f1e5102d6580863718f502ce64c86791741029e2b9888d106616b2051c28711a5001e003934b014618d43148cf481474d2c0518d00814b234c14282791af1)))) (q (q (ReplayFast.packedGroup 6 0x19cc5b341bf8ce219d463b41bd87a24bc42784195816241bc027823a832310e4919856a83133174a698c7882e71bac0acc01922a9044e8548c5c81b3150c1b840678bb25612032c6a525c1018e21c92550ad6135c0d7405180a2408a030c3c509d500961b18b348047044c69040198046151400c40238032036438b40198032008c012813902b20094033806500c60d8c44b932704aa562438680610a3e1462030c06500c601841a6837503220c5c0128067292e06520acc025117206440328063266e0e641a6896e80c30784012c061032200944738907062e19cc4da406182e605640de851f0322062403080d9114a4f240df892d0dde0d740c8802511ae244c18b81cb124d018606c88a503224c9c9e480610a7220d440881bf0445018699393c9004a018c03081970256088c40c87c500ca01841ae88d7121e0ab41168180844734dc99383a512310646012824d291a239c0b9806300c206440cb835d11ae0e5c48f41918322088a0acd36102b109360328061055e078601281e08447018c03080230032065c9b081bd028107860f088e682e7018c442817305d507861b18890839714b403380630c7640849608571270106fe1ae93cb1181056603180610416065a012c36104ea00941ac8159031224a20dec54305d5065645c88b5117a4fcc4564189872a247a012c019004a09020acc159050a4ca20b9c06300c2082c0cf4167a4ce49ba0acc061265209e413f8d6e82ab4cbc372925482a7054c0aa8cf70c7232020aac62d0c4231e20a9caff166a187c59d4111822237244678fae82931bc43798ada824f31d43368b6e822b197433182fb103d044631e82c11b7902ee25284ad116d0296a7884e704b102462e882190bd102161c88e2681070524ab391f0807f181430690e1007e0fd40528107010a011c04195a304ca097c20f8470810b00fc0528085032a062430580bb0d9d021601f860b010a0a8c3674085807e029408383ed00c2020c00d808502b244740b980e2810b00fc3058085056e1b3a042c03f014a041c04180450c16438404286cf07da066c2a384b3066611240cd8543003e0fd4a1695371ac610ac0758361012208dc1eb86350cd22bea048cabd01222ae2075c0eb06c22b0a075c66d06c22cc2052c60b0d99024631a83bf0445022e045893880b7016c0de81bb1cf5016e00181b91c4100fe03080a500f6097c01f80930066098c03e86050c1a02141f6815501c6016c04880eb096e080c2a3819a81d711740564091812611c202dc605014a01ec12f860b07da00fc049806100fa098c071805b0065020661f8631185900fe052825f04c60994151807d00f6181430590e100c20fb41fa80eb0066038c01f805b9f8e06b491a403f8c16049c3068605014a01ec870860b054609941f683f501d6097c03e8263010a024413a942d007e016c04086350c5e04261ae8bde8103501c31d835d17b5016e8708085285a0fb41fa860b0c0a199430680a504ea01ec03e82a304ca097c131809101d600fc02d80810cda2ec2040d0e1010a50b41f683f50c161814332860d014a09d403d807d0546099412f8263012203ac03080e3007e016c04086310cda2dda040cbc3156208dc1ce81e708e230fc04582b51d01016e67d8cfd2812343a01fc06100660554238800b0336020427d8fd700b600fc0888ea881d7025c20d4091a85a01840c49001032a13bc0488097013202241ed800b120223ec47888f7077e11da048c03301c6134c0f18516811723bc0df81b91c05016e045800b007f00fc71d8e251c9238047278e451c9a016c0e582e10122419201fc03f1e4e3ccc7928f311e5a13fc17080ea807f00fc3ae87b7065e3d8c7a7935d1eb5022e0018ea51d52396c73f8e910116016c0e58eb0814b054c134905102a609a4030826b014a040c0f0824c814b054c13386050c1a11d40a9826b068a011404290e103360294083847f0a8e12da052c3450336182c19f83330c0a13dc052851105163c9c7488ed51f1204540848166814b0454052428b851611bc1688ee31dca3b7408a84530d8a117c585446f865e39fa168c05b05a20a2c04581cb240e3a94754846f1d611446001832f1c5913dea16895b03fd11ee14980f688eb011c914847084d7054c134806126c60e74081824d8106006c1f680e282a70114302860d0c164384042942d056e56941fa81ff001611d4126839d226e082c32f84f31fae1194a0c81531eba0d74a84424d8c1a182c17e826b003e020c0658d53049911d60ca84f71dfa0e721fac5491fcd0f5e7928e891d8e059c71641ff83fe535c9d58c770c822cca0ffc3d7191207fc5a243d7a6ae4eac3198afe8447088c74d422588e65422111ce3f1e52481c76e419399de4fe465941539c5232440a98e3d15720d845bb4153ab1e2e22094c09f00050446237847b08ea3ed2042c3a7009601840888129032609941338083010a031c0a9803283270adc0888129074e012c87080610a020f5c1fa9081031f032c8b8412980960e9c1f785110a120384067908102b6411c139411180960e9c870806102520adc0c9851507de035407080df04e6088c1128111098e504c1c984c3031e0e7228ac19302520adc02590e100c20f5e1d383d70c1a131c2a18fe707ea04d48238033083f025c049841b8112002c475890a8327012c1d390e100c2) (q (ReplayFast.packedGroup 6 0xde414e85df158619b4598429d9c5e3b248048d7a85271824121829322fa3d547158f4306c20b3c24d42938dde16ac41a88330fae3efc391829306120dcc3288b310c6a2bea149c293053a35da23dc5ff061e1c2c121868f0d1209443878481094a11fc05a860907a6183c37294fb1ea611ec71c468d8966446c086839c8d130c3c34483870d191a263858365061e169c34786d506360c4c2ff80890d12038c100815706a20ca4354905f129a1a9a354c157032e011447c86a788ca3272348c54b21ad1a26344830e8d1f0d9404483a88d1b1a24345c08907221b52344c69d0d991a1e4028eaf27391a0e2648ed28cff1a741f6860e8cfb02241c88f1101c5196e6b18fc711b11966267859529e518de06580cf0b3d0d962ff83648b4f1a4c3664365804a18d431b85a6804b1c3c8a18365004a277a329c4c90dd5193617b8558829b1c2c0a6464b86c22cda324c1570699191e37483430a3913ce27984ed09d60f1416144f389960bdc16183cd09e5180e25780e281e711740798460816b02d43208635166d076e25481db1ab507b60f6830a83ab182c30181d502c20d0c96d90c48c5f35d427646098e1e18247b486371205182632086350a4e2c422ffc70b061e02241328299062e0aa468f84f1809211dc1a9917b089b1b94284949684b30964278442789921822187c70f000e1c3c0ff85ff0c5e18d40898eff04ca1c3404480bd208215dca7f86e7089a109c03d8387061e0fb4ab180e2823304640da464386c6295231ed2d7091e4ef231cc57f287518ce18a839c8c2f0e141348617073918861b18a368c2f1c2c17982f50299184e19495528c1b0d8c5264609a89e45ea303c361166517fe2ff8bac8c0b0d8c52745ff8e1e07fc00386050c7609942e9870b01120d8c2ff8a268c0b1c3c00381ff04ca174c385808906c6293c2ffc30f00f615da187c089061d17f61ba8978861f1c2c1328d1f0c220c3c18a86a70bfa0e1c07145fd81120abc1a6831502ae038a2fdc0bf01c517e623b84e88bef0ee423c45f586ba3d72091c3772aca15cc0d281228bb70f042ed40018f0a398429f91d5025600021e0c35d07822f6a0c6c4c7031917ce29f91d4831b398429f818c8383082c9224001838200040e2446d8afe11b22f5d5a529cd0ade35386a901c5044e0898541056d0236046838b071a1a542e483950abd178695482c4856f0adc2edcc790cee2dda2eac6950106172618d902e8b330d6c51642b7856e088a127c70725ae093c2cc83910a99171e2d2839c8b8718ac6394067811a019c39845b9862a0c3c071422384d6088a2d9c9c10e6516a626385788397164c0e544538b36038a0ecc39903b1112e1ad8ace804703ec0b880231a4a112c2298d228b4f0d8c4eb45a58712249428b458f8b1e1adc39b45a386c6289a2c6c26505321562156c2ad0552012c8d8457d8c6e187457c4083852e020a052c0ff015d006600c80a48177006405d44e9803213a2249c01909250ea600c83a8874700641d14259803209620ecc01903b10b0e00c82c28673006419c42178032085a0aec01902b9003600c800c83a300640e841ab803206aa2bdc019286115e600c93968aef0064acb4075803201d2041c019010515be00c913a8acb006489840d78032035a2b1c0191a65157e00c8cc28ab30064a8a45558032490a2a9c019116d153600c8dc28a7700643c541fb803207ea29cc0191e2d145e00c95668a2b0064ab64511803255ba283c0192ae513fe00c923689ef006471944e78032550225bc019207111de00c950088eb0064926447180324f12237c0192479107e00c92188837006490543f580323fca1dac01922650e4600c9028865f00647fa40e38032038a019c01900650bde00c8fbc84d719dc3378b7483c3160c92a41bf8b0623cca74856a822706fc0f08112844b19dc44e41e18b264b8c0e5c70505be0bda0dfc6fb0226072c0df81e102a209aa0f0c1130b26078411241bf839619bc0df8c4e844b4b5c08441e18cde072e0898c7906ba0c1c5ed414780321c0c0a3878a82271bec0f0811318ba006449e836306ba0d845118bd707222bc2089c01903960784089832f044a0a5c1da852312aa020c256831b0da61a541edc66d190d0ed600c832f052e251404184ad06361b4c34a866d18d50cbe00c851f1c2e4442089c11318c219dc5b54113865e044c0f082b7856e0d741e080ef05c10ade4a383b4822731e45bb8113046e0ada1ebc35d078319dc5a543b580320d8c1ae8361144e2f6c57b8391862e370a197cc290cee2d82175c36306ba281a170c6770cd22dca097c88f025e1e1a168c5d32ac1078637d81e0858304cc15bc3c1030107860f08c5b0cde3152145c70307124b5c6df824d8a1a524a0f0c22303c219bc64441e1844607843378c63097a0d745ef92d70ae22dd454a8237034a04cc2ac93dd0301088e86d8c7683971bec0e5406780ce0be4114822311b5019e8de8067130d072e0e5828b188a31446138c43189212f415b869b25c609349de8571189a2f542e386f305810ade62482b70cd2313215bcc5118961bc462485c5097a03bc5ea82b70ae20b068158a8e856f1a548b9425f9312097c366428b8cea098a135c669190d098e33c8b6e84bf00643839309236e1cc2126c7011fbe0722111c6e1076a141c8e241e18cde30aa0e5c1bf189e) (ReplayFast.packedGroup 6 0x3e0769055242e00342e5870b01120e9c02b952f0ab2003c2848254874f5164006419386c20d8c47f40eda68a0032047c5cb07a2193201fc52d03250046161956a8013002401f8009001a0e9c04786cd0daa1a4418d8011076e11fc24780ec88ff1b5418d90e72a8e022487580e32a16081421f84518b0a16f21dbc69d070619f2008c3cb0022179ca2c8356874f002401f80090952003404783b7074e114433c951715711146577862b1895113663e866d16e10ede25384af0112172c00980e30707131c29f8382811f002401f808e823b3c8c071403fa4d600fc180838702390e9e3208629158a19e45834277895e129c8e7408f801a002413b815b011e0d0e1b1857c811f1c342e5808f053213441a186ea84ef00340048277074e1b3423f9177076e48b4386952f09350ede1d390eb05fe161c0b343a78e1a12a42539267067e16c493783ef1fb6494a13bd34520aa023e9a282770daa429c2d3945900ae1c342e5867f0112023c273921508a109de2e580130e1a19fc04484a9095e499c04780e307d609da1bcc5cd18e10d1e0f7859e84d34ad4a5d865e843f1a5c9854059870e1922009c70b0d3e09a4308401180b24cfa004c00d0012004c10f8010867f499c1bf85190bce0e9c04742598e1a556210fc31724d649cc36a95030906446c08386332a0a0abc2e691bf11123cfc19f83470ca64c2a0eac15b287236a41bf951d01470e9c2f3408f8bce46ac2f44059822e04e402985a280230034004801306f215f4272801100b2023c37280a3022e13b2051c00d0ba21b7c37386e50112168c2b78258811f17a4a9792dc80b3023c02c90072236186a008c013089a52a4a5e8013089a52a4006800906f215f42728011011e07542f4922d0dce1b7c2bb8375068a028c2b083b7043e170a226c00d0012004c1bc857d09ca004404785e7237e17bc37386df0ba215dc226856106ea07541db821f072a4a242e14011811e04f400844e586f2002438785510e1a131c0069547011213940af84fd0a02168c12c80570bca12da12cc00d2a8e022412c85a289cb126ca9784e486af1b9c1ab4379801a00241bc45c395de19ac57d421f8c8218a410f8ae914da0e7c58e45a3811217bc2f483d10aa913962f785e909ca1b9c36f80f886f30de427dc6e709f5023e04793130bdd15f62be862b0c8228a22bec9d70c5227822bbc34f0a2709b4a5d83130d9d1296048824088ff17bc2f3952f06af1b7c24d416f878e179a009c4a5001a05bc00480890026529418b86d5095a4204791830f070e05841ab401382de1294004801303a90d5e386808906fe179c1e383cf08ee0d5c2fc4013801a010c09e870f130a1c34044851302c2057c2ba808f2a5e004c1dc856f0bca003c7fc92db06aa12ec28493f106ea0e1418786d51df2215485383991022153c26e8a90802715d404485e70ba21554226804f00260e1423f4575811211d62f783c708e9144e386837f093613eea9785e8894b05bc004870f001a02242a895470796131c99f870d0bde179caae8053202a15540af93df01f21c341a881ef01120ce41a9830f053e1b5224dc35306a20244a90447f861e119223dc30f0da91136a5d92af0d9d0ed62a1804286af02441ab437f8b9e0dfa0b7c00d001205ba1bcd52306df0244820430f895a1294071421f8c8218a459341d5aa7e320a0b7c16f079e0f1c0ad8089061e11dc2b184a520821b5404883172a4105be0ad85ef0bce46fc10f86e72a52548c1c28317209a49aa004c70f00120032039d52f24490026a2c934500ae172c044836f001201ccaa384c70ab101ce38583d524ce154414c807307d607542894009a8b24d1402b870b011215dc13390e10012551c9b5803280134d14385808928b2015c2bb85cb0cfe0f5493383eb24e205bc00486d482df52e4346816f0b3d0dbe0449459268a015c1e384770b961c2c9128c7106cb003c2268352861f022423b815b24560ce41c380e3095a1a2a184c4af0da90bfea1984a9282e1142167c3dd2839097e044869504bd0a4e03f8089010a0a5c2bd80e3095a1b52114c37524b507c61b18a58823b0c5c04486d524d6120c301403f81120c5c36786d5073a22cc241810b040a038c17f94da801b00fc00682930c1a18a42d140e988360e72006c229061e04740748385070e07c418b86d50112120c00680e3020e314c157834504ba065c09b824881d308a401f830f029a0c5c9b1839d059e3c8c17f80e8823b0c3c01f814d062e4d8c114870d02b602f436a808909061444071810718a6065c029811d22f50b3e04486d50a220e7214ec4c70a390a4e30e863506c628a212dc361164908a618786cf062e07c601f814d84b615f412d85c315ed02d61148660807f0c3c04483650d1200fc25784a70416185c1a480e2807f1a2418783650e16022432d803f09061b2c34f936301c612b464e403f861e0d94344803f070a0e1c05a870b0c1e1b940a69270838f066c0cf80471fa9053604483b50d9d02d6044885f0d9d00fe187868f04a21c2c32d868909220d942ff8089029a4094134847b016a1a3425680e3038e08040ab952906a2183c18f832907d600fc0cf819709f604ac82f894d03e2068c121829306c20c24167836f0e420a742ba917d15ea35ec2078f56859f1f643ed87bf0f0a0cc49c585df038a0b5c561429d8e42))) (q (ReplayFast.packedGroup 6 0x19cc33b8d008c4719cc33b8a4e8c3b12645f54615877a0efc5bd45f98cf227622cac595034d111624084b4882f501401784448823162c2c38390881b17e45a0440b87ba117a203c40d080e105c20584111b5d168e6aa86148a6f0fd436941bb8a6e34741fb87590006168c0dd8e6488130f748e8925687fb10241fe8f848c1f26644de8e948b4739d41fb8e76827f174c09f440d880e168c20684051b91168e6d984131f4514ce20485a2881f103c4f3852d13b9103e299852f1659101e307840f080e10246e5440f9b8e103c7db45eb8d2617ac6b145d18ba217b230dc5ff07390016002865e85f70bec15f46178cbe198404c81588c1f3e9c7d084151b61183610684fe8c13253c49d892f11e2230c39d893e8c07296c33989fc8bff033406e820e850b0a147b84037807200dc00143f19b360fc46ce43a79b8e05d46a44111874e04422fccb0d084a2c8217ac2f50d6d168e1fb8f14807f4fe401f446d8e1a151c0ad846c807f00fc62d459d8aaa11dc96e459b805e06ba2c2c88b26a2496409a81370aa90cbe2a191d483db07b4197457d8cda19ac4f845798a3628aa2bac5cb027d11ae3358aba80db11ac0368a388adf1f1c66b44538b3a114a1d6c66b14e90dfe2e5837e82a71b8c323414d829a054a1c1c38307590b1e38282c685e3044c63d416f8b9e05ba129c2f104a511ce239950883f74ce40fd42ed85da19bc3338c0c88e72da4239852d171914c64928280807f1c3c01f451b8a4e14cc51c4517a3e2166c28b444d889a148c2988a0a8343082c0d0451186ba2a22285c1a1022e067a279c32117a1129637986f118150abe6a682ae889b283c2958bee88070c5c15882af2a9a1ad20f5c1ef03d6146a1dbc20508a10e3e1c78b550cd22d621c7c66d0cee3032170c66d161108cea5c8510839315fc0c640e981d20d740048bdd0cda2d2a074c0e90c5200241ae8c150cda2d5a0b3c67b1b2d03a60e4824702ce0e3c07441d583aa2d9c3358b7283ab19b433c8c4c81d300240e4816701d20baa093c2e1024d07260e481d50466172caa48b8483ab07240ea43ad8b1606321d3cd1b260636ac2038db6868b150c279433f8586130a0e4c233067e0d140e4438f868a08ca15ac2b5013e38c21a2d4592a8e4d1404485cb0e120064730433f839208cca2c83d1268a02241408009098e0cfc18b952f242e15e21a1c3170daa540ca5c926b090603341a1433f8b96552436a94b928b20f44384833f0cfe1a7c1a1c3930d190d0626385670ada194c2ca9230867f4d142e5926b094a539a074c23300124d14a2c85cb0e12131c2a1833f06e21baca97821d06560484a7c926b26f203a219fd547011200620e4c35d039107062a581c0839318d400481c8855b1bbc392429386ba2b3a13ec13d0005097e8e5858925ce145a123c5850cce19cc5b942338012091ca5087110465091e123800906ba2d3c3368bf2848f149c119c167268a08b4a2c83b900120d741238bcf04662a1a123c66d169229cc119c32305cd08463368ab483ab18ec31a8009280d059e0b3800906ba07265aa866d1819059e004870f0c6a176a074c089062e1b54367839d04ae14e2072c26129b5030e07486d4810b26348cc86ab087d00d62d183b6801b1b9c07c40098392003401a83ab0012030c072808907a20f2423b92dd0bca4aac0ea80e5001a030c1e8808900120f2423b92dd0bca00d4042829706ca314c07140e5801a00d40e480090e0e022406180e5239616241d693df02ce08f424d856f09a20d04937416784224f7c2ba8167068a0ab2108c15b0421039601a81c901ca00341d5844c83ab18f41c491f104660ab20bfc4d304b10396061803503920024383800d0e1e0224042829706ca0a4ca2d857b01c6407436a810701ca154419f8c530ade09f415740e580120a5c042808906ca038c01a800d0526499c38781c901860eb4a0e857b0d9e1cbc36a911b020e0ee41d5815b03aa065c629922b0a3e04ac116831f06621f0c40b84e31721030e00685ef0bce1b9c01a85cf0112126c004870702be05fa01ac03503924aac1a1403580124bbc0e4800901da0e3c1d68b13052e0214044836501c6039412f800d0e1e31a412394a91f5252f42f495450dce00d402a804b2a4615442be81311d4234ec74e8e87052a100c061424783920024076838f075a0a5c042808906ca038c12f800d0e0e0f3c1e3830f08ee1b54366825301fe091c2f284e70a15091e0448365010a0c3c36687070aea091c9ef438f801a07242f385d10dce548c1a14365871e1a8c98441c9801a02242e581c9098e09bc2f3808f8792023a0e4c00d0b9600241b283a70ab607221d3c08900120a045c283658112002400683a70b9631c438383cf078e15d423b83650ab1177e266849a8b8719cc3388b82814727fc33c8a30801f028c24d4009801e00341d580088b4f47aca0c86388b47199c3398bb48aef296c33689fe87571c3404485cd245a46fc1bc945b093615941d5811480130024006800f0aee11362d186230c7611322d1c3b70c5216165ba866d190915de2e58265053231c404484e5a68a126ea2d823f0065004617b8010801f002400780ec863b0374065831c88ff2b243368b3e876f341c3368bb681db03b4387862715fa18ac63f40ed8c8218ec3148b38801f03b400685cb0e16003c9958267297d) (q (ReplayFast.packedGroup 6 0x21f42b882208c930d743ae45d980161a1a28ac6a10e5e24942d285152471132e24e86d3094e16920bfc4c90c9100be017817e886f176421b40618996018205dc4a9017502364d7808c86fb03841be41dd82660772343c3630b6516c6103839c89db132418b86d30d0e16c434784ec8d0f4e740a186868b37166ca0d475b87361d8a34bc52d28c9180e3ad86028c371b5449283908bc34e1497e45b39abe1a5c6ab45a783e609122bec33d0992232c137808e8ac719ec4a944eba67208ec1bc822683ab150c0ea4481a5561de210fc5cd0cc6087c4c6400d8dca003217ac5b305ea186a12cc4c7079209641134445879217ba113c3d1079216720eac4c71b260a84a8e807f879213aa005c1d50016147c916807f088a120445484c70c5e089c2754481888a0754916848100fd153e102932c8903398414885f30ef204e40138226888b075403f83ada68a4aaa0ead22d03aa002a19dc20b0b8216ec24084b5020e02fc75e82a6862753c425042dfa7fa1a44086844480174d14916800b1709029619e82dd0ac5002e00580a5062e48b42be40a580fe4aac2f7922d170a1c3c16f807f001652a42d38551203a0cec18b831b062609b40528399041e077c1a640a5a45a029403f854f070e06bc1d6454fa45a01fc1a68561075b153c3be83ac8b4f48b45c294a90676002c03f831706360c4c47c826d109209160ad8196844f172c0478227048913d619e877680174d1400542c5877217ba125c5bd09ea1702122c3270489089e385824b204a0b147e485e1044e263c2848f0e8017002c916807f0ef61e0c1c4870725ae0e743bc85ff0b66169c31784fd24da0d34193826c8f0748b43c18b8486831c3426382dd001a0d023c1c77b245a49cc2bec57d0efb19b44f1477b80fe4aac00542e186c20b823bbc4c70a861c340ad8f9c8c5f131c932862f0eed15f61b1857c8ef3398414884c70a7e1dde03782590271002e00582b12a8a012c2f7466b82b606746d4804b2a25169e629950280171c3c3ac807f245a19ac38685ef24ce0d5c19d906f0bc2056c00585510b4d0d5e1ab85e88cd70b7c2f745a794ee3a9a16fd22d170a48b403f92ef05be0cec93983b90eb219aca8c819b8416151c0ad819a85bf1c342d3857f05bd07c696892df03e11dd638694a724d91dce1b083fc8ee30d844f2476f8ede1d3a1d6c3ad14f51dbe339867116991db61b0949888d70d841ae876c80ff01fc1b0835d15a219e455a42e185c211ac56342e18cf20b823b6cad70a5a2b3a3b4c2311cc51836102860c8ec71b4c2e084ab04e7083403a407f8ec64d14939831700fe516c1394767980e14b45ef4763a45a2e123a4c3970e6d082610082070d55080e101820900e91cfe55e8679160515e647c8103033514ae3a986730ce252ba28dc5790a3614ac62d466ba5a21d2439f8b9127062df43358b9c83ab07542938b908ec319b458a457d8afa27f23afd47d16b219cc60d475d8cea19dc5a6475b8cea19dc55d4759a45a03a2301cac30cf22c122bbc5770cce180a3abc6a513191aae99c86aa8cc30f748e8866089df150c277475594e22c3404f8aca8d571ab435580e28ea71d4c649867917251d4e339867116f51ac61c586b0858f054438284cf0b264bec39a83010d6e0b1c2448f048ea3108c8cc474f96b619e45f5474d8ce619bc561474b956e19b457543fd87fa2b2433c8b0a89670434259473f972219e43369383192d1c068df80e88b1f037406f838d0b1d1ad622e8b890ce22f0a1fec6730ce22aea13dc27b20350aae38082aa83c31ad40f0412f834a04ba1f8cda107fa0fc239ec9970cd24f421dec3cf0bd906261de81888e770974130864c8e73198c32e86ad20351cc67e4824b0e651cae0d981e703d21cd2393cb6314fe06945d0445d8cf219cc655404da816013488080ab08ba033ca0141598036056218cc3190de51c9603a865e87e70fcc112429f853e1b3a390cd5d0dc5056601583d92abd02760ac809d00650be618082f90cbd1c6e386857f1f26158496a4717891e06c2362c6c505f51c067e38f068c7319dc5ad41e199c219cc5d240678d2a019a0c8c58303c20644a2046238c4618e2379d50509391b8e651867917651b461ee924125065472363d2f3087206c20aac5710cf60552308c5d30cbe3f1c30846c5805a4d32361ca51077e28ea313c627178619bc5d846c18cf22a621fdc3dd0d1200c41fd469d9fca1a72184d1171fca0c2235ac6770cde2ea2311c6230cde27e2357d52b09fa4e72353c66f0cee29f2287c5cd0c9909ce13982a8880b176404ec09d086d0fee2ec866487f33da47a68f6a87e710b42938262846b08d4a3083f31f460fe47cd4235846a143a131c6af0cea19dc5bd4225844a098c6244235846a3e841fd8f9887e710141f98fae877b0ef43538cb88d5f2e3c33c8c8e8d53244477488f485f7198c17d865c8d4f0eec1df8ca0877b0ef41df8c948d3b01f4a8146978cee28ba05bc0fb02da02da347d4550d051a2e47e85508d130fbc8e883dd01c202d233fcd630ba61a4c7a04665aa1a1972324c02f0c91194e38286ab298d194615d8d3d0065193615f80048c9310f49a64485890a199221bc4370cc5185e33d86168c8f10ec8fc46418c8219cc338866f170119063208baf0cf2327a320c6750cee2e1a31cc62313fd18ae0028bac8c4f) (ReplayFast.packedGroup 6 0x46d4ac394e6828b051405d85dd003600a412481590a71051605d80d1067a056c95582df0eed02ee05d8677074219dc3348145017600242ee92ef14060d8c2d986230d3227f20a2c0bb0bba19a433b81d1028a280c1b1862301de27f20e8c3630b75051600492d110d221ac37780bb0cee0e8433485dd06c616cc31189fd062e19fc4f689fb13de17143a084bb028a07444f9414593da10144fb800925a221cc41d89bf02aa27d42b981450a7a11520aac00925a221cc41d815508f209e41ba83cd014916ee4fb852d13dd0e861b0836313a1090e132943c8177090c0e382430176147c060c20b0b76435c0ad80bd2b3234d406040bf9f8a02fa121c70f0742184c33b85c10c662b3423986770012090c2b1c361157a2afc3018a64848700249688873107621ac33b86690bba090c29c84cf06c22af45638ac10bee158a319c38904a20d94136461582b64ef41c4904929fe553cabf8da887431c3c33b861308e602ea135c053049102ee30980090bba02f41278157017609ac1d0831708f619d433b85dd04c62df43018a74874319dc33786a7173e180c5c9426b80124b4443585dd049e055c05e826b062e0e84979830f01c650dc103867b0c710e8633a86770bba098c5b386150ac509ae33b866f172609ac0e8c3bf0ac502ee12786770cde19a405d81d0849f02f431a41d197462d945e08bc5172e0c8c33f84bd16f22eec1df85c5074102ee05e8519057e1c3433b866f0cd217740e884cf02ae2e2c5e08bc5007610e492a80bb01e71b9c07941d18e0e093c9de8389175a1ab431981d08c931a1c43e415781ba01641c3815726c609947e39529062e18aa31ac38925ae114c319c2070c65184e2ee80708b8319dc337836115910d4e38682911cc204e4194815f06a609943bc457986ea562a2b1c8411022137427186d9241d1466193861280e301c49558345064e099c8204071898e150c0ad870d0a7201c48bd438189a60e02245c15b12da5662022c045234e041c232419d8af206721a3cd930542122c2a18777068e078ca7f90e12b310fb6a5d92af0da50f5e1b18770817f02fc1eb851887b302f40ad85430542364c05f83ed0aa50f5e1f680e28783037406f86bc876f133c2fb42f98e2e1972176c59f218a477a0f7c1ef05f20e4a02ec05d0c6a0f5a02ec35d00b909e621c8eec811b1c14046405d80ba19242ee83d9071e24942ea405d80ba19dc5af42738a96170202ec35d04e619dc13c85dd00ba2d4a13cc67704e60edc1ec92d110d23efc5a88b530ae6365ca2e901f0cf61244a1b427386ba09cc32483c10bba147c105924504f20bb21e0c2790cd2433213cc35d04f109ce1ae827904e619241e0940d13a6082c9fe854b248a15c47e09410878309e42ee86c105d909e6324827304f2274c105854b248a0f6213cc649124a1a641ec427384f20f0413985630a461db2139c3b704f209cc9684279878219244e98279041617d62a39244878317d41e046c18c920c5c25494370cf6415c33483751166520a34fc1a5258917d61db869f0e1e09cc2fa92d084e721cc41d886b104a204433b835d04e51a7e49286490d320d741ec4699862e12a436987630cf6081428f8639a916415a2b1c35d15a50ede1ae83b707b319bc31c43c186ba0f021dbc35d076e0f062ee838e876f0d741db867728b90ede1ae83b682ab415c0aa887c876f19dc324871f062e0edc2ee83c10872356449282bb0dde2d5c5a48b5306c61714191852d13d64b44435887310c220ec25d934d08f200b400e834507b10ede49284a90ac60edc10286992661097e329825e8d1f12a43ad924480a310e402846878a7a12e22b1c4a9076e385c2e486d3086a10c41c843a59b2e158c8d9427394e62d4c5a78b510a460e9496281b908a90816102827289e70c8c279461b9d76564a309c25d2081183634a91468c0704cc19bc33725a117ae2e985ea8bb30d841ae8ad084db53fc824826c8a73011c00583f28a2b0d8457144ed86c22c9a265c52d27a512ae64d867917490cee1ae8a0485bf0e24a494277862e1a6c36740f786c627e202ec52d0781011e13b80470bb20c5c07b9502808f011c2ec805d038f082c0ad8547038e435a023c5d905be011c02e42df8bb2017417e82a38902123a0a0c20d0c65011e105870d0a8e066cacc833b008e0a8c16f86130281123e105854703365664017807b02810f4e3608a7885fb0c5c46642798cde504213bc00b0c810176005805d0c8103de03e83150561017602e80e901ee174c349926b0bd503de02e800b0e1e176c31a86292341017600583f300ba03dc00582770d361a7c17e827884ef0c5c492839d0daa081429c40f7801649ac1f9405d80ba03dc35083d313a6082c49282770d9655c41c84277841609da1e9c317124a183413bc515073903de1e989d300ba1bfc13b851f0a9603da13bc20b04ee1b2c2df84ab091e186a13bc20b073a1704492830104ee071a1e9c31700ba002c13c88b306020bf61a4839284f31924a34405d80ba26ec17e40f780160f4c4e985471f4e3d7c7b7827901ed0fce1b0860285fb274c1058925073a1b3425383490721017618b805d09961cdc1ce85b50da5017618b800b0bb2082c45986d30d0e147c2dd81ef07260bf4a37807b07e613b42f98fcb00ba32721f9c70f07e51a1e18b88b306ea1a1c00587208d0f))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc1b1824f13f5014624c80510c4a05063398bb880a34b5c2b893bd0cf618f41c486bf0ce61ad46538b630d5a0d342d5883510721e043a386c906060e740f9820927d6078c20f805108c210e40a0434d8a3e0184239428786720d34007c5cb28f60994a4b848d001e01242dc400f84ca172c3858287292e003c466434d8672126435f8387001214b4339834d177a0dac501434f8a3202f4326434d8ce61afc968901f10e615cc41d85af03e60d3401a85c3069e2e6a1a6d2d110e21d1c1a693f2870f0ce424c86bf12b619cc65386b5178e2ee42e686c7174215cc17a851f008611ca1b5c519017a143a1a7c5cd0d8d0d36340837529121b22030c06107d2177c756433992b60d3435f824f06710d364ad8013069e0994024834d0a3202f40ad94ff07b20afcac3837506d6004c1fc86bf0c4e2eb432f800927210d3e009834d0a3202f415f834f25560fe21a7c34f06d719cc5d9434f8d7e001c24c8627175a1904315901f086e198437283e2869b1afc19cc62706c6188a196ca5306c6341218ec5cd265d0bd62d5896927c90a1610c826884ff06f423b406d94ee19cc036418983122aa20ffc47f0ce6199c56341ab878e0f3c23b4189826632ea05dd00727d6421a03cc6b303ae3dc4142827f1b9e3f9435981d71f21004e05d80790026071a0a6c31d26c502ee05d801312b606242ee81ff029a10aa0c4c18900f2256c00980bb035608be33b8baa835718cc0d594dd0bba19dc215842d14fe2f1c5b18b95035208bc0c08bb90f821eec3e185c50dea210c41187411076178c34f84bb0772136c23c8ba0856f2abc0998cc4845f35646b1869308663f1c2e4805908de53fa10accc102662aaa0d5c5dd054210ac0b083fa83532e540998a7e829b05340b0c70b0cb501e6009895b017601e41af84c482730b9c4e740e586be297a04bc35f1459022e1af8a4a80f319dc5654049870e05841a640178ba60adc07184850c31004e05d85dd002e004c00d802712b622ec49b88d1027204b4049801b012e00a404a81a9121609240458e811cbe11a41b583991d09004e00b801312b602ec02483530621014653f812d140101264ad80bb0bba10ac024895b0176005c00992ef062e153c2ee867f00f206ac1ba8385097e19dc0e884af093a2f1c5dc822f080a1a3c33d92950a3e22043de818106a603940288ba08357256c33b8b62828329fc81e8ba081cb08dca6f8bc716ee2e542e286f5077e0cb203cc67f07f60c5c2a78141073a01d425f86d304c216dc2da92cc8093012405d861280931514009c079002e02ec0c4895b06220c5c09e85dd01ca1c2c13282fd1a3e012412483270bae0d3c009838708f605fa072c079002e02ec0c4895b062204f410a85dd02fe0c5c072838925ae0d941ce81e3061e06aa072c31724d61b541e0950501ca0c3a10ac079002e02ec0c4895b0bba04f4188821502ff26142a8817e842b256c33f8551005e085426782bb0b2a09460d7925c842b256c4c28311027a154433f802f036a39b44ad83ea83d3497492a856103d248c41a841898176256c309417f8312085203cc54100f102d678c8f1307ee359203cc079002e177405a831702fe09e41c4863d25ae0d94128839d03c6106c20f81cb25d109e618b8243070a0e1c06e84ee8487131c0fc8317073a17fc80380dd09de0fbc0f194f282ff0c5c0bf838925ae0d94061417f8bba037408fc3172a6a49aa06ec3170e160bf468f84c7009245ea05ac0790176177439e40a5a77a0e2431e82f480f3005c05d84a300f20e1c26080a5062e4cb41fd81e303be553ca7940a580f213041c380dd0e1a131c0b0825d2a52389c3264079814a184c18b867f01de10141fd80b5070a0e5c18784bf00f218dc9ef83a282172eac50081f714fd02d620280ef073a17fc803820f083e042c2cf85c92922119432a83cd096d0296264925524ba07a421c827902fe047c0a886830ac248c400e8243014a0ce432383970aa602d4a4887451136131633b8a00816b460405a44c1870e0584a4944bf81c601d49ec80b4894702ec2ee81d080f301e4054810e85c70994a1e82e329250f960678433094610d212ec32704ba3fe495483e4865b12f436e9383065a205442185e281370694821812d11be51c200bd2b70176059413a833306ce1f243b580170126006c04b80290bba19bc4db83170352092448584c52106056c04d407b80f61c6200bc01701b3036424780bf84ca0164385815b0a8e02f405f42398b723d84071422f96ee187c5dc40178176059413a833306ce1f4406c85dd0c2a256c18b854d0a3201ec31a86030b8a19dc2398b6314fe2ddc4848905178e0c8c1df86f505ce1b7411c822f097e130400b463592b619dc5ca407b862e0bf468f807b0491185605d92b70c27177431346038cee2ee22fbc70b04ca23622e0c13327dd16ee21c81148b6706940ee891a81b30364060c54b0181036606c833d867a4aaa277c30f05f2541436642f9861e038c9ed843481b3093c06c82f904ca01643bb43eb8cee1c9a19ec51905420fac16142f98a32131c2a184ef005e19aa0e8c95b0859051692a843905f102ee05d81450cee45820a2c0bb028a19dc0e842df8a8618543bb41d186c223520a2c1450176177400d8029049214e40ac85dd003600a412485391c2e03540698099012e056c30092ab04ca) (ReplayFast.packedGroup 6 0x48aa05ac27512b6004c0f086331a0101664ad814500f209d405a8059005f147c4c2815d02b64d141bf802f0bda12840ce405980f209d4085895b028a02d41af825100b232a4043c5cd010e06b40a9941f04760c143324153835a0feca0f94b480b301e44ad810b028a02d41af827504a2056c12981e504c241540f4815300b24104a7f825508ee0e14a0e804f061e102a130c27502b6094c1ab41e584a6056c31b81e303ca41540cc81e9234e3fdc0cb8fd321fe117a129d45903d24d12128ca431476298c4e7809b143d078e2e682ed03c64cb4129804882a7216c10c83ed2456475c0a941e9879e06ac1b7824083cb056c1ab40b580f20d7c4ad814504ea02e405a835f06d60b7a05ac4c70e1a0f2c1da804303f24cfca2c8a4314c6273c50f955d218604642b981a5016a13f4006827f01f1021e3858086835b173482a8f8b050a10fc02c80e1019e053680d8724828b004c4ad807904ea33440f08d0506be051465c83f9186a2a9c04dc1330135051600994531b261ddc31b81e30915042e4ad805100f209d468a80e519b605346638521187e331c55893d50137492434f407980f20c1c03c895b0026026c5658b350e1a133c33c8b0d1596042c06ec5cd0b75026e03c809b01ba06b40a241d1a8b6529432841ada8b6133c386831724e649ac36a823f090605fc0d685cb0b1906b608f951f0d7a194413094ee82ff1734a47414592b6026c0078ca7099e17340a286b482633f2432b81e52a21037603c809b0992037409895432a8e516c23b803309ce4894368815f035a4f7ca9485912a3e15ec367413192b6329a06ec70d099217342758379022a10f424d409b92b6004c04d851f0a5e0fe41b8833d14a1026e04d895b0026014468080dd0cfe10aa06ec4cf12b610ac1fd80dd0cb249c405e859101c6081c03e82451da610e40e840dd92b6004c65c8a510262154401784cf07f604f432c825102fd026e028895b002634045d8801301ba4aac528870d1a0a50542648aa70c5e07dc16e867925aa32842b882790bfa07a203cc05112b601e404d8b45159603bc085c66d1681026e03c809b01870d9418b838901864b5a04dc95b00a2026c66d8707051630fc558824f14be02941d985cd06f2331ca4384c7064e06f423881148137004c5d88d01002603bc1ff407980a2256c03c8b451596004c59a8a71168e2c842b9809b0216148405c8b1682172d1c590857301722c5c099836d0f8e19b4211880f1682495c6ac8fbf0cf6512459d40b9868e0eb204dc40f13ce410c0fb812d106a1e0481e8aec80f301444ad833300f205941b387cb0ffe026c05c851f0a42042c18b926b26c61b54241815b017a17ea085c00f03aa331a05cc95b00a201e4199816506ce1f2c3ff809b0172345466e8ab3062e49cc9b18c41045a06cc08582c11991042e11f823d2a8e0b0c17b83e7093502e64ad805100f20ccc0b283670f961ffc04d80b90fa6213c3e487dd002619b4137857302160c5c939926b26c61b5411f867b218a12442d58835106620947df888d0e461ca48ad86d70dea46cc322842305063e0a085c5731562117465383b5198e0db4211919906fa146415f40b997862f1c5d0831724d615cc53f8b630daa19ec0d28491075d026e0098d051a020c5c9b1809b0eee0fe204dc01319a234045538c35034a0c5c9b181b30ae62ec433681d1085617dc1fd82a1017a32e418784bf06da5084299807d0572358203cc95b00a201e41c3809b021619e4336826f04da15cc33680b90756331452e8aaf076630f21c3c51f0a5e2614500806106d719e4519410b813619e4336826f021609b21a7c92124ad09b668a8cad04da344a137ccdb01663364136c31724e649ac2e686d5047a5524a47410b813615cc05c8551062204f475340b982160c5c93595430daa19ec2419101092216ac4198fbf0e520dd434683cb0171042e22e8ca7014f0f2c0fc85cd0bda31c411f859c81372f0c5e38ba124d629fc0858b630cf606940534079802633445288d050a5e15cc61a809b154d0146028836100f10966465857d04b105360a6877680f3256c1b5805112b601e413782750d7e1ad465384392a1501e64ad805104ea1afc1a68079194e3adc9de83890d5a09b203cc95b00f212643398bc7172a11cc5d084bd0ae616ac41a88110352137a1a6c67305bf0d7c500408f89920d3203cc05112b601e40a1808e84df1afc313408f899209d435f801303c21c341a684eb194d01e602882750d7e01e40a682de80f3014413a86bf12b6004c38684c703c201e41a785cb04de06f404782410bdd0d3e96b80a50b9a04548df9549060901e6009895b00a2078435f80790d6a172c263827524b206f482a855880f318fc35f86b504ea0f2c99f85ef237e438c03c41e186be29420a1c3a9255502ee00792ab0c5e147c00483cb267e02ec0fc955d25e619642dc8143073a15e49ce405180a207843398ac083c301441c386bf03c2003c1b194770ce62e9c4fb85cd049e0d3a1c3c05112b60dae3398baa869b513ca3a4339802601c4012405180a21afc19c834d25ae15c481086f10ce607fc75b8ac4869b0ce4296800900a2126435f874d0ce60ff40ff8acd25a2407c43485731f7e49ec55f433980a2256c181c67315950a1e202803309360f3c11d405186720a1c14592d70ae2256c02890210de2)) (q (ReplayFast.packedGroup 6 0x144039801e80a3256c00b804596ee19cc644401f92b6005c0098c78802f016400b801f008a0d84560866d165101160288059002e007c022801304b6256c0478633028600bc0ad80090b9a0de40b083fb094213b403b86f1010e1c4c0f2886b283a204425d86e904aa548c14285d107721374587408f86c20d8c4ee404586c22caa00fc01f008a022e0618072808b005c00f831700b200244ad8013174a0d8c523854d26c62a846728071017a32bc1fc813325a212ac336833710d60c3c66f8ccb10220f84811401f802e0164028801319c20d8c524824f001e339c0048cf1255600fc96f88691f7e00d4a3b8cea802f007c00b8059008a03bc3198078808b005c1c48045003e0164028810b07ad011600f801700b2014400980250c66181a00fc01700b201441c492d70c7a0a2c0618571049e389c2dc839d03e62314321401780b2005c00f808b003e005c02c80a72a32004c325814312b6056c29680090b9a0de40b084a107f601dc04381e5283a1ba412a9523050a17441dc804525be21ac4088361163101161b08b3c803f016400b801f05c2016400b801f001214b438680b5011e01e40ad86ef04a6003405c82bb09ce4b6463883cf0ae212842f680450b4e12e205cc0b906c2158c3a5866d163e026c53740b986c21d842b1408f8e1a016405d800b011e02e403c40bb80b20ed403c40b5802603aa00fc0b5014e256c00b80590a5a02ec0b08f3f0e1a03741bc800925a221ac40883fb03c6507425d86e9023e548c9159041003e0dd495a861720ad047e4ed819309bd037626780dc81770de411391be816b016400b83f3002e004c02c8339016a14b400492d110e620ec435881100260d845738a6b0136245c1db8b1a816b0d8458840a780b2005c053836103fd029e0288059002e0f5c05a80130c0e1dcc2e583b5014d02d6009805100b2005c30383d702b61c34006877306ae07a42f340a7a45a542c8df81e90ab5028ea2d922d06f23e2c2b291be806b14640ad85cd0c9a1cec1be834b29fe0f741149270802f005c01a8073a4e601cc11f811e806b005c007805900a200d41b18a610a3202f415f8bbd0b9a001201ac0170e1a0164296895b006a133c051800b047e2e142e684e7087a0452051c4cf00121bbc00792f301760aec1f78659283a16e40aa403580b2014400b800f006a002c5c2823d06c6173432680bd014500d602880590a5a00249688873107621a47df886b104a005c00780a702b6146405e92ab016a335c01a8c5708aa365c3428337258a06e455640b5880a02d2053c0590a5a029c1b18576814f014402c895b014e0de42a8806d027a06d41b18e6d148227340d28a1c81f310e49a640178e1a005c18b80f904ca0bf468f829909e103e60a9801300b203e4023822d0dc614b400492d110d6098c1e987bd1022170207cc1530026005c18b80590a5a00244ad80f903122ecc67c8cbb065a4b7c05e936310d619b418787bd102233fc9f793d707f612fc16983b900fa0fc207cc31700b214b4004895b0dde03e426792f305760fbca0e81558ae2192207cc00925a221cc41d88691f7e0c5c00980f902b6146405e9363061e0afca1b867b1b2e0ab45cc83750cda54a41ce8ccf040e1c920a9c013002e0c5c38680590a5a00244ad807103e221a44398fbf10760cb40a98047084e03e20a9c013065a00240f88873107621a47df84c7062e1c3431781f901f2055497982dd04860fbc114829c81f30d8c51e8a4d08aa14f41e140178e1a0164296800900a2004c68192d106c621a45278fbf02b6146405e82bf0c822eb40ab8405016a099400b80cf047102d632686890dca54a4114926e81172b343368b4280f31df41d0405980a2256c02c8cef00f2030c4ad8b2d0c66022a03cc95b00260164671805119de2eac386815301f202d459680790116056c0068c71094201dc3368cec816b02d40a9c95b0026338ca2c934500ae047c59688bf04820dbc045411f84ca0a6423b9557093503e64ad8ccd0026338c5518bab016a2cb4045823103aa32d401781330f8e1be424f40b592b6004c67180738e1a0c5c939926b0daa120c039940109a2173c0b78115023d01ce11f870d093611dc1bc815f2a3e0d4202cc059060e01ca03cc4cf0e1a09641a082dd280200340de84e680e7057402c807904ea133c05a8073268902d64ad80b502ba01e402c835f02a609d4017870d035a056c0068c71094201dc1228ca9046209d4386815b001a31c425084cf01f206ac13092d9008a15c40cb81f30b5a20d433687bd056e060461e424592b601e413a8059016a05741af8153035a1c340ad800d18e2128403b8bc703522efc5dc8ca90e1a09d4267815b01f20c7c13092d9045a15c41989031289501de38684cf02b603e4193800d07f604541348659087a10eca7f839109ce0e141cb84bf00ee09120d6c95b00f209d40ae805906be054c0178551062204f452b862d1d4d054e386895b04ea050c04782df09d6054a0aec07900b2256c0098bb1046207842678c35028632e41fc8aa706462ec4099867905ce060465083b90f8620ec23c842a816b016403c805112b6004c68080e5178608c461f8143198e14845e193d50cf20ba465583b9002a329a02cc05100f2016405a835f04ea256c31980ef05be054e3368a5c816b02d413a895b01ca05161c4810b89f6) (q (ReplayFast.packedGroup 6 0x19cc5a5409d813a32240048108813b52cc004835b17bd00f601e83771359026604c808f8012023a04cc36100120a4a04bc0df0299023e5f0835915fd021ea718ae080ff0d645f6401f803e11345fb8525181101ee541809f16a501e60b58b5c80ef08740e14071a51a1b3a037d41b1d063442036c60f02d203ea034c00900b9016e7df83c280a3086c1244047808e308421c804918220c748cc8131005a133c07c40498cee2d72023c6bf008e05442e686bf0d8e133c92e80f9024a3d2a023cc210cde304201ac323034a00d40ee842306e60acc8cc403ba3320df480d4035826606940c093dd2441009e021822f19c500961ac8c08803f113450c401790d621a44128fbf0749004e7a48a00802300b400e8248801300440098017003e24ac00440178022007c00480d501a6034406392e502b64adc0e394ff04aa0e2400b85530069004e00f8009002623741b092b71335007e004808901aa034c00f870b04ca009c1058025267251ec99583df25de151c236819b20821ae4acc924502560c7c939831728b21b540348609045a0ee4248841d0ff61ef41984027803e099437e870b0012022406a80d1004e009499c947b265619ec1ef815b208253fc7e2831f06ea0e2405083d924e60c5ca2c86d5042608b41dc849103a23e7428f803b20ae255c4bf841912e5009600f8009005201ea00fc2a3256e002404480d501a6009499c815b003e4ef41c492d725721adc91595292a9e15c418b86d5063e17a42f3839d045a0ee47ed81f31ff60a8428f803b008e12e437889a0808f259417388c6807725c417388d0804b002404c80290026056c012838911f654a417d866d132900960048013256e266c4c089910112005c4b3852325be21ac412899d130224c4013801b00521aa446486510d3e25da00bc0d109e90046004801712b60094385800900224ce406a80d3018e0994a3d932b29b60c5c35c8389049a4b5a00bc009002e256c012c02506c20d7c45d40358056009c00d802926225072012c89306c623a200bc0170022002400fc0d52672034c35e926b1141005e00480112672035406980d1018e4ef41c492d70d6e0c5c36a839d0b6a083a008c013001222ac1b18534801f016c779805b1c2239aa006c54b00220bdc03f40098012005c0e3800901b2005a004c01725de007c00483a100a2004c00f8009004a003c00b8073027a01e40b080870019003e004801f074219cc1eb4009802e007c00483170a9e003c02386d5061212bc03b400f802e4984004c01f002e0d4c01a8641008e08b4004800f007614ac28d403b83e221ac3de88110ea601b49f74035806a005c7c9856105c61c6a01ac035003e005c01d8009001e01240378527048d01be26c81f110d62044036856e8077007c0098605002619cc07b4035802e00d41a9800f0092315a01ac01f002e004c1a98620803f005c977801700e2071c01d801f00e2005c0378035268a516482a805707aa0c2c2e583cf078e06ac2ac84e9072a099ca7e406f8b96398414884c700de156201dc071002e071c01d403f8156007402784748077005c038801f0ef204f401a80a7001a1c34047871b012e04f4188803b007e02bc0524097863612bc379824b0b7a173408a94012b09003638684a9248a50d4125871b0b16161c27e81b30722141c00680a3061a0e743758385012e547c193810f01520272053c0170ef204f4047831100e200ec00f820d014e03d401f80a580060d7c05240a7841a12a404384350e365004223839b27b10296538809f161900d6038808f0069028e1948380812f038c25385370b79023e2a28016803f01c400b80130a8a071c00f408baa3e0e72043c4a9040a07f2039c53f008501c600b807125de01cc18b800f014649cc2a786d50902123c18c911700ef129c08e40738a8a1ad40078545194e0126977870d0b9a0de41f2873b080a0a1c0d8804909360c9ca51825d045616e4153835508ae032412540718026005c2a28aa700e232e40998bb100e60c5c1858ca1013e01dc05f82fd027a50bc00140778a8a004c61a8c7919722a9c247871b14a23344294812e80e71514313407181820d4a02cd42f056100fe01f8a0080a30d841b185f8807f28cc09e8311015e04a44e7403b85be2b2a01ac02f069a0392017c3031689007e0f08b34802f007c00b895b00261c3401f8035196e0d8c8b781450076050c0178361157229a45788ae50cda19e404d8afb15de0374579403f92b6005c00f870d00262bfc6378b7718f2025c118815b185a0c8c0288633028632340178c5d152e026c1738c65077251640068c710cda128403b8c8680770d84580403586c22bda00fc035003e005c009808b18cd00d600f801718da19cc5b6401f806a030c00f80170076256c01a870700124ef41c492d70c7a0a2c12783071c4e15c405285b90b9a0de435686ab073a1dd407e81f30dd20c9c40f8115050e5614010806f08e226142a884b900da1bc41648b70806b00ec0398017006a322c3398b78806b00ec007801f002e256c1b1805914564aac01f803480b301c402c80350ce611ca01ac6ef00121c4c4348fbf006a091a038d2ab00b319cc4f7403b803e005c4ad801305e20d8c5138059062e4d8c6148a930e1a146405e8071057e0fe462a809b024e0894630843900760c3c0794059802e088a00fc0510186) (ReplayFast.packedGroup 6 0x19402a81be815b02b404385c6815b32c404385831c0e1b2c08680d7028e163c0c884b4810f160c06f8087196211f40e9408781be160c0e984890e9101c6004846680db1c3c02540558b36478a00cc019010e01c402a806d23d6129ca9e40ab801202aa050c35d15b9024e1b0814881170d645ff40198032000a03fd5330bd1006600c8220803701fc586401980321b3c36a84af01420fd4038839c80330c5c00d805500e2161c2c480190822022c36740198e1251642e59345010e024c73095470031024e02b905507a9006e043805508861514049801b00520904005897d12c226c447488d10ed2242a055cb4106b23072043c0710952021c6589571286a385c02a81ec810f0154043934505fd021e03894350952385c02a808708c210bc243845107220c2a043c4a9214e1b52038c20b0005012e02580ee80ab4ce402a84a9010e01c41cd8087810e173402a80ad214e03fc2f683cf015502b602a9435095217347d29339017e02b42c580e2815b0c6c043c30b00a901c610286d280db15fc2de40558b9a179c2e685e900aa18342e6806d0afe0b6426780ae80db173444f901b043d01ae038898c80ab54e477b404d868a07e2025c165010d012618b839d0daa1b3c1c683010e5a041c2af4041807e000c47e835b001251cc525403f8006002401f804106c623f4604404191fa007201bc2d70661007600e801f003a008e0048c110012012200fc00900ba51a200ec8fd003a00fc0018009010e007c93583170daa540c0838483018e100c346828120b9007e01f801d009a000c00484b1008a14bc00f80230082012c0358ea3006e01548b8817d019642046e3406b82f205dc6e38d9f1e5d012e04380030aa2061c837804b001254ac079800f03be083a025c0092a56000c06680cb062a058c0798121001e3ad42ba82ae8083000c00491bf0082012c8ab84070a020442025c04b1f42391c2278fb28097000c004850102224d9c0c790a48083506411a855109f2140c35784168047011400184b1007e01340119157008246fc025806d28324d9c11a404ba37e455c0228003096200fc0049001214a033ca9e85e7016e172c0784041809642040818041030e01ac75f81691cf501ae0b681771cad0106770816d1e5d008e00184b1007e0134035812b0046061c02080368047011400184b1007e46fc08894191d72008a026c00906c62fb201bc0091e5e3a8c0c290011dc205c41d3401f892a187200ec03f11fa021c001801f258e030400e803f008a14bc0b7800901e607dc01b80ad267e55241e584cd022e1b7c2e6955d0a3a01342b8859301e2410c41b886d03e2329a078c7010002189461040ad807e03cc0018009027a04b42a88e7d0bfe0e6c3b282ae806f07d49a2813d025a15447538e7d200e458c9f58d3b082a3a8a00fc03f0006002447e80f3010e49ac18b94a50daa12b4880908129b6100c30585f103ea516409e801f025a1a2c22b8e9d1a763a9c7478ea1006e03c201fc03f0a8200fc0048a19015a017450a8a110b9a552407b40ad801219b44f5403f8006002407d8a1111fa03bc2a88a191416283c5038521015a0c5c36a803f01d218a407a403f93d622647c7867905aa282472584ad007d03ee47e800900ba2862057c5670bce156c22b858124aa43aa001c545000602bc07d8a3301de498407eca5f0ce6280207dc0af000619e42a28a0081f319d452840af86ba000c00480af01ef282433c89ea81eb19fc50940af800600241ae870f01de4984056ca1700b319cc4f5400386c600242a28467010e03cc096835b00b21d14001809f01ea2fb2001c00917a603cc00180ad202206340e4853f07622ffc0d28e1302ea37c202cc0090a8a119c04380f301f203dc057809f041a0c541ce805920ba180405640f9801215141ad8467010e03d69308673184102be004846701e602bc07b809f015a03d4730838302ea060c8b88d1881ef0024a2f40f5801202b4730853f070645c469381711bfd02b6188827c810f0d7c00489d3010d0166056805881e70d6c0048363151503be00489d304e2286206ec6a50d62019438180dc802f12f400b40eb80125042072cf09251103763ab82d10a0a207a010c0310042092206cc00917de23f41ae8cb481ab1d0c0bd80d501b2373c1468f6281b30a6c1478d7a81ab3e446d282951ea100960128b2c81a7145c8b940d1a77e16fa064d22d087200ea061c00900ba519a060c16f093611d205fc433228a495a05ed3f7066100065dc80010cee33da000c0bd000202fc652400188920304000800918320d6459d83170daa540c08384028183050468540bf801230641ad83b514ad02f65dc80bd0cda342205ec60319ee08546608bb9017a19e465240bd800233a45dc8009183226a43398d0b0baa320468686f70176335405e857327ce220c211834e8177173421c84cf0d8902d6116922c800302ec66a80b5000230ea05ec4bd06421efc409885106624fb42704001955606940048c191ce60884686857106ee432c1bd87db0002330205ac009016a306205dc009183215fc11080b4807b1bdc01e40b985661d442ae40b586b6295a054c00928d1029e00482da81430024492409d984201746074045801201141ae80a10139011647e8044814b002417580090b322f82051c00901460d7c22540a38012281c1ac89d68143)))) (q (q (ReplayFast.packedGroup 6 0x1262e69549009101162a3804480ef1004023406d8826011a034c06929a901ae1df8047814a4adc02340498b9a17a411e802fa4d605fc92f401b847e02e2008c527011d001e0048011000e1c3c011802f0cda0282008c01b000e249402b800fa4be12b404140078012001c916800701ba012411e8093000e4ce402480110e0a01dc00d825f0b9a0c4c10d898d0cf60374035823d01da1ce4395864f0e1e008c03680af01d6082404c846b0bce126493f845708b23e04724800f0f4901de00385cd2a92006a024c0070b9a012439c84d30aca179a024c01b080a001c06e93390b9a1c1438786eb065601dc90b94f1081222bc12f80d324961544103807d010d006e024838d0716006c00480ad000501268e5801b80360044003800b04f61c142e68739010a00242f0401b970a006c3828009124a14c407b80488037001c00d8011000e002c13d9055010a2e12003c0071ce6007a024c0490805001e004805d0e1e001c06183170115024602e93d2800f002402e81130996002402e93d30012001c02e870f0daa022e060835d0121001e004808b00ba1294003871310e620ec38784910b5e07cc49280c3073a0e2c157835d00920274048c67301e1001e38780e91312001a045c2ab175a09dc06140118b26024404587050e6a0e340318539002206bc77a408ba5ae2494048808b0a72008400880a31b0211042449172814706bc06580df0a761104370934c811724cc04592e30ac21c1496a408ba2e6022c35882c681170244267856901160e340e984310d6e028c00881ae81470e34048856924620e5451282a90185022e06287350d6e1b8404540918396172c172406f8502006c05f926a80af0d743af404f81ea0072017cab506ba2b2a00dc04f005e13ec0488009016201ac3828731124a020c06680cb06361b5423d806f0202476488580570e86002c37d801a809f00bc06a8009003217bc2f38923242e415437286df0aaa3dcc07f804f01c6036405183ef022212b4259911b035e06ec37d80e501dd038e065808281b33dcc07184ff0d9e0bcc399402f805e179c36f80d8805f414c36a86cd0d4204142d2802e81b317bc2f386e505790246048851301ab24ac14040b18e0a03641e583d100d6131c00482970a82520439882cd124a0a04041831b0d9e1b5433d8107080602c4a3a80d50016006a07bc1d90d9e1b54351823281b3516406c8009098e2494041831b26ca17bc36a8ff9020e03da07fc05328e903de2018f7481b31b7c2f340b9877a002a047c52d01b1021e08d950680bf1f5441181a50172489a023c009011e176a021c57f044100fe6828aa719c6048c61a4023807e0d84011403fa56e0d6401f402380120d641af8a1900460d640048b5d01fe0d640048b5d008e0482011c359023a1c54004805f00460d840438f5d00860432043c361023a1c54004810f04ea017c08a8023010e2d7408f83b501ee0234090c66d1839047e38a8009021b2d7407fc67917d9021e1b0811d04ea1c5400480ff010d008e13a802280bf09d408e804500471c540618022808b082c00c80452856162c2c3811f0342067c285850d00be043425a83b5129a388c2f7410d84160024066810d015a0e7202fc273129a017a08fd0d7020e414c8d385ee823b4adc087827506b2151c08a800906c20d6413a851f0a862fdc08e802f06ea2f4c2d98a8a823b0d641b0827501ef00246128bf71516026c07b4115801202bc604410f86b20024087836117fd043e00480f5256e2832085c00917f901ae34a806a821300241b0835d15a9040e0848cdd256e040a084c0091801040e07a8a4481f71c24995401d803a0d74009408b8b2e462c39b404b81162c82017c6fb01f6012c043802f00120d6407fc67316b903f600491f681f70d8402580eb00120d743398ab480971bec0258009124a03e4041408b8012022a00dca711596006c20680ab056a2bb207cc31b0b6103de0048bd306b22bb200dc0090035021e04380ba81df299c1ae8a70816b03d4009c01314ba19b4500401381fa004c51986791401004e0778013016a03be07784c514a21734aa440ef81de0c8c05280f71476261409c83b9237e1b0a07bc04b24c2006407c8a3280ab015436340f586b6059401f40f382964bda069c6530e0a14ec06986ad08a503c65aa805d16b903be47e8a1f00120cea052c8fd0149035e47e804a8083002428a401d803a0102030c88b00c103060049406817702ec4f292b701d62d1205dc35b00122b7a05bc0092935028e05b80990a92028a05bc71d0131023e05b827506c2023c95b80a2816f011400480b7122a2b3c01f926b01761a6c05fc40300fa02fa05dc0b70012011448a8acf01762f24191803f00322a045f0945b17b22f8c939822d01822f5caa3833e8183148c09982e706620ee43e2870110ea4b4205dd2b7007d02de1ae835b016e275c95b808e816f23f4022801906b60d740048955145a2ddc9358317185a02dc201807d2a0602ec05fc049040213fa05dca9716ee00646378c8d024619b463280bb190d02de33f83da80d701ac91640af80121db204bc5cd1f16500421f80e1019e025a056ce730725021e0048359184101960048bcb00ca0d746194065a56e019201dc55b0075019650d800906b62f2a02ace07010e0154106821680ab451c65880870b0602b406592e70396) (q (ReplayFast.packedGroup 6 0x150405740c58a82013a03ec07d026e035a03ec00901ce045c2aa85e880d3008c03e405d800601a4a11805c80b30164099806281870024030409d8116027404640b5804602d2060c6770e46022205dc079011101f602a86790089011e03e8047017500fe000803f000500b605e82fb001e005c0168ece808f18b402340bf8a42011a007c56d001d02f621c800e817315fc007402b899e003a00ac02b002900960048024816f0044939409d8932011a04cc5710ae6006a037c151001d00ee01180988023002437d803b0022003201dc9250c9e00ec037804e809b19a40014031846e027200ac0310099000e0018014804b000c0124079800601e2000c003000102d60018754804f000c01340b3800606a2058c00327a902be00186b4815b000c313408180060202055c003085901c600180708153000c0eb40a780064b0a052c00312c1028e00188d08143000c4db409d80062e2204cc00314e1025e0018ab08127000c53f409180062d1a047c003172902360018bc28117000c5d5408980062f1a043c003121502160018d148107000c620407f800633ca03dc003199101ce0018b6280cf000c61f4063800630ba030c00316b901760018c2080b3000c546405780062aca02ac003161901160018aca8087000c57040138006331a006c0030856000c02182b7187a0c8c0098d130012307400680410dee02ac939926b045a19ec05e4043809e0ed40018ca88083000c65340138006329c001800901ea004c01d89b100dd00fe30f80468077000c21540398a52011a019cd630d2654dc868402f8d2612a4868839b0495006e0a7800e8007002400140178ace003a00ac015000e082c00b4015802a0024608803f001e133c2168c35002a34141bb801b0ace0bbc2b6401fa1ba3c0200dc4390851005e31385f508590056313842900231c14165808d00cd003660e8c3d06ee344a003c01f0169000e02180470066000c00c80070a3e0044030800c800f1c3c01980430006013c00383b5001b02c4005c0190685001e02180330072000c003800b28b60d74006802f183d003600180332852010c001803900660d7400592d110e620ec82b837524be1244a2d801924d6497c18b839d02fe07cc2d78c048017001c939822d06ba002c968886b0cda1ef44088b4f0b8229ca005c0070cda2d7a001c057008600cc99c85cd002e00540058003000e173401d4003847a006c0068002802b005c0218073000e00541ae8059184500560218007002e173401c803301ea011c00a851f0a4e0d7450590d704420d240fd81ef1165005602086ef0e2621ac408835d0a222fd448b813307720cdc00a800e80830d743398b4f14e604cc0208337001d0106377871310d23efc2e693391296135c26a84e500a9005e1ae8041007200cc0218047002e147c296801100c22f9c258807b092e065472440178ede01140218007008200e400b80598ce62d7a00bc5cd25a221a47df8673169e2d4c00b927b001d0116020804301ea1dbc1da80588083010c2e6803906ba1d9c2f3800729c21c4c435881106ba0ee40208bf5122e2a22020c35d07961d3a01cc03300861c3c02380890c761c4431480e90eb21c04027822d047e08f41dc803906ba305c0228041180d01161ae800d0a222fd427982e68083001c611874f03ea2fd402080c9001d010641393830846203c92b8fbf02cd00e602180e90e1e013c3ac8033003200e420180490d3900e62e68693053e539a019c9250072503c022800700821bbc074871310e2211c0118043006603f434281cf20ae0cd4108403381ae172c9a2945900fe13ec82a9217006608642e585a903161c242d180fb033214240ce4039808a008c02380390c7618a407585eb01f90116021804508d500e601c806301ae008c02183b50bb2017433880ba80c7008c05b405d8046010c0038045015e00e402086ef0e2621cc41d80d7008e002c2ec809720aa1a5c39f85710a86069a01cc00700821bbc3898873107621a47df88710ffa21ac40880430b9a03d4011804700ba02bc00b800f099e252c00585d9045a0eec24a949f27ae137421081cd00721b6c173907480bb010c022c04501ad010e02e80a9010a010c264808309860cbc1e2835d01e60e3a021c085008e018c021801080c70d74042805d01062d541b08ad901160c5c0438571071e10e4031856b03ce095a045c05d0e1e19cc053408780ba0d8456c8083008e021c9308c02810f0c5c003805d18261bbc48e808706ea03e41ce825703e60be425c88c501c219f460540878dde5094895408580ba001c023800f010a021c0088091289a0d745428bf101362f32043c0830416151c922808a810b017404180850382021a045c05d010f1c3c045408581060174003800f0e1e011c2618543010a4f4c1ae8c1321b20272042c05d09960464492805d000e003c1ae8b55150a304c5e68c03073e06942b983750cda030c7908c0d062e124c12b82ec810701741ae8b550cf22fa203ec625008d012e3188046807b125c023400f801223f401e800f0ce62e8201ec00f0ce6511a007c03d001e01745fc403d801e23f466888fd0cee2e82007c8fd00fa336c04188fd17422ffc0078103009649ac024867b19b200f4618400f92fa003c025408391fa02ca03ec07d06ba2d4433c8be480fb042c03e835d16a219b45fd407d8212) (ReplayFast.packedGroup 5 0x663848d63006606dc017881e802f004c001867700e500460088015815a004e00980190042009400a800d0cda023c03980b308e6009c440801700024d14a2c822d07720ba2013c3230f7a204419884e3045a0b1200bc6850be200aca2592950ae201e41678016804b00840098019004a018c032805900e615cc05f85570f8e19b4211880f001a356492b8fbf1a820002012c02100260064013866d001a01240124027811e022c239809b0125009600c803b0012008c01281230085008600980190022015c044807f00f6020c336800d0092005401a8231012100562e680148027008404b80130162023402080670b9a0c8c00a84bd034a017c3bf87bb006e0712010c673011e00842d0866f0006002423980610642009c000934528b208b41dc82e70125009e33980210b421afc057866f0006199c006809d08e6023c0138089012602cc039806f097a017c40787c6804f026417a40218cce003433980a70d7e02bc0458093011e01cc12f800900e202ec03082210ae20dec05c4015805600b2003c011015d00162a0803d0a82001c0048005000619dc0304007800a1504003803f0e12000c0258009002a0034932812b0c220aac33f867b010a017404086f70f760ddc78640158a82001402640078a82013c0038005002a3984135821d005217cc152861b0042150409a829100a20ee4300853f045a000c2638669001a0f9432f8663027e05cc801867b08ae000437680d10b8a15c42f1883f018100562a080c50a8600140368011000e000c00484c7008e0cbc01382a50cd2003433b802d00c201cc04481230125001e00a8491000e011a00ac047002a15040188005000600240628543065e130c22d845700da070425689250cd200346ac84932736197409d807503d6095a018c031000f00142a080070986000c334800d257e124c02985430012131c016867700e601840498089024601a2036c0050a8202b2034c691004d014e0028541002202b2023c0050a8202aa018cf5b0a82001400180310a82001433a8002800b1504002803d8a86013a002d2650a82013c263854100fa014c1da8135065e0f24034803d0bca50bc27d90e9290e01b48d380cd019e062c00286bb000202a402380b51c9d01b603e832f098e150402983b5026a0f24034803d09f650bc2a1818b0002011c05a8d2b1c9601b403b8e4923ae390201ec23d093613dc06d942f010e02540639339014a028c05084b5001e003404f803d084a390a034c3b5001200440058541076a01a203ec54100fa03d400e854306fe17a203ec1170012131c222807d0796161411d952b22e2471c82f80df1d16118a03ec07d016e))) (q (ReplayFast.packedGroup 2 0x9436e84bb0036003c2b881a3001201e4030801f0511009619280c280431bd425e857327061b74a10880f06d2016a00ec423104e02f200cc017002a004400980030cd2003433b81590952023c044840503b602f400c851f0072491400e82030d99006625e800300d619a400680190002171437a83230db9) (q (ReplayFast.packedGroup 1 0x2bc05580030cf2002c02a40038046002400580448003006400b80150022004c0018669001a19dc047808908e6022c035801d1ab200042e286f50042) (ReplayFast.packedGroup 0 0x8fd000a00040118009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38383 : (runProg 6 (evenMask 217) (s38383,get4 s38383 0) p38383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h94 h96 h100 h107 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s38383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z790 96),(R Z4782 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1827,Z5487,Z1827,Z1827⟩,⟨Z2651,(R Z6915 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u100 100),Z3882,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z976,(R (R Z4954 u78 78) u100 100),Z976,Z976⟩,⟨(R u71 Z2012 71),(R Z5700 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z7083,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z364 71),(R Z4240 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5137 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2224 107),Z5860,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3048 121),Z7331,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4652,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1578 u32 32),(R Z5262 u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2429,Z6811,Z2429,Z2429⟩,⟨Z3452,(R Z7680 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4838 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1844,Z5506,Z1844,Z1844⟩,⟨Z2670,Z6941,Z2670,Z2670⟩⟩,⟨⟨Z268,Z4020,Z268,Z268⟩,⟨Z999,(R Z5036 u78 78),Z999,Z999⟩,⟨Z2055,Z5741,Z2055,Z2055⟩,⟨Z2859,Z7159,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4351,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5170,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2253,Z6723,Z2253,Z2253⟩,⟨Z3231,Z7392,Z3231,Z3231⟩⟩,⟨⟨(R Z598 u92 92),Z4696,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1663 1),(R Z5290 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6834,Z2454,Z2454⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4880,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1920,(R Z5586 u93 93),Z1920,Z1920⟩,⟨Z2686,(R Z7020 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z315 7),(R Z4062 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u86 86),(R Z5066 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2093 57),Z5781,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2884,Z7198,Z2884,Z2884⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4485 u100 100),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1379,Z5188,Z1379,Z1379⟩,⟨(R u107 Z2271 107),Z6752,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3325,Z7508,Z3325,Z3325⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4737 u78 78) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,(R Z5309 u86 86),Z1729,Z1729⟩,⟨(R (R Z2506 u110 110) u128 128),Z6869,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z4902,Z948,Z948⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5681 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7056,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4172,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5840,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7283,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4548,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2334,Z6774,Z2334,Z2334⟩,⟨Z3384,Z7563,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z4763,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u43 43),(R Z5452 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2576,Z6893,Z2576,Z2576⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,Z4802,Z802,Z802⟩,⟨Z1831,Z5492,Z1831,Z1831⟩,⟨Z2657,Z6923,Z2657,Z2657⟩⟩,⟨⟨Z194,Z3955,Z194,Z194⟩,⟨Z980,(R Z4963 u78 78),Z980,Z980⟩,⟨(R u71 Z2019 71),(R Z5705 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,(R Z7093 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),(R Z4247 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,Z5144,Z1205,Z1205⟩,⟨(R u107 Z2230 107),Z5864,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7346,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z577,Z4666,Z577,Z577⟩,⟨(R u96 Z1586 96),(R Z5266 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u107 Z2433 107),(R Z6816 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3469,(R Z7710 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4844 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z5526 u93 93) u100 100),Z1894,Z1894⟩,⟨Z2674,Z6955,Z2674,Z2674⟩⟩,⟨⟨Z286,Z4024,Z286,Z286⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5046 u78 78),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2070,Z5748,Z2070,Z2070⟩,⟨Z2864,(R Z7172 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5174,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,Z6728,Z2257,Z2257⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7466 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z5295 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6852,Z2472,Z2472⟩,⟨Z3521,Z7814,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4886,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,(R Z5657 u100 100),Z1924,Z1924⟩,⟨Z2690,(R Z7029 u116 116),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z319 71),(R Z4100 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R Z5070 u86 86),Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z5788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2903 u64 64),Z7214,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z514,(R Z4494 u100 100),Z514,Z514⟩,⟨Z1386,(R (R Z5208 u86 86) u93 93),Z1386,Z1386⟩,⟨(R u107 Z2278 107),Z6759,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3337,Z7515,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R Z4745 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R (R Z5419 u93 93) u100 100),Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z6876 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3581⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z961,(R (R Z4909 u78 78) u100 100),Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z5688 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7062,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4184,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5110 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z7295,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4571,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1459,(R (R Z5248 u86 86) u100 100),Z1459,Z1459⟩,⟨(R (R Z2344 u110 110) u125 125),Z6789,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,Z7584,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4767,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5458,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6897,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z4807,Z811,Z811⟩,⟨Z1835,Z5497,Z1835,Z1835⟩,⟨(R Z2661 u116 116),Z6927,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3978,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z4992 u78 78) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z5713,Z2030,Z2030⟩,⟨Z2851,(R Z7126 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z387,(R Z4316 u93 93),Z387,Z387⟩,⟨Z1215,Z5151,Z1215,Z1215⟩,⟨(R u107 Z2235 107),Z5870,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u28 Z3091 28),(R Z7368 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z585,Z4676,Z585,Z585⟩,⟨Z1598,(R Z5273 u86 86),Z1598,Z1598⟩,⟨(R u107 Z2438 107),Z6823,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3473,(R Z7732 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z875 26),Z4856,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1899,(R Z5564 u93 93),Z1899,Z1899⟩,⟨Z2678,Z6976,Z2678,Z2678⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4032,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5054 u78 78),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2077 u100 100),Z5770,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2869,Z7176,Z2869,Z2869⟩⟩,⟨⟨(R u26 Z456 26),(R Z4400 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z5179,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2261,Z6733,Z2261,Z2261⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7481 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),Z4716,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5301 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6859,Z2485,Z2485⟩,⟨Z3546,(R Z7828 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z4892,Z935,Z935⟩,⟨(R u54 Z1934 54),(R Z5661 u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2723 54),Z7038,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4116 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z5091,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5826,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7241,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4504 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1390 u92 92),(R Z5214 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2294 u100 100),Z6764,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3355,Z7521,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4751 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z5428 u93 93),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6884,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3586⟩⟩,⟨⟨⟨Z164,Z3862,Z164,Z164⟩,⟨Z968,(R Z4919 u78 78),Z968,Z968⟩,⟨(R u7 Z1990 7),(R Z5692 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7070,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4208 u86 86) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5128 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5851,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z7301,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4584,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5253 u86 86) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6797,Z2401,Z2401⟩,⟨Z3427,(R Z7632 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z754,(R Z4773 u86 86),Z754,Z754⟩,⟨Z1819,Z5467,Z1819,Z1819⟩,⟨Z2613,Z6901,Z2613,Z2613⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,Z5501,Z1839,Z1839⟩,⟨Z2665,Z6937,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3992,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z988 28),(R Z5006 u78 78),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2047,Z5730,Z2047,Z2047⟩,⟨Z2855,Z7148,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z418 65),Z4338,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1227,Z5156,Z1227,Z1227⟩,⟨(R u107 Z2239 107),Z6714,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7380,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z594,Z4684,Z594,Z594⟩,⟨(R u96 Z1640 96),(R Z5286 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2443,Z6828,Z2443,Z2443⟩,⟨Z3498,Z7799,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z884 26),Z4865,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1905,(R Z5578 u93 93),Z1905,Z1905⟩,⟨Z2682,Z6988,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5061 u86 86) u100 100),Z1046,Z1046⟩,⟨(R Z2082 u100 100),Z5777,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2875,Z7184,Z2875,Z2875⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4420 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1349 28),Z5184,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2266 u43 43),Z6743,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3263 u125 125),Z7494,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z653,Z4730,Z653,Z653⟩,⟨Z1712,(R Z5305 u86 86),Z1712,Z1712⟩,⟨(R (R Z2501 u110 110) u128 128),Z6865,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3551,Z7845,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4897,Z942,Z942⟩,⟨Z1957,(R Z5668 u100 100),Z1957,Z1957⟩,⟨Z2761,Z7049,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R Z4144 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5096,Z1129,Z1129⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z7266,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4532,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5218 u86 86),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6768,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R Z7555 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4757,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R Z5447 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2550 121),Z6888,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u28 Z972 28),(R (R Z4931 u78 78) u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1996 7),(R Z5696 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7076,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4224 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5133 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2219 107),Z5856,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3033 57),Z7309,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4631,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1568,(R (R Z5257 u86 86) u100 100),Z1568,Z1568⟩,⟨(R Z2423 u43 43),(R Z6804 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z7642,Z3443,Z3443⟩⟩,⟨⟨(R Z779 u32 32),(R Z4778 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1823,Z5482,Z1823,Z1823⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z791,(R Z4783 u86 86),Z791,Z791⟩,⟨Z1828,Z5488,Z1828,Z1828⟩,⟨Z2652,Z6918,Z2652,Z2652⟩⟩,⟨⟨(R Z190 u100 100),Z3883,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z977,(R Z4959 u78 78),Z977,Z977⟩,⟨(R u71 Z2013 71),(R Z5701 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2833,Z7084,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z365 71),(R Z4244 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5138,Z1182,Z1182⟩,⟨(R u107 Z2225 107),Z5861,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3055 121),Z7334,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4654,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1579,(R Z5263 u86 86),Z1579,Z1579⟩,⟨Z2430,Z6812,Z2430,Z2430⟩,⟨Z3454,(R Z7685 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4839 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨Z2671,Z6942,Z2671,Z2671⟩⟩,⟨⟨Z269,Z4021,Z269,Z269⟩,⟨Z1002,(R Z5040 u78 78),Z1002,Z1002⟩,⟨Z2058,Z5742,Z2058,Z2058⟩,⟨Z2860,Z7163,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5171,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2254,Z6725,Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7393 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4699,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5291 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,(R Z6837 u116 116),Z2459,Z2459⟩,⟨Z3506,(R Z7810 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z4881,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1921,(R Z5653 u100 100),Z1921,Z1921⟩,⟨Z2687,Z7022,Z2687,Z2687⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4076 u78 78) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5067 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2100 57),Z5783,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2885,Z7203,Z2885,Z2885⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4487 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨(R u107 Z2272 107),Z6753,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3326,Z7509,Z3326,Z3326⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4739 u78 78) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1735,(R Z5310 u86 86),Z1735,Z1735⟩,⟨Z2507,Z6870,Z2507,Z2507⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4903,Z950,Z950⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5684 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7059,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4177,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5101,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5841,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z7285 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z540,Z4562,Z540,Z540⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5233 u86 86) u93 93),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2336,Z6775,Z2336,Z2336⟩,⟨Z3385,(R Z7566 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4764,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R Z5453 u100 100),Z1788,Z1788⟩,⟨(R Z2584 u58 58),Z6894,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z803 96),Z4803,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1832,Z5494,Z1832,Z1832⟩,⟨Z2658,Z6924,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3966,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z981 28),(R Z4964 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2021 71),(R Z5706 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z7098,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),(R Z4248 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u32 32),Z5145,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2232 107),Z5866,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3059 121),Z7349,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z579,Z4668,Z579,Z579⟩,⟨(R u96 Z1588 96),(R Z5267 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u107 Z2434 107),Z6818,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3470,Z7713,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z4846 u100 100),Z859,Z859⟩,⟨Z1895,(R (R Z5529 u93 93) u100 100),Z1895,Z1895⟩,⟨Z2675,Z6956,Z2675,Z2675⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4028,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1019 u116 116),(R Z5049 u78 78),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2071,Z5750,Z2071,Z2071⟩,⟨Z2865,Z7173,Z2865,Z2865⟩⟩,⟨⟨Z440,Z4364,Z440,Z440⟩,⟨(R (R Z1282 u90 90) u93 93),Z5175,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2258,(R Z6729 u116 116),Z2258,Z2258⟩,⟨Z3254,Z7474,Z3254,Z3254⟩⟩,⟨⟨Z625,Z4707,Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5296 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6856,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,(R Z7817 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4887,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1925,(R Z5658 u100 100),Z1925,Z1925⟩,⟨Z2691,(R Z7032 u116 116),Z2691,Z2691⟩⟩,⟨⟨(R u71 Z320 71),(R Z4103 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R Z5071 u86 86),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,Z7227,Z2914,Z2914⟩⟩,⟨⟨(R Z515 u43 43),(R Z4495 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1387,(R (R Z5210 u86 86) u100 100),Z1387,Z1387⟩,⟨Z2281,Z6760,Z2281,Z2281⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4747 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z5424 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z6879 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3582⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z964,(R Z4915 u78 78),Z964,Z964⟩,⟨(R u7 Z1984 7),(R Z5689 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7063,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4196 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5111 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5847,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7298,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,Z4572,Z551,Z551⟩,⟨Z1461,(R (R Z5250 u86 86) u100 100),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z6793,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,(R Z7586 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R Z4769 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1805 107),Z5461,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6898,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4808,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z5498,Z1836,Z1836⟩,⟨(R Z2662 u116 116),Z6928,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3980,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z985 28),(R (R Z4996 u78 78) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2035,Z5714,Z2035,Z2035⟩,⟨Z2852,Z7145,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1217 96),Z5152,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2236 107),Z5871,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7374,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z587,Z4678,Z587,Z587⟩,⟨(R Z1605 u93 93),(R Z5274 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2439 107),Z6825,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3475,Z7772,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z877,Z4857,Z877,Z877⟩,⟨Z1900,(R Z5570 u93 93),Z1900,Z1900⟩,⟨Z2679,Z6978,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z302 7),Z4036,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5056 u78 78),Z1023,Z1023⟩,⟨(R Z2078 u100 100),Z5771,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2872,Z7177,Z2872,Z2872⟩⟩,⟨⟨(R u26 Z459 26),(R Z4403 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1341,Z5180,Z1341,Z1341⟩,⟨Z2262,Z6736,Z2262,Z2262⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7488 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4720,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1701 65),(R Z5302 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R Z6861 u116 116),Z2487,Z2487⟩,⟨Z3547,Z7833,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,Z4893,Z938,Z938⟩,⟨Z1937,(R Z5665 u100 100),Z1937,Z1937⟩,⟨Z2735,Z7040,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4120 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1089 54),Z5092,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5829,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7244,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z522,(R Z4506 u100 100),Z522,Z522⟩,⟨(R Z1391 u92 92),(R Z5215 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2295,Z6765,Z2295,Z2295⟩,⟨Z3357,Z7535,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4753,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),(R Z5429 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3587⟩⟩,⟨⟨⟨Z165,Z3863,Z165,Z165⟩,⟨Z969,(R (R Z4922 u78 78) u86 86),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5693 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7073,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4210 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5130 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5852,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z555,Z4588,Z555,Z555⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5254 u86 86) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6799,Z2404,Z2404⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4774 u86 86),Z758,Z758⟩,⟨Z1820,Z5469,Z1820,Z1820⟩,⟨Z2619,Z6903,Z2619,Z2619⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4819 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1840,Z5503,Z1840,Z1840⟩,⟨Z2667,Z6938,Z2667,Z2667⟩⟩,⟨⟨Z247,(R Z3996 u93 93),Z247,Z247⟩,⟨Z989,(R Z5018 u78 78),Z989,Z989⟩,⟨Z2052,Z5732,Z2052,Z2052⟩,⟨Z2856,(R Z7150 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z421 65),Z4342,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),Z5166,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2240 107),Z6715,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7381 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z595 u92 92),Z4688,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5287 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u107 Z2444 107),Z6831,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3500,(R Z7801 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,Z4866,Z887,Z887⟩,⟨Z1911,(R Z5579 u93 93),Z1911,Z1911⟩,⟨Z2683,(R Z6990 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z309 7),Z4044,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5062 u86 86),Z1049,Z1049⟩,⟨Z2083,Z5778,Z2083,Z2083⟩,⟨Z2876,(R Z7186 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z488 u78 78),(R Z4472 u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1358,Z5185,Z1358,Z1358⟩,⟨(R Z2267 u43 43),Z6744,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3317,(R Z7499 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z654,Z4732,Z654,Z654⟩,⟨Z1723,(R Z5306 u86 86),Z1723,Z1723⟩,⟨(R (R Z2503 u110 110) u128 128),Z6866,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4898,Z943,Z943⟩,⟨Z1963,(R Z5669 u100 100),Z1963,Z1963⟩,⟨Z2764,(R Z7051 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),Z4162,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5097,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,Z5835,Z2138,Z2138⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4535,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5219 u86 86),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6770,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R Z7559 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4758,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R Z5448 u100 100),Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z6889,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z973,(R (R Z4933 u78 78) u86 86),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z5697 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7077,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4232 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5134 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2220 107),Z5857,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3045 121),Z7313,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4636,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1574 u32 32),(R Z5258 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2426 u43 43),Z6805,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,(R Z7665 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z782 u32 32),(R Z4779 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1824,Z5484,Z1824,Z1824⟩,⟨Z2635,Z6911,Z2635,Z2635⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z794 96),(R Z4799 u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1829,Z5490,Z1829,Z1829⟩,⟨Z2655,Z6920,Z2655,Z2655⟩⟩,⟨⟨(R Z191 u100 100),Z3885,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u28 Z978 28),(R Z4960 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2016 71),(R Z5702 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z7086,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),(R Z4245 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u32 32),Z5142,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2226 107),Z5862,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7336,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z573,Z4655,Z573,Z573⟩,⟨(R u96 Z1584 96),(R Z5264 u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2431,Z6814,Z2431,Z2431⟩,⟨Z3456,Z7705,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4842 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5508,Z1879,Z1879⟩,⟨Z2672,(R Z6944 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z270,Z4022,Z270,Z270⟩,⟨Z1008,(R Z5044 u78 78),Z1008,Z1008⟩,⟨Z2059,Z5745,Z2059,Z2059⟩,⟨Z2862,(R Z7165 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z430 65),Z4356,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5172,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6726,Z2255,Z2255⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7409 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5292 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6838,Z2461,Z2461⟩,⟨Z3517,Z7812,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u86 86),Z4882,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1922,(R Z5655 u100 100),Z1922,Z1922⟩,⟨Z2688,(R Z7025 u116 116),Z2688,Z2688⟩⟩,⟨⟨(R u7 Z317 7),(R Z4094 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5068 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2102 57),Z5784,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2888,Z7204,Z2888,Z2888⟩⟩,⟨⟨Z493,(R Z4488 u100 100),Z493,Z493⟩,⟨Z1384,Z5190,Z1384,Z1384⟩,⟨(R u107 Z2274 107),Z6756,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3328,(R Z7510 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4740 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,(R Z5311 u86 86),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6871,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,(R (R Z4904 u78 78) u86 86),Z952,Z952⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5685 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z7060,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,Z4179,Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5103 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z5842,Z2164,Z2164⟩,⟨(R u121 Z2961 121),(R Z7292 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4564,Z546,Z546⟩,⟨(R u28 Z1414 28),(R (R Z5234 u86 86) u93 93),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2339,Z6776,Z2339,Z2339⟩,⟨Z3386,Z7577,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4765,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1789 u43 43),Z5456,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2596,Z6895,Z2596,Z2596⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z804 96),Z4805,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1833,Z5495,Z1833,Z1833⟩,⟨Z2659,Z6925,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3974 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z4977 u78 78) u93 93),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5707 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2849,Z7114,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z370 71),(R Z4252 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1208 u32 32),Z5146,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u107 Z2233 107),Z5868,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7363,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z581,Z4670,Z581,Z581⟩,⟨(R u96 Z1589 96),(R Z5270 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2435,Z6820,Z2435,Z2435⟩,⟨Z3471,Z7718,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z4847 u100 100),Z864,Z864⟩,⟨Z1897,(R (R Z5530 u93 93) u100 100),Z1897,Z1897⟩,⟨Z2676,(R Z6957 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R Z295 u78 78),Z4030,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5051 u78 78),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2072,Z5752,Z2072,Z2072⟩,⟨Z2866,Z7174,Z2866,Z2866⟩⟩,⟨⟨(R u26 Z452 26),Z4366,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1290 26) 28),Z5176,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2259,Z6731,Z2259,Z2259⟩,⟨Z3255,(R Z7477 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z638,Z4710,Z638,Z638⟩,⟨(R u65 Z1695 65),(R Z5299 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6857,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,Z7823,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z4889,Z917,Z917⟩,⟨Z1928,(R Z5659 u100 100),Z1928,Z1928⟩,⟨Z2692,(R Z7034 u116 116),Z2692,Z2692⟩⟩,⟨⟨(R u71 Z321 71),(R Z4108 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1083 54),(R Z5072 u86 86),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2119 121),Z5821,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7234,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4496 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1388 u92 92),(R Z5211 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2284,Z6761,Z2284,Z2284⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4748 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z5425 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z6880,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3583⟩⟩,⟨⟨⟨Z162,Z3860,Z162,Z162⟩,⟨Z966,(R Z4916 u78 78),Z966,Z966⟩,⟨(R u7 Z1986 7),(R Z5690 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7064,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4200 u86 86) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5113 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5848,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3018,Z7299,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z552 28),Z4576,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5251 u86 86) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6794,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,Z7623,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4770 u86 86) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1808 107),Z5462,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6899 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4809,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z5499,Z1837,Z1837⟩,⟨(R Z2663 u116 116),Z6932,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3984 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,(R (R Z4999 u78 78) u100 100),Z986,Z986⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨Z2853,Z7146,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z398 1),(R Z4324 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1225 96),Z5153,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2237 107),Z5872,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7378,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z590,Z4680,Z590,Z590⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5275 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2440 107),Z6826,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R u26 Z879 26),Z4861,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1902,(R Z5575 u93 93),Z1902,Z1902⟩,⟨Z2680,(R Z6980 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5058 u86 86),Z1032,Z1032⟩,⟨(R Z2079 u100 100),Z5772,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2873,Z7181,Z2873,Z2873⟩⟩,⟨⟨Z470,(R Z4408 u93 93),Z470,Z470⟩,⟨(R u28 Z1346 28),Z5181,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2264 u43 43),Z6740,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7489,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4722,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5303 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6863,Z2489,Z2489⟩,⟨Z3548,Z7834,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,Z4895,Z940,Z940⟩,⟨(R Z1946 u46 46),(R Z5666 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2757,Z7041,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R Z4124 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1092 54),Z5094,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7246 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4508 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1392 u92 92),(R Z5216 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2310,Z6766,Z2310,Z2310⟩,⟨Z3359,Z7543,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4754 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),(R Z5443 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩⟩,⟨⟨⟨Z166,Z3864,Z166,Z166⟩,⟨Z970,(R (R Z4926 u78 78) u86 86),Z970,Z970⟩,⟨(R u7 Z1993 7),(R Z5694 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7074,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4212 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5131 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2216 107),Z5854,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3029 57),Z7303,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4622,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1553,(R (R Z5255 u86 86) u100 100),Z1553,Z1553⟩,⟨Z2409,Z6800,Z2409,Z2409⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩,⟨⟨Z769,(R Z4776 u86 86),Z769,Z769⟩,⟨Z1821,Z5470,Z1821,Z1821⟩,⟨Z2620,Z6905,Z2620,Z2620⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4823 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1841,Z5504,Z1841,Z1841⟩,⟨Z2668,Z6939,Z2668,Z2668⟩⟩,⟨⟨Z264,(R Z4004 u100 100),Z264,Z264⟩,⟨(R u28 Z990 28),(R Z5019 u78 78),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2053,Z5739,Z2053,Z2053⟩,⟨Z2857,Z7154,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u86 86),Z5167,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2241 107),Z6716,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7383,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z596 u92 92),Z4692,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5288 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u107 Z2446 107),Z6832,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3501,Z7804,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z4877,Z894,Z894⟩,⟨Z1914,(R Z5582 u93 93),Z1914,Z1914⟩,⟨Z2684,Z7012,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z310 7),Z4046,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1062,(R Z5063 u86 86),Z1062,Z1062⟩,⟨(R u57 Z2089 57),Z5779,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2877,Z7187,Z2877,Z2877⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4476 u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1367,Z5186,Z1367,Z1367⟩,⟨Z2268,Z6748,Z2268,Z2268⟩,⟨Z3318,Z7505,Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4733 u78 78),Z657,Z657⟩,⟨Z1724,(R Z5307 u86 86),Z1724,Z1724⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6867 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4899,Z945,Z945⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5670 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7053,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4168,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5098,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5837,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7270 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z531,Z4540,Z531,Z531⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5220 u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6772,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z7561,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),Z4761,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1764 u100 100),(R Z5450 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,Z3606⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,⟨Z974,(R (R Z4934 u78 78) u86 86),Z974,Z974⟩,⟨(R u71 Z2007 71),(R Z5698 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z7078,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R Z4235 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5135 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2222 107),Z5858,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3046 121),Z7316,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4644,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1576 u32 32),(R Z5260 u86 86),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2427 u43 43),Z6806,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z7672,Z3447,Z3447⟩⟩,⟨⟨(R Z783 u32 32),(R Z4780 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1825,Z5485,Z1825,Z1825⟩,⟨Z2636,Z6912,Z2636,Z2636⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z801 96),(R Z4801 u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1830,Z5491,Z1830,Z1830⟩,⟨Z2656,Z6921,Z2656,Z2656⟩⟩,⟨⟨(R Z192 u100 100),(R Z3927 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z979 28),(R Z4962 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2018 71),(R Z5703 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2838,Z7091,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z367 71),(R Z4246 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1204 u32 32),Z5143,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 Z2228 107),Z5863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3057 121),Z7339,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z574,Z4662,Z574,Z574⟩,⟨(R u96 Z1585 96),(R Z5265 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2432 107),Z6815,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,Z7707,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4843 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z5521 u93 93) u100 100),Z1893,Z1893⟩,⟨Z2673,Z6953,Z2673,Z2673⟩⟩,⟨⟨Z271,Z4023,Z271,Z271⟩,⟨(R Z1017 u92 92),(R Z5045 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2064,Z5747,Z2064,Z2064⟩,⟨Z2863,(R Z7168 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),Z4358,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5173,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6727,Z2256,Z2256⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7442 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z5294 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6849,Z2463,Z2463⟩,⟨Z3519,(R Z7813 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z914 u90 90),Z4883,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1923,(R Z5656 u100 100),Z1923,Z1923⟩,⟨Z2689,Z7027,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z318 71),(R Z4096 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R Z5069 u86 86),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5786,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2897,(R Z7213 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z499,(R Z4492 u100 100),Z499,Z499⟩,⟨Z1385,Z5192,Z1385,Z1385⟩,⟨(R u107 Z2275 107),Z6758,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3335,Z7511,Z3335,Z3335⟩⟩,⟨⟨Z705,(R Z4743 u78 78),Z705,Z705⟩,⟨Z1744,(R Z5312 u86 86),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6874,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z4906 u78 78),Z958,Z958⟩,⟨Z1977,(R Z5687 u100 100),Z1977,Z1977⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7061,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4182,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5109 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5844,Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7293,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4568,Z547,Z547⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5247 u86 86) u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6777 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,Z7581,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4766,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),Z5457,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6896,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u78 78),Z4806,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1834,Z5496,Z1834,Z1834⟩,⟨(R Z2660 u116 116),Z6926,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3976 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,(R (R Z4991 u78 78) u100 100),Z983,Z983⟩,⟨(R u71 Z2023 71),Z5711,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2850,Z7124,Z2850,Z2850⟩⟩,⟨⟨Z386,(R Z4314 u93 93),Z386,Z386⟩,⟨(R u96 Z1213 96),Z5150,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2234 107),Z5869,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3071,Z7366,Z3071,Z3071⟩⟩,⟨⟨Z583,Z4675,Z583,Z583⟩,⟨Z1597,(R Z5271 u86 86),Z1597,Z1597⟩,⟨Z2437,Z6822,Z2437,Z2437⟩,⟨Z3472,(R Z7728 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z873 26),Z4853,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1898,(R Z5549 u93 93),Z1898,Z1898⟩,⟨Z2677,Z6958,Z2677,Z2677⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4031,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5052 u78 78),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2076,Z5768,Z2076,Z2076⟩,⟨Z2868,Z7175,Z2868,Z2868⟩⟩,⟨⟨Z453,(R (R Z4376 u93 93) u100 100),Z453,Z453⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5178,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2260,Z6732,Z2260,Z2260⟩,⟨Z3257,Z7479,Z3257,Z3257⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4712,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R Z5300 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6858,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3545,(R Z7825 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z4891,Z924,Z924⟩,⟨Z1931,(R Z5660 u100 100),Z1931,Z1931⟩,⟨Z2719,(R Z7036 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R Z4114 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1086 54),(R Z5090 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5824,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7236 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4500 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1389 u92 92),(R Z5212 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2287,(R Z6762 u116 116),Z2287,Z2287⟩,⟨Z3353,(R Z7520 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4749 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R Z5427 u93 93),Z1757,Z1757⟩,⟨(R u121 Z2541 121),(R Z6883 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3585⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z967,(R Z4917 u78 78),Z967,Z967⟩,⟨(R u7 Z1987 7),(R Z5691 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7068,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4206 u86 86) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5127 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),Z5850,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3019 57),Z7300,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z553,Z4582,Z553,Z553⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5252 u86 86) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z6795,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7628 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4772 u86 86) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),Z5466,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6900,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z5500,Z1838,Z1838⟩,⟨(R Z2664 u116 116),Z6934,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3990,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5000 u78 78) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2042,Z5728,Z2042,Z2042⟩,⟨Z2854,Z7147,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1226 96),Z5155,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2238 107),Z6713,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7379,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z593 u92 92),Z4682,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5276 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2441,(R Z6827 u116 116),Z2441,Z2441⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z882 26),Z4862,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1903,(R Z5576 u93 93),Z1903,Z1903⟩,⟨Z2681,Z6981,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z305 7),Z4040,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R (R Z5059 u86 86) u93 93),Z1044,Z1044⟩,⟨(R Z2081 u100 100),Z5773,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2874,Z7182,Z2874,Z2874⟩⟩,⟨⟨Z481,(R Z4416 u93 93),Z481,Z481⟩,⟨(R u28 Z1347 28),Z5182,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2265 u43 43),Z6741,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7490,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z651 u93 93),Z4724,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5304 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,Z6864,Z2498,Z2498⟩,⟨Z3550,(R Z7844 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,Z4896,Z941,Z941⟩,⟨Z1951,(R Z5667 u100 100),Z1951,Z1951⟩,⟨Z2758,Z7048,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u54 Z1095 54),Z5095,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2128 121),Z5832,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),Z7258,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z525,(R Z4512 u100 100),Z525,Z525⟩,⟨Z1393,(R Z5217 u86 86),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6767,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,Z7545,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4756 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),(R Z5444 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z971,(R (R Z4927 u78 78) u86 86),Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z5695 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7075,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4216 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5132 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2217 107),Z5855,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3031 57),Z7308,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4628,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1566,(R (R Z5256 u86 86) u100 100),Z1566,Z1566⟩,⟨Z2411,Z6803,Z2411,Z2411⟩,⟨Z3441,(R Z7641 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z771,(R Z4777 u86 86),Z771,Z771⟩,⟨Z1822,Z5471,Z1822,Z1822⟩,⟨Z2623,Z6906,Z2623,Z2623⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4824 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1842,Z5505,Z1842,Z1842⟩,⟨Z2669,Z6940,Z2669,Z2669⟩⟩,⟨⟨Z267,Z4008,Z267,Z267⟩,⟨Z997,(R Z5031 u78 78),Z997,Z997⟩,⟨Z2054,Z5740,Z2054,Z2054⟩,⟨Z2858,Z7158,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5168,Z1235,Z1235⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨(R Z597 u92 92),Z4695,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1659,(R Z5289 u86 86),Z1659,Z1659⟩,⟨Z2451,Z6833,Z2451,Z2451⟩,⟨Z3503,(R Z7806 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4878,Z906,Z906⟩,⟨Z1919,(R Z5584 u93 93),Z1919,Z1919⟩,⟨Z2685,(R Z7014 u116 116),Z2685,Z2685⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4056 u78 78) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5065 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),Z5780,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z7197,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u90 90),(R Z4484 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1378,Z5187,Z1378,Z1378⟩,⟨(R u107 Z2269 107),Z6749,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,Z7506,Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R Z4734 u78 78) u86 86),Z663,Z663⟩,⟨Z1726,(R Z5308 u86 86),Z1726,Z1726⟩,⟨(R Z2505 u128 128),Z6868,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4901,Z947,Z947⟩,⟨(R Z1973 u118 118),(R Z5671 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7054,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4171,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5099,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5839,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4541,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5221 u86 86),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2332,Z6773,Z2332,Z2332⟩,⟨Z3382,(R Z7562 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),Z4762,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R Z5451 u100 100),Z1765,Z1765⟩,⟨(R u54 Z2573 54),Z6892,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3609⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R u28 Z975 28),(R (R Z4935 u78 78) u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2010 71),(R Z5699 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2827,(R Z7080 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z363 71),(R Z4236 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5136 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2223 107),Z5859,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7326,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z564,Z4648,Z564,Z564⟩,⟨(R Z1577 u32 32),(R Z5261 u86 86),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2428 107),Z6807,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,Z7678,Z3451,Z3451⟩⟩,⟨⟨(R Z784 u32 32),(R Z4781 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1826,Z5486,Z1826,Z1826⟩,⟨Z2637,Z6913,Z2637,Z2637⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38383 ok38383)
