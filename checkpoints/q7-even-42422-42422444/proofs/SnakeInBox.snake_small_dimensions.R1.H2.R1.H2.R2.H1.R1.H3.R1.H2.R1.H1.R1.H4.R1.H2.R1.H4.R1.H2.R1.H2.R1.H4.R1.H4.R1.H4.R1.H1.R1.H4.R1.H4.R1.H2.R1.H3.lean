import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s38840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 983112) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1130504672680280102) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941681) (lf 7231979443291280621590) (lf 1941681) (lf 1941681))) (node (node (lf 81000833945388945089052676) (lf 7822338305145354944536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128654404575394) (lf 1053954471044661324) (lf 128654404575394) (lf 128654404575394)) (node (lf 5436465223) (lf 1103512763743715396) (lf 5436465223) (lf 5436465223)) (node (lf 140204310388959) (lf 7305739408983605051434) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117110136316053) (lf 123156845821996) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 1130525561388253192) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 7674593206973476683784) (lf 15101255893) (lf 15101255893)) (lf 3440925)) (node (node (lf 14698127515) (lf 9371783759039157452854) (lf 14698127515) (lf 14698127515)) (node (lf 105016045559963) (lf 1130517865746268182) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321377) (lf 7453232280287582666764) (lf 15101321377) (lf 15101321377)) (lf 3162443))) (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 128657088397396) (lf 11611185285) (lf 11611185285)) (node (lf 1477220814650114056) (lf 1130504672948715562) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056439) (lf 7453313352777456877594) (lf 2056439) (lf 2056439))) (node (node (lf 9961593105863934033926) (lf 98966515908636) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 95119232770189) (lf 117655798071382) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 1103503968455868496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227907) (lf 7674701319752812838968) (lf 3227907) (lf 3227907))) (node (node (lf 10256777027746147745798) (lf 1008900882584829996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 1103489670241091596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 7674701293364533772296) (lf 121510733373595) (lf 121510733373595)) (lf 3309867)) (node (node (lf 1279039888305586188) (lf 9371909859828724056118) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 1103492969715548186) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542276) (lf 7010438369321756573716) (lf 195719848542276) (lf 195719848542276)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 17046683659) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 15033221216) (lf 1368229) (lf 1368229)) (node (lf 128657491853515) (lf 1103492971191943216) (lf 128657491853515) (lf 128657491853515)) (node (lf 8121147447) (lf 7674728328156437577760) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 10469818396) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 1144042956669255786) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 5534689829625983565832) (lf 14430134467) (lf 14430134467)) (node (lf 3178765) (lf 8781541999571487998020) (lf 3178765) (lf 3178765))) (node (node (lf 31338296188951) (lf 123157382692916) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015777091751) (lf 1130496974890811412) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 6789068428839538032652) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 8117414157133615890572) (lf 128655343566906) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 1103490771094913056) (lf 5033730115) (lf 5033730115)) (node (lf 1630361895557480490) (lf 7453232284685629177876) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3277151))) (node (node (node (lf 9739988966106397196292) (lf 837753101628162072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515657) (lf 116556286296136) (lf 1515657) (lf 1515657)) (node (lf 121509793849485) (lf 1103512762938409016) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056379) (lf 6789194543922755797030) (lf 2056379) (lf 2056379))) (node (node (lf 46731190542357) (lf 1053928082765594652) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 1130496974085505032) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 6272586614173472079880) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 10805780629) (lf 1008905280631341108) (lf 10805780629) (lf 10805780629)) (node (lf 1405154423445291032) (lf 1103473178237517846) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 140202833862875) (lf 7674521151578461880332) (lf 140202833862875) (lf 140202833862875)) (lf 3277119)) (node (node (lf 1297089471455658000) (lf 9371927876426256826426) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 46734412161093) (lf 1130504672546062372) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 7010483406417541988374) (lf 1957999) (lf 1957999)) (lf 3391851)))) (node (node (node (node (lf 286727) (lf 3506553) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 119860458373196) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1130511269750145062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7674728322658879438870) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 954846691940007960) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 981901275053113428) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1103496271203270726) (lf 6375989323) (lf 6375989323)) (node (lf 1148555360443678942) (lf 7305793452179133595690) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117110136283269) (lf 11543707692) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869908) (lf 1130488178260787212) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15034138836) (lf 7305676339897124077576) (lf 15034138836) (lf 15034138836)) (lf 3211553)) (node (node (lf 14698111123) (lf 117659958689846) (lf 14698111123) (lf 14698111123)) (node (lf 105015911276715) (lf 1130534358420930582) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101206689) (lf 6789194529629104635916) (lf 15101206689) (lf 15101206689)) (lf 3375437))) (node (node (node (lf 1409359877) (lf 589835) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 123159664394326) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 1103490771766001706) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 7674755346455666966554) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 8633895967397272535068) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511117) (lf 119854821310554) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 1103512765488545886) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 8781532985775163473976) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 100067638165556) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424645268) (lf 1130514566540247052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675162) (lf 8191237149027105013768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522861)) (node (node (lf 103914386186381) (lf 100063612010550) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705591) (lf 1130534358689366042) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848296484) (lf 6789095454835348815892) (lf 195719848296484) (lf 195719848296484)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 8043483061248158040088) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 835684) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 1130525564072607792) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7010510435711887654948) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 85769960620060) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 1130484879457419272) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7010429355525432049672) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 8191291226307494019142) (lf 3293453) (lf 3293453))) (node (node (lf 31337759285257) (lf 12080578612) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 1130504671472320532) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (lf 3178809)) (node (node (lf 1826977) (lf 102262635036730) (lf 1826977) (lf 1826977)) (node (lf 14161584323) (lf 1130517866417356832) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 8781442893991406600212) (lf 131407411765419) (lf 131407411765419)) (lf 3375461))) (node (node (node (lf 9740205143287027277830) (lf 117657945423896) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827026571307) (lf 123153356161096) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 1103490773108179006) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007277) (lf 7453313359374526644262) (lf 2007277) (lf 2007277))) (node (node (lf 83417800140907063963435012) (lf 100067101294636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 1130504670667014152) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 7010483398720960593928) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293463)) (node (node (lf 12416458905) (lf 1053941275965571124) (lf 12416458905) (lf 12416458905)) (node (lf 12416639157) (lf 1130500273559961622) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 7231817308207136849932) (lf 17114603743) (lf 17114603743)) (lf 3195205)) (node (node (lf 15100813465) (lf 1053944574500454458) (lf 15100813465) (lf 15100813465)) (node (lf 55531042086981) (lf 1103490771363348516) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324303) (lf 6493992586751244533782) (lf 69826438324303) (lf 69826438324303)) (lf 3539307)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 128656551526476) (lf 55528894275619) (lf 55528894275619)) (node (lf 14362927298) (lf 1103496269055787046) (lf 14362927298) (lf 14362927298)) (node (lf 811059) (lf 6789122479731647971354) (lf 811059) (lf 811059))) (node (node (lf 112161729912964) (lf 981868289704280088) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055082509) (lf 1053958869091172436) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1103512763877933126) (lf 7449862223) (lf 7449862223)) (node (lf 9408965512754617893054) (lf 7231952435987167510576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822230218758660702340) (lf 7896161321232462676012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447603) (lf 1130494775330652172) (lf 103916265447603) (lf 103916265447603)) (node (lf 15034138776) (lf 7674638242969750470664) (lf 15034138776) (lf 15034138776)) (lf 3162407)) (node (node (lf 1286173) (lf 12214648886) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 1130496975293464602) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 7453313345080875483148) (lf 7181475939) (lf 7181475939)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 15033171975) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 14362280022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 1130525563669954602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7010591498306157215776) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 837755300651417628) (lf 3288604689) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 123153356193888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 5903588682303826657288) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 7453367415764194721854) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 1130534357749841932) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305051) (lf 8191291192222633558024) (lf 15101305051) (lf 15101305051)) (lf 3260721)) (node (node (lf 103914654638221) (lf 12482838586) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732696719070832541742) (lf 1130496975696117792) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 13208400242012121219142) (lf 6125039689778361270292) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490135))) (node (node (node (lf 73735) (lf 774702706844860440) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 15704342630) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104516) (lf 1130507972423172152) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114783927) (lf 7010591500505180471332) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 8043744272225569259548) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1130488177992351752) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 5903633718300100444168) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 88520954929301) (lf 8633995059783214399540) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 1103496267847827476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 6051207673089068548108) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 1564823) (lf 9371900854828492554298) (lf 1564823) (lf 1564823)) (node (lf 15235342531) (lf 1130534359092019232) (lf 15235342531) (lf 15235342531)) (node (lf 9224435015574619766954) (lf 7231979442191768993812) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506533))) (node (node (node (lf 221195) (lf 10201382936) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 139646433427528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1130517868430622782) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941693) (lf 7231979452087373643814) (lf 1941693) (lf 1941693))) (node (node (lf 117108257235091) (lf 102266124582956) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 1130511267736879112) (lf 12550840499) (lf 12550840499)) (node (lf 14430134471) (lf 6272631650169745866760) (lf 14430134471) (lf 14430134471)) (lf 3162395)) (node (node (lf 32437539397651) (lf 102266795671606) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717040857240) (lf 1130507970141470742) (lf 101717040857240) (lf 101717040857240)) (node (lf 17114587351) (lf 6789122472035066576908) (lf 17114587351) (lf 17114587351)) (lf 3211591)) (node (node (lf 2617548835) (lf 13690830920) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1103503965503078436) (lf 117111747289221) (lf 117111747289221)) (node (lf 17047609578) (lf 7674584207470803320854) (lf 17047609578) (lf 17047609578)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 119860995244116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1130534359494672422) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 7453205266386399789082) (lf 2056437) (lf 2056437))) (node (node (lf 139271) (lf 1143997876692516888) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 9371927891819419615318) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388905489) (lf 1103503968053215306) (lf 44535388905489) (lf 44535388905489)) (node (lf 3162371) (lf 7674728336952530599984) (lf 3162371) (lf 3162371))) (node (node (lf 47830433718291) (lf 8265105209906579554348) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995733) (lf 1130500272888872972) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224275530) (lf 7674674271766769500168) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309863)) (node (node (lf 18143888187405) (lf 918834387595395126) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 1103489671180615706) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 8781532961585907662860) (lf 15772442819) (lf 15772442819)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 15704342535) (lf 4630814725) (lf 4630814725)) (node (lf 12215181474) (lf 14630568026) (lf 12215181474) (lf 12215181474)) (node (lf 129207314784459) (lf 1130507971886301232) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023543) (lf 7674674284960909033504) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 1144042956669141092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 6789032397843495747592) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 7674737351848366751806) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 112162266251316) (lf 18143619768341) (lf 18143619768341)) (node (lf 93696104730989123407855638) (lf 1130491477332590612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 6051198665889813790732) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 8117288054694580748428) (lf 119859250413626) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325175) (lf 1130504672277626912) (lf 17114325175) (lf 17114325175)) (node (lf 61030076604459) (lf 7305631310497920057364) (lf 61030076604459) (lf 61030076604459)) (lf 3473755))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 139653681234026) (lf 1351817) (lf 1351817)) (node (lf 114912724082885) (lf 1130514569493037112) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161144) (lf 7305793448880598712356) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 15944596496403) (lf 9371927859933582409756) (lf 15944596496403) (lf 15944596496403)) (node (lf 167129056116752) (lf 1130493675550572552) (lf 167129056116752) (lf 167129056116752)) (node (lf 14832804037) (lf 7231799291609604079624) (lf 14832804037) (lf 14832804037)) (lf 3391763)) (node (node (lf 10805780631) (lf 963869284357554228) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813337) (lf 1103469879702585366) (lf 31339772813337) (lf 31339772813337)) (node (lf 12913288357932669026382) (lf 6789077436038792790028) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3522875)) (node (node (lf 1318945) (lf 9371909862027747311674) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1130496975964553252) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 8781559987581718446100) (lf 15906726061) (lf 15906726061)) (lf 3424615))) (node (node (node (lf 42333143965709) (lf 918817891968155672) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204227498147) (lf 981896877006602316) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132620) (lf 1103492972534120516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735135) (lf 7674737338654227218470) (lf 8523735135) (lf 8523735135))) (node (node (lf 99516339658901) (lf 112161729380396) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 1130514566271811592) (lf 12282388643) (lf 12282388643)) (node (lf 16577650887) (lf 7674584199774221926408) (lf 16577650887) (lf 16577650887)) (lf 3293467)) (node (node (lf 10404368996933625331722) (lf 837769592960401462) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1414164371814629402) (lf 1130512368188047382) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338081) (lf 7453205258689818394636) (lf 6510338081) (lf 6510338081)) (lf 3342663)) (node (node (lf 11208532131) (lf 15033172040) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 1130496976098770982) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958097) (lf 7010591492808599076886) (lf 1958097) (lf 1958097)) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 17046683720) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1103486373450989606) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906513073) (lf 7305766419586253045782) (lf 15906513073) (lf 15906513073))) (node (node (lf 81000834017446539126980612) (lf 7896125281440327368728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128655344107691) (lf 1144026463994839116) (lf 128655344107691) (lf 128655344107691)) (node (lf 6376005711) (lf 1130534361507938372) (lf 6376005711) (lf 6376005711)) (node (lf 140204310388927) (lf 7674674290458467172394) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516339626117) (lf 11543543852) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638579237) (lf 1103512759717183496) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150809) (lf 6494019600652427411464) (lf 14430150809) (lf 14430150809)) (lf 3490077)) (node (node (lf 102814874558611) (lf 12214403126) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399648939) (lf 1103503964563554326) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305041) (lf 7231889365801174908940) (lf 15101305041) (lf 15101305041)) (lf 3195211))) (node (node (node (lf 106663500726404) (lf 12214255627) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148056197) (lf 14228062292) (lf 12148056197) (lf 12148056197)) (node (lf 1477224663142154248) (lf 1130507971483648042) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2023651) (lf 7674674281662374150170) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 810733702887145500) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 1144031961552830550) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206733) (lf 1130525566220091472) (lf 15101206733) (lf 15101206733)) (node (lf 3252619) (lf 7305793459875714990136) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044238889312262) (lf 94566053871660) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759956) (lf 1130511268005314572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066955) (lf 8781505937789120135176) (lf 122610245066955) (lf 122610245066955)) (lf 3375405)) (node (node (lf 88521223397517) (lf 8265123229802647207990) (lf 88521223397517) (lf 88521223397517)) (node (lf 851282596235411612) (lf 1130514567479771162) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 195719848542244) (lf 7305586274501646270484) (lf 195719848542244) (lf 195719848542244)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 8053653511) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 128657893703776) (lf 12416589991) (lf 12416589991)) (node (lf 1053962173263995074) (lf 1130514568956166192) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523800679) (lf 7674737335355692335136) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 128653330300956) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 1103458883646619656) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 5682263782215928414216) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 8191291225207982391364) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301641) (lf 12080414772) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 1103478675661520916) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832738461) (lf 7010429357724455305228) (lf 14832738461) (lf 14832738461)) (lf 3408183)) (node (node (lf 1319067) (lf 12483231802) (lf 1319067) (lf 1319067)) (node (lf 5033746499) (lf 1130512368859136032) (lf 5033746499) (lf 5033746499)) (node (lf 130307900137643) (lf 6494019607249497178132) (lf 130307900137643) (lf 130307900137643)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 10201137176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 1144030862041055304) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871693) (lf 1130534360702631992) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056429) (lf 7010591501604692099110) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 98967589650476) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 1103478674856214536) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470535) (lf 6789095448238279049224) (lf 52232641470535) (lf 52232641470535)) (lf 3211543)) (node (node (lf 10268876937) (lf 9371954894725486215220) (lf 10268876937) (lf 10268876937)) (node (lf 11511308765289750364184) (lf 1130494776001740822) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101321435) (lf 6125012663782550487052) (lf 15101321435) (lf 15101321435)) (lf 3309887)) (node (node (lf 1297089471455625232) (lf 1008908579166224442) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55530505183301) (lf 1130507971080994852) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 7231844335302459260950) (lf 69826438324327) (lf 69826438324327)) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 123158993305676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1103490771497566246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 7674737329858134196246) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 9371900836136794882072) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 1008922871475208276) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1130517868967493702) (lf 7449731147) (lf 7449731147)) (node (lf 1148555360443678910) (lf 7674728333653995716650) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6641530511650192507012) (lf 139649520484396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363446580124630417428) (lf 1130491476795719692) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123159665344664) (lf 7674611221371986198536) (lf 123159665344664) (lf 123159665344664)) (lf 3244321)) (node (node (lf 14698373275) (lf 119858981978166) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 1130491477735243802) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714698912) (lf 7674638245168773726220) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 13690830859) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 14362116182) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 1130512369530224682) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 6789149504627947126816) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 819740902141902876) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 1144034160576086106) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1130534363252768862) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 7674737348549831868472) (lf 3326211) (lf 3326211))) (node (node (lf 14429659287) (lf 7896026217641687826484) (lf 14429659287) (lf 14429659287)) (node (lf 1499191) (lf 1103496267310956556) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 8781532959386884407304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178801)) (node (node (lf 88521223348365) (lf 100063612026934) (lf 88521223348365) (lf 88521223348365)) (node (lf 1432179320012849198) (lf 1103472079396962336) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 61029808365607) (lf 7010456383720266088468) (lf 61029808365607) (lf 61029808365607)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 702645112806801432) (lf 13221666949) (lf 13221666949)) (node (lf 1515687) (lf 15704342628) (lf 1515687) (lf 1515687)) (node (lf 44535388921869) (lf 1103512762401538096) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7305676355290286866468) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 918820093944234012) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1103464381204840456) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 7231790284410349322248) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 8191291228506517274698) (lf 3326221) (lf 3326221))) (node (node (lf 31338296188937) (lf 139650057355316) (lf 31338296188937) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 1130507970007253012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 7674512144379207122956) (lf 69825498701915) (lf 69825498701915)) (lf 3277113)) (node (node (lf 1269911) (lf 918836586618650682) (lf 1269911) (lf 1269911)) (node (lf 15235326147) (lf 1103503965234642976) (lf 15235326147) (lf 15235326147)) (node (lf 9224444023324234498250) (lf 7010591491709087449108) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3391845))) (node (node (node (lf 10268778629) (lf 119856968712216) (lf 10268778629) (lf 10268778629)) (node (lf 58827831877675) (lf 8053882952) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 1130512370872401982) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007261) (lf 7674674288259443916838) (lf 2007261) (lf 2007261))) (node (node (lf 83418980732527781374738436) (lf 7896026213243641315372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 1103486371437723656) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419007622332438) (lf 7231844327605877866504) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326231)) (node (node (lf 12416393353) (lf 98964100399156) (lf 12416393353) (lf 12416393353)) (node (lf 101717107974297) (lf 1103483073842315286) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202699612375) (lf 7305604284502109274124) (lf 140202699612375) (lf 140202699612375)) (lf 3227973)) (node (node (lf 123705863938201) (lf 1053944575440011322) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926090784102505085681668) (lf 1130512369127571492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826438291535) (lf 6789140491931134230550) (lf 69826438291535) (lf 69826438291535)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 13691191372) (lf 55528894341157) (lf 55528894341157)) (node (lf 1753287) (lf 1130517866820010022) (lf 1753287) (lf 1753287)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 112161730035853) (lf 83570937593880) (lf 112161730035853) (lf 112161730035853)) (node (lf 1351106279510458404) (lf 1144030862041350228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1130534361642156102) (lf 1712209) (lf 1712209)) (node (lf 1040505) (lf 7674674293757002055728) (lf 1040505) (lf 1040505))) (node (node (lf 7822230220957683957892) (lf 8043735273822407524396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 1103475376589717516) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034122392) (lf 7010591485112017682440) (lf 15034122392) (lf 15034122392)) (lf 3211559)) (node (node (lf 18143888236565) (lf 128655075131446) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 1130500273828397082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6778806339) (lf 7674674273965792755724) (lf 6778806339) (lf 6778806339)) (lf 3539277))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 139652339056726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 1130534359763107882) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 7231952427191074488352) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 10469572636) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 1144037459110953056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 6051162634893771505672) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 7674728344649111994430) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 8264979113515059462196) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930775) (lf 1103464382010146836) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853205) (lf 5534689831825006821388) (lf 14832853205) (lf 14832853205)) (lf 3309873)) (node (node (lf 103914386137229) (lf 112162668904506) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325111) (lf 1103478676466827296) (lf 12819325111) (lf 12819325111)) (node (lf 13208400242012121219110) (lf 6789122476433113088020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359067))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (node (lf 1450149) (lf 983142) (lf 1450149) (lf 1450149)) (node (lf 1495239061920104460) (lf 1103489673193881656) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577650871) (lf 7305739405685070168100) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 8634040082585348653084) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 1103469878763061256) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681532436) (lf 6272568599774962565128) (lf 186922681532436) (lf 186922681532436)) (lf 3260687)) (node (node (lf 84122774184073) (lf 918833288083767348) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 1103512760522489876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451407) (lf 6124994649384040972300) (lf 69825364451407) (lf 69825364451407)) (lf 3440955)) (node (node (lf 1826967) (lf 8043744288718243676218) (lf 1826967) (lf 1826967)) (node (lf 14161633475) (lf 1103473179177041956) (lf 14161633475) (lf 14161633475)) (node (lf 9224444022773874507946) (lf 7453367392674450538516) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539301))) (node (node (node (lf 352267) (lf 128653061865496) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8265096220299510841420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 1130525565012131902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1810621) (lf 7305766428382346068006) (lf 1810621) (lf 1810621))) (node (node (lf 99516339626131) (lf 7822257251347178405932) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 1103490769484300296) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 6493992579054663139336) (lf 14430134423) (lf 14430134423)) (lf 3195163)) (node (node (lf 50031738724379) (lf 837769591081353270) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1103489670912180246) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 7010483400919983849484) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227975)) (node (node (lf 2885984291) (lf 14227767368) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 1130525563267301412) (lf 116561924366530) (lf 116561924366530)) (node (lf 1958125) (lf 6789149499130388987926) (lf 1958125) (lf 1958125)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 123159530176596) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 1103478677137915946) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 6789149501329412243482) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 94568469331996) (lf 385041) (lf 385041)) (node (lf 103915728511147) (lf 1008923972329013334) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 1130525565817438282) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 963864886311043116) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 1103483073171226636) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 8781478916191355863048) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162411)) (node (node (lf 1279039888305635348) (lf 954863184614424630) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107357) (lf 1130511268944838682) (lf 12685107357) (lf 12685107357)) (node (lf 15772442787) (lf 5903633724897170210836) (lf 15772442787) (lf 15772442787)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 983047) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 14630715482) (lf 11879637157) (lf 11879637157)) (node (lf 129207314768067) (lf 1103489672657010736) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523817079) (lf 7231979448788838760480) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 119857237147676) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 139646433427556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 7231754255613330292744) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 8781541996272953114686) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 116560312827956) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 1103472078591655956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305037) (lf 6124985642184786214924) (lf 15101305037) (lf 15101305037)) (lf 3473717)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139650796044470) (lf 1130507970812559392) (lf 139650796044470) (lf 139650796044470)) (node (lf 1630363545429098570) (lf 7453205263087864905748) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 819738703118647320) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416589961) (lf 17046683768) (lf 12416589961) (lf 12416589961)) (node (lf 130306155323595) (lf 1103496270263746616) (lf 130306155323595) (lf 130306155323595)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 29138736029715) (lf 85769960849436) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450157) (lf 1103473177297993736) (lf 1450157) (lf 1450157)) (node (lf 14832803989) (lf 7305586267904576503816) (lf 14832803989) (lf 14832803989)) (lf 3195157)) (node (node (lf 10268893321) (lf 981883682867068980) (lf 10268893321) (lf 10268893321)) (node (lf 66524279136309) (lf 1130491477466808342) (lf 66524279136309) (lf 66524279136309)) (node (lf 12913288357932668993614) (lf 7231799293808627335180) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3162431)) (node (node (lf 53328528777241) (lf 8265123232001670463546) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734143692867) (lf 1103478676735262756) (lf 46734143692867) (lf 46734143692867)) (node (lf 1941709) (lf 6272586621870053474326) (lf 1941709) (lf 1941709)) (lf 3457383))) (node (node (node (lf 42333143932933) (lf 954846689523990552) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 1008918473428697164) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 1103496271069052996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735103) (lf 6789194546121779052586) (lf 8523735103) (lf 8523735103))) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 1103496267042521096) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 6789149491433807593480) (lf 14430036119) (lf 14430036119)) (lf 3326235)) (node (node (lf 10404369013426366930954) (lf 837769593094619190) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1414164371814563866) (lf 1103492969447112726) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 7305649320498383061004) (lf 6510223393) (lf 6510223393)) (lf 3408201)) (node (node (lf 11476967587) (lf 819272) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1103478676869480486) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958065) (lf 7231952421693516349462) (lf 1958065) (lf 1958065)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 1130507971215212582) (lf 56630687948871) (lf 56630687948871)) (node (lf 1712305) (lf 7305793441184017317910) (lf 1712305) (lf 1712305))) (node (node (lf 95118293049477) (lf 918817894920978456) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944578930204834) (lf 963886876543598676) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449747535) (lf 1103492972668338246) (lf 7449747535) (lf 7449747535)) (node (lf 140204310257855) (lf 7231979454286396899370) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108525670533) (lf 11543560236) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 1130534357481406472) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255833) (lf 6789167505832317108232) (lf 15101255833) (lf 15101255833)) (lf 3522845)) (node (node (lf 120409073885339) (lf 112162400469046) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399648923) (lf 1130525562327777302) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304993) (lf 7305676342096147333132) (lf 15101304993) (lf 15101304993)) (lf 3260747))) (node (node (node (lf 1089541) (lf 12482723851) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 139652204838996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477224663142137864) (lf 1103489672254357546) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023635) (lf 7231979445490303877146) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511141) (lf 1053959968602800214) (lf 103915728511141) (lf 103915728511141)) (node (lf 15034097868) (lf 1103512764549021776) (lf 15034097868) (lf 15034097868)) (node (lf 3260675) (lf 7453367412465659838520) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044238822162438) (lf 94566053888044) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002839869819446395028) (lf 1103490769752735756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 7453367386077380771848) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)) (node (node (lf 86322065875085) (lf 9371927874227233570870) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1130517866014703642) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 7674521155976508391444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 1008923970718318603) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 15033368672) (lf 11879637129) (lf 11879637129)) (node (lf 128657491845314) (lf 1103496269726875696) (lf 128657491845314) (lf 128657491845314)) (node (lf 8523800663) (lf 7674755349754201849888) (lf 8523800663) (lf 8523800663))) (node (node (lf 82814444134824463330082835) (lf 10469965852) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 1130480481410842632) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 5903624711100845686792) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 12080431156) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 1130500273425743892) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265136760400524181660) (lf 7231790286609372577804) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424567)) (node (node (lf 1319063) (lf 139650460008506) (lf 1319063) (lf 1319063)) (node (lf 13356277955) (lf 1130514567882424352) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 6789167512429386874900) (lf 131407411962059) (lf 131407411962059)) (lf 3342687))) (node (node (node (lf 9740205138888510980100) (lf 112160387203096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 119854821228616) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1103489673596534846) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056413) (lf 7231952430489609371686) (lf 2056413) (lf 2056413))) (node (node (lf 46732801187861) (lf 8633886968994110799916) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 1130500272620437512) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 7453178234893030866952) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 12416393365) (lf 1053941275965554740) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262908952) (lf 1130496975025029142) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 140202833862871) (lf 6789095450437302304780) (lf 140202833862871) (lf 140202833862871)) (lf 3350935)) (node (node (lf 10805813401) (lf 9371954898024021098554) (lf 10805813401) (lf 10805813401)) (node (lf 55531042054213) (lf 1103489671851704356) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833871) (lf 6125057705276382412822) (lf 61030076833871) (lf 61030076833871)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 13691027532) (lf 1351717) (lf 1351717)) (node (lf 14362927298) (lf 1130512369261789222) (lf 14362927298) (lf 14362927298)) (node (lf 974899) (lf 7674755344256643710998) (lf 974899) (lf 974899))) (node (node (lf 94568470126724) (lf 8634040080386325397528) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941055131661) (lf 116556286427220) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1103503967784779846) (lf 6375989319) (lf 6375989319)) (node (lf 1148555360443547838) (lf 7674737340853250474026) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7822122132367603810436) (lf 954857684640268332) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387137825643986964) (lf 1103472078054785036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159665344664) (lf 7231916385199915925512) (lf 123159665344664) (lf 123159665344664)) (lf 3277089)) (node (node (lf 120409073868947) (lf 123157516910646) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 1130493676758532122) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 7231952416195958210572) (lf 1859683) (lf 1859683)) (lf 3440973))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 14362132566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1130514568553513002) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 6789194540624220913696) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (node (lf 103915460010125) (lf 1053962167626055770) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 7674755362948341383224) (lf 3350935) (lf 3350935))) (node (node (lf 118209782161559) (lf 8264961099116549947444) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772796967) (lf 1103503963892465676) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224362949183415074970) (lf 8191246156226359771144) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211569)) (node (node (lf 103914654638229) (lf 1144014369366786102) (lf 103914654638229) (lf 103914654638229)) (node (lf 1432213954964701230) (lf 1130493677161185312) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 56631493189671) (lf 7231817312605183361044) (lf 56631493189671) (lf 56631493189671)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 9371648634557661675544) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 983140) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 1130534360165761072) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7674611236765148987428) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 954848890963263516) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 1130485978969063432) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 7453151213295266594824) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 10330428900450345598996) (lf 1008905279020531764) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361651925158) (lf 1103489670777962516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 8191020978444014092300) (lf 69825498701911) (lf 69825498701911)) (lf 3309881)) (node (node (lf 1564827) (lf 8634031091878768312378) (lf 1564827) (lf 1564827)) (node (lf 13624729795) (lf 1130525562998865952) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498218) (lf 7305739396888977145876) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424613))) (node (node (node (lf 10201669764) (lf 123155503644696) (lf 10201669764) (lf 10201669764)) (node (lf 58827831894059) (lf 139646433263688) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 1130514569895690302) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007229) (lf 8191183122324250886182) (lf 2007229) (lf 2007229))) (node (node (lf 86321931657363) (lf 819749698234925100) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840787) (lf 1130507969201946632) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248573974) (lf 7305631303900850290696) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3408153)) (node (node (lf 6789122479188201341064) (lf 1053941276905127988) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 1130504671606538262) (lf 12416639129) (lf 12416639129)) (node (lf 14967070935) (lf 7453178237092054122508) (lf 14967070935) (lf 14967070935)) (lf 3342661)) (node (node (lf 123156108116120) (lf 9371999934020294885434) (lf 123156108116120) (lf 123156108116120)) (node (lf 97926681115941660810297348) (lf 1130514568150859812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110621361574202983892762670) (lf 7010501420816051503126) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10200743947) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 139651667968076) (lf 55528357404677) (lf 55528357404677)) (node (lf 14362927298) (lf 1130525563401519142) (lf 14362927298) (lf 14362927298)) (node (lf 1666396739890462770) (lf 7231844337501482516506) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918828892453707908) (lf 83570937610264) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351104630041640972) (lf 8634058128869695373398) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750412361) (lf 1103496271471706186) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040481) (lf 7231979457584931782704) (lf 1040481) (lf 1040481))) (node (node (lf 7822230220957885309060) (lf 954857685848326188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 1130496974353940492) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 7231952413996934955016) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 18143888236557) (lf 12214796342) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 1130504671874973722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181492323) (lf 7231979437793722482700) (lf 7181492323) (lf 7181492323)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 819207) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 123159932829786) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1103483075587145776) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007253) (lf 7305739403486046912544) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 112160655638556) (lf 5436219409) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 8053899364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 6272523563778688778248) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 8191237178713918963774) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198226) (lf 837768494790950964) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772698647) (lf 1130485979774369812) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 5682263784414951669772) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 121506572181645) (lf 116560715481146) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551866551) (lf 1130500274231050272) (lf 140200551866551) (lf 140200551866551)) (node (lf 13208400238163494748198) (lf 7010483405318030360596) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391835))) (node (node (node (lf 319495) (lf 810731503863889944) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 17046683750) (lf 12416491657) (lf 12416491657)) (node (lf 1495237412451287052) (lf 1103490772705525816) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139654554370230) (lf 8781478931584518651940) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 7748434236364146507923) (lf 963856090218020892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 1130491476527284232) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916741) (lf 6789077433839769534472) (lf 14295916741) (lf 14295916741)) (lf 3293455)) (node (node (lf 101715094462613) (lf 954862085102796852) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 1130534358286712852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418639) (lf 6272568601973985820684) (lf 69825364418639) (lf 69825364418639)) (lf 3473723)) (node (node (lf 1827007) (lf 8634040099078023069754) (lf 1827007) (lf 1827007)) (node (lf 15235375299) (lf 1130494776941264932) (lf 15235375299) (lf 15235375299)) (node (lf 1941739) (lf 7453376399873705295892) (lf 1941739) (lf 1941739)) (lf 3359079))) (node (node (node (lf 614411) (lf 10201530392) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 954875279242330188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 1130534361105285182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1126034063100707004) (lf 7305793449980110340134) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117110136283283) (lf 8043618180232095678508) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 1130512367248523272) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 7231862342004387381256) (lf 14967038151) (lf 14967038151)) (lf 3244315)) (node (node (lf 50031738707987) (lf 8043618185729653817398) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1130511268676403222) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 7231844329804901122060) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 2886000675) (lf 14362001480) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 1103512761596231716) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960209) (lf 6494019608349008805910) (lf 16040960209) (lf 16040960209)) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 12080021515) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 14227898452) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 1130500274902138922) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 6789167515727921758234) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 7895981168451274506268) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 117655798054998) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1103512764146368586) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195139) (lf 7231979461982978293816) (lf 3195139) (lf 3195139))) (node (node (lf 47832446984211) (lf 8634058105779951190060) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447573) (lf 1130504670935449612) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224209946) (lf 7231979435594699227144) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195179)) (node (node (lf 1279039888305635340) (lf 8265105215404137693238) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 1103490770692259866) (lf 12685058221) (lf 12685058221)) (node (lf 128658095751330) (lf 6272568606372032331796) (lf 128658095751330) (lf 128658095751330)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 983051) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 139652607492186) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 1103490772168654896) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 128650914381926) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 7453115184498247565320) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 8781587032269226901566) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301653) (lf 117659824472116) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091763) (lf 1130493676355878932) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101304989) (lf 6272559594774731063308) (lf 15101304989) (lf 15101304989)) (lf 3506485)) (node (node (lf 8117414157133615939724) (lf 12483067962) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 1103489671583268896) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098538) (lf 6493992585651732906004) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539291))) (node (node (node (lf 40133852209157) (lf 9371765728147973521432) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515697) (lf 981896874993221704) (lf 1515697) (lf 1515697)) (node (lf 114912724082829) (lf 1103503966845255736) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056427) (lf 7674737337554715590692) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122323) (lf 1053928081826037788) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 1130494775062216712) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 7674521149379438624776) (lf 14295802005) (lf 14295802005)) (lf 3227925)) (node (node (lf 12416393367) (lf 1008905279289163828) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 1103472078725873686) (lf 66524279136281) (lf 66524279136281)) (node (lf 12913288357382577635406) (lf 7305586270103599759372) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3211583)) (node (node (lf 1297054836503805968) (lf 8634058113476532584506) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55530236715075) (lf 1130500274499485732) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941677) (lf 6789095455934860443670) (lf 1941677) (lf 1941677)) (lf 3506535))) (node (node (node (lf 42334217805837) (lf 1008889885857742872) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 112158239916108) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898083468) (lf 1103503967650562116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523604031) (lf 7305703380186586021930) (lf 8523604031) (lf 8523604031))) (node (node (lf 99516071190661) (lf 117659287601196) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 1130517864806744072) (lf 12550824099) (lf 12550824099)) (node (lf 16577650839) (lf 7231871349203642138632) (lf 16577650839) (lf 16577650839)) (lf 3375389)) (node (node (lf 10404369013426299748362) (lf 8633913996089433210934) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1414162721943142426) (lf 1130514567211335702) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212113) (lf 7674584201973245181964) (lf 123710025212113) (lf 123710025212113)) (lf 3457353)) (node (node (lf 12013838499) (lf 835656) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 1130500274633703462) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040730801) (lf 7453313350578433622038) (lf 16040730801) (lf 16040730801)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 117661435084876) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1103489671985922086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857723101360) (lf 7453367393773962166294) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 112710479093893) (lf 954846690597830680) (lf 112710479093893) (lf 112710479093893)) (node (lf 128655344099490) (lf 9371909876321398472788) (lf 128655344099490) (lf 128655344099490)) (node (lf 5302214727) (lf 1130514570432561222) (lf 5302214727) (lf 5302214727)) (node (lf 140203773386943) (lf 8781505956480817807402) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136348821) (lf 128654404042796) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869924) (lf 1130485979237498892) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15101239449) (lf 7231889363602151653384) (lf 15101239449) (lf 15101239449)) (lf 3178785)) (node (node (lf 12550627475) (lf 116560447045686) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 1103512760656707606) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890896033) (lf 7674611223571009454092) (lf 123709890896033) (lf 123709890896033)) (lf 3342667))) (node (node (node (lf 872488965) (lf 589831) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1130511270018580522) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 7453376403172240179226) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 8043600157037493141532) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 1144031961552978006) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130534362313244752) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7674728341350577111096) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 1144008871808794668) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 1130512367516958732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 7674728314962298044424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457325)) (node (node (lf 103914386186389) (lf 1053942375477182518) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148527) (lf 1130525562596212762) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 6125012668180596998164) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (node (lf 1450151) (lf 139653010145376) (lf 1450151) (lf 1450151)) (node (lf 1679437) (lf 1103503966308384816) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 6789149506826970382372) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 1103463281693196296) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 6789068426640514777096) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 8191264204709729747014) (lf 3260685) (lf 3260685))) (node (node (lf 31338296188949) (lf 128654940913716) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015642742935) (lf 1103483073708097556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 1564833) (lf 981886979388538938) (lf 1564833) (lf 1564833)) (node (lf 13624713411) (lf 1103496268653133856) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 7453277320681902964756) (lf 131407411962027) (lf 131407411962027)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 116558433779736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 32438747504683) (lf 1144034160575987784) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323589) (lf 1130511271360757822) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056381) (lf 7305739406784581795878) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122309) (lf 810742498980167724) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 1103483072902791176) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 6789122469836043321352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277079)) (node (node (lf 10805780617) (lf 98964100382772) (lf 10805780617) (lf 10805780617)) (node (lf 1405189058262892568) (lf 1103478675795738646) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 15101321431) (lf 7010456379322219577356) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 15100813469) (lf 102262635266106) (lf 15100813469) (lf 15100813469)) (node (lf 55530236715013) (lf 1130511269615927332) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076833839) (lf 6272631657866327261206) (lf 61030076833839) (lf 61030076833839)) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 13691043916) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630402) (lf 1130514568285077542) (lf 1630402) (lf 1630402)) (node (lf 811091) (lf 6125039693076896153626) (lf 811091) (lf 811091))) (node (node (lf 112160656171140) (lf 963853891194765336) (lf 112160656171140) (lf 112160656171140)) (node (lf 24741897609229) (lf 116556286443604) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1130525565549002822) (lf 7449731143) (lf 7449731143)) (node (lf 1148555359906676926) (lf 7010591507102250238000) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7822230220957885309074) (lf 918828890037256236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387139475112755220) (lf 1130493675819008012) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14363033752) (lf 7305703361494888349704) (lf 14363033752) (lf 14363033752)) (lf 3195173)) (node (node (lf 981886983818403986) (lf 12214632502) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 1130494776270176282) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 7305739392490930634764) (lf 6913040483) (lf 6913040483)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 128657222615126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1130517867088445482) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7305703374689027883040) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 8633913981795782049820) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 9371999951612480929882) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 5682227753418909384712) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 7305793463174249873470) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 819754096281436212) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796951) (lf 1130525561656688652) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 7674755336560062316552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244337)) (node (node (lf 121506840682645) (lf 1144014369366933558) (lf 121506840682645) (lf 121506840682645)) (node (lf 1432213954964668462) (lf 1130494776672829472) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 94568200896536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 17046683748) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 1103486374658949176) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783959) (lf 7674638258362913259556) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 9371900838335818137628) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1103466580228128776) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 7674512142180183867400) (lf 186922681647124) (lf 186922681647124)) (lf 3211535)) (node (node (lf 10330428900450345598984) (lf 98964100153396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361651925142) (lf 1103490770289606676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938767) (lf 8781316788803793485836) (lf 52232909938767) (lf 52232909938767)) (lf 3359035)) (node (node (lf 1826971) (lf 954865383637680186) (lf 1826971) (lf 1826971)) (node (lf 14161600707) (lf 1103512761327796256) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234301610) (lf 7674674278363839266836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457381))) (node (node (node (lf 106507) (lf 10201366552) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 128650914381896) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793800333) (lf 1103496270666399806) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941725) (lf 8781478932684030279718) (lf 1941725) (lf 1941725))) (node (node (lf 99516071190675) (lf 9371765739143089799212) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 1103489669972656136) (lf 12282405043) (lf 12282405043)) (node (lf 14967038163) (lf 7674566185375712411656) (lf 14967038163) (lf 14967038163)) (lf 3490073)) (node (node (lf 1269787) (lf 1144013269855305780) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1103486372377247766) (lf 12416622745) (lf 12416622745)) (node (lf 17114587355) (lf 6125039685380314759180) (lf 17114587355) (lf 17114587355)) (lf 3162439)) (node (node (lf 1335331) (lf 1144016568390189114) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1103496268921569316) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114718443) (lf 7231862349700968775702) (lf 17114718443) (lf 17114718443)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 117661971955796) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 1103512761730449446) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 1053925883742339096) (lf 139275) (lf 139275)) (node (lf 1351106279510409228) (lf 981902374564741206) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750395977) (lf 1130517869235929162) (lf 53331750395977) (lf 53331750395977)) (node (lf 991329) (lf 7305793455477668479024) (lf 991329) (lf 991329))) (node (node (lf 1237015) (lf 954857687056285740) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 1103478675124649996) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909840411) (lf 7305739390291907379208) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 15944730714125) (lf 139650191573046) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 1130507970409906202) (lf 12685107381) (lf 12685107381)) (node (lf 6913024035) (lf 7453367388276404027404) (lf 6913024035) (lf 6913024035)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 819211) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 14630551642) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 1130504673351368752) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007221) (lf 7453313356075991760928) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 128650914381924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867)) (node (lf 3211529) (lf 8781532989073698357310) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 12080185396) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1103469879568367636) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 5903624713299868942348) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 6936696433977169445004) (lf 117660227125306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 1103483074513403936) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 7231844334202947633172) (lf 1925227) (lf 1925227)) (lf 3440987))) (node (node (node (lf 581639) (lf 6863008534118911098904) (lf 581639) (lf 581639)) (node (lf 1515685) (lf 15704457322) (lf 1515685) (lf 1515685)) (node (lf 1495239061920055308) (lf 1130512370469748792) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147449) (lf 7231979450987862016036) (lf 8121147449) (lf 8121147449))) (node (node (lf 1220629) (lf 981870488727535644) (lf 1220629) (lf 1220629)) (node (lf 167129056133136) (lf 1103472077786349576) (lf 167129056133136) (lf 167129056133136)) (node (lf 14295916693) (lf 7010438362724686807048) (lf 14295916693) (lf 14295916693)) (lf 3326223)) (node (node (lf 10268893333) (lf 8043744285419708792884) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1130488178931875862) (lf 1515577) (lf 1515577)) (node (lf 12913153249393756520526) (lf 6493929530858903093260) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506491)) (node (node (lf 999903581619568790) (lf 963872582892437562) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8338874188302428700867) (lf 1103475378200330276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726093) (lf 7674755343157132083220) (lf 15906726093) (lf 15906726093)) (lf 3408231))) (node (node (node (lf 1155085) (lf 139648178307096) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 963882478497087564) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 1103490773510832196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089087) (lf 7674728331454972461094) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657349) (lf 11543314476) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550856883) (lf 1103492968507588616) (lf 12550856883) (lf 12550856883)) (node (lf 14967038103) (lf 7305649318299359805448) (lf 14967038103) (lf 14967038103)) (lf 3277083)) (node (node (lf 10404224881745549475850) (lf 8264979114614571089974) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1414164371814629418) (lf 1103490770423824406) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 7305631306099873546252) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 3422871587) (lf 14630469704) (lf 3422871587) (lf 3422871587)) (node (lf 112163408068740) (lf 1130534359360454692) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040960177) (lf 6789194535126662774806) (lf 16040960177) (lf 16040960177)) (lf 3473779)))) (node (node (node (node (lf 1597587) (lf 98964099989511) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 14227914836) (lf 12148121765) (lf 12148121765)) (node (lf 1477224663142154308) (lf 1103483075184492586) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007219) (lf 7305739400187512029210) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 774704905868115996) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 1053959967663243350) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502292496) (lf 1130534361910591562) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3219847) (lf 7305766438277950718008) (lf 3219847) (lf 3219847))) (node (node (lf 10256632912558071889926) (lf 981879284820557868) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996881045) (lf 1130507969470382092) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558295504352788506) (lf 7305766411889671651336) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244331)) (node (node (lf 1279038238836817932) (lf 963870383869182006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 1130512368456482842) (lf 12685058205) (lf 12685058205)) (node (lf 55531981545509) (lf 6789077440436839301140) (lf 55531981545509) (lf 55531981545509)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 15033204832) (lf 11208532105) (lf 11208532105)) (node (lf 128656552321218) (lf 1130512369932877872) (lf 128656552321218) (lf 128656552321218)) (node (lf 8121147479) (lf 7453367399271520305184) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 10469802012) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 139646433427558) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 7674476113383164837896) (lf 14698602707) (lf 14698602707)) (node (lf 3326217) (lf 8191246189211708604484) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 119858847760436) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 1130494775867523092) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 6493920523659648335884) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 8117414155484147122316) (lf 12483084346) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 1130511269347491872) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545428901930) (lf 6789149498030877360148) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3244383))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450121) (lf 112158239719496) (lf 1450121) (lf 1450121)) (node (lf 112713566560397) (lf 1130525564609478712) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 6789167522324991524902) (lf 2056411) (lf 2056411))) (node (node (lf 29139004497941) (lf 85769960865820) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1103475376321282056) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 5903651732698609958920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)) (node (node (lf 88520954912905) (lf 8634085131775761973300) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119897) (lf 1130493676490096662) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195735) (lf 7453160222693544607756) (lf 123710025195735) (lf 123710025195735)) (lf 3244351)) (node (node (lf 10625756950164750401552) (lf 981886981401952314) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55530505150531) (lf 1103483074781839396) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 6789122477532624715798) (lf 15906480301) (lf 15906480301)) (lf 3359083))) (node (node (node (lf 80999653353768227677749252) (lf 83569595187224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266125508770) (lf 1144026463994675276) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465227) (lf 1130525565414785092) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 7231952432688632627242) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108257235077) (lf 119858310889516) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 1103503963624030216) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 12550643867) (lf 837769594302578742) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559979) (lf 1103496267982045206) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321425) (lf 6789149493632830849036) (lf 15101321425) (lf 15101321425)) (lf 3490121)) (node (node (lf 15235063971) (lf 15704342600) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103483074916057126) (lf 1630279) (lf 1630279)) (node (lf 1941713) (lf 7674674279463350894614) (lf 1941713) (lf 1941713)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p38840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff43724fab81623d4a7d4cb5b170a02c424880089f4f1b947d2c7fd0da13e8e3698f05023d026612080989f431aa43994f9f800e1022004c2c30cbe19741698f530e56002402980570d362d945bc871b1e1e09cc2dc8b7c9f3b01c40398b9095fb02d40568afc9f3706ac7a74f95901a1b8204cc6670cc60d0c159824f03aa07440e681c71f1a01cc164809917ba2d7c5c68bad17e602c42488f771ea2050409f8be104922b627bbc191032602340218b3c8133093c1a18f8d059201cc0e381d103aa02645da8b691892124448e824d15c93d460298f76923b014c01580ab027e206603080a11ea21ad204cc24f06863e340f981c7039a0754333866305660a2c40c865f0cba026405880b5123a2f247af8bc490330b24039865b1f2a1cac34d86cd0e3609cc40c890b0bd202827cac2c905a93e360e381cd03a20754330865b183a2e445b28c3117620b0c03880bd00a6124405880a10da21a8c372834118420eec0a0832b023d1bde3f586f6923b0b24039865f0cba122c2dc891d04e61c7434f86cf014202c45c5851717992f9e5f38ad908322faa1a1c6610cba3e5a127c6670cc6198432e824f1f1a0d0c7ca82b31f2f08041434f958cc2196c1dd83430682318c0e38bd11f1a2fdc19583471712014c0a08f95023e1b8434d86b5048a2c1401580ab00c13e5605e81cd17510d06330865b06820eea1a1cc191f2a31347cb824f06860a7461982c500e60154330865b03aa32ac7a68f9981421b4435187151f213e5e7ca8c4d038e2f44330865b01562c140e883bb0c56188412d83509f2b3e345fb8c1903e2093c33386630cc2197416882b3050e00640e68ba900e23e547c980b1015a2f4477d8b049f2b3d340ea8caa9f270afc02a86610cb6028436886a307761c54195822c9f233d547c7c32b07753e361a1824f054230cc03982a7189a0af40ea8cab1e9a07445c48053038e2f440588f8b81421b3434d872b1f130a241694f699ed21c427abcf531e9a3d5a7c2c80d0e210d0e598824f1f06071c5e880a500de199c3318f8518660ae40ea81d1039a32ac5c48ba9032a0d0c09f8f888687014c7a6834301420b1411d8c189f1309445824f87901e1bca7c2cb31049e3e0c0e38bd1014a01bc14486610cbe197414c828717ee008401881cd1752065403f86c10d361bc40ea81d1088a32ac5c48c9f017a145c0bc4f838cce198c330865d056e3e0615d8f7f83f60a1a127c1c7049d3df6406876e9ef3120402b80a10d9a1b4434d86a30f2a1dcc24d8549080d22763798785901e1b3a127c24f18c622747b08c3300e62f440ea81d1039a32ac5c48ba91e9a05045aa80bd1ef2029405580b316622c14653803b0122111c22e8469193e320c28b83c102f210bc37b87eb0f093de605e805300e6198432f865d0cb60d0c050826704d227b40bb89dd0de2152c34d8f758e0e077a1a1c0bd00a63dd2127cf611866198432d81c717a23de462683bb06560d0c1a08b891832014c0fa82c5049e096c1168bf7160a1c4401580ab027e3dee34d86b500c13de67b08c33113a0a2c5fb828d166201145e88255160a3de40c8808c9ef3014405882bd00e607540e881cd19562e245d48f4d027e3dde05e80a11eeb1b3436786d10d361a7c35187070de61b940ef81790a9204827b9c22d1ee31b9c7b7c7eb0e2d3db608f80611ed71b847b4c80d0d693d9e3848f65901e1b6a44ec65f11fe227432d890a9ec7204c3f84f618cc219741414f5f88ba11027aec305006a086248cc6a90e31227633386650cbe1974314862103aa07440e681c719562ea45e885510a96145c5aa8c9f1e1e110427f889d123206f422e858a9eb73c3c27f47e190221f827acc71901421aa436a4f57839232aa7aac1f504593d4e16980a10e563d4640686cc96ab06440c9819516aa2cc47a7c04301193d3632f865d091a12246498f0f193d3d2e2a3858a8e8f197432d85f08d671acc3a34f3d9e7a1d3a101c203040a18ca7a4c12d06a13d1e0b9819a9e8b0c247a1c8010e6f204439b4f3f8c6e3cfa7a0c6490806139a79fc2ef06451d0640987409e7b204c39a4f3b8c6a0bc408083229e7312ac267433982360ce23fac7f50c291ece38087a3900a1e8a377c7b310261bf2358c6b10ddd3cde3dd87c70ead3cd63cf8f3390261eca798c17306f91abe27384290f5e146435787b69e5f146c796c6150f6e20143fa4f2b89ce1e7c3d5c8130f553ca6330838f07220bf41404f2786121cf435887a7099d3c963808739900a1ce2791c4ad0a353c862f986749e3f007400f859c9e3b175c29a843908e53c6e25484cc9e33005c00f83f49e2f3c2c78ac1fb05013c4e29d81ec9e230f3421e4f0f879a1112786c2d50e22203439543938cc20e641c94f0b8cc20e4a3adc80d0eb53c260af806c9e0f1dd4782c7eb0dcd3c0e1cb82f1064107f60fe81ff0c653c060b485129dff14ec23c4efd88fe127a77dc16700d93be60b0851282a3054477bc0c702193bd629d847c9de7242c1cc89c49de324241cc89c29ddf20343ca4eed8afa19d2775caf90a2e2c02773c3c71dcd3ba61e2840e9dcf116421e4ee58bbe18a430e8ee38a860e8433a4ee18a8619d276fc20104fd3b7640087cb90221f2a76dc53b0ce93b66214851e9daf12ec25e80229dab080411c4ed38a923b4625685189d9f125c766c403083d) (ReplayFast.packedGroup 6 0x2f123a8c8110ea140c602880ab03ba047c817cfad0e1540b60a28b5aa0570b847a250298f3a1d9436550278e4240963e186c89fbb0a9c7ee50238e420054810c7c30d4d1ed640887b490072014401501f8daa028280ecb9703962dc23d0c8110f41406e1708308a0330b841bc50178be231d280ac2871845400e32e86612005404e32e8906a02309041595003a0062702807c0550cba19847aa822d1f522e42801c65b0cba400c32e8992a01b128c303500b848e3fd2804c2e1060d401e636848b18e940160fd8284a0070ea452c500180763ffe09b806c9ff7197c3308ffa9ffb197c330802700522c7c5a58ffb819206940c746db8db6203c35b4ff9972216e45d14eeb9dd62b427fbc1d106a13fd632d865d0be20d02606c48d0912303259ecb3d02722d7a7f6c74705a20d0238dc80d0e353e7e7cf8fed16293fae09f80609fd3197c32e8c2d1e1e30aa7f3c65f0cba110464584471fc7009c0404fdf8ffa1c527cfc291051a2f627c9c70b1ea31ff435c4c878326077254fc071153d30366078f0f18192c8e02980a11f4e0492351c0bd153d0d0604c824f0cbe197435181d11fce0d046078b631e1e30347a88af517f22c8c0e38bae964701cc2478fea8d370284366869b15fb1cac16b434183a202647a8825706811d3e409874e95eb198432f865d1f310d067f3824f0d460b0c32f865d04c20d047878bed15f207c40568af505aa0154330865b0e561a6c3888fde95eb0a24145869f9ec230b21a0c2611fce093c35182c30cc60d045f68beb15fa123c2d7860715b22fac02a865f1ebe3b9c5878be71f3d0d0612786a303a23f9c7c98055058602640f8834115f2321c056802b045e1c4434d86b500c204fc0e38bc4868307c412786a303a23f9c7c9869f0cc60d042d786070926322c0378fe286831a8c57e81f100aa093c161822f0e221a6c35a834115ea00ac030813f038e2f0a57ec0ad014e2bf47af8ac48683093c24787110d361b04351865f0cba2c8c1a08f5f1dce2b142208af100de0a440198fe896471c4434d86c10d6a00ac35480610836106409f8b23038e2f22591c65f0cba3d7c7738b23088201bc1488fe9888e020a7c9c0550586197c5be8b5f159a2de40f880ad091e16bc11786a9083610645c08ee716e92a7e0e68b8e8d3f026431086a31fce198432d83bb0c5607441a88a9f038e1a7a54fc24f0cc219747f48a9f185a303c14381c703de2f140ea81cd0162326c5d1849100e23e4a54fc24f0cba197c78786610c5218840ea844509fe00841438a9f17f13fa6330865f0cba2df45b28f99850e00842224a9f985630c42d784e5153d322e32f865d1e1e1104593845d19151a7e0398fe703a2093c35182c30132197c32e869f181e2d8c5d78f0f1fd2123c606469f8d4609847f9825700e63f9c12782c30cbe197434f828b17da3c3c5f5848f1f313fce05880ad15a93f9e7f3824f0b723fc632e865b1fdf295c3498a588d3f07d402a869e9f33015416186610cb63e627f3cff11fde093c24580750d460b0c7f38f61038e2ec47f9826115c13fce48e825717b13f9e7f78fe700aa093c24580750d460b0c333866305123fcc159825515c202b47a94ff39fde3f9c127848b00ea1a8c330865d050e071c0f78f93016202b41308ad49fe33fbc7f3824f091601d40e886a30cc219747f88b65050e071c0f78b5b01623e4a7f8c075058616e40fa826104ae2b345af80ad05163ec6139871d1f620b527f7c1d101323d427f6c28b161d3c2601e8f089fcf074404c8f51049e026435181d11fce2fe42dc86670cc6197412b82b317aa0a2c4834feb85863fa6130825715ba24745ea4fe796c6014c24580750586198432e82830512071c7d58bae990f303c2d78c869fcb203c3614fe3849e16bc35185e506823d7c59380a71f253e4632f865d171e2e8c2d78f0f173d1a7e330865b04e61c7434f87131f213f862d18f638c2a3d8c3e44aaf8cf22aba7efcf8f04593f76022808c9fb71c4c7ecc80f0e393f5e01d806c9f4b3e9438a4fd5832a3f4e05080811fa31b3440686c09f9f029c7e6c29105a93f2e01d808c9f93199c332803b007a06fa7cfc0270d52019411786b500261a6c3b784088d5b1de405086ad0dad1aa638887190d361aa435a87771f3d3f1e36880a09f3f3e7c0324fc58ffa1dca7e0c7190f861dda7ddc22f1f5307bc1434f8383ea08ba351c1d10d453d7e32f865d1ebd1a8e3518097049e0d1c04c8bfd059a071c7c18f518cc2196c315862106a20eea351c24f068e02645fe82cd00aa07440e681c716d22e4c03880a10da21a8c38a8f51066a3e0c61b4f8d8b5e10227c1c25704c23f027a8c0550cc219741168f5503de0a1c60e4b1d8cc2196c7c743478cbe1974245848f18863c3c61f43418cc6181a04cc24f1f1a02640e38f831ec2198432d834107760cac1a381d5039a2c747a88b18963b199c33281bd059201cc58e828d014e3eec7d484911f87014c7a94fc1976a2f74572891d16d13efe7878c8e9f1b02647c18f611f1a093a7dec6e5023d3eee5e68ba7032a226a58ecb1d16162c1c5978b090162014c0a084911f7302f47d14fb780c2000c08f4fb580fe0b4c7d9c6c31f63203c3964f51986e0b2403986610cb62ed41dd80a5068e07540e68b6918922e4c0a08491032a3d427d7cfa701413e8e7d180a09f5b)) (q (ReplayFast.packedGroup 6 0x419405086cd0da220343fe87070dca2cd2832c343039e30c403988ef03862f3409f865f0cba198483f8c9b1e1e1114647801f078e1204247818f18fe328c6558191005a10647af8b2f0bfa410c1468c488edf23bc41281c3039e073432f865d06561dbc60a8c73179a0d0c1998c3118be01cc163823d17e6247483f9065193541fe32d865d091641e62f88caa8edf23bc41281c3039a014432f865d0cc21dbc8268c05175e04fc5f38c0d1fd62fe47b0828705120074010818f088a0644607807520f2203c361807f162241445fe82c11ea541e638481dc9fd720946068be711de070c5d7813f039a3014826805100e60b1c40c4c0d804e00a45888ffb167d2f9e32f865d18191dbe32d865d20ea23bc0e181cd00a22f9c3b7880d0d6a41e4015907f1fd62eea83fd07900562f9c3b7880d0d6a0d0c47781c300a241fc5d88feb81563faa83fcbe70ee61ff436888ef0386014402c8073058e41fc05080ab1fe6420e1218bb4a10316e42fe8bd0a0f32f9c3b987fd0da2070c0e6805121020d5c11e907d17c62eb403982c720f142065f387730ffa1b441a188ef03860734833908100e641fc5f15081865607e283fc05106660b1c5dc907981560282833cc23066630825f5cc6d066631625f3c32b11de419c83c8be703f307e411c4be780a2016432f865d17da3c3c2228beb077a0f1c2728be7080d41f61a18c21047a2f6283cc8ef039a0cac833907b06660d0c83c824b184141ee32f865d20ca31b283cc07311de070c19982c7123a092c5dc5067868623bc7f881c3039a01d483385b918462ec419982cf184208f448e8bd8a0cf0cac833907898c731d45fb8333047a318a83cc65b0cba08e42f881f917ed419e03a834311de070c0e6865b0cba17c463a8bd118660b1c48e48ef904a3fc40e58b6306862d94477832b20ce2df42dc87471711419e32f865d20cb11140108238a067106420448ef8396073c5c29061039a2dc44128b6306862d9416381c316b602ac028807301421b4c3f587610e8e2e2433f83ae894315dc25048258386073c0e681cb00a220944778b5b16e22e1405582cb20c240cc83280a10da21ff438a8fa98cba19847aa822d1f522d92819c1cb039a23bc5b882cb03862d6c05588250c561884113835500a22da4411906691df070c02c88ef206641be0558ff3176940ce41281c3039e072c028865f0cc241bc1658fb7205a04fc59c8bcd1ff60324585818f00de064483b87190f8640ca83bc65d0cc23d541168fa917613ede0288fb70f861c64116800f000a3db2477c8250386073c028865d0cc241bc165907711de2f3409f8fb70f861c647aa822d1f5230c27dbc0510d7a1ba47db5077a0de0b2c41281c300a202ac0518b0b1ff6414459c8bb1027602e47aa8f71023d23be83782cb104a014432d865d11de1fac3698717045a003405090758be241c62488f4c91df41bc41281cb039a18ac310822706aa3fc40e1907520e241dc16d88ee9f4b3e9411948ef8cb619844c08f6111de09ac5d850778386196c32e867f0be22f4283ac825039607343158621044e0d5432f898aa0df20940e581cd0c56188411383550386073c028865f0cb619847fe8bbb18e602ac09f80610d6a1ae435d880d0ffa1fac370870b20e2047c09189a5016e15348375073978a3c3c5e150718e1a1b9c028865f0cc204fc08f8123016e1524837c18f20db06440ef506981420ebc82fc6d30fd61d8282ecbb105322eb259ac0510cbe198409f811f03ba02dc82f4825a0ba070c0e681cb00a2196c3308b5b16e202ac1658b3520b6419c41283a91081419e0e581cf170a418434d4b358396073c5c29061039a2dc416581c316b602ac7f880510cbe1974330906501421b3440686c120ce2c1c0139069205a2cd4064818f0322020403f8447051211047b08b7d16ca112c2dc906b970217f45c450698396419c5838027039e2e1483081cd16e20b2c0e18b5b0156014483288189ef73dec36650678396073c5c29061039a2dc416581c316b602ac028906501421b3440686b51ff62cd4014814500c14196039806f16ca418e8288b06a0c3197c32e8489091a2df47878b78a0bb070c0e680510cbe197433083371ffa2eec055813f00c21ad435b880d101e1b3437086c320ba027c15f82c51872308c7b09051050e0a2458f801d00fe417e0c8818ea0bb07340e18bbb027e02ac0e78c7300a2197c32e905d169602e409084e518d63c3c63680750912028282ec1cd03862eec05581cf18e6014432f86611ff6032458f818f00de06440508489090612347f38c6ca0b730e419b8b688f0b005405087850d391c863e18720a0b307441a64f7f8cba19845ee8f7f1839415e0e98c30a0ab41545d4429983f60a6282ac37518651dae3fe876aa0a707ec15b47798eca1de2828c65d0cc20a741414f439e8640227e8cfd10141413e36780a0913b0dd4050889d02ed3bbe05084a11dde1b3236dc02900a202ac0c980630db603a2826c0ab03862eba825c0bb01722e3c0e58b62a09330741ba8c38853319743308299050940b609d902ca08f3e4c0ee504380a2028c82150458156028c5da8bad1fba2c2a821c07f00c641067a886c4a07f02f408f503d86ea09c281dc4ad0a92146a81cc07304e140de33386630cba198481ac287057140ce36a86c90142120c244848d1fce) (q (ReplayFast.packedGroup 6 0x2f0c01084e5050e04945d886e7058a3dbc7aa4a9f98e6071c5e6497392e608cc38c87c30daa02842f48747195525ce32d865d0bc641e242bc0710596014432e866106ea05cc6188287050641440f78289165e08b4051802700fe409438c476f866e0b2c0e480bd00e2014432f865b10ae2f0c3b78bc90afe15cc27081250dce1fac38b90768edf072402880af09021dba42bc1c900e2014432f865b0cba3c3c27a8bc50ae610ac2bf8bc9015e1dbe05086d10ffa1c5483b46e1974e07245c54553817a01c432d86611302154c2a58551164625dc0f4885700be25ca164c025175e072460a8117038e3014315862106aa1b0c5c7865f0cba19841648bf9050e00842228c0f0a2e1a8e32f865b0cc2262c51e83a913710b260128baf0392305408b81c7180a1b0c5c7865f0c42196c32e86610c520dd44e289b90a2e15446078f5b136d009632d8661004a3e3c58e80250ede075460a8be70d462a7c3618b8f027e02ac028903f20621b843738195101a1fac58887070da641440f180a117f215dc1648c130bfa306258ecff500491dbe58e876e91df01444774025827e02ac3618051004a2ce44228b3f172e30e405e903f20621b840c88195101a3db458f86b500c63f740158be2967f009459c813f01560b2c7db4b39804a076408b86c303ae04fc0558051171e301405e903f167240c43728b110322064c3fe8b3f0ebe3d3c5ea8bf9058e3ef61ba83aa804b076408b86c303ae04fc0558025171e301459c8b111f7a06440c98b3f1e9e2f543618b8f180a2fe41ba86610cb6271434989c297ab0a24028905105422ff45ea82c100560b4c0308f510e5d3ef659c8b110d862e3c09f80ab00a2197433081dd166a1c341d383750fd62fe4398828320a20a241698bfc96731b0c5c78071027e02ac028865d0cc206540ee8b350e1a0dd43f58bf90d8e0a0c144802700fd2cd605e8071166a05da012cb390d860cdc5cb80711efe02ac08b80511eda3ef46388fe3004a009c015802d163e2f8c633808d011e3f74144845f20b631b415f847f1ea53f8e3618b97017a01c409f80ab00a2197c32e80630d6a203434c86e1002a04841de84e1088a31b41e1840d18d53ef67b686c3172e02f403881d9022e075c09f80ab00a2197c32d865d1fc6018c35a880d0d321b8400a8121077a1384222857318da15d47de4fe3804a009c0168b1f1fd6319a7dec6c3172e01c4055805100c61ad435c880d0ffa1a64385801503be0f047fe8c669eff197433081ef03ea40527b6c1d9022e1b0c0eb865f0cb63dfc6388fbd18ce106463584f51ed93dfe20d8f7f09ea31aa7dec6c3172e02f403881d9022e075c09f80ab00a23ef409086e1101a1b043838ffd03be15d4252844708d23f8c58f4ffd832606545a58b1f00863fae234808e9f7b197c32d84e11edb15fc2b94b398d86198432d832b07760cdc5cb80bd03b2045c0eb813f0156014432f81911eda077c38587fd0d721b9459c812109c215cc7bf857f18e13dfe20d841d18d6319c7bdc3c508193db6333866503b21b0c0de86610cb60cac1dd8337172e02f408b81d7027e014432f85750ae6138409086e1101a1ad459c84f518d6106420d8c6718e2303623484a4967304fc055806980a201a259ac65f0cb61bd437987fd101e1b94384812103be13842ba857291df00ac0304825804e23ba3b7c76f027e02ac361865b0cba3edc16685f117511dbe422876f027e02ac028903f0dc2203435a88251632009c0304845827e02ac15f8fb6904b014409f903f0dc2203435a80ab0cb619744128fb700c20b3401585f1108923be0ca807e908b30cc14c8bf6904b04fc05582c51f6d1dbe028813f0ede40fc370880d0d6a04fc05580510cb619747db8061057e0b14166802b1efe414459c476f827e02ac3618fb7057e0b145c9905117211b0e32f865d0cc2073c0e1882511de1dbc3618c15175e3fac5fc8f61050e0a2400e8021031e11140c88c0f00ea04fc606904d03ba40c4386904b0fd62cfc3638ffb00fe2c42361c8ef0386073c0e5865b0cba0d0c832884520ea1b0a422c6650cbe188432e862900e601bc03a8bb1162a30b47f48f0f1ebe139427f858b185e15dc42246c386861dbc47781c3039a01443618c23176202ac09f8f6d01421b4459a87fd00063ef27b6c3430cb619741678b398be230ca59ac8ef03860d0c5d8813f015601447bd46c391de070c0e681cb00a2197c3308b350d86050c816813f17722eec8428b39058e009c06480a1031e1b340c8880d0d8201fc14690828d872cd43b788ef039a014436180031ffa047c1638fae8d872cd43b788ef00a2197c33086c3031e02dc7b64b35838601640558ff3014642045da46c38386016480b906f039a405c83f819120ca1dbc4778ff10386014405086cd0da21b4c59a880d0ffa1fac36187070dca1d84146826b02462ed461c81df0a9a0ec283fc2c7057a30e280bc1cd00a2196c32e907f21022cd405082c70592405a59ac76f11de070c02886cd0da220343fe87070dca047c05c8b35210b2c2c7fd8b38a1033fc40e180ab015e2f245858f5f21022f1283fc1911fe2014405186c304d22062361c0a320ca1dbc47781cd00a201fc36286c30ffa203c37286cf0246028427084e5058e104c635506586861dbc47781c3039e07340288c73179a30c40558073058e) (ReplayFast.packedGroup 6 0x324c22383c71faa320c59884191ebe3de4653475f859200940e8805b0d86197c32e875f182a31cc5d3876f18620dd4412848b091e25ce7df8c9a904b1dbc61881f50d862e9c03880510cbe197405086cf0da2203c3fe871d0ee609d42dc8c9b1e1e111464783bd078e16bc3bbd03318fd1dbe3618ba700e2014432f865d0cc20a1c01081ef088a326c24586c90b5e103c647475f859200940e880510cbe196c24887770ebe209403880a10da21ff43b9876f12e6301460789758cfe145c51e49738922014403880a10d9a203439581d112e619743308c2318723e2414149738cfe01c4248865f0cb628f45ea85171885209601281d109221b0c32d8b8f172e2e4c33f884117a91d7e3bb84910d8601cc3af8b8f17aa2e4a3bbc49105921b0c028865f0cba1ddc7f88b8f104a3e745c88ff9014216e478784450da23e445cf83bd078e1ff45cd87732065209636180510cba19841439051004207bc584806f0d9216bc2078b9e8eef12441648025038a0744028865d0cc201c405086cd0da21b4c40687fd0fd61ad43b987150f821d7c3b78777175e2eec5e28bb120ba19fc28b828711de157400e9077026e138419581348eef1244164805100e2028436887fd0ee61d7c3b786d30fd61f04366880d0d6a1b0401281d10cba19843bb89750cfe25cc28b8c2d050641441448825165125d6038865d0cc2308c14190510512209458f4973859200940e2855d0ab213844b98413185525ce36186670cca197c32d9051053206f446c81db032a23bc587477789220b24028807101421b443fe87730ebe1dbc36987eb0f8200940e88777180a303c33f85170af215623bbc49100a201c405086d10ffa1c5432e86610b5e3eec32f865b184630b433f851715551dbe028865f0cba1984213844500420ef41e38287184e2fe43bb8fe88ebf1244164805100e2028436987eb0ec21b443fe87150ee61b3440686c1004a07140e8865f0cba1d7c7878441088a111c1de876f078e124c7af8973134625d459381951fcd268e0388c09162200b40ca808092eb01442d78f8292e701445d78bc3177e1dde2d790328edf197c32e802503a20714248805100e2028436987eb0ec21d7c22283bd1e1e1b443fe87730ede2ebc5e48bc308363e323b7c0250cba197c0e8849100a201c405086d30fd61d843af8441088e3c3c366880d0f2a1c7c6388c6b0aee106c24d475f8cbe196c32e871f0df231b238fc67f06ea0eb22a9c5b913b90b2601281c503a2016c361865f0cba198405580ad014602bc5c58bbb179a2f445da8b0b179241447af8bb1178a0dd42dc851713b9009602d80250d86014432e866116ae2d8c5c280710aa641841648b65050e00843a38b89059a1c7c36480ad0146418c5b4471f8b5e103c5bc46c99eb208ba164c0250cb61974164802516c60b1402d8b8520c21b0c5ab865f0cb619743648b7d0df3145c2dc8aae8d93154c028865f0cba3c3c2228b79077a0f1c2d78b75083210243bb87c30e3208ba0ebc47f0141016e01281d316c6154c3618b5700e207545b882cb03922d6c055862b0c420d54028865f0cb6197402d822f0d9217c45b48b890b5e2de47878b7d0916028436686cf101a203c360871d03ae2d941ba85b904e91b263618b5700e22dc48018747171217945ea45538cba19840f781f5050e2d9202dc051004a074c0ea8b710d862d5c5b181c916b602ac02d82cb0e222034395855305ae416a2a9c1d3004a07245ad80ab0d862d5c0388b6303aa2dc416580510e321f0c36a80a10e2a1ff43af871f0d92196c32e81d716ca07d41ba83ad04ea17a4164c5f11711075e36181d316ae01c40e48b5b01561974330828320a20a244128b0680b701c4165865f0cba19847d487190e221c543e1880d0ffa1b54395875f01420eac1ba8b65050e0a0c0108289088a0b4c5be8b69091611fc83540258c56188408b802505921be41d2835500b60cdc4d182cb074a045c361876f03ae25d42a948578cbe1974245848f20e5154e3308c490d46215c4b8405b804a0b2437c8337022e18ac31083a506aa268c02880ad0e8e016c3b7855319551dbe19b89a30cba1a8c3b789928aa701c4165865b0cba19842a98c3106ea26044b9897c8aa7197c32e8661050e0a0c0108289088a3d4c2458c9a80b701441658337015a1d1c4d180710d86016c2a98a9f0cfe12448344be7a0be028254fc65d0cc23d5c82a82890505268e16586c30dc2403c3888715101a1ff4395875f075e19fc5d485fb172602b416b49758cb6154c351899702e6152c45281e71319154e32f86610aa625d237cc6c30df22e5c0128bbb0592045c315862106aa2ce454f89a317ce1d1c63a4be7866a31443618b9700e2045c2488bd504ba416a5eac2cd00a202b434d46f9804a2ce454f86c3038e1be45c54b3f850e2ec259cc1c903aa2eea3f9c8110fe618524d1cf7f017a01c4028865f0cb6197459c822d0e321f0c36a86e9024a13946358f0f18da122428b80a1134a02bc2a68c710b12268a59cc65d0cc20afc1628c3918462c7616d82828df30b24012865b0cc2071c1dd832b00b60afc1628bb517621b9e16d8f6080b7014405e86e7178a145c244807100b241dc38c87c30daa1a9c37486f9014240fc09281791fe6016c27084e503222f0c82281f1081a0ef400a46e78cbe19743308f0f088a)))) (q (q (ReplayFast.packedGroup 6 0x111c24e473381423e9c09046f98cbe197422246f3866e1b0e2dc897c8abb107424d427580e209d22a9c3371f6d153616082cb17f909d605e83371645093e167869a82fb093c63a409d804e020a02fc2470c0d016e4068795093900963e1873305ad00263618009015a028c057802517262c245d28f5f0bfa1bca012c009015e028c32f865d0cc225cc0e381c900b6322c13a8747013a00946398c9b19560dd42a94025813a09d400480a3015e016c6458973038e197c32d865d0cc215744ee89e1004a19fc42b40258cb609d4330865f0aba278400480af0e8e25cc653802513a615342c489da804b1b0c01283431f3a09d44b981c5038e0274004874702fa1bd43fe86e5171202f4028865f0cc21384090805f138d15764b981c7004a002405680af013a0dd463883430c0a412204ec02500b60d0c6158413004a00243a38343186625cc0e38c23039230c433f81c516ca02f413a809d00a2197c32d84e10aba1efc53387fd00be1b94090427580b6002405680a3015e322c13a8c970c0a310a13ac9730a2e002405781c9194602b43028c4880b725cc0e481c7038a002405780a3004a0d0c32f86210cb61974330862907fe13fc3a382750ede23641ba89dd13a627844d185b90cfe1be402d8b84934732ac2728b8891b318a431083ff09fe197c32e8c7316e231d46388b1f09ca3d7c42b8a948edf18a431083ff09fe197c32d8c2316ca30c461984e50cfe2a6213ac7470c5225cc0e48621038a0ffc27f81c7001202bc05180ad004a0d0c4d188d90ede0dd402d86f90a2e09d4624405b93b2016c5978f5f1945016e32d866100b527665988f5f194d1be664f8c9b0cfe1be213ac0250686002405180af12e607244d181c70ede0dd40e288d9017a1d1c04d86c31f3a0f0c28b8cab0b7209d411d8bf28edf31cc6388b1f0a2e1dba46cc8d9160e3d7c5c049a398622c5461785171ebe30b24b9c009015a02ac0128247176909d6028802b03e6408c13a417d971231d405e837502f91b5e36b80a091b32e1428b8b7c90af16e463647738cfe0ec23afc0a10d9a203435a80648e3f13740ab85128e3b014409f81208013009412380088df318a42a3862107fe13fc32f865b0cc227844ec851709ca2df2379c02506861b0c370cff11ff22ea21d6c65f0cb619fc28b88d8868f15dc77740999ea21e62004c0250cb619740048347187217c404c434780120eb41a3874718990eb60128343001230743618b9306ea197c32d865d0cc20eb461f8f0f18861d1c62685b90cf627b21d6c6c3004a0d0c7ce8009183a0b1c02880a10da61fac3b086d10ffa1b943618009172600941a18c1d06ea014433386630e8e31341d68bb50dc231240e98b69027e02f408f8b35066606440c98195186e2d1458c823d05663d3a370c343183a0b1c38f43ad87fe188432d86610c5207140e48b6909fe312402dc4e50cfe2762004c65b0cba17c437986c3004a0d0c7ce865f0cb6197404c86cf00122ce45dd8b9718ea308c63981c516e202f437c805a801300941a180990d9e1bcc3618f9d00a2196c32e866110ae0eb405080090da22e2c5d887fd06ea27144e087730b721d7a1d6c48b0e3900260e481c50de6009404c83430d9e215c3618f9d00a2028436686d3101a1fac3958761001219fc3708c31170a0dd41d5833318be08f43bb8bf280131b0c01283431f3a0264367805101421b4c3f58761038a0eb40048b6506ea2d5a004c6c3004a0d0c7ce80990d9e014405086d30fd61d841d783ad0d9a203439586b5038a1bcc42b86670cc60ccc0048c2120fa08f401582b305a601847cf813b1f362d02004c6c3004a0d0c7ce8ff104d6002242bc6c3004a0d0c7ce805117a230cc82a81c503922e246558f4d01421b34369880d0fd61cac3b083ab18c61dde14582d28ebf1c74028865f0cba19fc2f1875f03922f14787844517860ef41e3840908322efa3afc0510cbe197464d8f0f088a323c1de83c70eed1c7632f865d10ae124424781c912e5016e02d865f0cba31b483d8f0f065631ac2728b228de700941a186670cc61bcc3a380990d9e4044361802506863e7402889a3027e2a7c555871d05161d7a555d05716c92a7e63981d316e1268e0ec86c3004a0d0c7ce80510cce199455589a3153e074c03b8027037a2abc146871d172e2dc47b6819520851c7632d86610e3a404c7a9890b0bd22ea2557c6670cca07643618077037a074c012834300a2196c5c88c2316ca065405e8b3520620ea44634aab80a200ac03086b98d721ff439782d6953f00941a186c300a2268c0e98a9f16be2f8c5c68b0f1eee2f641ba8b34953f090401249a384822fca412c6cd01411d7e012814b0ebe074c5f9823d18bd1dbe7af8c6c8ebf04fc0a58b5f047a2db238ec37511e11bce32d865d20ea1b0c01283431f3a01447fa869b0d9f41fc1608c22804b196c32e85f100490b2632e866103de07d459f405b8cbe1974244848d18da3c3c6354025804a074402d827184e20b341678c0484e330641658c7480b70b2401281c503a2016c36180510cbe1974330875f18322ea45e88c7519563d3403880a10da21ff438a827118660a1c01081ef088a327c28b822d06561a8a138c6c3175201c40288f4d01421b3c407871d0de6197c32e837503ea09c41448b5502ee05ec00880030a2e327c7878441088a) (ReplayFast.packedGroup 6 0xccc36140a180a602c40508f5306661a6c833429980ea072c38a876084e3093c0eb86e704b209c2050c66101623d4c05089710da209ac3fe8b410dca1b8212ac24f0386093c0eb829900122be41248c0f04aa2fb40f88c6d0a9a072c5be8053066e08b4388880d0e5618ac310835518863fc43308bc5016225c4169826b05121a7a14cc2610dcd09c60e582990c5618841aa86e700ea3fc42a686a3085610b421487610d9a2ed45d78bad066e0b2483b87190f861b5435380a1014e421405c82708d9b15340e58299075a3fec41c80b101423d4c3668289101a3d847e587070322229a1d6c3ad12fa25ec7cf8f5292f72c645ee8c1d051e00c458748a9802a408438c48a783ba04e459e828b168120e614c8bfd168a2f7482d81f11ee61b823b0c1cb16b62da45af80b11ea60a241458f6116c91b9e03a8ff103960024315862115da2b9456681c30582014c7f986e71ec20d0c14483551ea610ac35147158686197441c874715291b9e03a81cb00122b947f98acd15aa014c3738ac9017204e40e78b010912028436686d1101a1ff438386e503c6047c090832b0a921a8a373c00915c22b94333865b0cc63fec56282b7051a073c485867d16011b8605c8139023d075e0eb8ff1048a075c1a1800915f22b842fd85b9160909c601a801483af093c0e1824f03960a640b78ff1001209c480e8aed18da301412d8c51066a1b9c03a8c0514ce308c7aa85b90e3205f43e185fd0daa31c458381d684e3093c0e5862b0c420d5412f82708d8725c413588e88533014c02a8b6284e33fc40e580090cbe196c56e8af915aa2b3402a82cb00ea0cdc2fd8b05091616e45708f61053241441448ad9158a02940188b0f0852073c4d2867f1601093e004824f04e20934568469b85162f82138c24f04e200241268aec84e3093c1a1865b0cba19841388c2d06ea27144e08747193e178c4df467b847e0aca30cc12701a90eb605880a5163109c6127824d06861d1c453424f84e207241278b8f172e18ac310865b174e1d1c5d4867f075a0d3433d8b94875b00241308ad084e3093c5c78055174601d41388b970a9a2e4c5c580b10e8e2ea4245869a849f093c63686c30392002457686670c32197c3158c730a2e0eb462882591e122f8c1908b4b060a24fa369c04100d91b0e12782710e8e2eec0388c390162301402a82bf200e1a6a1d6c00904c22bb2127c24f03920eb233dc331132d0eb63a380090c56188432d83ad15f2327c64d867f04c20d345558996875b093c3a380090c56188436183ad16023054130834d18be0cc433d43ad8c5618841d646c38c56188465583ad8a2e1a8c0e28354849f1d1c138854d00e218ac310865b0cba19841278c0f1886327c5e2805501621c5464d81d306aa2df4801833712e2265c1ba85e9075a30b2127c2710e8e18ac310865d0cc2093c0e983550d860a0c3698baf17a22d6c19b867a8da70a24315862106aa1a8c2a680710da602c4801842b0dc23f0c5b146e180aa3d4a369c62b0c420d545fe8c4d20b619ee32d867a8d8718ac31083550a9a197433088a90da62ebc5d88bd116b60cdc36146d38d4601c432d80b1200610ac54a805301421b4c3f5876112f616e43708bf892f7306461983371f7922a632e8661153241244e0424f84e21d1c1278c4d12f6312238ac00915f22f1464f80710cbe196c33090710cfe028451e89c50d9a05cc40688c70e0e3f247ff81dc8dc30cdc33dc67b132d0eb67c58282849f09c43a388a9075a093c60c897b18290eb63708bcc849f0eb4058848b00aa01c412743ad816201542a68071195641c428b80a1075a1a8c368832b0ffa1c5412a822d03e22fda454c0090cbe196c5828eeb11522c02117c055045d25f633386630cba19847c0828292f7197c32d8974915319fc51e48a7801219743308b0515c216e41ba89c08de71b4c05046e18a2e09841d6c62b0c422772138c65d0cc209c43a38b1d0dc109c61388009155d09c631586210bf609c460783ad06aa2df419b8b11193e196c32e866106ea26044be85e312f50eb62fd8271193e002457c86670cca07140e98b09178a326c33f83ad06ea30b48288b29037a096c0ca8aab11490eb60048af90cb619844c0825b155509c62fd82710cce19943158621075a0d544d181c90de60a6482881bd04be01c4004865f0cba2b745668b0515aa2b645628055066e122c0188195014a22a47ea8429114d1bce3158621075a0d542fd86f2934718ac31083ad06aa17ec12f80090cbe196c56e8acd160a3bac580833716150eb62fd81c503a6097c00486670cca2c147758b0115aa268c5709051037a0eb45624b098c5618845844b118cba198458e8c2c91b3015419b88d88de7097c37946c386ea1b0a379c00915c20dd43794b0f9fa2020a379c0090cba198456e8acd0de62c12585c67f13492c2612d834c960f31c40598bba94cf299c16382c51809299e5338c22955f097c5764aab981e0cc462c46df8fd61b7a54fc05110312a5654a8b889533310c60e85b918991b3e83f86cf18392a562dc8b6494cf0b2c5fc49e19efa1ad202dc0a100b61b324eec34d0d45276e1b6834c93b316c44e3c7f30fad268e32f865b0cc20dd433f89e092e740bc0f148d99f4a028242bc2c51ea90eb60ca83ac8f07203c3c147bf80a20284366880d0d6a019400286c88edf)) (q (ReplayFast.packedGroup 6 0x1e225e4c1850a512f163db8bc38f46133a5dfc4b90a4d2eee1cc8674977307642c54bb5820e0c9a5d8c0e5033d0e061c08674975f09ec2e64bad8e9e0df25d4c27b07192e9e170837c974b01d40398b9a973f200c3f14b9b8b2217025cbc4ab0a3d2e5603a848b0f012e4e338867308e52e3e29a852c938f271c2d94b8d808e023a1d8c37507612e2e2208445078e3bd25c4c0af014602b46c54b8588122e064f0806496fb3e543604b798a7a07025bac02d083210245b8c9e100c52db601d808e96d3177c23d4b658c9e1a2a5b1c333023d2be603f8af903bd2d7e19b811e96b712fc298855f0a4d1a6e2cd869a96af2d5c241848d1d892d5e76584811d8d2d562ce8632969717dc33a4b458a8219d25a0c3d1079e18ca44ec073058e227259fc39f06412cf629d847296730cdc2158f7104592aae555837696170cdc58549a38556268a59ac4fb02692cc60f888ef1ed208b2597c2ef06412ca62f583ae964f193c2b2868c963f009c20e844f00c62c7682080809633175c2e84b158baa19d2588cf951ee92c3e2ea85ef0b9d2c2e05c811f0dd2246441c46038c0619d2584c0a3004e0182583c3bf080d2c162ed86749603077c0408af99fca1c22578c3c907f12bb619a878681d301fc0748ae98dba1b12572c5d50ba12b867c981de856b0ad441c4add85c20dda56cc44f01012b560908f050d492b462ff8674959b13d420a4ac9878a0fd2562c02107ed2abe3c08f7495571d6430a43db87b603aa54cc53f0ce92a560fe822494cf3d4403249dd8c6e0dc24d2c6ab0e690eb63c083ac934711b404849818c9e1a224bec5d905650ad638b874b06c10ac615a8671056125ee02282ad036306c404648a7803a033c191822490af0cd441c8f710f0d20963d887f090273e543c348119ea201a235cc6b900c1203e2348090901b0f141fc48058bb20ada3fdc7fb0d791ff67b580608ff73e8416a43c987960f243194471808a0abc23880908d9b0abc36647f98c9e159434446a3857a0a2c0f986a28fdf029c01882910fdd1fde25583e109991fd627d841286a704fc3c3434b8696189c1a947ef80de3ed2364c0550d911aa602b86a88fdb01cc81e455d815e1572250c48309411fae16082d684eb0b2c13a46db81761b6a3f2c5431e250276037809c80cb0144032406180a20182033c05100cd018e0288062845b0154116408380de020a139c07304e505e603881788813015c204407f80de01fa218c0750861101e02b84068817015c205417b80e205ea118c055046108d602a823484670154119412580a60492090c0530241048e0298122885f01d4217408180de0202219c075086509c632d82708fb320143fa47cd900a1f623d7c8050f5d1d1640287448f8f20143e640c5902203123c5c8110f151bfe40886fe8d431ff435046dd8ffa1b723c0c80d10491a6640686988ecf20343c047598ece1d6239fc7670e7d1ca63b387288e0b1d9c38247bb8f8e1eea3d8c7c70f611e9e3e387a68f231f1c3c8477f8f8e1dfa381c7c70e051f7e3f787e48fb71fbc3ed478f8fde1e3a3bec7ef0ef91f3e3f787ce8d57204c35547d590261f7a3e2c8130fa91d963b287c48f3b1d943ce476d8eca1db23e1c7c30fd91d363e1874c8f831fac3e0474b8fd61d2a386c7eb0e191a76407869c8ed3203c3b4470f901e1c3a30ac7fb0c291fc63fc86148db31fdc30a46ab8fe21852062c6d90189005635580148d4f1a9c00a46a58d4a0052350c6a100291a7634e80148d331a6400a469f8156014434f483980aa215a3c3c0bd023f014c08f4763872e3cea192c63706490c9e31b83268b9b19742e646918cb61a42347c65b0d1d1a2e32d868a871f19841c746898cb61a22346c65b0d1914a632f85288ba319742e8452b8cbe14aa296c65f0a59149e32f852689bf18d426f45cf8cba173a2e9c65d0ba5172e32e85ca864718dc19143298c6e0ca2190c63706410e563308394872319841c8438d8cc20e32297c65f0a5d1d8631b8f028e4f0f34206471980823bea38ac00915e11c460048ae88de3002457246e780122b82372c00915b91b860048ad88dab002456646d180122b42367c00915d91b3615686748d870af4351c0731f611a7e823806082ef01c405d819302ed1a6e2cc80228cf7175c33a45e98e7606e63f78726836f06e433981b68a9b15340ca81931a9115366bc81971b7510b62ef84728857015419b903e875b1e5424f42c98aa2153c5f383b0853316240f642718bde1a3a12ac7c30ec5093e05681431f6d075e3b2878682fb203437840a18012199c31586210cc6198412781cb03ae09541a78ff101422be45be8beb12e205f41a18c2d04d619ec474417d849e02840be81c3178905f605081d718860954607862b0c42093c0e5834f0cb62df45f58c6d132e19844b8882300a60b047f880b102fa30b47b082891f5617a43a38c9e82fb3d541358f0c8143093c0e1824f0c5618840e58255069e3fc40eb80a11776314461c8271180a0d0c61185b90e8e05f2138c16f203a014c03a8ff10cbe198419a82bf131625c42158fab051209ac7b08c228143093c0eb82550dce01d4315862103960d3c7f886670cc61a8c215842904e20d0c11f86cf05660a6416480a117722eb45d88333051623a2050c0530d9e18ac31081cb069e3fc41d68ffb01410b263308c37183a) (q (ReplayFast.packedGroup 6 0x174c2e650d5827e154a869c63106a143467b580628d530bc41cb838e800b001435450cf8ad60452866c0490225432e1f48c7ea19312a42754abf8c9218fc3228abea18f24dc1af886298b3009c62c50c582b63f5a861c1f1059608b20a9c03d018e054c08650c18a6242fe25c8528a17b0f04224842ea17708041404c598146316403050b98bae166421b85caa16f14f41d0906898a300a462850b584f60aca859c047011942c62a181c0a15f18d428950ada10e144a855c53f09bd42a630e861709fd429e20b8d308347068c04750a589561332580c02f1601428e10685a8a1431c4c116509f923208ba84ec4ff0a11426e2c18674a13302c43994d8180de01d46c050978c4a18c41aa509589ca0482842c5110a824212849c4c90a11424629a8478a0ff02ac83f508f88d62b42846c199014a0202845c02f032e03aa37ac6dd0de92c060cc8b0095d300bc0528ae8a113196482f8420a10f14fc842c4b709bd33be6758cef082e33b2841c41719b942062c18ad0908b0cdc422507f827e41f65708060a0f70a4404150798aae1d94375507783e208b283accc71b9a106c6e75073815a0afc3c087330d6a000c03050719912107463b506f84260c3c835cf690b511cb6387872ca0d3177433a4d2f9a5e113465f4e419c72106c71a4e3d9c7a106c720506795c223ba832c4dd07f1418e39b8b94a0c3196435587fe9dc318dc770505f8efe20222a9c2cb0aa5417639b830e9c2f009c40c4d7788323a9a574c19915d135ae6b58e17032e35da6b5c199032635aa82dc6130c1a139a82bc02901721ff438e50558872172a828c337059630fa826c5df011611f2364c1f10d91337e0b284dd0a25330e1e1842e996309743034caf995e33146568195198532be6578cb1032e337a657c199032632ba825c7cb2093084c2d44ae981022ba40755047a086345a5c2c58f1e8216843e587ac800b004c0028b84a0630e6c81850458b1e1682821c41b083a3a8a5bac3bf16e940fe4d283069bbf303c6184d9f8ed20faa660c1411981335609c8cd49b37366c0a5813f028a367a6cdcddf1b66050c6cd4ddf827605246ef503d846a3dc4092503389b619d2619c3a1186540c629b8185037540be1cb86749dc30e7c770502d8a6e19d2812ceeb2035209632488251e81408e0718c2e8eeb1aec3ba841b080e001c03146c9857e1b22354c6a9045d408631686310415407617b901787320e3a80ac1f1059a08ba533ca670f31404e1e3843ca0231944345500f811a0244803c39b1dc11dce1678772a00702f40924ffd80a6407a7fcc1a301193fce2608ff187aa18ca7f5c3d5087d3fa60f38fba9fcf1f7c2dd47b98fbe1ee27f1c7d50e693cbe0b7837890171cfc40586588ddf0b9c0b98f2e833b146c377819c9fc312dc7eac6530c650c2e1f284d30f4a1ea43e7873f0b4e18441854fc987ca3f0e2c885a09c8b391409c8e0c9f7f194c7da4fbd8c1618347934fbb8a7a162a7dbc36b18713ed625f8527183a13fa7d8c3e30b413ebe1f28bfc9f5719c433781bd0376010c0484fa98b1e16842288fa78f221f42602c7390f8e30141844c198b2230642dd4fa585ea03d41934f9f8b221f243ea85ba9f3b0e842ef808b056d3e4e02380949f2333ec73284191ccd3e3e72f8e690b7239ba7c6c5911f17168c607cc0f0fa539261998e489f1303846174f83874a1a2a7c0c7c70ea535867c08d610892356a7c0c44b089a38227bfc5e10d1d3de61f48f778fe23dd63d384cc9ee7150c23c4f6f9b6636a40ca8d409edb168c7b4c7cf0e753d8616f80df06112e5616f830895fb2e5457e4f5f8e6e40227adc5910b453d662f08f578b2209ac2de4f558852146219cc64d06713d3639e87a7185d3cee2c8826b1e2710a42e04f038956038c7934eef86123bae39f87a89d9712e42964ec7895a3b62709c26b06fa16f46e4c7df0ea936d63e785a09ae712fc2b5852e9acf359c6e48db5032e35ca6b3cd671c251d363a686bc8d671acc4054ec5897e14b26d5c5ef0c0d359e6d581991acd37260c981951a851ab635684069b8f193c3464dc3808e02426ddc207041218ca6c5c63304123c2a6bcc0910742023a655c48b078616bc2054ca7817a1cca651ce3b032a389264fc2cb1f8d326e07e8328992f010c649c29d0121323e0fd827e991700fc0364c83897e2f2263fc5910b4d31d622584491a8931ce3d187e2934f163c2ca89a698e3371c6e485b91b852dc65b884068ba7174c2eb843c98db0f4420746a38b721a8a635c02708960202631c517085d317e04c849c98b3410403f4c51815a0182626c0b9017a34d2236c46d0bba0242399c0530e6531260268022988713d42094c3f9f5e048a61cc2ef073e0c8a61bc38b04fd0aae15580909867150c04581c09863163c2d14c2f8952133a616c7c50f9130ae2c78fe0984f03e41914c238a7219d208ac4bf0a51043e08a8017021d30863d9819e983b0f342074c198b421e263e387e287fb1e2422a43f387e6006c1fe4c15808e304e22f83c707e9303e39f8306981310e45ad4c058c2216825fec7a10f96168430784cc97f312e426f4bf78bf2172a5f9c185037d2fb60968beb8ca613fa5f3c653069d2f8e3d184d297c30bbc19247238faa1c8a5eecf3d20352f66329812d069d2f5613d839297a314d421c8526979b14dc5e447898faa) (ReplayFast.packedGroup 6 0x16542f185baa1db14a4872c61d0ce91e263c49102a1c31cfc1864be384260b7c18647898f7a438487690f30f122f8c4628537073606140df81bd022207ac33c4be38f7a438487690f304ca109c7f7867917c614c41cd8185037e06f40f581108f131ef4132842721ca284c52b8949149a24242c883e91736084c3c485a6a1cb0644132842717c63fba870c01d05013016022808e8f7b0e6460287bd21c2440a3dec39921ca30143de90e11fdd1ef61cc87bd228643861db90e0a29b23148a5c697117945267b4830ca28f039434b898d14820b7c32089e30b2a1cec39a87df0d5616ec25485e1130228a28a1c399224a450c0729145a1fa23128a1d1451426450c52651458d262854527914387d2450c865913f8fa21f4c39f87a7227e0c328a1c20d05b60aca8a0c5e3128944fe30984d0a2771e9c2694ee5a1963e9c22a4c05980a440c772911087ab0f542ce4c0584ca43943de8427228244e47728c0521d7295c34b8a42980b4484602913e9dcb0e64330853122763b9430e90ea980b1a5c8908a3f117a26345058b9b07d203941ad8c050fc545067f7826521ca1ef4213912517c644fe50988c501ca44fc5264be38d26449450a88c7149e0fa40728be3173544fe5cd83e917c72f8c3f1513d8bc20e94347513b8a622eea89cc3b5226b19443464b9787d23c6a559c3cd087d1ef629b818515651d663ac8399226a1d648729139076e109c5dd91250cf2440c891861f09460e4c0b7910b172e0f643de847d0e0a01dc5d888bf07ca22ca89cc399071a187c5dd913588c244d2872c3990eb214d40c590e4a1c34384346513785ee0ecc1c6513585b60ada899c697107944c62fc8688977719845dd512f8cb6193c3194979a0360c2416f8978a25b0b6c303512b8536181a5e1c7e30f8e3f0a3acc75917863e641d085430cc219d430b91271e7b022c79e8678a24728f43498a3a9e6f3cdc1be4bc39f322f0c8919103a2062892891c3990cc2449c30b8edb2223441450d4bc387320994213912322223fbc2dfcbc30d26231451d80e50b7d2f0e4638a3d149e03942558bc3173519e633c91298d2e1a4c523467994b61a5452245bf8956133c3d2879f0fbe3ccc2df86790a3144461cc866104ca109c89386170c72193c3288edb22221a5c4c68a291486290416f84a90b2a43fa888ca571476294c5228a31132a12ac8885127876e1a32891d123224b43d44a45123a24214ec87d51219292447e34b8940a23b007c00d8110a2370d6c4c7511981ae0c2288bc4c1004544563d387d0a227072c1a751119da60b7c2ca8f2ca21f200439b87a10612184c2674bc397861f8a886c4c30c65257e2c8895f1f91442e2558b971e6a133287ec693118d43ee33083b71dc93cf62518b8a9dcb1a34496c6170ce91d663ac81810a6a24b24f2cba71e7a40224afc7890b8124b677285288eb314d449685290c3a189487e895f084e1d6432f8535086a19d4151910b14361a54512475984ca1a3434483a50bc2288449d85bf0fd21d6456e89b492c3100c2d8495f925a43f429a85290c3a129c08a895f13ca43ec4b050ff8fb21f8c2e050fb8cbe14d421a82890cea0a8c87d910b08b210542f890ff221a1a5451f8a4113f2178c20183e51d8144365278a031de629542c88fc905c219247b150ff94661a5451449618a6a10d432f86750546442c87f896093cb43f44f284270a6a0454294862504ca1a3434483a50bc216fc3f187e90f461d6456e89b7115a039461749e5884e14d4294862521fa2792555c3e51e35279634686890bc209942df87e90eb20e94132893106ee0b9c1dc892892bf24b487e85350a5204545558535086a197c4f2861d12be19d24f2c9e514852aae4a38625094e099434683a5138228bc5258a5105c219242c78aaaa217128c87d495f850e0a8c00c84a312bd43f629a8ab38a52187432f8bba93cb1a5452c49e386b62e52496c92d0a6a128c4aec1c30b1524b687e818b039a109c4ae826502de072c7cb892d1486278c55986931561278e2c885c10fd21d645d389e50d26278a87dd0fb12bf0fe423e495d839a1a34499c64f0a1124b6499895d12be16442e087e90eb20df416e82e7125a0d543288960987f014c61f51098eb20df2883c35b1325441634b8a22a2071a4c51150fd8a6a43f4284864f0d2a1a5c52d51018d26293a87fc695129543f60e58fb50a1143ee00c828692c70324089496192c21a4c4b150f98be2181a87bcbbd0aee31f287ac6931295403e330900e95f3029457c48a7818e229a580c0a516011dd605787749f530f8c7d44c9f80aa327a86ec0b105a50ec616383b096730b2c59c424f857e093a864c63f219142d62ec90b4a11702ec845507b806241ea7f0c6351fc12b660548ad8963f02a458f47ed858e1fb2250c0b30941435e05887ea8db7051436d50bd8a664372846c47f2179309e1cf8c26a09b00bc8464c838a8641325d1c53719050276051809c972301c403a8ba300e62bd45c84fb785e2435a745c0f91f6d342e7468e8b0832342a879d0ed012143c60228224a1df110421f84b9078e137a5e4c441087e00841e98bc9050943b600c8280a1d70e2c29440058b5e0012874c6710cde439e0c290e58a5218c478550e389ea3dea870c6270719437e1098294a1bb061485f50db85ee0d3286cc3a52021435e1cb838c8ba7))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2e890918307023e2c25d84449f17460c7c583810cf2176c31a86610a7e19d451d8427227229342c88373148a265477882df04263f9c8bd85e10f6e1a24769864f1461463607d85109f17460c2208f8b23060e048b49120a31742ec1c651898a7e021c1f8847ca3030a0478551698a7e176c31a91689f17460c2209183070218d42ed853f1f1645a65dd91689f170e0429f85db2302164431a867922722eec34b8901131a084c16f835b1f1546068c18441070218d42ed853f177646028c3c62f071946061c0917122d314fc2ed879322d145ee39c87c7061a45ec2d347e98fd21f9c382879123013b7676e8658a30b285403e890aa3070e0425c8533031614a28c0c07d08aa067c8bdc3d901ae137a81fc7e30f9a16ca3acc533097201342dfc04909bd0e062df903f22f6288c2df9139070211043ac90e8a2ff12b4830517d8ffe19628bdc5bf220543ee16d82baa07f16fc49d4ab985be40fa2dfc38121f61e4c2df8ab90bb614ec3ac9168a2f312ac7ba5177927a24dc8bac4a91eeb0f947e48f750fa145ce255912789522a5a87dc5bf0a12193c89347598bb60e643ac90faa2e31a5c51f516f87d2442a8b6c23904c516fe2df83810bb611022dfc5bf1fdd45ae07184cea00f12ac1f284cc9e7b198480347598a861d622dfc5bf07023cf433c879322d614ec8b4d1690b1545ae33c84430042006c1e38225224a45b433088c51212284c8b58a4ca2db1a4c330914512162854527916b873614f41f4821317ca19d279ec5bf0702448c25591451e7a45ac5098951149945ae3498a4f12a228528b4c4451716006c0f3808ca2cf01341fc5165895625428b1c16f04ca3c2a5fec3e917f925461f4889f92a21e9426645bf8b7e3fba3c9c4a3088116fe55c87930b7e449433c853b113d453e1f28a0295730e0422045bfa24a0e043498793157203940c88427224619e448584ab0a76128c2c581d9099e1ea438281a100ee3bd41ec85bf149e0a3c8ae4ab98d26109c8a7479383220e043ac844087030e042ee8793157244e449d8a2321d323ec50e8a1f130e084c16f835b1bbd2ae63c9910291cb13946a647938f260e0433791608f7b09945cd47938702176c2ee84270f7a1e4c46185db0cde251c8748ab911ca284255ccab90d262ada874c5dd120d1e4e1c085dd0bb61ef489290e922c61e4c10983e922ba4512536c69311891e4e1c085dd0bb61ef445f87930d2629323c9c3810cde44948749163084e01f43c983e114d9458e1c085db22c61a4c50951638bb628528aec0e5227e31fa89dc0e312d143a61c090e90d26177448450e98bba242a5d8c5a112d344ec3e847bd8cde2f24874478987d216821c0c7890a6a2ec48ae8969070217843de8427143a28847f388faa2c3062c1db852922bf18943464fe78b22084c7f3515d927625a63c48535176243b43de8969118614d41c085e121da109c450915d0b2216ec3f187c722be226a8aed0ed117d25a65d8878922721ef4213915d01ca25a4525890714a2264c10982df061a1cec3e78c3092d314d41c085e1227225a25f1c2df0c961aaa4b4c0e512d216442dd87e30e721f1c8b0890917c626528b0c0e513c6457c4744969949a29244c7859512d2278a8afc2131eb50e06330868f0d12189430b83810a5145764a38535084e4484251858b128616448a385e10b761f8c3e391559f9224da8a3c1c70d1d25862ca85e312c12ec65d89102a2830b7c1834bb18f1214d45d8914521db19841cd818521d92ec67f787bd0f12449429a8bb1113f29340728909042619e4251858b03b2227c26990e787ca280244fc7a50f521f3c382889f18fd3bbe7779022976303943498a4f1762242c10990e69fcf16ec7f387e2a1cf16440728f6d13c6265a5d8c5910d2614d4485821317623f9e3e385a297630bdc21387010fc62e6c13286790946162c0ec81c7033605bc1ca48e38946162a44fc1a107b201dc23e478da282252a3c4c7bd0f121e3444f8a212272287447d898704260b7c471873b060e0d6c51148e38b221f3c2d1489f92761e363de878911c61e345d888c3084e44e44718fe721ce164446583e912a2227c10990cb0f921f542dd85e10d1218e432788ab11aa0b7c25486d8a1cf238c46d4fe7917e226c45a915511492ec645088e38a6e2f24873478d8f7a109c3c688e31422241c5258a5107d2084c03e858f12cb11547d385a691cb0fa403e879291c71ef43c4878d01ca44e421388e311ca259450949699fce1cea4b2c3e912a21e9426949518f9e3f0a472c4270f7a1e2489c878d149a238e07291470a62238c2c888e507d21e4c03e88e913c63da47e148e5930a23e44f182131ed9238e072898f1206283452482df0c82278c03e85950e6a1cf4355870317611e3621388e312a223944b2896907d201f42c784550f1a1f1c2d048e3884e238a8adc6890bc216ea471c9391286238c03e83e922b311547d38fc2a2af124c2f086069dcb011404a4789a2061e248738ee5118a439c87e515584260b7c8a9c35b181e432a8a8c2df06b60c1a873c5370736439a772cee51fdd3fc61e98ff09dcb1ef48929153084e4544509807d1dca29328a9c7bd224a109c8a887bd12111e4e07284550f1a1e4c3d1870509a22ec65d884a702de14a28a8c693229f450c50a807d149e3b9610983e91dc9450e349890aa1e7) (ReplayFast.packedGroup 6 0x2e8a873c4cd22b63fbc484915b241a440c2ed86611dc2448c892821321ce47968ff90a4899b456c266839b2206479489192091fdd47961cd818517933c2c354853d0ac62f22266d15b1fde0e6c3548661099a176c77090ed23f201dc8918d8b224a242451882130aa247940b7851b0f6e1f1c7ad51e59e1609948f251e3a3c60a5a876c5db21da1aa24b7c6450c8e267a266c661124e2a9c54984a90bb63b844b7821314e20f9426651f98bb6128c5c58efea1db14f42b190eca3d336d43d2519d8646095c1934bb98a8e2ee28adc17f23f1362e25584ad15092ac629e856122c11aa63548d8b22e22ac23dcc7b91db1362e34b8a4d0d531aa48754ab9a4060c1a354cd8b0b221aa455c82f70c3e0b748b4890123f6084c50583070e761f3c7d889f88d531aa487551498426452463f46a98d2e1aa48ad850315720bdc30f82dd1b16465490c83070e761f3c63f8a0123f60f8c509515b8d52164455c82f70c3e0b746c58a31121226548fd8a1322b6481451d515b957218c42a082dd04260bdc1cd81850a5a456c07d91951f19456e2a084df037e117c8774d8b95720bc48904ab9a1d61aa4908919d23d2150431a839b0b22487c33c8901146a47ec1098a0b08522ae425b864f2336362c8b4915a957328d490d8a29095a2ae2607cc0f0b45487e8f48a44a2b705bc8ad521d873605fc1c74ed38c823b4a8cec6a9233a448290bc5470d1d484e1f784dea3d31a5c8f4520d8ada2e8a8f4c6a9242e12dc31a839b23d2194c0bf8d8aa3d31aa490b84b70a06484c2a08635241a0e6c890919521d619e42c8864f23f624246c58a13042605bc214915ba3d21edc3f1915b0a3947a63e38739061e0c1c06b861123d2137a90bd2172437466c33c5217a41a484c90b90eaa433084c4845217a2421aa431a859123f628c44ca8a1305be481290ac3b50ca2436a909c6a91476484625c8f8aa41b1aa48cec39b020e0c9c1918541233a198433c836f0446087431b91ab1dae137c1e4864f0a2146ae10e82230045463e2bd8bee8d531aa433c51058bb611f2354c6a922e21aa4526499d9ec630c2354d105120244143549211241a26748d5839b21d644842c88a35042612ac55c918f09ee44e255cc98d22d2190455c5211a20a286a906ca45220b1a5c4ce91ab220a28ec2558a571eea2802905c7670d8147c630485a297872f0c8f3503b8f6a1f8428d91e70a8e17843484ed385be0d6c830499d8d523b4c8758a1b224216448cd9169148a26744808a29131a084c2548ab89da71aa488290eb0d2e44842c88a310952482c51d919b132a0b7c8f88ed30f6e10a481d8a1302de4832905c4a9073606149058df1142626541f482df241f19347bb520da3f6187c8fc520ba3f6187c0c291f987360edc1c746a9873618dc17886a9241647ec8fc8a1a984f0dbc61351f9a3f2290a8f5c7cb0f423d6c8f584cea4171aa417886370736441434b91fb1476295c904c7bd142547ee2ed8f3c8d530e6c31b86610a6e1aa425391fb21d619d42ed8a0b12a2286a8fdc6a9094e0e6c29b86370cc219d42ed90eb23f64412354c1850d520bc431b839b1b161a145e65207884e2e6a8e1d1c30e6948162148ed2a197084c1f490cb240348043e852039ed231fa900c7a72149133626691ffa22a31fa769c64d095a3b4a8fec985140e24e432684ad05be26948a051fb9eea25444f8518b81c60c2a86dc2f72316436a8cec39b003a46728fcca350f7a282a858c087216147de0df8161037947d61f28f76a3e7038c18451f185be19343ec51ef8efe1f428f6c1cb026a007417f91809da73cb476951eb81ae083419351e987b2169a8f3c5910b794796109829523c63d6a6c5c6611b1646025e4c185179214aa7c5c18507363e2c5e651e38e521f4a8f0d1190fe5477e7b48f5aa3bb084c7c646ed8e6e1bb28edc7b90b75476626891151f8547068e091b09d9715040c28ecaa3af10a4228514190ca23e44c283592217084c8a040158eca00523dec42907d2429488587a502de1f7c3de8f0aa3ab2d0420a51d387d242948e8d1150b513c9e16f84ab1e4d473e16f91cd8c92472e2548f76a393130489747af8f5e3b4a8e3c4c10c65471621383d908e5470e799851aa3831edc3d1c7a3214946fe8d78047037d46f60e38faa9ddf038c77751bb87c23c6a8adc54722b546e651d8697146946de313868aa36b178428e85470d1146ce40086588f1f12ac1f0849708521334228878f0f4946c6255851aa35f02440df51ad89563b628d5c56b174546a68638a00a34f46544295169a2d229128d2d199071946568c99194935b18ec320863d135924ae320863f125546368c684dea3470d2c32a51a1838e06ea8cfd199071d46760c19180a3370e6c0bf8df0a3330bf417f8022a32f190431f8988a32b26541ac8874a3270d6c1af8858a323111423d499d8c7e19044ce518f85ee0ed4328918b06a93d9e0758f6703bd460e1e3843e9f73014c7dc5119894e184c88c84dea2d30d6c4c64f8b83aa3ca2764c16f0a3d37c617b83b5071d37be6f78df1083a105c67b4df19be2139472e4def9cb213946f74ec3878e110a3d7c7af0f6d303e3068c0e87030e048c191691f1534c67618ec9083234c2825d04b10013e2e7c590eaa2f717745dd4f8b8702460c7c59169a2d211027c5d1831f1611027f3c21322f5)) (q (ReplayFast.packedGroup 6 0x4a9629990ce981f182460752a3815a1fec0324eef85be0d6c77752a188fe127294fc04d04494a76908802301de0c8a94dc397064d4a660838c389fd718b47f5852c8aab155437952978876149a94ac6730b1549c62c887cf0fbe49c42d15293809a48b23afc0510ebd4a4601480bb032602ac0bc924100c54a3e24383c3080d4a3605d8178a5170a0c13f82090b954a262bf84a4a50f1174047801b08794a162f785cca17f14cc85f52838f421dea940c22b0b6549fe1cd838ea4fb109c2e5527ba2f61aa293cc4e51cd949de17086aaa4eb33ec2d78d16829f02bc059814ea4e71f2c3f08c3124e3479c1068265056549be31a863309ae0c9a5d4c399175148e65d7827b230d2ebe2ec8bae8f2711042ed8793171522a60f888a921851dd62408774849f0cd4127522f827248aa5abc54716ad2da60458b68a3370e7c8cd4c598a6e31627ccc5c91f3142d61cc90b4a0f7029c83d50678a6248e2828c397245d3f0602a90509f47014c7d144778156419a23ac4770cde11d2655c33121851fae160901f1f421faa119c5af19563f041194b71883a00b40314003827e1dd420d8f050e3a00440018b70a4db01c4653526ba46e1aa292bc53124ad49a60258f190219499e06f901aa4cb00f403652638f9616a2930c39d043e0c8292fc0e5203549761ce8674a4b7012c1fa52598ad2162a792cf471e4a406a3d9c4ab01c2133c3d98f46a4af15842c5510da41a443292ac99706b6252a927d24f127d494e0938350a4a307341a7524f86b6262a926c6250c4e03528cac69322a545a68b489409da73b4c7bcd1951ef1492e4fe85e313fd49260e6834aa48f29542ca8a58a48b08dc10552438a0e19e2920cf870d6d48fe0db81cb02d948f60ad834aa47712ac26851c7809604420c1c0230306467a260c4c107ad2afe32991c695472afc5514f4b9e82124c7a5429384d60a4a91cc55f02293fb62fc85cc99ab1a4c43b4cc79b36339c66a8cc69fc73f8c2de46f19fda1bc291bc6610736382291ac1d5071d3f5625f8fd4a46709ac1bb52318b2a178c7094ad980662b62917c2f1064548b61e380229e070b84781522b817204825abc48916ad25b64b688e68df31be4050522987a610f2913c26b138527be0e280d4924f27bc493522589ca329a74cc2ef1fa934466888e9908323a6a720ce4119cd449e6c591271511488e0c08528a44300a4031521f878a484290ec9c504d62962560c1d302d925b649a826b12d927be560826b13dd4436329910ca43709fc2e8521981e6008a908c2f305ea008a907c4971241483617c920c901f011c407520d85f6008a839c05520e548264e183a91329416682c83508f1b1e344a35205824e0d2a8fec107065147e632984c305f618ca8f6c4ad0aa23d028dec6750a7a19e28d3c6531e913dce0458f72a33703e419451938c620d328a9c87714b60d7c4a54bed8a262fb42845141936a0ea44c34beb82662faa883c0cb019a18ca835c5d90cba19d24b7c63b12dd2da62a18b6892ef0b8416f8976a097159c09984fe954718f45514f8b8bb20e8432e8e098a7a19d2702c4c5087d37f64c3835b1275217683583068f7b1a4c42e44cd9c12336420d8e0485fb3e2c17b82fd0f7a133431a86a90736140428391ed23f648448cd9193232e37f44ff890714220f8c82586589bfb465c1cd91ed06e216442209153220e47f46fe9141233b27d44c1811b10c5466e7bc8371128e24fc4948853127a441c220811b1bf9453e4c98873023628ba883c591085247f27c5d107099a18d435491fb05fa14042838f8b0d263fbc43b8a33142a280c2c8835f0c7e450676e8fb09f17133435485070a02441c31a91fb05fa3e2c8c991970cb220043e587372282453c4ff890707c641228a7c5911f62453a8a9d20511fd453e47b92031305441e3de915b224943b62c88fb0a197072c0dd4f79a34e0d744944ba384ca2e8a62cc1850a5917de1488c5885fb0bf40bf839b05ee0ecc1c742fd8f7a0bf435484cd0a0e25242fb8fef1da63e3416f89949747109c2e045f7a432252217ec6610d5214f42668635073619d43de850723360dc48fd915b0c62189c17e8ba3076e1a343458239188616042fb84411ef207047eb90f104c53de63178631020a13741eb91989da746544a44bcd8b2216ea3dec4cd07360bc4083919c899b13343de82f105ee441c3de82f705e2187c16e84cd0b2243b48fd8bcd1ef2453c2558ed311d2432c4c2514f91fe262c504821322a53de649f8929127212ac3208f78a1db1ef417b82f1099a2f26874893a8f7b456c7f7915b099a450c8ad84cd23f21ef45e4869322464494109914f23c91ef6354863723f6198429e839b0cea43b434991230f7a2852876c39b030a46f41c74bc9873606148768bc8a20f251c48389930426441c16f864110160c1a769c5911da5481649f898b06b6480e16f91dc9f170ed490e4a27a3560c824b5c4ab0952289a266c4cd0c3e47ec17b82f105ba18c44b58bcd1446449452b9123240624224b5c6a91746288c4b58a5721ce164451d84ab2406246c4878f8b11d9480e10991e523ff0fa4509496b92a625b4497895b07d216442558f770c9625aa873c3b7164d3e2e1f4920e979b18c47c54ba38ac22f32266c4cd22b63fba266d1f9099a439c3548ba30736456c9049122a3f3456c8814ba38abe) (q (ReplayFast.packedGroup 6 0xa346f4532b944623140728948a44714dc9115327a64e104a994c54308e54c9e99385d525ca17c2533c0af14ce40a2993d2e50be231b42e8532581723e8a991c1ab263d4c862488780a63f010c0894c13808e18d460952a18096044a814c44925411276814849ca63b162428952f7808e4bda98dc3c707f14c5e0088406a62b0e4c0e6838c8b0f161c252531388d612926cdc2db04fd0c4e317831506260bcc17a83d7009e008a5e2c4ab178a1462668c213127d331e109890a998b12b42734cc19b36331c6608cc5027a3342988c02107f14bce25580e1099d476e29e8b6e9dc710a48ed85189b7b0a3c1468dbc9b4f177c7714d6f9c6204fc6fc4d6b895a2f8a679c1971add32de0b5806c996b35ac6d34cb3996a33cc659828b196d33ce146828f19e5340e0ca81de99e31d3c80c4cb5996a33c41488d02a5a312fc297512b8ce217bc8959284a383087c8cd50f7898a43c69748b8ea0830e6414e8f49839a3c2a5b7c65b0ce9169613d8399060b023c15c4297873a087c15940e78ad6260206ec0d70c6a18dc1ab85a516de037407382971e9237f214bc635142d039e06e82d1238243dc1ad830516de169406b866b0cda039c97981c100ee0b6c47e82970e4a1f1c820507d8d2e28a2820ca2b13ea0f9482440e78a0a0d5c06b8f49231d037633685a501ae19ac8e090f716de0c141ad904125e6070431a8a1701ca03740738a2b026e27d41f292d121e22ef461d80b104b21424577857520f943c6336866b0382011431a863707e60fe4619802121e14b4609b863517b62eac5f78be5016a142402392f70aea2fa44b9841b16ba056c56b504186ae1414820918f8d2e263287bd1c1060a2dbc2d2835701ae19ac33686350cd218dc5188a4d144614140728a45118a070450083e5231e011487b8c7b182a0fe401090f11ee60fca87bc66d0cd6070402286351446293450083e50c6e125c5098c3321e20964010816d03a60fe487b518fa31e2eaa7a4c6170c3e3d24096824502d94706988931316dd410630b861f1e9204b4126816c97db0fa47e14b6f8b4a2dbc820813d028e2d6433586350c6e1874769931709f613dc2c58beca0832dbc2d280d70c6a4c5c98d886701ca211c968816f2082151c31a8867262a18dc8d4869307ca454c2b591c110d5410631a866b20814c6e31b885296df18dc98d8b6f10a94c6e2d2813d028e2d645b7866b0c6a18dc4ac84f72083162c2894b6f8c6a21d40718a22813b410404e45a58b4a2dbc31b894896df2dbc2d2863514452dbe2d280e301ca21d40f288c48b4b2dbc31b893d0b4a4c4e31b931296df0d6c2d283570c3e18d498d8a1716de261a98dc5a501ca4c7498d81e525e54c761ad81e511494c6e2d283570c3e2dba98cc41b17d12dbe0e38bd88b4b2dbc2d253178c6e21a41af893c8b4b18dc31a85a506be24ec07088a103ce44822d2c637218e214c98a86371da60d5c30b861f0c6a19a4182886707ca181c2f088710c7a163c2d287c90f8a16cc11381c706994c56437863706be250a989c50522414bd63498a3296df2dbc97a9311060a0d5c30b861f04a6091c5ae835117a64c3c19a899ea62318dc49e52f596de056497a530f86b6262297ac63704a621a40a4930d060a24f25b7d2f50c6e091c30b861f06ae071c1a68ed296c32d84601833516dd4bd62828617038e17ec97a530d84be2b5a5b0c33306622d82985c0af015a31120fbc1f103ee0c1a984c611060d2136349884c93c3278494753079ec61682982c2cd057e312a117c2bf045d004e009822ea60711a41f9530188d22e3297fcfe501014bf631b896701ca236a5b8c0af16e137f66fe8a22a5f7039446a52f98082203297bc6351019228e46680e311454bd63458678a5e718d431b8a17127a039445c52f1881e13fa977c2e104d60df2976c63507422d12975c4f50e4d0f4e1e9852308894ba60e785269f0717847c14ac580322b12973c043012944368868022a5cb193c2b8868ca46b073c91a52e3897e48a24dfc90514a209ac4df42d380a20b4a171c2e306110b4e029805719b5086605682bd03e600ac14582d30e5a0862970c051015a0af437947ef85821fba3fdc7fb11dd4b7e31a865f0a6619d27b3c0b91ecd4b7601d8090a5b7011404852d98df20f1c0504f2b9e3612a479552cf87520b9c1bb4f55895a3d526b2d2cf1aca065c70852d78522029c78652d58192033429452d38a82137a597c369165d2cf62518b3ca5a319b433581baa59f06646b24d638332064c6b152cd8c6e0c8c3338632a32718948c952cb94aa26fc1d489909c2b17241404005891e00126d8c0a300c935d630984ea9ad335a40cb81931ae935a66b481991c29369e6d38d469ae335c469d4daf9b5a06546db4da79b7206546d74d719b4e06546d84d659ae2064c6b252c98056018a0f0c1e10e1a1cc2200c05708021e02963c0bd02414b16883810aa58736ec13f52c1804e018a95fc41b1b454aee00b92baa57b0b9c1bc4cc1828e07646cd8cc1198d4aee00f83f692e725cc08f52b9827205046a04de59bd60cc46f24e739ce6399c19b8e9e9ce70cd41998e728edb1db436552b79fba0a7410552b5826a005c03652b3948e21dc0ed88c68bdb12442f652b19fae098a957c439171d4ab629885610a5105560aa92ab818e04d2954c98506b624e2953c0e51729) (ReplayFast.packedGroup 6 0x350c0098d4b04ea34dc24080b3000632b404b8d3b04a2096c69c8d41066a08c2215c261257109260098d4b04ea34dc24080b3000632b412c8d391672092213ac0131a96120404b8d3b046a070c0e481c7195a34d46a68d43015e139413a422d84b63502009c013195a08d469b80971a76097c69f82bf0162004c65682591a7208d469b80971a7608b413092b91a6607440e581d30f82350c69a8d4d1fbe01c43b98c9e845b025c69d842b1a9a1dcc1168071001634d40e581cd1a66350c3ad83370fd510ae21581d31a6510ae0e78d3503aa350c04b8d3b066e10ac3f5cf710fd51dce24687731a8d1fae6a180971a76004c65682590f87430c69c422d802632b412c8d39012e34ec02a86f3203e3c1448c87c1045a34ca3e0c0971a7607446a182611a820cc483b422d802632b412c8d39012e34ec02a875b189a07346a1822d04911d6e0098cad012e34ec08f8335049309846a04013812e34ec02a80131a86071c0e881cd03aa17b469b8d331a6a31346a680ab00e209246a387730eb63c14576871d1a82138412e8f7b1a7e351415f802d10311d6e0098d4303aa35342f681cd038e34dc05582491a8e1dcc69a8071012e34ec02a86bb11de34e43ad86f28ee7122460e8d488eb7025c69d82bf0eb509260098d43039a34d403881c71a6e02ac0ea8d4d03a234cc62685ed012e34ec24684e5212a41cc7828d3f0d7623bc3e140138026181469f4013802634cc0e28d370156072c69a807103a6353404b8d3b059601542fc90d71a9e4c8439540138492004c2fc8d4e8493025c69d833705961f041248d370156211459887728f87094c69c47c18dd2246404b8d3b066e154c86180ad0ee734e43adc2531a7d1c5e7b580688bdb071c0e88d37027e34ca1d5cdbb050d08f604b8d3b03a607540e48d331a86435469b4097812e08f469b8235038a32b43b98d32847b08f41268cac847b025c0a5823c812f4d2404b80b1015a091669b82351959025e11e82451f2a1c5c3978f51075632b411f8d390bda025c6a345ed8bda350c3e0875b1a991f060e981cf1a6631345b1475b80ae12343f5881516724d0a04bc0970e6308e4010840e8e2f025c0fc8d391daa1ddc69e45ed83a207340ea8d33189a42546a64245812e1ad439583ab195a08d4122823f1a6e34fc69c8ed51a7a0af414590dc8757091c1208d3f1a72095605688ee812f090469c8097269109260e281c31a661e1c69a4097849a32b4015832b015a018435a875b1f2a080404b8d428403071c0e881cd1a6e329c6994097815a0b043fd83ab05120a2c69e83731dbd00960e7868c8027025c0098d37038a070c0e481c71a6634d46a68d43028600946a08d3b04ba0954100401382963504009824b1a75004e09b8097027e34cc38b8d47015601440e88d43059e072c69a80710de61f0480f87c31f8e3f7c7e281d31a9a19fc12485ed0b6e004c27087308027004c20547319a9a34d4288850f0aea43042ac85171a92111422083c7097642aa38bc4fb1ef61054288850f079e0b5e29c84de849316bc3fa8d46840309d427084e50826351a04bc48f0922122c6a38d4d25d63522012c097038e07340ea8d371a6a353438b8071027e009465640979a860b3c04b8235048a092469b8d3f1a824ae4058833305ae1cbc3958fad0eb61e1c1d78d350cfe1cc204bcd43195a080403880010016025c69a81c31a6e04fc03086b504963e545b18d40840332b41008773828608f61258d40840332b46a182cf165234dc0e181c91a6a35342488201005634e411d823d04ab02b469f42018392353433f84910386313469a82cf00a620640568d3f048635041998b630dd209541d887731a7a0dcc1008d9a965332b46a182cf022e0764055824b048235040b68d3911de0ccc48e86b510e21d6c5944717839a075469a8d4d00e21c5c012c491048a34fc16180b1004a3ff238bc1d51a9a12440e68d3500e232b4055871705864d22653c3531a6908f605e80711f462a7c199802b04791c5e9128d4700e249b454f84e1005a3dec6a24231846a34dc0598141046216bc6a781d51a9a07342728d3500e2329c15f85fb1a7d08c60f882351a6e050411887171e0a048c27281d51a9908b619981f1059608b438b8fdf1e0a3f1c005811e96730ccc11a8d370282093469d81f1059608b459c87171a6a3c1409184e50e63073c6a6436586ca1d2c3984235a07a351c0e38d43049a08d469d534b9682103a9a4c2471a7d40f60b38b2380da239600d840e846b096469c82611a8232ac38b8f050662070c0e288e5269234d2006c053066e00347e38b231fbe003c11a400d8016003481e4777857a1dda9a4d0031a650d1e2418346847b350411e8d38a68f0b043c0534580e60b1c7e34c49879231229a1c15b1a654d0612f8d3e91cb071469981c911c94cfe0578064a67b056c369533b82520d3a002c0b5059a106c002518388b2460a5eecbdd20310a9e153880ea673160427f50db8ca20ed41cb868b0bde436a993d327183a103c01083d104722b941dc85f0a66f0c8479f804902194cd6432893906be284a999c4b725e14cc634b886c852f177416d82969edf45c45264d659aca3dba997c98f075226f2996c8e911e20ea448546c3816a1b0a993cc1d264d4c569048a5a9bd3163c2da4d5787324c526a8cd51051e0a2c6ab4d519aa2)))) (q (q (ReplayFast.packedGroup 6 0xfda767d1ef1d9d47a629b927aa3c71774976518d8a8614b40d49090a30347a478d511785ba1fca889c2e7067143768f48aaaa1ab0bdc1da834d069e072c00650d18a762dba6f8c6511be20bdc1da9112a1971c9c21650c383d63eea860c5df177541960f488e2a0ab163c1f491e9172d308e31a8c2291c714ec471503f8b1e16c20f0c0b103c140f607284d29f83013498882249f4703940cd4f9987e60fe40238efe9beb168c7b48df49ee7495452d4d6f9ade344a70bc06f00a2028c70b45b38b2a178c2d94f71944a039446346918ade3dc42958527039a18943484f718cde002a7b5c56d24453cf632883b906993b6e0d681ec9a8713746a14d558b1212926a8c04b20c935066a08d511aa93b162f085b2829b076c08d814c9c0f09f41054dff8096137478c81109beb0b841864deb873606148c04de79c5637cc09f8cfa9b9f163c3c44dc98bae3cf26d2c2e70fe51db601983eb0eda02026cdc2131a9f1f2c39b8d4da612168a24ac4950c5a4aba6a5c69b15c90cde7238e51066e37aa0f0c1e121ad000e24080029a9305149484d47908a167478f801902152176170885c9a4f4ba40c74d259a4e112c6924d459ac2381a6a1c04b223a0fe26a0c0771aa2379c1488df49a7f006400e810c9a7b012c5784d3b808e2bc20aac1551a7307449724d378752280a631c48918c5206602882bf1031033606691169a6b16f46e483769a674ba476246ed8086023a0a6c0df06b205343768b948f5f152425687af1e812e7e5cf865899bb17bc5b24ccf8ac6488a65bc5d720a932b6010827e994f10e45874c9f82c6499263ac36f233531368f185a2987f176413d839905712f662ed8eda976b177411090fa96c7040c1184b5f8bde1a2a58ac65d16292d161f890aa86d70bbc1b580fd06492ce6177836b17b12ca61d081ba95db0bbc1b591a6959b0e7410f8b2e94cf177c15882bb0ce60e647cc847894bb11f423c8973878e111248cc63d147123662b88bea908b007c00d810a902b20546d28dff0292337240ac815199e050c6e74815827a04ec68c47fba1e6165481f47eb85c2084c977826b21be065c18647c381ca409426947c18cbe14d43dfc63724b91dce1cf8bb48ebf1b74075475b84d64b3a3acc54123191c5e0b78ba68d93432c0b645ed8bb209ec2e845578046166c13e84948a5f04243ac8230892b10e458c442b8736198431a8b44868f177c7b9425b8c5e188c1a6409f8162027a122c85910ee0ea442f423d8c3e19d211ac45f1b8508c6178929a845b00b420e933e840300b4100422b88364cfa100c41d14cd027e1618fc6812f176415d40698b920a1a009c287202e0a02006d01721760e52005c6890c46172a000c0971a76004c6a5822b0002002c65682351a6e00346a681d303aa073c6998d431a6a3134165833700e201a47d1849512e501a60068d4d001632b41188d47026e01b400d8acc801b002c65682311a8e003409b8b22801b004c6a5800b195a08d469b8577090608ac04b8d3b00aa003469981d10396350c69a82cb00e21bcc38681e2801b004c6a58483045608c46a380971a7600340e68d4305960cdc2098c1d09c2352403a8c3e801b002c65680971a76003415f8d3f045a025c69d800b195a34d40098d4b046a34dc2bb84830462351c57686eb0eca104c60e84e11a92145c2ab400d9a6a01c462680131a96120c0058cad045608c46a380971a7649b47d184e1066a10546a0801b196d002e00080131a9608c46a3841d1dd23512000c0131a96000423f8d490906353411892eb1a8d00060098d4b045608041228d37000232b40068d4303a234cc03481d51a9a15dc0e68c4d012e34ec005816b1a820cd44b9400b800232b40098d4b0456080400580971a76322c69c86c9268101a600580131a9608ac04b8d3b026e4ae4645825b1a721b2469f400d8026352c1158201000232b400582451a6e08c46a380971a76015416586f30e1a003469981d31a9a15dc0f1813709f6105400d806c801b025c69d80131a9608ac00582cb11b1002e0098d4b045608c46a380971a7601d4038809f1a9234d41e681cb039a34cc6a1800d09c21052000c2451a6e004c6a5822b012e34ec03480710002002c69a81cb039a34cc6a1813f21a22d7a034c2451a6e004c6a5822b0402025c69d823d0f7e35341658d430bda01a435f879d094109263ce849a848b004c6a5822b0402025c69d82350386071c6568d351a8601c416587be845702bc05982448403080465682311a8e004c6a580971a76103c2098c1d00360f141e784e11a9211d4036807518ea04dc0958d331f82350c0e681d51a6a14bc6a6851714b908061188d470402103c60e83c51a92351403a82488403025c69d82cb0456350c2f6871704010926016875e8463004c6a582311a66071469b80b3039634d403880971a7601540e88d430596074c6a68249195a106c1a34249812e34ec02a80131a9608c469981c51a6e02cc24081cb1a6a01c40e88d4305963f1c7ef8fc502b60924036832b00824ad46a284e104eb105c58342318026352c24080971a76015413a8d37016608c42728d4d03aa073c6a18d35189a0b2c19b80711f8e3e8c7ef8137027e32b4124c0971a76322c3e142318026352c13a8d37016612040018cad0492350c0e68d35046210ac9364231812e34ec15f8d3f0492) (q (ReplayFast.packedGroup 6 0x19ea9c3c21d235616646a253858b3210f290cd3410a1d409e0e181c09cef176c77a4e4993f21584501403180620a3c0f9807f204e1fb26f6c1032431349604585431866070c0df4cbb9a4a32ea6f2c4191ced0cde19b8e491bca37b29c1c3bf07d54e062ed8a98a6ff041c3b9863125a54df658a86a8a6f7038478153798c6a14e45b74e438832390a86ec3e50b1e43729bbc10725a52fe62998bf8a6eb120420353738a2a10f29b8c1bb1af206da9b7c3a105654dae1d0936aa6db1f3c3c4536b81164da62ef82baa6cf1e946dac58f1b6940c62c09030a6cb041c1cf92d31ce718c41914e558bf6098a729ce551ca5380e7398e02a6c705046754e558b5e39529b0c5dd0f7d4c4e2c78f02a3970f948e54bd5872e2f6211ec6610bb208f45ea47eb8f921f4c3a787290e7e1faa978d2c30ba149061dc92e4a21b0ed45af4e9396da3f2c29d842c8d4702d43514d899d26364c05a8d889d27029c0548e929dd740f40728eea9adb01bc03a8d6c9f7301c47dc45238a4648a2727c399071938365188a5b0aa228ea31dc63f0c75358676b84de957f2afc88643b187620dd43ae8f8702f528662568a189a8b197c31984c7898e35126afc1eb0a7a2ca26a2c4c5004503a6053802f01d109ce6b08d451abe113c70641f583ea0b141394dcba51a49048d84cc99b96344c09e8cc89b9704ec0a18dca9b4336846fc814919ad20161cc827b100935f67268d7d051a393a7a1cf430cb12a6631a8a98a5070e045df4e49866a39226decdbd00014916989894281d302ec0cb80e8a413034429a90f7242146c601480ab028a01828abc39d043e0ca2812c2131bbd30e61b48c389ec718c425d84bd23561dca781c3e912d21e22778c479216611ca762cf1b2506107a6facbb10b1e3d8a5d8c58f1f6109e613c859b248929b61dc901091531ce47e147cd8ca215bc34647c3895a152441247398806192433887c90fa21f143bf903f22ae3b32380c3a1118919f68128f0286f329b433e8a450f8629b41bc8a3a8af30f945d8437994da29345368a0114da294c2c78673073a0e842bc88c505123bc40b98a230cfa482434a867906f20f642d087c90e9e40641d292e486f3193c2c784b702e620ec41e84df0a06035c43a8df503b6085c0cd87010dfa1ce43e387cd1e661d3c80d85a106f240641ac83dd0c1612d41d288a91d8a1a2a2bcd20914da0e8414488c501ca3ce43cf87a91e661c1477881731e8e15e48d84fa383b61eca069c18f0396034c00f92f094bb19cc3388a5c94db1a5c9b092091f4619f43e18a410c7a29b451a82e110da290431e8503143612ac79c879f0d56163c51f53618cfa0e6434b89ba9f6741ec7d98fcea6bf299c30352098cfa0e7489047a38ea60f943d15025831e034c00f81cf081e2faa7dfd20d0046166c7f04fa38cfa0e841ce8fa3229603948904fa38cfa0e841ce8697222244848a5850301be21b2089c01f0036044a781c62f0c5a38c609880d48cfb141433e48a3914622b2678c2fb02252f7610d82210045228e46383a9114921568128f388cfb14043e183a1073a0e64144867d10aa22ec9ac88b7115a2284781884690ab140442a9125127e24ec49888530c9e159434484ab02e64bcc3d9879f03b217bc79988e3128e147c214893890ab140442a88a31432440c43389b50c9e1594346835f01be05cc1d28bdc9147039445189b910d62464536c35f12ab202c80d48a381ca12ac79c879f0f521e9c799874f0e7e20241bc885f06be3ef432c437985c205cc80d83790a36454c1d285471b8d21562808a3b1446215452d8ef11e72193c2b2868d02e61e7c1d28cf08cfb0e841ce82890cee29b4881912522461a4c07284ab1de23ce40b9879f1e661d3c28d867d20311f0e1d0839d07324d4c9af8955228a228c280906702de157c9a99103224a039471889c514061f0c80d83e10e7a285438188e303b23e8a718d353039619cc3498fbf1c612556282935e9147141483381cb0abe19cc7df8ed290ab215445180e101be2552718c10f07760dc49048dcb1c622156444884b01ca2152718c1cb038638c29afd3530cf14d763a8837ca6b70b847c653599142211c1af88c4a6af0f943e15355943e178c51053538ce64d0a4e6c947115e03944e64e319b9638c409c8df8a6a3091c7cb82b0a69f4aec4d0534da552284a9a4c2cb058e397a775ceeb06194d0e2b59341a19e193c99fc1cd0d192576833855f12b9045627b81cb02294cbe9978a4ea64317bc073531386be21ba988c6270c3e18ac31883aa9343349c29640d181a2063a273c4ad0aa2139a31dc6410c7626824d7c96f0c9a26ba357c4ad0aa21aba078c0f101fe008a2d9c6430b6543de21a90f69bd318f46f452e180e64b82661c487198509d624082748f83177c3e0457d8afa4c4a909c53f242547061b791c0967b176c59e52c181464b026d8c0271b614a360c9928ca50b17549424bbf8a662efa984c1ab0dd9060e1cd8182a5df175490d52e98bba40d2119c2cd04654ae688d8a4c914f005c4534e998c6e3a627eac65f1fa92a8e31d8aa2a097194c82551618ade458295ac3c5079e137a83cd07924554a6e9278a3aa52305040f14d03814a340a93dcfd70a06305292ec7790d7e018292ac047078e117c1fb52258b923c52869c62521a5411e8238eaaa303163c8c051ef878a) (ReplayFast.packedGroup 6 0x3d4011507f85f6494a81dc22306d540c61cc92389ecf128c9b583471906013498d4f3781920432770c1391ecd3a9681890bc9c93354c5004e138d26280a359c6b30cb138160f58b79216e2f6496d4d5d9582162a6a9c6931a6f06745014b9f8742022c2a181bc93fb176c77049f78a763812391c5430e4520a64148982936300ac83f48299a6e26c21efc2e704d60f7a413c5ef050d1fa66dd82848f730bdc0e981cf001a0d5233bc1cb06a9185695d8d608a5f17bc2ea91c28a372d7c1388627039e0e3a174c7df05d113a65f1917c890b05cc25687b888a70b7c6ef43df885212b40b98f370a3d0bae8f186350a824df20cec705033a146c2838862833b067438242e9a40e2efa0cec51b0a0214e486381370c6a27ec0ce91a905d245ec50089f511ee24dc31f821301be202c18742e99402067409b91a90a36140486389f5136224dc134c63f01be25520cec9fb0a3614e4863865b26c2067450081371d4a140429c865b26c206445ea88f70c6a0e5c58a8575026e19dc4f889ff00fa09a425c8e49255a14bc89c8bbf02de072c04a89fd233a109c39387e91aba35645e685af0496354a134c8f726da27fc4fb89f113ea209c4148137130646744fe84ad0852164431f8659100220243e5878b0fc21fcc3588f5b208a114c2e08bcd05d20bac10a83df029e12141348784833b0674500437ba55a158499f419d93f6431c28d85010aea18d433b88f70c2a0d744c1865113ea26c4914863f033a12e4724933f255906764ff826b0ca2196c4fb8173095a1ee41bd89f10f5a128c5ec8a5d00ee4ee42a384e90282067230ac51b0a0227ec47b85750cee27d44d8863f0c2a4ebc72489ff177e16441358427173e170230ac51b0a02431c4fd89f50c7e26c447b89f702e612b430a8e1313fe260c135865123660dee3a8903b074a0dea3dcc7b91e75185628d850113ea27dc25689b10c6a17bc2ea92290c4619444fe85cd1306163c13282e7221218529cec64f0ad61a329bec39b26f9431e38290c7273a22cc28d863513f6196c85b93cf278226c449b88f704264f329ced0c71166146c29c865b26c24f3c31a8107073e4ec47b189fb17b24b4c8df816f27824e729e7c35d14014e7628d850113ea26c44fd8e1391ee0b9c2ba867713fe16449ce826b1c2612b41be85e113ee1d4c72487450d1e0e9488953cd85c2377c4fe52298bde17549d78bb9238748a49c250c793063ab62b493b89d4f406c256817323853a961ab8863218e0d741cb8df1130536461358b9a9b1b03545a280229a5f43bc4d04cbb84e632ec0a18cbd9d4e32f422584491b1932f6752844f1b2132ee65d8d2f0892113c65e4ea79b263ab42268ea6a79707342b4868ca04f409c0df53c9839a4b929e3c10718714f160839050a77f084c42e42b987420ae29dbc1d109fd1b2612c86c8a3431c647eb8b78a2d707348d050e79a7e0c9a28dc51b13e52ac61bf93848a37146c38249e384f64e121c9c5ef175e09ec31786230726073c344451b8a36196c4fd8a01156222cc8b58bd5126e039487389f5185e1ea439f89e313064db62b4913897ab18dc5ea516b93e20fa49b6916b10c54db64f883e901c2134c3d287cf208a27f2558d3bf13e20fa4558916b8a0a27d48c089fc95634efc9db8937156227dc25589f110c645ac4fe87a50b1e4db29e1c2530c0d4f0629e839b216e2c5417e53bf8736196c5ec861f22b531ce63984d0a76f18dc32d853d216e4ec417e51c98b3247229cad3950ba121e61f48878a6830bc41b792609c0b177c3df452b8ac24ab4702852a8a37146c9db93410e091a462f784390d214d0629a856111c64d049dec1e90a1d329e2ed85ef08724a2c65353b7a76e27ca9dad3b513e14ede9db8704a77717bc13886890c4a073429453b78a3615842989341276e27ea9dcc65107721a329dbc9f113ea41544fe53b5972e27d29d9c4bf199d4ec631b839f16294ebe2f78561271609c49d6c6252757073495653a98b2209ac69a53a7841a2f82797c4a70c263cbc9564bfd97fa46ca9cdd39b0ea60df29d2c62f05e64e8e13f92848a3727cc28d8704a7430b6c9b58f9d03f60a1c32d939f9b4e185c9cbc5ef1d932d7c0ea86888e470e840458b69037e109c764470594021a5c4fc451b93624e5c3828bb9273e27ec28d872313ed146e29d84a30a351c8e25185db126e27fc47b821304d647941ec8ef5265201dc21390df0e462e6a9cfcbb913ee196c31b8bd90bb63b8429d84a3116605cc52e80771842218c2b48f4698434bcc0708c209e8f07a42c54bb98a76128c2b4858b038e09c2382d3970a76128c4d8865b26c24e7c28dc9f7095624dc459817301ca3ce43cf87a91e661c1428d8bb91e8d4e7e25185db01160d1c16d8dab17154e76173859104d6384c1be85e10ea61fe43ec864d13e906c602381b08573177c04582b8a453196c945922925854e16587938525094e5e9cb89f0a7370b9c32087d8a72f27dc4fd939713e612ac1f4889f13fd4e662148c18a72f27cc4fd83e90bde28044fe918113ea1a5c3fc89f8a72b48a431953938bc21fe211ec399047906361f783f103192f460ea8bd0a30f09ec8c385eca7233e6478e5297873640b2530ca6123fe29aa5f9c4c7252e008a2abc39b17e506361fb92af031a155a9c7c69b0c654e360778a26a717158434453898a6a))) (q (ReplayFast.packedGroup 6 0x4a541914015a32e00547f78993229e29444398a2f06ba196440387ff0fb61d043d589ff080635d427584ed074a183c2a38f7f0b61005634b80151ef201749fa898d15ea263c4c889891306100c2ca8859232e03141ec8f7b1f861f243e887ab0f8a1dfc2d884210bc205240a184ed0a8e1a3c26e81d11b4503164c4898308063de41ab936527f603143eb87cb01b23f0a062c8e9023226244c184030b2a21641ab85b50b62179c06c80c51f861dec3e884210e0605240a581a0823301dc03e8e7713090366474898307c626142518e77167a2f547eb872712e20a0c1358e8d083a3422062c82310421f2c7ad8fc3285e083401c820f20ee1d8438989710d3a12c406c811902e20bb4062405d9ef2465c1ae93f326622bd42ca869306ba21dc43493311ef20d5c9f48d53080601741ec8fc30f921d3c3e285b506620cb498384ad10d63cbc26e905110bd01761ae8869080616547bc835704521f5c3ee805d0f62184c19784ea84533de41ab835d10d2100c2ca85b50b620cb419a85e100ba1eb427584ed094e12b42a3886b029f4eac347405d8f961fcc87684a7095a2194851886b0946503c73b4015a32e196440387db10021f2c34b8015132226244c6898f134e3f0c1ec8983080643b42d889850bc250d200ad1970cb220043e5851100ba354c0a78fc307b200520a7c6590ffe1eac3a088070fb644044378a2b1492046c201859509da16c46ba8547227900568cb86590ffe1eac40387db10021f843e586930d2e3d6c7e190ed285e00e400a8af5137d00565d2859115ea005447e8a07167a2f542138d91136d005620284030b6a16c402a82290bc20054a1a8864802b046c27584ed096212b400a855880bb465c32c88090d621ffc40387db0efa20043e585e507b23f0c4fd886f1456292441b88351286100c766811b0b2a485c2028be30b6a10840a784b1095e08a402e87848bcb465c32c85110a72200439b92810b2218ec2f2878d128a23041ac88708f1b201c3ed87ff286e1e3449b528194924a044a1463ba32e1964288853910021cdc2c8863b1c924ddc4a2910b12094dde40387db0ffe50dc49e878d88061e342d8463b8f963d6c10685910fc22e8c8f1865b0c754a062ca94369ec73d8c9bb45e590d224f41ac88b8880b16542f284050b61485e2ca85e725011e362f087ab0e82214c3c6811b1aea13b41d29216a873196c8f152b185660aec76a92b0a7f74fec423543790021cdc3ff911917c550d673b8b3d0946176c3038fd70e4e0974823540f9f36495a4dfca0f17aa2cf44df920695eb17741ce86350a7245ec5b783bb15e94e36318940ea7130bc49c647b987661ee294bc661252d3d8632f93889a4b0e8469249af8c7e26ba273c64509cd000e055800286f7189c1bd435986b23d8273bc4a31ced155e29b8556a30f0e648c350f78a6a43da6b6c0711ad90e261c49310a42712ec90952d7857e4b5a189c6310625206605688188ff7178c3fd518d8ce24632a19c02b0d3d34ce25f8d32a68f02c49a345a58bb21692a18d40114a52e8e15c8ba316d150be1ee85930b4150b602191909e8b0b7c7a28658a857177461154298e4e11caa13c01b0112012c8c85425808600f49a88262a8471c9c050443f887e48a21bdc63106f550861e4925a91030f941f18880a83f1a4c527941da2063fbc8ba8a32a83718c425e84bb23560c92851c53f09be484c85154199ec6484c9fe50a3a81e0f648518324a82f1a4c881910127ea21dc50a864106ba2ff231dc6930c76384c8808fef142a21dc2c88fb1282b0d7476e5413810e013a8bfc2e722fd47f61cf91fca82318c4909940f85e642f45a292109aeb046c6ba83389433286450b540d838e1a3294ec36f24224a72a05ca2b185e287294ed29d003a289a9c6c36f072e4e3482854098ac22efa7a6c0e51e9a4a9a175c66105d5501e15f92a2a80b42dc33c519f8c5a18bc31180d51c1f074c0e8868c930315c44c04dcb8a2e372a042c3a1010a2ed26b8c18b0a59061e1cc801f002e061c8cf4d638ade2efa679cd711ac633cc7075403876e4b92a00c99106b625129ffc997146627148898876a43b487448553fda7fe088c10e93fca7ff0e7c59f8329020648429fec39f1bda484419153fb86ba22929fcc2f127ef0e5c3b093f7039a3c5a9fbc2f1072e1d8478a838ca1cf0bcc87353f58d26265a9f3c07d27cd4fce1ae8870a79f4f3c1594f3185ce09ac79853f186de1d8a9f7c5df15312bd69b0829715ea02829f6c16509bd1d6e4818a4b0eb626f29f5c903149609ac4de53e986ba21ba9f3c0e100014f9629889a09c0b497c0728f4c98eb0e642ee86611aae0acc15b861f216e3012613c637184e0e7c07c8c750c5638129f1c35b12854f8688d8942a7bf18fc31e8a2ca7bb1a5c480533b87724cea883d10702193ed62b585331f694f6e2b2858aa7b305842c553d79e7e19cc6b043558c460d529eac39f1c1146168c290fca7a707a40b653d182520d2a9e7cc05056d3b8e2ca8ee2a79b3c7c88353b18cc24f025eac66117a940868108d60a66f0bbc99b937d9e3e47e29b6c2db21694cfe29886749ed712fc7b55253995a10f291cd28b0b9d48a625c853323872684064852ca36718d432f84b90c6509de13b82b2a33b010c15d50bd821242f269dc4731a7611e2884c1590b15431e064818ea17b) (q (ReplayFast.packedGroup 6 0x1f842d08f5b07b208341b78761065e0d749038b3c865f1e843e58855065d25ae4b58a1893071d6c4c1835b27c645dc6fe49838eb60bf44fd8943117e28744c180e50e7a1e9ca0549fb819e1d6c32080151aa6196440087cb1f5e0cbc88189f98ad241924c1c943117e4a9c50e475b819e1d5628380148663164498340cf819e1a5c8b88d5322220ba68ba8a28819f260c1ab8015019e1d8c08086411c921a5c8b88a29137616448ab82e714822404201826b0eb61eb43eb85b5066a0cc427584ed06ee12b42a3875505d228d23adc1010f961d6c87684a72146282a4c1c6410cb220043e5898322e2354c7e49110933b27d45158fc9142d260e320865910021f2c067801502021a5c8b88d530eb63f0c87684a707b242ac505483586de455a3adc5910c8236949f889ba89971bb415d40cf8eb6190432c880109964484320878d0a7e196440087cb22e216447e183d9019d1e3632c88010f961a5c8b88d5321da282a3adc35b2241132e3ad91210c820b7c8b887cb0b223f0c3f984cb22211d6e3d09063106909de01082db17ba17741cc827685fb00543c68c2705fa0d6c00a878d127a24dc9f191750ab3141c6fe42fd8f1a14f400a81eb0c820bf42ac875b073e06ec32c88010f961e8442a8867839e238a3adc2fd002a1e340f585590c82196440087cb0f422154619875b09521ffc3d588e30a8e354c7e48f411491215626488671f924ed22acc64101ae03e432c88010f961cdc5ca915512850bf63c6853d002a07ac32088550ab20e7c0dd816f1306141c50e82fd0cb226d41ae880105ce4d722acc0150f1a190442a89830cb2200439b85070ab1260e0f58c330a0e3b74197c32f1439215632080d701f603e47a2893a8f1b19043c688550d2e0d5c00a8a1b145245a425480f9073e0c8c19482dd041a290451f8595133921563c6869710a9219e50e8a2b13f646ec50648558c82196440087e10f96286c5148a3f17fa12a42c88fc31eb6282c6d283d9041a26ec5d182fc906b24ec617893c8f1b150400a80fb0f1a0d5c34b9169073e4d94191876322ae50648df83d9147e0b744dd890102de3f0c1358bad0f9120869c683228f1b190432c88010fc21cdc3e5869713f228fc2c88fc31eb643b41ec820d14164dfc5d1878c8eb724f447e920314551ac620190888c1b0de433a437d860e183432c432d917e26f49f5875b05ce0ddc1be8a4f074a05bc0b98a37255a15848af42298cbe14c49b040cf8e6e0b7c8f04015819e264c1968229019e00549fa8859131e2294280819d130e3f241f280e112d108a6067801504520cb41cf863727ea1fe42b285f523b50cb6067918e84533de40678015125221648c793f50a024ecc4c3898b01c6500c42a8970819f190419682290cb220043d08873019e230c3588a2101c2134c52583e513fd1ac619686b10029033e067832d002a1ac451086410452292c5fe8a11134e3fba067c641065a08a432c88010e6e00544a3822910e6033c51086b18a0243aa202d3cd02190d764da826b11f50cb61ae9101065a10141ae864127d2196440087a1002a132443788bf0d2e4bcc51f8a370aca14c490c435d865a0054320835d13fa219a1aec64110420d7499887f90bc206741f28f75183212ac2138b5b10d51016202832d002a1ac441a9101002a0cb420286b1106a260c4fec35d19a920d64d388350cb645c44dfc7f90aca03142fac5f51fd120d617e883506ba213c42f886504d60fa499893931785269e32d89fc8d630cb47bc86b12202260e32088678cb220043e58fc91aa51ac63208f790cb2200439b832d0d6220d632088218cb220043e58fc903391e364a0910b120110161968641080a4fa432c88010f421e3441088bf10de038426992f3146e27ec1f087c114192086880821f0c6e196c16d863b216e4dac29b8a3f13f628343c78a368f1b19049f4865910021cdc358c86f019e250a202c01506f20cb432086b1043e1e3416d85dd25620d5c32c8801100e1f2c9388fc908091e36358821f002a0de41968641033a3f243e7880705da0d5c32c46b18c823de432c88010f963d6c106801506f20dc417645e58d262852196c0150bca0cb43208a1d11f6219c1ae865910021f8488891030ff217848f3826b280626d231dc65b26c10cb62f2832d0c822874433835d0cb2200440387cb13e643b450285df043e0e7431b82db24e20aec2f09355144a196c84786068bcb0cb400a85e506ba140499845e58bca005431d84af0c82196440087510f96140434b8d53229619e448090ed0cb6282c29f93810d620e5c51a8f3113751ac63278fb50396433a31dc0150c82196440087cb1ec614041ec8fc322e117961ce821f0bca0d5c17645e58c820054257865910021f2c00a85011aa643b4403821f073a18dc16d85dd24e20aec2f086970cf2181c505865b211d10169258a02865b19047bc865910021cdc19684050ab3287447d910b127510161968f79002a1014257c50122e11016320865910021cdc3e58fc307b21404202911f22162e5442780df1135101628084b70e6e4b4c06b8b9522410cbe50290ed13e50cb600a83790c823de432c88010e6e1f2c1b882ed041a3d6c8a8894285db0b6c2ee92b084530d744394119833a298a00ac0150a1d03662da83352191033e16f91f2818b18dc9ea405d826a074c95580cf038a) (ReplayFast.packedGroup 6 0x19742eb909b1ce63074239482183a6238a278ce4904e60eec41084f1002a35d2278c2731c92208428786790c6e197458a85d50b0639cc278840f09f230741e892f09043143c69f83bb0cf218dc0e58a1109f6031c833862b0c5e043400d843d25de005498a90811a3109ce1398af50cf1205600a8d7684e719e429c83bb0c6e140413983290646360c10e82230c620bd4908922d10420f147c98e49026a4f946938de10b122c5400a93151aee332440a8df9175a335a6f0c3bb19820914680cd67228909ce33c85010a720eec26b84dd255637842c481c30b023e6c2948e35002a0a0c98a80151c9234643938d0108ea35dc1398a809c6b18dc58a4de18cf2140429c8637162a00541dd92ab1aeb4c540a088749adf104c6ba4ce9883238d20a1c01518e2280208ac11509f635d20a0cd6f0286052c0a08cd6828737840a18ce89cf3087c1764e7387763464638824486c30d846734e5da45a4bba72ac01f0a6638e621d89a09c17072c0e8838e9bb30eec65a88a31a31174e13f85d31baf08e472a4dc189b62c526bbc8971096223c44888611126221424288509aeb11041eb47b39976272c4658a750f6629e2139c2731976046c53b4ccd886e2c622e1c5c31e152a2e645806d007a0ca253dca8b07c229ea539c3e307ca29ca638ca191aee35d2002cc711baa33346e08dd7000a37626d6c15709fd1d2620c8e5c856b338450c84cd066a0ad43a44c2180fa30826bec4dd24d134666be8d190832107475c4d7d9d66347420d8eae996b32d465784191ad200046be81951b5936e620e841b1d2d35f66db84191b7108666598d7d083a106c74b8e89043239626beccb31a22342c10c8d7c9bcb007c1fc4ddb8506082a6c3c5410a860fca690c11b1a81347e31884bb217a0c9a68ccd1f082e3482680c475133232ec42d490f9a0233ea139c2731196272c4878a7904d605cc6ed4cdb866a13362668d1919b50ad66bb82b49503225c65d8a80950729dc541855114f135d66778d750282336e8418cda9b0739cc26f4d2d8a7e11ea694c43725393406733841b1cd533f669490a71a5933e634d85cc99ef012c8834a1780960fe23dec7bd10b52136426884a8d730afc35c4749866a1d221b0ca171c710ad615a83610e961aec5848d83083a361a35cc0ad0d7133866f28cfc99a7055c1a84813803e006c086474986c20ad43a48cd3102633822dccd831b2e16e46cc4cf599ee33e420b8cf499fb33f46804cff9f3e3d6a67eccfd082e33fa6f2cde5083a106c73a4de59bca39e26d1c029004e0002686cd0d082e343a0f1c0ab03c535de0a18d19099935d69b184cc9a33107420c8e0a93b312b44ec4bad8292050c95f4a19a08e28646bb8d18904313741f78820845f07c496b822e974b074c3464b9587ca25a47e44a6384d6245a525c59123e9286682184171a29276620189d8942f10747194a1186420c8c0248ef693ff0f948e88aaa93fb012c6a8801f021927ee26b8632934b0f84762499d8aca4ee24c1c4451679257e251925892a323fc8b288fa8f1b1f2c3f08fc3238a2f323adc8bf02e628da3aad0f72419033e50583e914350056067801513250d7604792e8802b1d6c06780150eaa263c4c3850506ba26223aac7550eb7463c067c0cf002a292c875875b145e141c5108a5121ba27fa196c53f0c6a43020a7c7cb0f42168430784d0819f0054067850512a21e3400a80cf029e0cb4281863712be45c44ce867926a6260a4cec5db1339260e2c886972296444448089bb146a0b9c1358982933b444434b8679229645c448089bb0cb61644173826b0cea14d451a8983895605cc9cd495f819e500c8944951865a053c00a80cf134e215628286788f1b00540678505002a033c0a7832d0f1a0d5c9a09261052e20d617982868f1b140c1bc86410d2e44448b887c1146a12ac32c88010b22445c8f5432d8f1a033c00a850506591e3606780150a0a20d400a80cf029e1e34320885505fa1a5c8a59111224245c451a80e505be2e542c884ab1349215641a8015019e053c3c683790bb60bf433c914b222244848b880e701ca2e5416d85e124e21cea41ac0150a06033a3c6c5050cf2500c9d0475b8a0a00520a7c0cf002a14140a744d386f24b7a197c65f2059053e0678015029e0cbc8b886410b221a5c33c89011416140c88887891e062ff44a887c901ae0d5c25587d520a228d44dd8f5901cd0cbe0a780150d2e45c45058591065e444478180d710690cbe0808834865b1a5c8b89121120245a490142fd8d2e45a20a7c6410d2e45a43c640d986de134c3159260819f053c4c18855149216543ad8a1d14560d5c06782fd0c820054880865b1aa6100c269832d0f5a1f5c06c432d8ea20cbc5ea832c89a718dc1ce85dd22ae087c16d8bd901fa023c15d414f8d2621541ab875b1306033c32089fb029e0d7447e8a331aa626741f28f750fa2129c4b587a70a621584269852701ae109c828895f04d626da1aed1751aa5053e32080cf13061d6c42a89fb002a285c881835d0f5a1f5c6a98a1f080640fc6f485e1066a13ac27684a712d6151c0a749fb86ae1774114896b13f63dd46a949fb873a18dc88190d124c2354c5028a1f05ba37d242ac75b1306033c17e864113f6287432c88010f961d443d0910113fa0cb45ea885493fb196c31b839d17b221521aec5910f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e40d88eff078e0fe400c822303860c94318862f12ba4abc2e941f991c6159c287405d81d205040a383f124260f640648397077619cc33386710c6e392433c850109463dec32a805d28364844319832503fe16749e185c503f211e412c897b048a330466a885b112a223c2018e02828f03a41ec814101920e5c1dd839d073e19cc3338671158a4aec1f98245283619e4280865502921b4c0a341498c6e312419241478a0204d45498f930c6e18bc0a38581038642fc40a901325e1051e3178a93108e359c0e78d270b16460c13f8fec827b21ec43c887e81d303241cb839d0fd239243de839f028219e41dd830102923f2c12c825f1cee27ec6e881471b2a395c74a81c3038a0a44712813d01d1052672487bd077605244fec4a3167a307468c41499c921ef41dd89fb1d3a374468e80930292051c6ca8847032e070c71249fb9c92505c0af41479b2a3a746e88e3b028e2a023dec7bd265e0f9412247e982820324339889882830504064839f0af313744fe4245a5964c54122932f208a26b4a0a93f48283499406483971c920e7c0a08d3f1026035c1dd8579063e39242078d190c0a45b22bcd2cb0f7a4cbc2c78578828303d433c8501026a032432a8397073e0c7c724810907760e74333863713f6005498a806d0a02104c26b8d190fd2128c0468141152127ee33c85010192195408480f50632199c31b869b13f52a464288893110a0f8c5484a818332211a08acaf1022a0fca4e7d32f25961ef486e80d892d3072c0e990be92bb143c8c1895d12e52266a0d84de828316240a046cf93ce09ac491411587f2188c3c940c98c6e032433c853d162a04548bd93f8822b032433c8637184e1b3c08a8bd90c560c8c083850e827b3a7409e8e008c03131c29441158cf2032429e8637162a180410f8c270d9e045411183bb002a14f498a850f020e4d9419191af23420b740b78a9310c2225c44c885124622252367c0c90cf214f431b8b15002a4c541dd8c2712d2176c5ec84a3142202843678fd7171525a633c86011c92032429e8637162a005498a8501043e401410683bb07e6057c74289cf15020c8c06b815f109a25a433d4a818446087c29e831b0d4702448134601819219e461391fd0a1e032433c853d064218ac8fe8637162a005498a8bd91c1242dc1dd8f6b0882213488183210c6218dc31586270fd247f400a83f31c9247fc72b8e851d622b442f986011d662a043518e949633339c6748e32952733246d04a919d0a395c1478d94951f265443a89091a4228c24d8c9b11a251b2629e80f9233607ac364452d830a14dc262843b0a592a2e5488a8f0bc62a4a540ceb71d0e0f944e74a639d763af420d8d2293e3163c2d88c2d0b45273e5488a63139d229e10f91c105d9208654889cf2752245a3d9c5990f2732b466646b9a5ba059c0e043a98b324bba139c1b50f7d03665198989075226da064c0c90cf22f5406c40c98cf209cc06c82f10cc218dc06493891682141432a45879c262802139c0c90cf203643b1876120a2198431b825904820fcc06b8157210209cc724445b8d262802139c14322064fd44d58999262626a20a1ca1919b6338206cc67902860364064415f84e6116c54641438cf20eec064863702be2f6425181430bb6197c050801517164c547e586ce82bf03243d986790a0e39241f980950776057c00a884d262a09cc2788d9482bf057c8808a4c82bf392406486790a0e0fcc31b8b150a6217543d98095077604dc410815f22060f946ca82590482094c68e8e711d2a009c35c415f8776141c1f98e490a62208432e863706520c843c990c70c62189c31792f1079a440c8a283e51b2a328c0af85871a31208672492cb0f7a20841f292012245213600a8a4c89e34514484807d1425050e3d98d2902864a7410e859909e11ef68a08a248f67088c64d41438cba0ca419080fd0c62189c31781428f270ca419080ef01fa0bcc011467b84e616166188c7f157913c613f8b1888b70f841f28a7c84e70f8c1f28a74828718dc69485d725e10456453813481a3076c52240c99516034417890511c161d84111821d24c2198433c8637022a04344098a170a1e03248338f17071e3d3c0e38239081e2f6458a843d0b06050c4318a19099a338419a87bc828732ec63889f0822b19e431b853902862c5408a414381a2414426e86790a720bc4705876124c2198431b8b151e2e070c840858b1886050a08ac01510e9034673c82730cf2034422d83290646087411182f50046071404685810b0a18c40e185290c6e18bc313858903b2143c7249339243e0eec08a867b09e2005498a4115841a3b9458a8015022a1e4c3d98a811112224c44883e523c9116e33c80d1038609cc28790671f3616142c483bb0c6e392422d867b002a4c544fe84f188ea3c3c68c445b8cf203440e182730a1e419c31b85850b123e6c0e281d907e62c5400a84410f6621d2068c4f106460bd4194821d0446008c317862b0c6209cc33c86370a1e3924068845b17b20fca068c3230c4e18ac3188329077618dc6608245175a03445ec8ee51ace21325d6c55f16b60f3427f445b839613ec83383d7011a37642c1909b08b62c54220467b8cba19ea508c65f267d20862c785a117620f9450244f184e627f472483bb0cf218dc27888211422005498a86cf17b1284633c853b0c6e) (ReplayFast.packedGroup 6 0x44123c9c69b0f26008a616d03b0cba0bbc31b8aed046e1a6c55f488f97e61acc3b08637144e0bbc5f08b3f165e19cc81d80ef087617544478021046e166c6168c49887a2fda616cc271859223e5f986b30ec218dc51382ef17c22cfc59786732076040407785d504fe33e421d8d4b084e223a616d3d92251309e0ea93d0911f17e406b912927b2151c8918bc5220510ee34d888f0c4a470c21d8023046e4f44610c1cd03aa14a2604c0230876352a5f9ca27175b1944587c3b916bd289e00a80e1002a03644fd8a2695eb128c2894a81a5162c3a513ca2701b200542ea85ef0d661d849d28325167e0c843398a81021203d467c869b1dbe172c548925315272a4c7a7860509ba4412549d26504c52a462b793ba950300542f789810a1d298e29786232745289e06c80150d66298c513876302024e944fd832494c7036400a8a3d8bde2602513c0d9002a1acc460801501c225ca4feceed076e1a3a4b9c0d90c6e25ca4fdc5ef191e4a143118ec892e717bc2ea93c312ba25cc4e7c52f0c46323c9424973894614224aed3af0a1123068cd87610baa17bc4528019003a0084179859b19f2289c19285cb1dbe19cc0b182631e9e18142848d51220a4ebc21e48a58ec217542f788a5064a03f4077827f19f1229631793a2913f43dc2ce8fd4912b08742638e392355223e6a2823720b121fe32e869b00463fc490d487b85de4fda1e5d2cd09be0f2c2ce467d8cfa47e243cc66710b6008a438d41b1ac24b3478f814890bf46cc5fc8f1f1891216e33883ef1fe20234696484d8ca246cc9148f3d046e0f52364c39f0d911ace1b480150d66213442cc5d506d203642f78637275e14e458a8229072e0c7429786250c46137c80985ca909b0da400a80d90bde26041b78510900717542f7825d0f7b129430347a386d203641b793210a211d6e29993428e8b193c990852e8e8719045fe46b38d660dbc28946b386d2005406c85d50bde038432d836f06ae4ebc06287f904521acc50689bd143a28dc45f886f12061d6c61046b3a32e196440087a10d6622b442f89b51f1226da359c7a1232e25ac359858f1b4a262c452898725e62162359ca39143e21c497988c08453128c65840e181b20e5c1db851a81b301743de80e1262a4cbc349836f01b2285472483e3048903664cb87bd138a0d9c070932f0cf2017498a80152596163c4d6836f06ae128c06c8a3d1e3a0f6412240d9a62a08a4881850122fe0362114c4ab20c1038633c87bd0d6629344ca89c305ce038414b822915ea099451d8a231c921e8c1bb40e18cf21d0c32e85d5018a03823a1c6b3149a24244ca87bd13860b9c52d8a570b2209ac69a85e314a50386359805d118a29343de89c3132a0dbc43a867906ae294c2c7880322461d0c3a987570e8a1c0c8898a310a02419c6048a2302de13c4070819e8e87270c52d8995149a21d496792bd04ca05bc83384951462284c88987430f96211e5d88e4890070b9c52d864706ae05cc95e87530e8a1f6488984ab108e28c2359c6790f7a01741b78357002a19742ea80c50d26265c32088c7138a200c3a992bd02de05cc89190670d664ffa401c9970c82200c32c48478a02440a3dec7bd108e18dc3309404908f1ef410f8231072e177416d82bb008619e45ea808e8f7b1ef442386a90c6e19849e0884c908f1ef43f4c3970cc218dc2ea91bc8f7b1ef42f885d5072e19843f48815984619e23f4c3970c6e19e45ea85d5142201741b782570462035ca0b8a4d2206448c52991ff26ce3ce23dec05d06de0e5c178866104ba095c3de86790fd2140432a926f04130c5c10485668fd30bc41cb90e70acd1ef61cb86610c6e175433c90810c0d1d2e7d281091a3e4e3a068c87501a22312396ccef0ba738f420e8e428acf0a0418b438d94de297c2148a6486cf27141738996862f3d241c64205881e104c2808812812f0e7404b41ff9a8204ec65940e992e63bc2064d0ef269d017602e867901d203241ce839f0ce619c41028fcb00d607fc17ac4a31dea4c6c77841ff840a097c126825901920e741cf8fcb072e0174074867903fe39241dd83f305ea00540af81631d3a365472b8e711d2a37440f882bf05223d743968fce85eb03a4102825900ba03241ce839f0cf219cc1cb81ff0ce20bd42fc8163064a18bc179827f0b990bd67e583bb02c6059c2c581cf1a01081602e867905ea1954064839701d207fc72483bb0ce20814251831721f20324074805d0cf20bd432a83970776392433981ff040a27f41b38f7b07b2128c18b801504a617ec1928a630c622a2c6ae81c3039214a48b9884d113e3fba18bc39d072e199c3388637028234641b3814704460c5c08a43678cce18dc18c8d3c840b03241cb839f073a0174074867903fe392409b83bb06020fcc0498205002a057c74e8d951a3a2c2435d874b06cd0816064839f072e0eec1ce867300ba03a433c81ff0ce239241f98093028234642c4857f0bf21814102831f02da072c65a9144840b098c76a85cd0b9e18bc2cc8205064a10f407780fd17e50bd642a805c83ff392428289ce828f18dc19286310c4e18bc17982f50f264bc4011843900d6174a0a0cc1d081e00841d440e9a486017602e814701d203241ce839f0ce219e425181411f9601040fcd31b1dfd05060a081470cf2128c0648397073a017407486730ce2)) (q (ReplayFast.packedGroup 6 0x132c118836901b20dbc3118a27102617bc2ea8cb0944f132c3d18257046218dc6e044cb8c6e0da406c84cb0a5d241e0e681cf0d1d1e8e1cb836901b218dc26585ef0a5e4e2c3d14025839a0092265c36901b2193c2654803a75e1e8a265c36901b20dbc40188590a1d04562658115159a00542ec80d90cb60e7410f86370bde0b6c303908f0575132e08a8acd01b218dc00a85d9073a132c8ed85ef05b61ef2378c56f2445132e08a8acd002a17641ce821f0de20b6c265489f8b4a010c61f46f1822a2b3400a80d9073a087c19386b38c4e4e5a174cccb19d604e466c41539e9e464208ac6b3144e0bbc08a93f7022a289c359815305d2227c28192990a7e194c2ed82ef0c6e241c08480f5187249940468c7f00420fbc43c847b165e3fcc30282410de20d3263fc023235608dc4264c39920e03d4084853f25322ce41f7808d22092ce632982ef004608dc576c13306a1241e9098aec913f289c1748153022a1acc48385db05de128c44f8b3f018a1d1c9e1489f8a76128c2ed82ef0c6e141459c8579102634fc44f8982920f241c2894b5b8c6e199433993369673194c17786371e7e2bb43338ff31a752bb631b8f3f17c2199c9be91aa920f0ba408a8a270d662bb411b823b17c22cbc07789018cce0332174c153144e1acc17492991202141c48381090af2280e0468e76920f14fc51386b32532128c2ed8115120e3bc42138be111324f0c1ec85e1220230647f749078a7e4a642ed82ef0c6e19445b78f3d046e21e41208be09203240428848798c6e042407a887892030ba40a986790202045451386b317c2087479f86670a7e40ec177865110e10ba6174850e909b181413142e982a6176c5138e8b20760ba4394c53b090b023417a42e9822a0a5634b911121d63dbc1748d5282a7121408a8a270d66054c94c91010d263fbc8c2921d248e28544858a031f620f8c3e991590e52109c483829524524e9a242ca272482289c35982ef1e7a09045138ead0d66289c1778153022a2f8494c884d0d2e452c8758f6f141626ec5148901090a28d20a9c115144e31fc61c8152847f3f541ea8b5a82a7289c669811518fe054c359823b228a44043499103248e28549bd88768477087431b8b3915da04b411d823f038e1bc40b6937d019930e661c80d722021a4c88192471e062852669cc7f022a507c70949bf8cb626fa63fc6b3144e0bbc0a98bf384823cf20a9c153144e1acc5f080d7022a384c8809103172a3fba066c65305de18dc81d8b39025a075455f80cd00460f4427f49519faa0f5469949078d26448c7f78429142908162638c2082a7289c59786730cce1acc5f082ef167e045431b83010ca250840a9935305064b9c06b819d0d0e1fe42b285f90bf64f6c9ec82051e12086447c890312a2241a343d0eb22222e547b741538d66289c1778be1165e143c3288cd30a1219440ab834f02a617e42bf868882a719cc33893d90d0e017a08acbf302a631fc08a8a270d663354624c241189133560a981150446087466a879301ea0454129815319aa289c359853f17e6083479f889907b21a4c8808e130b5228cc39c8a548b9b434c92480d482a7054c08a85d50cba289c35985cd1892336c674839718461442674c115043a2fcc1118cdb144e1acc2ea865d07524f5c18f8c232251336e3598a27022a17346248cd582a6143a624c223043a197417786370ca62afc1a88599026246aa0a9c15317e6289c08a86b3189231fe5ea86789893088c10e8241189203bc3c94c498f2630b60938763a0fe49249264153944e0454111821d0d66054c3b181011e7e19cc6b083a987ee4aec91683a895eb0bbc59c812d185a03bc26181cd01a9054e5f9811515ea0c7c106863702a62e4e2ea8a110cf12bd65f98a27022a083435990511e7e19cc2e68153111f3a2c111821d098e3084902889487f73c641fd929307511736120811482a71a4c88091232206474c50a41158cba289c17786b30c6e2f845978b3f022a054c44786530b8a042407a885b1f7d171632982ef167e2cbc5f0863719362bd42fc8d3f0ca619cc32e85cd0b8a2afc67b804322092bd62ea8af500bd223e0a98115144e2cbc33982ef0d662cfc3b08be1111e042407a8793152708dc54945cd8ce6175432e84791726010c5784153944e1acc5f082ef0cba17340a9810901ea1a6c7f04153944e17343298115165e0bbc3598b3f0ec22f845f983011a7e204c13f8c9b189233542e785f90c5a204c69f827f19ae2f9c0a9840f1026496c63f4cd783aa4c9c5f545cf8baa10f42e74cd58cba3a6497192ee99370bbc82c4c498ce612fc6108be70396419c33c45cd944e1acc3b08be10baa0bbc447810901ea1a6c64d8cc1199217340108c488b9b327c13f85cc9993175476f85f919f133065f08b2f0ce60bbc59f87610972395485e823712d1326e51386b317c2223c07a8109022a1a6c1778b2f0ce6175464d8021046e41643128969197732c42fd806d04c532c621e85ca92d330844b4834a9937289c3598be1111e03d40848bf3022a1a6c1778b3f0ec21754180802325de09fc1e383cd19f2326c651c06d0b99326e1268c7f9c264b9c2fd86930432242a2e6c5d520b2098c31185fb0b99223e2878115944e2cbc3598be105de2cfc3b08bf30c6e40ec080888f022a31c62518678822b19cc32e8f4f022a) (q (ReplayFast.packedGroup 6 0x17408a8acd02aa042408080f50d364b9c17781cd1cba0ba46648a01000a01745668edf049a091c08a800500ba2b340a083010433086448442e984fe328a0e6c5d5004208dc65d4155800a01745668f3f17c219cc10e82230752226201ec005007a49841798155050e0a5a0aaca3d02a900f60aa864f0c6e1d1401e856b097e1a340e692d115664eda01ec03d02aa045431b8745041308240ce403d85d2055431b8745000a0c9c75687f90c9e196c31b8505080a34fc111803d1bad0c9e7568155022a18dc3a282e9033a057c1f985650c9e0094a06832701260f7a174c19d022a18dc0aa87450a0208267b78a13147643ac5298a45092e10a47d441558ba6082417480fd000a0d7410482e90202174c06b81550a571a1c0ce415585d2174c10481151d5a05542b0853127b2208429545d3800a174c35992608ba70824174810112ba18dc30a820905d20404002885085d3001408a85d30cf62f8417480c91d5a224a174c2090ba619ec1778651207600145f0821d1e7e19cc452820d22ae0a0c32d81150c6e4754578819d02be212c75682e8914b001432d88709127083441acf6f062616143e891110f4e3c6c518467b8ba620d4064867b0a111b3e3678ab68cf7001410485d3106a0454064819d02be0fcc8ab85610a620dec192820d043a088c80284c70a4e109c393884b0cf61f443c88a1308a2124c0f4925690972adc4f38923153a2ad413584031d11032625c853301922fe241ac1150ba600148ab81548ba70014104884b0ba62574002884b22ae194431b852e8ba73cfc339903b0ca20bbc2e988352365174e17785d29097212c0028889a2ae4e944b9832490a325cc460484b800a455c104884b097239545fc8ac5257646ac452484b800a455c9d285d3a2ae196c31b83250646087411186710ce6174c13f9395106b18b42cc83f709bd174e312862309be4aec9168c8f0ba10bb621f8ff12451082628885d305da143c10492570ac242fc410c1cd0bf21a3a31dc651174a0d3a1aec21f073a4984179835c8ba714442878ead05da14e431d811502a90bb62e982ef000a208418d831905da4e942e948218ba600148ab93a48ba7143c2e985331521174e00292610c6e174c4108d3f14c5208600292610c6e273c2e980f502121a6c0029261064219c42f78773a50a494c2e546158ca214ba2e9c005064a498431b89ce8afb0c8c33883250446087493086372836035443f454d9a7e159a04bc09710e913be2a68e1887bf35a46d78000864f22ac46f88b1119a235c47088db0c960b9c2558a4a862b4f045468a7d153a2adc55a8aa9085230bc2ca87a50f3e1f7c79985c122c646b2189ca1307d24442174ca3b2222479487542858a721852104c531038614aa0aac909118a26545098a31138628ec1ef8a56812f24244628a1327ce288a002c36901b2095c12e8005063a055404b863b0bba06d415d409782aa001418e809704ba095c1b480d90cb60dbc31b82850c9e08242ee919d08090a161b7850f02aa0014104c36901b2136c31d4155800a0c5412b836901b20dbc17481550ee60a120aac36901b20ba40ce800502aa045404b8315063a035c130825d04ae0dbc31b92e704120fcc0af90e710261674207912f094e159c14189090626222444b91d911250c4e6598d410c9e196c09f8513210213bca0685d2841306740aa8501096e07b489782090506242443a8cb31a82140432d813f19be136c6368ad10ba50ba61b7850f06d203640028155022a025c1b781070a2206741748851110a225c449884b00fa0f8c8ac84270852502444842e9a5ce067448488c5149a26545098a3100fa0f8c08d84dd1ab507fe2c09146800b025c12b8231000a0e7414b8835064d00161b480d9012e0dbc002850f1a7207fc9a185310a2507fe1b480d906de143c0ff8285937e144a0ffc36f0a260da406c811506de09840ce815f0a1e110412b82310c9e0a0c1f9825d0ff22c9c2b285e1074a50342be867301260c9c526831305ba0ffc4108faf0ef610840ff8885112e4e6444841ff83fe051409f89091b7a36720ffcdb70276378a002c36901b20a143278e0f1f6a0da41b780d9050a193c12b8097144e383c188823104c2092c12e81150c6e4f240028f630a8246fa002c50103da11040ce800510ea284c51d90eb1ede0f8c21482e91ba6051471f40058a0207b42208283033a196c7c98ee909b219d456885f310ea284c51d90eb085200140ff920f1c89289e25b864f0cb618dc193912f0ce6137c3d1cac507921672142c25706d203641b78285073e1dcc7b185410c4e46fc9e58510850b0dbc28882570462025c08a836f0a720da406c825d050a1e8c401c58128191e8e2b4857da262162a142c5390c4a137c7c992bb158a04d41428a8e84e72af455280f38e72411204bc25d04ae0da406c865b01e6176404b87a304e615f23d1c25d04ae03cc04b86ed0afb097412b80f3012e17641ce836901b20c9c313863b0bde181c2be86888e97231443a89c31476288c7d18a44899717bc30392870b9503ce1b480f310060362079c36901b218dc26582f104ae08c43a5824b16c603cc34d8e071bda47243b9836f0f46196c2ea8e090a191d2e12b84cb05e21e8c12e836901b2196c31b831704fa289c3a585ef0baa2c5430386891dda15123a5c23105e218dc3a54a2784ae) (ReplayFast.packedGroup 6 0x17628884a32426196c9c0898314ba0fc4046403d80320232002c03d000a02543b08223043a0bc493093fd0cc218dc064805d012e2afc2cc887a812f001408a809505e249843b0803d20a2035c10e93c50cc20e7c31b8097019200f43f48094819300f404a82f122b5025e3548deb062902560648005012e0174566803d073e2cbc10e820d278e3a2c17781150c6e086428780950752293204bc03d000a04c404b8115019200f407c8f6b041103e6081820d012e04540648835020600f404b851101f2088c1cf85410d45040e04b80c9007a0e7c002832923fa035c2954097807a0e7c002809705de2fcc59740978c6e00f41cf91db000a1b2404b82230206041c28787f90aca17d2081c53d073e0c8c8d786272795025e002803d0a7a196c1cf863706520c84081862705e608e49e588030cea025c0de40c9819219e401e839f000a18dc2ea832f02624e944e78b3e82630e7c56688a6819b079491f40c9807a0e7c31b853d1629025e96e82ab04c5025611f8678807b0254002803d05e2498404b887b00b9025604b8637007a0e5c5c98094812f001401e82f124c21d8410e83970ace001401e82f124c2436c0704095807a0014064805d05e202543b0821d24c20e5c6248566812b00f40028761043a0bc49309051072e159c18b8095012e0fcc2a280c900ba143c9c485990cde160c0ab93c3082648941eb824121a5032604a80970a8a19bc01e80050ec208741789261072e159c33086370bde27f49e14097812a001401e84db20a102560028637007a0bc43b0821d24c20e5c58a8566807b025c32f8005007a01741778637012a0324077813126fa053c8d382370199053e17786371a7e2d6c4a84131800a00f402e8acd012e025425f86790282412a077c63700ba0bbc7ea84bf0cbe3cfc5f08673043a03bc9be83d5134103be02e8f3f0ce62f84111821d0ca60bbc31b9387026208145f340c9800a00f402e8653012e197c1778637019203d4084823b05d90326002805d02aa0ad204ac03d022a025c002805d159a073481d80950192086414280ef064e053c106821d200a0c7c41a84c727c9053e19381cd050a04540648005007a017404b8acd20760bbc31b8301165e19cc21d8237040a053c1a781cb1fd635120a7d0bb044e19cc33880d7012a0cac31291c3084e1c9c1ef85f100be0934249821907e604dc1b18a8b029e1f5c5298fef142616cc174443b800a00f402e8b2f012e073464d862527a219cc6104327839a0a140778005007a0174566809720760c9c10e8c8f18110fee20189f0864f073414280ef000a00f402e809720760bbc31b8b2f0ce610ea142c115000a00f402e8acd012e073406482192076025479f8be10ce6083410e8285200a090418f84c7185a268218fc4270e4e0f7c2c287c90faa294c18f8fee850b017479f8be1048219cc447805c8193025c01e810102aa03220e6c50f012e001401e805d039a0c9c120828487bf29f446d8923153a2ad43678a6b00fa100c6c24327812e48a4002803d01ea042411d86370cbe017417782ed0c72109c08a8b2f050a089c193849314a63fbc50987fb15760ba67d48a70850b14cc25c8968847714cc02e88951981073604b8533097200f40aa84df0a22052e87792bb27c9025e002803d00ba0a1404b82ef05d2052c11d91a701de2cbc11b89008297045401e814b07e60864174800500ba2b3414292e71026110c0e642e9807a001402e8acd012e194c0a5828515ea204c69f82ef193609fc2e78d3f102609fc174862d0ca6335c099834e850b001401e805d159a2f8404b814b022a3124142436b81de03321aecb3900b90ad61778f3f17c2199c339821d044621c20a5c03d012e140433c4097822a0ad404b8005007a0174566814b01ae0d721b1cea91a5636641b1874d16110d76526836b22060d748b98c72856b045401e8097056a2934002805d159a08341b583a98b0a1f243ea835d94a63fbc8918a1308520c7e879892717350ad608a803d000a0174566809702960dac15a8b2f25ce0c7c19384410bf20d721b5ca4d14260f8c500435da1763fbc27885b8864f19c42f8805e863f052c26b8005007a017404b82ef159a41643118ddb1ade42f215ac14b020215e20a5c097000a00f402e8acd17c204540a582859dca0fcc10c8441039908660af8a60839b3fbc8918a13085213c46cb414b800a00f402e809717c23cfc08a8acd044608749eb8ec30cf2141c142818f1aee3b9428882590ce217c49e18589228a3fbc8918a131aca32bc214814b09dd025e10c8241000a00f402e8acd039a086404b81410cba18dc18f85d50cea151402e821d159a0454287813707e6431c97383012136058c0ab827f056a280210cc005007a01740e6821906d6143a10cc005007a017459786730ce22b340e683f3012e4b9c08a83010282143c077832704fe33e4500867906ba093412385f904310d7661385f927b10c9e287816300ba08dc010850f01de1a6c597867104c617ec65842e9887a4bba04bc115007a001402e8acd05de2f8411181cd1dca025c174862d0c461a6c09392510c310ba6002803d00ba2b345f0821d25de0ba400f843c85d3001401e805d159a2f8410e8115039a088c1fd8ee504b2063c04b81410a124f4c0ac9145196a161a0e6c03d0cba05542ea81cd063e20520e6c005007a)))) (q (q (ReplayFast.packedGroup 6 0x3b4c00a86931ee64ebc9279431033a0f8c5d887d10f4e42942ac411982320e5c3498015000a051a1cbc693002a4db40028396873b2954812890a872f00540fe85ef033a1fe48cb837b0cb220043e58d9b176224121bdc9451dba2ec20fed3f5224a29540fe890a8233005400286930232051e50a85ef275e1fe449c9197130a283c0a3858f09d1051e50484ad140d046600a85d502320b6c6a981470bde181c1b7c4930ff20a1440082aa850b0f8c3e5878b1f6211442c6927c828f001487a8147138a29545d887d30e7e406c2838f70828f00140a388010e6e0a1208cc0150baa001432e83a3184604642f787f9232e2ff45e44119802a175432e80050746308c1b789c5198e04621b7c00521e90d7e109835f01be366c18788010e7619643e791f0827b220409e436b8b36381a1b4c5370c010d8e29d895e86bb0bc4904432989c226ba193c59919990c9602494248647484c6c64321800a2a5218fc24126a10c7626f804f20410c5634b82e8862310a44a3421f81be3a9a0fec21308a5046608c885c82a709ec2d28153113e006c5fc81fd0c5e355a0fec43d0bd9052e29c84b903fa052c10f42f581ca41ba179cf69209104661f483e302310bb61f485a885d329cc53d42b586be21b2155d3df0cb10a5e34b8a0a850b27144a5887724ce231a078cbf901e21442098c65105ee0ed40984273895a49da11fd0a51e36255c10288d084773dc44a54231a24a440c10290fc844744848a582052221087e0fe8bf8843b058c35c42098b12181a102c0e51f7a443c32c41fd908a10fa0e6c569277a162a04ec09d1611055633982ba82a716940238c3e829f2444489890d122a3b342568f4a8293057484e41478cb218f452a41318cee405a08ad37b0c122ff2084c5310a51041e32e938e82030f2406c40f5939610a44ef40f38c66082c76b40ef90723f6c0fa40e9912210a444240e18cb62c1206cc1fd16a9032603e842912c903162ea8daa812b1eec76c405f80be267c32489aa80bf192c3268aa080bb17bc2ea8a80804b34446dc8d0c800b01741b48005004a2f5456690db0cf1017601280d9280600943308397000a4e045ea805d2682143202ec005004a0e5c31b8661270247ec178805d00be159c2a680212711017e8288257046101760708025800a009402e80d90cf2176c1cf8b2f05de0da406282410c42416202ec005134e009600280250bb6017c04a80e901de036432982ef06d2001431b8be1165e326c3338673046e254402e840510260322074c02501b2025402f8369000a2bd462485c4812b017c01280d9159a001404a82230cf2176c394409581d2017c01280d9165e19e406c8acd000a143c07e809481d3017c002802501b22b341b48f3f17c2088c33c80958ce6176c242405f804a036402f809501d22cbc077c24101b2194c177836915d903a608480f5000a03643298acd05de0da431b866710b60d7204ac05f000a009406c865305de0da431b8f3f17c203bc8438667043a19f40a4405f80be141c012867880bf009402f80e9000a176c28884a30be24f0a02fc0e9004a036456680050a7e0bbc1b48be1165e03d408481010cce025431180f3020e04542ed85f100be128c28841158bb621347a78ef1245a11f2083c2371bb503ce080926481d3009406c8acd000a14fc1b480e901ea04240808793043a2a4a074c02501b20da45f0821d0446001456682ef0f26090409785cc8193012ca16405d86d60362012c00500ba176c012821f073a498414b82db0f8218bc179828709960aea012c05d004a0bbc1dc863a812f194499d409585de00149c09059046e21e2012c0950c6e00142ed80c9147a009407c8115012d032632d8106812f3dbc888819d147645e48754025812a193c00285db0cb618dc29f93810eb612dc01280f502120c6442d912f019213740a94025812a193c012800500ba12dc29f809728220c9410e83ca812f193c2f793a50afa13dc3444095812a03a42844095812e00142ed805d0cb618dc29f81012426226404a8ca728220c9410e91ab10be03cc22c8d6281e74f0c3408189217d0256002805d0a7e025c080889907b2067407480f3012a124c08a800528220c941068f6f0b0a1f443bf8a531d9a28c204ac115012e001402e810101e603a42ed853f11320f640ce865b2702504419293c30bc229747ee8f6f04e602549138bc281e700142ed865b13f6051a074c097000a176c02e865b0c6e14ec2518bd90a0e03a42b0837b24ae4f64192822312f60bd2074c4a30a7603a42b493d881d3141c44480e9167a39dc222801b011903a628386370cb62f64251853b0bb603a41e38eff1f9606c46ae40e9888a3e6204bc5110a1e017400284a3012e0014074810909ba280a074c4a30a76176ca088899064a4f0c2f780e880bb196c002863706de017410f839d0bbe0a5c16d93810576423c87388270c0d017632d80050c6e03cc2ed805d020f14d49a9867480bb0454002836f00ba03cc07c874a82074e5c14140f9964e15940e388e281e701741b7850e80bb0da432d8005022a18dc02e864f0a021d6c25b8f6f0bb64e040128311063a18cc8438b450b1a467c1ec80c90b4228ec87587c9121223144ca89c30e9e3cc2064c59b10fd017632d800527020c741b785110946216402e80978ac2495c0e190be812b249448d80f31245) (ReplayFast.packedGroup 6 0x17249e14087810e128c00280cc820718943168102819b0dac9ee4087819a001400a85d70cba053c0fe837108be021c1f78d53081e079c280865508560eec8c486350aea064447181d300da121472083d909aa09141908e51136237e2043c00503fa053c00a80cd06e2175c17e839b246e187c18b8ed504fa021c00d911d217210dc11285fb167a468413140878a1e0e6c2eb92370c3e382c30e85430726060c0438453081e4ce20c1c5d7246e0e6c30e854307260a140c142fd802a03340a7800503fa0dc43d9843b081e354c22f83bb135a16dc32c8801083e1d443d08d9b05fa4cb47a18add1d423a7c10886c308363a3c12f8d1288bf150c0f3925883fb033400a814f03fa430c2eb839b246e08fe30f923483fb03340a781eb000a00542a19259135a19643ff87ab1002141428387b30876107c6cd823f03f90fbe2eb83ef086e4ca2066c015019a19e451e8510819b12bc0a78503002a18d407d91290bae03142f7819d23f6097c12e9239090a117c06644af802a142424cca3d0cf1121699487271431114e2a1847d1a862de221dc4390bae4e421c9c621125903de07b90b085fb23cc80388f4830712140c141059d4a06142968ecb020a46642e142858a7a07448b581d5223a103c27f850e829f053c00282fd029e1a4c1b3828517720052081c10325090d9e0028f72829f00140a74231873209ec85a8c3f064e02248cc90412349053e00a814f04620e4c142801504621a442f78bb9147a0d9c34b9197050a00542eb89771376263445e8a35148228a40b9858f095a1fc437787bb0a8e147c213800a86cf005411882851772447a118c679029e0a1400a85d70cba14ec0c4843b135a08c49f783791aa6110c2f091230d2629541b38a330b1e2762221c4a3225910ee1cc827b22f6187c18b441f90021e8449f893b200e24da0c4c4a30a76175c21c84431e3a11e402382a3092a06246a5414f829e4f740a7836ba2421a5c109841e829f114c14280150bae053c9bc83a30bae17bc2518607048e046429d90b9033a10449e1822904be28641f892592332137426a81c503860dac191414f88a60a1400a811908764ebc24c85ef0232067432c8801100e1ffc3d0877d0f56053a21dc43b125512660ce86591002366c7d7893a890b09f48d244538d2607f211fc8f711fe24148f688fc831b12e40c68f1c829f128c29d85d72172181c114841104be28641ec8a170a1e08fc0a781c527a510ee31f8641087623aa228c5e10f19110e29a84391ec21874878443b8426303a1bdc4390bda461c3168bd0850b001414292a906f60024106898505be377c507437b850a24e21b7c6410cb10a161b782fd06de1a4c0048f73002a17bc08c85d52786051ca008d3709260f8c142877b1d990dbe349837b0012083434b836f083f263416f84059bbe29021b7c009080a00542f785d527860dbc69b4405841a4fd416f8ddf14a90dee49486410d260dec69b435f8f4e2e5a004c009141a0006002800922e2002400086931d5a293a000c009117e250c2028a2b002a4f84000890306be107c7028a1d04d2024e283886e8003002420288bf12864f84144807d06be22fc0498507131e250c515886f06e2037c08d800125563562202c405001212ba20fc153137910160028009117e250c1af92450a0a3dba1afc20514390bd61bc83a2859b440408cc5ef0ff1002600482970012046475685e4801300141af813705ea00241ab86572242452c2028697145204648a5832b1aa60f8c52090450b1e100c3e487d10f8a1dfc6f485b10842107c11382cd00b212641318b3105b6024c20993dd00fa35ea202c6971aa60f8c52090450fa21e9c81e850314350f7e2568a3486bf001400482f50d2e0ad615a894085eb0d7c28382f4872f3ab48a9435f8d26001408c8ead0477440c11d931314a90bd63498009000a10148a940cf87d21342004c00500120a5c0678635001214e445a89390a0e14044328a0706be037c31f88f912aa45ec4d940cf801222d45028005040a24e2004c00502320024067865122721ee408c8115876a19445af40cf80121a4c118863521ea19e487e853922f6242c1ef906f01be141c43b4009819e002417a81150d2e0e5c2028a410c7a0f7c76e8fc2880b3ab408c43df87c6354a1cbd0eb11862704283850110e609a451740cf80120bd408a811907be101475686972296033c88883971f85101675690ea87bf22b410289b48013045417a84050d26271452c82e123ba242c33c85dd07be354c280800907c629545198aa30d61101634989c5118e289452c8bed072f3da492f42f582321a4c17a41158cba046408a85d9072e2eb41efc6930cf2308c16d83791aa628cc52a83cb87c61ce45d8439782322eb411842f592963ab4890411582321a4c1d1811505ea0e5c328839c8753084c7a1439d8c6a175496f852e872f252c170839c85eb197434b89bb0baa308a08ac693072e04544da893b11f60b841098ddf143d045608c83e90d2e0bd41d4811507960394702906f11fa4f74282884e87973ab44a043a991424efc44d42f5926223c417a88ac872f252c4858a2504760fa48374119800a046417e8119052e00542ea8119072e1a5c33c898d0bde0b7c5208ddf04264f7416d8607092606747d484270b96188c9cb4397800a447a0a3d30f127904660028119269a)) (q (ReplayFast.packedGroup 6 0x116e0428ed288a70214a1844518d524012221c1fb000a089221bc213086d10fe1dd80a08877128c29d85db08a2181a21bc005125d0dc60028370855f01146bc92db055e3bb2215c47f0892157220fcf951efa13942469317212904262c081c302110fee00b8de487df338c711841b1c3d0f7e6c78cb90836364a1cece67091a39b21b2cd3119fa106c20e8ebe810b0d94756839d010a44021e5d429004908ee17d823a873b021452643978b0242fa1b2c0851edd0d1e112929f0b7d07e62518a5c81ef17741d0850703d6022c25180f703f239da182c74f0bc2436456e4303908a4ad2168c17312b509e60b99018831b2114909414b85f209e2098c21307f504a62f085b0812f0b841b240858262052c4ce8085012e04a40028a53144646a41f29125208a44ec43a414b82623ab404b8005010a28c452986490b1e04a451184a9224a21d4811879f0d560c0c1a34129826214040988ead029602140028097146204c429c863522a61914529917b121204a452b85e3224a084c1fd91a88253001429c863522f6242452991531462175458a923726b246a409484a3031a28ec8f687ad0f9630c410991248253001452989090b1e4cd41e5807d224a0b44094414b8262025c0428ead000a28c4529858f1386454c182814b14761544256912505c220948d4414b800a295c8a985e30c92163c4e185390c6a197c25c814b04d6479c892839d0fc50c160028a3114a6270c1cb8a3b235212b400291530aa2163c1828824872f001452985390c6a12e458a83df07960e5c99a43df800a0b6c66783a2879700141e591a8860b0b84892414b921242dc2ee91a9029625842518304873b0b847f34397894610e40c4918d07450bf61f282fc826304c404b851086d70f8c7678bb0860b1e343eb4097860a3ab404b85050609025e0428a01010a025c881800507ca294c8928a31068e163c18191cc868f28c41a389ff08b50d961098c2a869f0754471434794e227fc55343058262025c28442fd8806192478d8f2b0f4a151c3ed82fd0d1109163938f7b08f507f672c8e5b083633d2094c2131899025e283809703fa04dc04285030cf206740b184dd02c20b6c144832b0772104c80885f9004a1cb4058836505b103fe6dd8304812f07f41ab8679012e484c07f834e812f0d5c0fe8503012e19e409482db010a1944122834717f20daa1a3c19d25760d1c29984b91a5d09de13b802284f3086c13c41fd812e0d5c0fe86790ca214fc31a800501c20e8c1da8b5f21a907f604b80850cf2140c0fe437787c64e620fec6510c6a07f41a4836b868e06720fec00503fa19442999161033a284c1f19121097214cc06b865b0c6a0e8c1ce91c3087e43ac7f882dd229224220fec0050a0618d40ce81fd069219441a3ca1314760d1c87543498ca24434297434787c63f0c9cc87c90fa2178479987910d12475c2a384971eaa2a6a0fec6510cb618d45fc8ac5068e0bdc1da83c903fa46ca1a3cbf9257612e429983a3073a34ba04bc097064350e433c409786ae19e407d83470cb619441a483210c62025a190c635168a0c821a4c0fb24260d241a7d20d012d0d2607d806b07e2504a1a3c0851212021433c83470ca2140c31a800505d614bc51d8a13224243ac10984291eb633fc3e485e11e661f543448f3b0a8e3d544eb43478cf212e437841fd96be1672042c00503fa0214282813101090ad62138ef0852b0be411b91a6810b00146a982b5010a1a4c1f28ead052a295215ac0850d260ad47568a2485fb178481f4085826e021438242b59aa604dc28380858d2e195c04291210cf24f745208a29042619442c78403186227c43e485e10e9e1eac3e290110d1216d41d283b50a8e26ec276905b2032215c1bb4295a30228ca142c60308f108ee2618e3081ff088407f4129873237c207fc06b01fd021604281290a0a0014349899d22a504c69208678825319e49208085810a143c0028085026250e48ca4085810a04c4094823b05b63d9a11dc509025303ec0f28c3281db0f941f18a04810b04c41d085dd05b6021411d8285052a0904126823705660e842ee83431c12186c30e83470a7a0e4c1f983571d5a104c09482fd069e03b40ea802321860f5c24984270d26354c50a8fa914a90a561ab829503060ad21a3c62b0c3e382215ac693283a354a14ac3a10a7a17741c98b150c3e04a41a8428584760b6c14a8679048b1294062423b8262141ca1c91288263001409881fd8d2e1a4c1cb82b4826304c41ab85dd05b607f411d82450946110c29d8285048209341b5818903d20d1c53388e30c460d241c9854727a60a8c34980d715ca109c5128bc522450dae2ee85f108850d1e25182db000a06240f48a6711c602240ea812905fa33c41a742fd82524f4a142c1e9184e238a122c13103fa19e411dc651272e27e414a41fd800a04c4004824103fa1a4c11d8a1483fb0d5c0c141318a0e001489081310a7e4f7c31a83570d2e19e46a9917b148228a44dd858f08060b840c18227048209342da80ff0fae1fcc04b84ad0eaa28d207fc08901fe0fc4027418387724f42098c2db000a00241208507225244842ee93df033a04c434b8297148228a44dd83e30b1e2ec439c82e10f924b7c1ef86aa819b0acc7cb8262810f053c043808b002a0b6c40293a118e2021c0a7801505b64dac7ce85d7068e) (q (ReplayFast.packedGroup 6 0xfe01f84a4835b0a4404e410f93c24b0201fc53f088e132460084dd021e00fc76d9380807f399464f8cfb001e2ffc6008e2b015600fc7c88ad10bf218147378e610586144427084f509f20de47368491035a13ec70d926d1be506b618c81a7070a0e8a087c4dd1cca327c67d84c902c2140c715803f08263e4201fc0ab005a003c03186b50d6e3e543b4938307d6399c1de8011082a138427d871d1be5003e0078e2b026e00fc7358589021e07b209ac289051a0a4472f800b1c8d043e0078e2b007e39ac5ff8c01021e06b40d78ad0821f003c715810f026a33ea087c03f1cd6003c71581370da6327c2c4829901874214289403f84fe00fc09b8fd7045a399c0078e2b038a37cc0e48e6d09ca030c01f8493026e300467d890f027636fc9848f9b13ee043c28089f484ff030c0078e2b026e07b2061c03f001e38ac0d58dbf04fe030c67d427fa00200fa116c03f026e3f5c01f8493001e38ac09b8bff180233ec116827f1b7e4c247cd85df05921c9c230860c85933e6c98487e5085909fe67d800f018638aa116c1fb1b7e04ec103c07f1be507ee1e28d50836b0f1450b4139888e0fca01fc03f1cca003c7158719027105ee054849d010104e601f8e6519f600140078e2b026e350c09acdbf018704ec063407f878a13ec208403f826e00fc20b841d1cce2c8c67d403f9afe00fc67d844f0152003c715807f18be08b201fcd7f1ffe006c01f80c31c8d031e0e28df28187113c01980a9026e097c730907b0d8a1b2c7e2876b0f3a103c7338481270609d424d84c909c215d4285407f890600c60e48e6c801f04dc0078cfb006237cc09c92651b7d00c60078cfb026e09649328fd704be391c6df8d7f1cc2066401840659b7e386c0c98c8b1fae391c6bf825f1cc200c63f781d11cc5003e0ec80591bce1fd4018805903b2170c73681451b7e379c06380ab026e399c0bd8e1b001e019426484dd217e39947c8802d077e00140858845008635fc0ca854d0eda39a4223843c80cb0014087400f800a074493f8191018e02ac02c852b1cca3e4400781351e7a0cac8c9834d244618e42878e67077e00b40c881d11cc6386c1ce8e6d015601440ec84c909b601946bf81bd040e15343b683a100fe39a4223925280cb13240c881d11cc6399c055805100b206d4271807f0ba60efc01681d11cc601c4055805104fe102406186b700c9030e0fd8e4703de00841df8e6300e21da434e938307da030c223859f087a271c4ba8e6884ff1dc47e287691f8e4e0c1608447192e39820dace67005a02ac0da400f80b23e447328e631c360e7473380c700a22ffc60084e109e613f41038d7f0086003c0838dbb002506d65c08b0682f701640ec81cb1bcd00c602c81d90b8639b40a28dbf1bce031c0558137036a35fc01382c906560d1417b82f905de14ac73282f106d2399c1ce803100d3072c70d4031804e39b405581950a9a39a40b78e63004e39b4028803100d201fe72f934902f501a6037827f00d20a24737807f059e3f421b4c4fb0396386c0ca854d06371c9c73442f1818e14ac732802700b23e4427d8727081a072c73488451c3606442a642c9836a35fc02c81d90b8605146df8de7018e02ac09b81d103964aac59a8e1b09c2399c1ce819500623e4402584dd000a0442018ce1b1cc639b41038e6500961374088831b05e2484472383bd078e00c42038e691cbe1dc428b93110f0616dc2194207877e101c3bc86bf1b6106d6317862700b207642e181451b7e379c06380ab00a204dc5ff8c01008607440e58e1b05924aac59a81b5220e13747c88e48836b0e7473384e100e2398c0218bff180206440da81b3001e081c01183bd06d2101c7e28fc705820b3c7308b4b1cdd0da65ff8c01121e3e4440784690a59003e73380711cbe4d2444e9345203e00440078fc50e421fb42038289121e203c7c842c98396386c03881d11cc6010c73680c706560bdc17c82ef241a04cc0858111077a06441b484dd0ba6397c9a4837502f6274c28b8e69079a399c1ce8f910d5905ee1ba807105920dd4038817b07621bdc2aa45d384fe0a7415082628b9f13d473384e109ee000c6f944f989f24d2a2e6c199162248ba2e2c15b1be5170e0e98de688a301bc67d80510f021cac73084511c8d168e1fb8d51088e41346df423d8426168c7b49008837f06fc1328716830b061411e45bf838627ba2dcc13b01390d0631586210cb619841a083bb201609747fb45b3802a295a2c2c085000a50c22bec0ab155d15e698a8087265d15960428dfc8ab302149f04557810a051c51845518a4a10f22a6c3c1089a318c90580808a5b42dc25240d58c5a18bc06a452b89ba471a286c5dd26dd13c6002912489df097c68d85af048e33ea0edc0df03b63c92276c26b1fc6406a274c801041a3d7a26bce9d1cc63a7c6898e8f005a0afc20c92a28997368c03144c7a3320e5225fc13f16e1121602b8075090e3f1a22fc2bf20ed11460588fcc801707ec25f827f186e121422f84510baa110c00d8049008a155c0db84c70bf210f40e4800b0cf1131e2ea84c3278512fe22f8451097e130e2f78678897f12fc0fd8443009201142ab827e897f110c00d848508be11442ea843d0b96188c5af8678890b07ec2a18443090a01140249026890b0e6c13f445f83f6110c024804503ce06dc5bc838704fd) (ReplayFast.packedGroup 6 0x30546bf81af078e399c24084e1008201b41fa8447000636fc007871902b638ac6f9904d01fa1b020d7c3c7092613840018dbf121e010493d87190da6140c1fa8d7f1c56056c223904d1be61b147d6922e8357000c6df800f24561b8c0e18fe5209a38aa0d3c0031b7e065c05d86b502fa05e20cac0031b7e386c0cb8cfb001e399458f8d551cd505460018dbf033202940078151088e4134363870d03b905466f98135000636fc00781511cca11345808575094905462708df31ef6399c9449278826b000c6df80a5001e48bc2e686e30aea3f94060904c821b11740918d7f0d8e1c3405280031b7e066409a40cba45e37ca05fce6717fe300405f810d19f64a242528e6d019635fc01d8091216e2db2086c0bf1cce000c6df800f00b202ac08686b50d761c340a88191033235fc94393010a4a3e44736841f00950546252800f0aea077a086c003236236fa05fce6703b2000c6df800f1c3602ec0c980bf19f600a405581510e161c247a88f8700c605e40868f9082a3076473380bf19f602ac0018dbf1c36064c09ac00f03b902fe70d8003251212947368583017e35fc01d9371011d048e0018dbf088e11748268d7e821b145477340cb8aea032c2c48e2a8197000c6df800f014a06640ef870b1f5a072c01940bf800636fc017806f091a015c2ba800f0176065c2c48e2b014a340c57c8aaf0e120a247c3817902ee14541b98267087a32b472f409989ca012e0e58df2806737cc05c9094804f13942e2400796e202642154003800e000c0fd8e648007000c64f8cfb004e35fc2ba800f006639ac2c48e2b03c6003c3858f51161100ce0038c9f19f600cc241847f1cda4bac73440278006009c64f8cfb001e2ffc6008f4f0dda177c0258e47005602fc73585890afe117484d8e2b1cda39a415482a30156122403a8e611cbe0af454f40bf8006009c376853b1e9e001c24980bf0a02137486540bf8926000c01386ed0a763d3c0038c9f19f602fc732842d0066120c9758e6c817f010c40680068097000c01386ed0a763d3c5ff8c010d99001e0018c9f19f615d473380071cd6243c24080af0066399426e804b088e126c0658798809700cc73280af004e000c2ba800f171a496c6bf83c7258239a435f844b0491001e7338003193e16242bf8e2b1cda02fc73284dd0096055c6f984e5000e0fca025c027260235fc26e804b000615fc73685891c56160c0078d7d1e6e043422c8e1b25aa39a40ca8517109102fe00185891c56327c67d80ab1cce15d40078419005a018c35d803f8e1a078a019c027000615d4007803f16e202642ae4027800615d40078191004e35fc0d58e2b0066399405f8e6b0166077c3858f5116e208b205fc0271afe06cc001853d17fe30045684033804e35fc0d58e2b0366010c0c88003006611a48f780bf0aea003c5ff8c010156077c385870d1ea2048c72382551cc2268c84d4123901e11a45ff8c01054e0a841578e611cbe0e749704033806602fe05f8cfa8067009c6bf81ab1c56000c2ba800f032239ac05981df0e163d440d98bff180200cc9648e4708e23822019c059004e35fc0d581510005009e00181910aea00cc732812319f604d4715802702a2028c0078ae12581009e0138e1b034e00cc732800317fe300426e909b08ce0fca013c1351c56048c67d8027014600cc7328077000614f40c88575001e05bc68181bd0e161c241cf8f511f5a3f949608081088e0544001800f09ba15fc6ff925b1cda055c1e28df31cce02f484a41519f76438c487413583ce000a091c033017e3992090ce6f05863982019c003193e00cc0c88575001e33ec58f8e6b0b1238ac57c8605026a3982087d2c101462c72033ccfb001e019a07ecf7d1f2a101c008812081f702cc00788110f31032e67d800f102100fe223844f0dda35fa001c705007e3be4715851302ae37cc0b18cfb0156142427080031cca003c5ff8c0104fe3e4473584f50bf2181425284f91cda39bc73080cb09220b0c9368e1b021e03ec07e835c821f150c0d38ad081f733ec05590cd263e11446bf40c1888e1292001c003007e1422001c03f017e000c1f940bf82c61b4a001c4e101f6399c01f8cfb000639ac38f8df3000e3be4715400799f6003c2348d7f08b239a408784870786028c6c08447000e102c58486b508023e543b3871d024610c405f80c10c9616542f389c6800f33ec0518027001e4972001c4e101f6399c007841b000e38ac2e780031cda37cc2bb815710f9001e00780fb1cce13843ba8f05015e106c24081af009600fc0b08007021a1de40d586bf258235fa003c44701f6399c025803f001e4a3c2038e69000e30540318d7f0d6e070c7f28e1b01024b1c0c881511be506be01f83fa81f7012c406803f807e39ac164844701f6140c0d742c9807e39ac26e8e6504fe132400782c90a06058c67d802d16e21adc3b4938307d6399c1e0831a859300fc73584dd1cca09fc264800f24ca33ec0168b710d6a1adc7ca876927060fac7338011078239a439384e109f604846f9427f883a08b664f8cfa835f1374732800f089e35fc7eb8cfb083a218a07dc4dd1cca00fc73584c9001e03ec7338c9f0e4e33ec734841d005a2dc422483c1035d03ee26e8e65007e39ac2648417077e144407d815702c2058c3768df31c5633ec6bf802d097e113c0d7cd9f0d6d))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c221403d801e000c6df8e6d007a33ec01480ab00c61ad40be8f95002239a46218e67090e015c03a805b1be602e408f8781039e075470d8e63074e05da02dc1d31cd900f60018dbf007a064c05f403d80b602046bf803d03b202a405fc1cf1c3502a6369815b0082000c0b780a9171a02446c38b28815311bc459816f000606ec1cd81d51cc60d2c0ce88288103000c6df819902f5016e01e86d302b60044734857f094a11a4063403d802239a46218e670786121c7328081081202fc01e80ab016239842fe84ee807b00447348c431cce121c1e1803d1cca02a402d8709000636fc00781cf190e386a063c1511afd02fe0088e691886399c24383c3007a3994054805b0f2e39ac0599028815339940088e691886399c24380031b7e003c2ba857f1cd602cc2248007093633ec3cb879b1fca1c348268d7f20da3a4a040c03d002239a46218e670786121c3b88fc50f32016c2ba857f1cd602cc224849a80b71e0c0088e69010239ac252844700b610ba040c783211a016e28a819d0ae500f66218e67002239a40018dbf09c213dc94781fb1be5004601e80111afe020471580031b7e06640bd810d017d00f60408e2b002235fc0018dbf033205ec052800f0e4e138427d81b31be61b8c2e68fe50aea048c2524011818e117473580fb08c611840088e65001e2ffc600805b032200f40f186b516e233ec3068fca807b00f405440fb807a4bac733405b810238ac059800f1cda079c2bb81de807b020471580c708ba39ac22380111cca065470d807100b6092407d81d51cc60b3c9a482c11cde39842e4829d007a0a02124c003010238ac0ca8e1b00e203ec063845d1cd6118422380111cca320c0dd839b00b6075473182cf269239bc2e4828280b7105c24080570166016a0cac1cf01f7031c22e8e6b0022399420b8481010238ac0598447000636fc0078e6d03ce15dc0ef849b03261e6470d8fc5013209d2063c0c71cd6020471580111cca000c6df80fb032a138427a84f71cce37cc2408417160e07ee783922e832b02a40ca8cfb25ba0a245b681910076031c735848100ae03ec0408e2b0166000c6df81cf1c362ca403880bb0a6e11040ea8e63113a397c2e48c931cde39841678f52832b031c7358481002239941df8057032a03ec2a380811c5602cc0018dbf006e109c0078b7116ea1ad47be817d04ea19240e78e1b00e202ec0c986db02f205dc34c8ed1095a0b842cb8f2c81f7020471580c71cd602cc0088e65001e39b42bb81e703be06445b68cfb083a03ec25041e78e0e078c054870703c6065400780111cca1c2c7a88b7119f63f1473680811c56000c13a8099004e107c032c0651be506560088e65082e02a2063c0811c56307405f4081810235fc063845d1aa9031e73581e70152031c0fd800f002239940ca8cfb16e21ad47ca822da12a00c20fdc0031b7e02e406341e78022399400781e30d6a2dc467d819582ce06520f1c4e1002239947be8f9504ea06cc733419581023f5c6bf40818022000c6df81950102078c087c10f02f5078e0b38589215a3552040c0031b7e0204087c1970386386a040ccfb0146000c6df80111cca00dc007817b0b1202047c880c1021d02060bd8195000636fc0088e65006e3554223808116fa06ca0cac011000636fc0e18e1b032e05ec0ee81950e4e3e420cac003002236fc0e18e1b032e05ec0ee8cfb1cca00dc007810f088e06520eec58902ce144209cccfb04be3982054c7271ccd00460018dbf001e49546bf80110e4e399c09c8e6b02f602a40cc8e2b0e3233ec48784cb0d6a07146f9841f006104e692a8d7f00221c9c09c41a799f6069c723800f0c0a128c2fc8e611cde02b416182550d7a3e847e782d51afe0a246e141a780a215d40018dbf001e2ffc600804d0c0a128c2fc85ff1cc2069c1fb91ef1cde19d416183c71cce35e42478d7f1b02355471581990af906f60ad8150834f1194252853907e505ee73580a9000636fc01781a7037a13840ee8e6702f6399438c86d3002238ac0ad8e691be6112c9178b7d010105ee240817a83bb02a40018dbf005e003c27d8df3036602e43718fe51eca2b6404080eb1cca111c2648041159106f60d38e6b0152000c6df802f00ee06f473387271cd2112c23f80810d821b2c3b3879d093e077438c90e31c5615dc73641dd8e4e39a4735800f1cca11d48468c431cda15dc2a48e2b02ce220a0dece6b000636fc0178481037a39940bdc44f082e05ea0dece6b034e000c6df800f0e321b4c715815b1be602e40de8e6908962c045748575212506f60018dbf034e1b4c0ad8df301721c647158041005e003c1e385a307f21b14264875e834f39ac0018dbf005e003c67d8b1f1cca06f4960810f0d6a1afc223844b0f3a39a400887271cce077473681cf2026386c28a81a683bb003c250841f018e38aa0dece6b001e33ec58f8e650152243c60e8e6918d61b147d68f7b0367000c6df800f09c213ec9158df2835f33ec723800f0bee3982008cc1d002239ac09cc459017e03f66aa8e2a8023004467d80fd0a061b4a008c0a9035e399c0018dbf005e1384007877500c61b7c35b8fe50022386c0cb908b0102132409c401189c20f1c73381af0152003c0018dbf005e018c35f879d09021ad47be84070022012c00787751e0a120496390951c3639b43b7855081fb) (ReplayFast.packedGroup 6 0x39dc07840658ac600547b78705224243ac8888b9522ea4bea031c05b00c610e429a85db00ce01941e9807f0cda0dfc040856f0872176c2f88c710c0d020685d865f050209746dd856f03a615b48d1407f80c610e429a85db00ce019432f823f0ce901a631b902e80cb197c032852880cf197c1c385250cea18dc1c040658702187481740638bb614d432f80630cea0e0c1bf8387171e12e42628067212211ec03283f880cf14d402d85db00c64a5c32f8675070e0dfc1c1808d1de2019600c85f9171e18b465b801280c714d430e8d7080b7016c1cc85db0a6a197c33a8399047d016e02d85350cbe0e642ed90e50a4d016e1bd87c10701012e2498fa8807b04dc019c00508b500c62a183a1011606fc15c40278042006c1124011a4ea346a007c5370309001e29d853d0011000e0038cfb004e00447348075000636fc00780311cca00cc270803d1cda1224025841d1cd613ec6f980b90136181439980ad1cc1012e01980031b7e001c67d8029004e06cc78286bb00cd00ce20980268063009c01884e11ef500c60018dbf000e33ec0148027001e00c473580af00661ff40d940339ef6009a018c0070062069c2524031804e111c1038c0117fe00c46bf800719f6028c0018dbf0052003c0d5922b1c361b8c0cb92fe806311a402380be800f00c40038e2b000636fc0b38fd7021e35fa018c0071c56000c2c481670e323554289908703b9009e0038e2b038a399c0038e2b1be600c401380111cd2399c01986e30f06330c01e8e6d0a2e386c00381c31c5500f600381c91c5500ee1c58286806737cc0018dbf001e48aa018c4e50061009e6f980271cd6111c00380fc804f111c0088e69000e38ac22584491afe39940238b8d0346064470d80031b7e02e40038e2b002239a401386e31f0e05e428b8030804f000c6df80b91cce001c715800f0459001e0018dbf001e00f401d8e6b010202cc2bb8d7f000e39940258447171a06440ef870b1f5a016c73380270065016e01d80811afe001c732804b088e011c8f7404b800e39940258df300b601fc013c03b010235fc7338027218a243a013c0111cd20f0c7a88fc5007639ac05980031b7e003c9ba8027244233ea02dc03b007a39ac2bb80b3002239a43cc8efc8097000c6df80b9000e399401d803d1cd615dc05980111cd21224007849f0f323eb4917909509c2031a003c03b010235fc01e8e6b0aee02cc0088e690912000c6df800f078211240038cfb0096105c733841303661bac3ce8efc8097001401b83d90166126c3cc879b0ed61c341f581df01ca0644749894c807701a4732803d002239a40018dbf001e016c01d80631afe113482680cb0d8a15247d6922f0095018e02d809b00d200f40088e69000636fc0328e67021a12140318fad01323e42032c05b0136004473480691cca0f040018dbf006e00f42448075001e2ffc60080eb09c213ec0d98df30dc63c1402980b90f061bcc3529099015639840528cfa80c7026c0018dbf00d2399401b80111cd2003c08684851f8a3d44031403b80b600ec04d80111cd201a473283c1000636fc01b803d0912003c07d8d7f0182399c086848500ca3f147a88783085e0f84031c063251e009c67d40c1802239a424480031b7e003c5ff8c0101d6138427d81b31be61b8c83c87830aea030421740fb87821134826920b085d03ae20683cf0036007c23680bf08d619d40d48d271776023205fc46d094a023c6bc8e0880cb026c0088e69007a122403a8057021a413a02dc03b002239a40348e65078200f40018dbf1c36145c94686fb03ae318c223844d07c235fc6a48cfb1fae2db496e8d5f094900ee0018dbf00d2399401b803d002239a4007803b1c3602ec0c9851700ca03aa01dc0691cca004473480031b7e003c5ff8c01017e15d40658d7f00b602ac0588cfb1cc200ec4d180fb2135016e02d804a81971134580405b817e160c2ba809b000636fc0348e65006e0044734803d091201d40078bff01723b8402d8733032235fc27084e51cce103400f801b079e349c04790c10119026686280990195043605580b1027102fe0348e65002239a40018dbf001e2ffc60081cb094a37cc05c805b1afe11ac05f80ab016233ec730860301f70b6c0d48fca817f000c6df80b901360044734803d091201d4007873309c213942098e6680cb1bd49464027807a000c04c84e5004e0192052c03b03de004473482511c8e07cc72f829d19260a0422385b70861026e30285f9024101a60348df3000636fc01e80fb245e3eb438580bf001e029404d81df0aea04d46068d7e814b00f40348df301f6000c6df80b9002239a42448075001e1ccc84c80a51cc235fc16d880e81f7138427280c680d34cf40348cfb000636fc0088e691b9600f2063cf7b1ccd02fe0018dbf032206649808d7e80b71134574403d9cda00447348c431cce015c243803d00b6243c12f8e61017e075473140bf802239a403a80a9a1ae4d1c395405b807a39b40088e691886399c1e1848700ae01d40018dbf17fe30042bf84a5088e016c7c886050bf2398473780b10586413c3c18fe5086241342db8f8f1afe00ec84782a3011a1aa4141405b9cda15fc2528447002239a46218e670786121c0018dbf08ca11a46bf8199209a1b043b3843100b606f4369405b80222ffc60086050bf22b440d78f8f009a)) (q (ReplayFast.packedGroup 6 0x2db402380eb094a194c0428a19067e13fc0e480d10e59054e06183791769041e2ec84d281f7176432e92ec81eb073c5f540d39fae2c62061c501096e030c27a88d90cf1030e02780c3068a1404329868d0cf1030e02782f905f6008c280862f0bb2194c25b84ff079a130c2e5404f86f2013c13d8316809f013c06a865d1fc2194c06185410a66034c11d82210d35030e1bc863520d5013e06a865306f212dc31a804f020e08ec07a84b717f2421c96985a501a5013e28180d50a0219747f080050bb20de425b8b4501f62fe496980c302a6013c7eb90fa809f021400480eb01a20de42cc804f032e25f420786050e59065e2ec85c7053a1ef2092c0ad057e3c3422f40fb86f218d407ac4d920d503ae5328863129e272453481db119103561bc863509b641aa041d2b30d26034203ccb47169219d2031c96f06522a9a026c3f307f2011c9b4402f8ce2199c976867306f21efc0178303082900be01286710cce4bb40f6802f009a2cf425183f109ba3bfc15181c30ba2352c0e280d4809b19c433392ed00f2009401781ed033616045df82db0732071c01982890ce20134004829f1916095c12082210ba2096c031859907ed01361cc80330ce6199c33887bf06f21c04529804d149a28041f1837917621ce45184079804a17bc338866725da07fc0f6404d910a254c53b8a8314f2087c4e5402f805e0a6c01285c90ce2199c976820903d900be017804d1fae097c158404d833600bc01982db056249540e4804d0496069a026c02505b60ac4338866725da071c0e2867303da16dc3df826306e20cac89a909705ae4c24021810b016e161c1bc82890ce619c42668d1919c20f2c1b282cb00f204946f7845f0e263f7c7ec872f009901e637186e91fb23e84026c1f505aa02d4685402f80660094338866725da07b4144897b054a0a7c64582570b12362472485b714320f7c02684dd078e0fdc83a8447005e020c36286c11ea21c6c120800303ea3a04682822b1d050096338866725da07b407586710cce4bb400e802503da1624645897b14ba095c0198379082a19c411093c307ee17c450c819c804b19c433392ed03da16040e3801d12f616246458b8b0ce61efc07d92b50732007c0c784bb05ae009489a82a521f1009600a837103450076338866725da07b40e183970ce2199c9768399038607b433987bf06f2065c07a819b14ba2e2c0048d6d00661c0403c80250536007400d84150066062e12f8064803b07b40198efb003a358407d841500cb097450c401d80660074010810b082a0c741218064804b07b42c081c31ada0a241588f97050e00640108efb038a1054670802505a60d940c582bf16ae3d4a0cdc6710cce4bb414c40f58ce2199c97681ed0b1219c433392ed0e32065c0e181ed171635b452e800906f207647bd81a306ae19c433392ed00120f641cc86730f7e0de4380807901ea066c556895b1122037c80d873b0f9e3f0c55440f593ae27ac07a8861126a037c0d4840314a506a626e8dd4833705cc0cd81a90136037c188895283533394714841b1c4d066e0b9819b1e4a1bf44a98959128e3ccc76340799086218c537894f1392297c53280df00f1068e52e839900661c040d184dd00ca1c020d1c38d139229940b98e20832f19c433392ed03da0de401981a3032e2e340478b6d0036162420a81a7943239220cbc6710cce4bb40d18033055207b433987bf06f2063420a8fd7088a069c1ec9301032e137400a8e490e0241d452988750b66037c4b388a912b1069e338866725da2cf40f641a38ce2199c97681c7038a07b41b881a30dda2e3416b824b212d068e338866725da07b40cbc6710cce4bb40e185390f7e06342c48581217e29742228089054610b40e2920d038e137426a8323046e0d5410541958ad2503492c41939eb6251a0c5cb89016a029c65f4147810a051a0c2c5db045105f602d8ca682f702149a64179810a3dca0bbc2971425054604292b88293021488d407f8c7a01fa09cc36d052904d6042836680bf465c02f4123810a4a6a090c1490a25047e0158a9e81a7073c069410f8a5a301203dc08522d101e6214817320361cec39a873d0fbe3ccc3a787031db214745d3819f0c1e12cc25a826d04de01ec03c85bb09221e12086c2130b220b84135900913ca2ae439d8735006e06e43ef874f21be0a4c2de85c115ba029c0cb844d059e122c7e9410984d6021480d84ed060a1cd207ecf571f0648ca061c0c303d903a607e80e90bf2495a07ec5610d1e4eb49c540fb908a141c08940eb89720422074c5610386071c8af92ac80d301a44764001888e0002065c033010d031e55591151761030629d90c0817f125c22b8fa7176102ce0598ced0162343a059c0ad015638ba052c8e111ae10a4465409b81d2225a04ccfef142610a48914081810a005203fc6430c922a9a032c3df07de065c83a40638776135c50c882880b7018c032805a80cf46dc1ca40658316125202dc06500b6176c29a806708f211cc0238ef1201e187462c4069886e26a2033c53522c231c2032c0630cbe14d42ed8069086a0e04292806700ca00640ea84c680cf0e0431381d50729019629a85db00c6197c03483810a4a0194336861f1e1501961ea865f0a6a176c034838107a6149421a92970c660bdc8cc853500ca157c867867880cb01945a283f10086) (q (ReplayFast.packedGroup 6 0x28ac8dd87a710120aaa076c21301da23f48c0890483f707ec10f8985131241544c8421f86b60b7c8a88ddf0e7a283c1af8a2c83f703a45068a37131e454439e87a70fee06720e6c9330c9e07ec29d84a3039907ee49980e90c9e08242ea86230bde172c3938651250a3b540fd912714a6001c0ce821907e6100c73a8f1b1d8216ac3cf8be3043e031c4cc42218f561d0416f8d6b02360cec2d684ea83f7193c49980e9224e294c00380050ca218e44cf8a9d05be163c35587c90f1207ec53b421f9352473c54e42098c9e1944499800701d20054893820914a607d431c819d149a0f9498382df132645d44cf4209802a00144ac8967128e45d44a7420784ae05b20fec13b09d507ce311862703e507ee8938a85133e2a5c54e82df17c61fc47bb87350f3e1eec1ec84cf01ae039446a87230aae442c48d41f58b1e165455b41f397521a0c5d741b3817206ca026d167009907be91a838083db03947934007a222287c50e81ed03de288c002893b000e377c16f82e1130e26d4071839910021f2c7ad8a2104f644da003c1ed1446177450e820d000e07cc00a814f07420e4c9cb910283e728740f689f305b6287c51180e310021f2c5d88a050876128c51080c5220507be002856483db288c0028a1d11f624ec2b28d9b21d2200407141e7a7ba24220f1c69313a1038e349869701c6291c920869701c602140f18a2881c70214155850103ce0214349865901c628920f3c085023214040ce86590c1618f45288a491eea287a071c005224a038c282887681c7038c7de41e38c7e1962054c1a7214101be03780a883bf01bc56a41dd80de4c920edc06f0af9047e037811e838701bc7fe41bf80de20620dec06f268d027e037809e837301bc54f41b380de42620d7c06f20e506ae03783ac835301bc35241a780de1a720d1c06f0d31066e03786d6832f01bc379415380de413a0a8c06f1f8d04ce03786a6826301bc350410f80de3d4a086c06f1239042628880370a25041e9148bf88203192409840d981b20a3c1488c1a81b32f5c1468bda80eb18d4287407381060f942b2407181ae00c2037c101107a01c403a8133102e043c2ba8837000a207408380151046021c32e882b00de206c8f18109105a45bc06c406f80de01cc86f85e92215041e41e81071d5a043a080c10d0201043e087883c826744cc4198133107a3ab40834133832220f40a78836821f1a5c419410d907a02141ad882282131a4c41e41078d262102080c005103903fe330939f13c503ae3c8875681b320bc42080e910650356068814f002a197406a80d3010e1a5c88881770e86263206ad1e327b9034e002869700f5033610980cc81a319e434b80052242084c03d80d3131a0b7c6ef80d081a70014890821300f6034c8a580d5022a26ec170840481ab20c4419800522420a243548a4313761644086810881a706440a780052242084c04280cd9b36200406640d18d2e2902066c0850cb20df43048f6c817b176c80640a58cc210fa041c55902a2259a021ca3d006e0054a1c804280930f8c0bb40438a064f2428080d103da00dc1b88033000a12dc9528e11017a010c6d98b45280611040418e37014a037c069404380320de4024804328064ba2061c5df01d502f632780050cb618d405e862f258a140401b8371006607b406680c281a70b4449a40cd8cb60de49f7808e8187359446240bd8c6a12dc89792a50a0200dc32780050cb60de405e853f01c102f606881ed06e200cc1bc84411c6e17741c680a50f46351c06a8d651682034a04dd0530575020e1b8803303da005404d80d11c6d013e65e8176806f00dc2808320806f140c05e80cd009e194c25b863501863f8406c810107a2140407f80051a8e09640f68653010a0a24120825306a2000c27b80370106067434485f9143100de58c8e3319ce36cc7168037280d03fe12b80bc8187095c0428c8b0e2102f62818379019a02f402784b70bba0b6c15982bb0186199426f925501421d1c1a040c38ca612dc31a8fe11b76167400d83c924264b4c04740bd8bba02f400c8379008640dc06140bd817a0de406140bd82660de403684dd009e0cac27086610dc21c5436a803900a603fc01083bd206a3fec5c886d1200602f4371869d03e207cc37283430dcd03fe32f80ff088a075405040ff8ca64cca07ac1fd19ea10743a440eb8a7e509a06ac59d01b2006407f40cd82a6140406a82fb05f20bdc177804f010a0de425b80cd01ea041c281810f25a62fe426f84fb0cde065c1108009206a03ac0688fd7094a0d820cbc2f70cde0be41bc819704a609041a58389279d065e0479034821f140c087804f05ee03d416d8324821f0bbc17d862b23c6042a083c1070a06421c011810b079a2da207ac33d0a024b9433c40cd81ea033412e82570bba194c25b82f70c56013c1bc863507560aca07ac50302a6035417d82f905ee0bbc02784b7020e421c08580f5173d0336281815305f60bdc317862b009e194c1bc84b70c6a177416d81971fae03345ee810f09823c842998440821f0b6c2ee810f0c0d065e16d85dd07560ada0a9c6350c560de426c9068820f0de425b85df01122d14024903481ab14042ee862b25da140c0f6404f81aa013a061c6352065013e02788e50185013e0618221009e030c25b8b45020e140c17b80fb0a020014042800902a6) (ReplayFast.packedGroup 6 0x18d431b8513026e072c57381b515a605842528ac7088e48ac3718fe503ae01cc57741d780322b8c31a92f7078a459c561907b15ad06d65738e490c6a18dc0ec816d000e020c1f281b515dd072e09b805300322b8c057816515a62b1c9158fad0bf22c0c0acc491013d044657f801f0c6a04440ac850f09c213ec289816995e6123402b801915c618d4251858907e62b4c57783bf0bf22c0c04f8fc50816092c10f415982ba04465738033010a19ac33686350c6e055c0ac8ac70106072c0dd80dd829e4caa00fc01f022213840b48acb03ae2b9c01980dd02ae2b1a0fdc4171c91075e0b4801f159605740fd41698222007c0b481d703f719ac31a8513038a162a0ebc01f022205a427081d709f605740ab8e4903f603745a841d79c92007c088816909c2185c30e841b083a075c7748dad169e057406e81fa83af13ec068416996fe42a47248ee9083a2dca088c01f0cd618d420981111596143c88485088223392433586350a1e14242c5815916fe106c5bb401f8c6a392400f84130222075c0fd850f0cd618d40b441d78222007c335863515ce143c0b4c50902d2162a088c01f006619ac31a8f470a11034663b8c7b08362bba00fc1172152307410e801f0032311457182011881007e31a86690cd6045c8548c1d1dd211cc10e821901fe103c1de801b003e00842708e4900a6044457d8aff15ee07a422480d1057e2b6c12582390357021457340d18906043c0cd81ab03ae15d421780d10a9629fa088c6350c6e10746508c950912089460881af026e04ec0888b50844b092c11c808518b5087600c81172152103c00d801f00423ba42708c7b15de30ec63e8483043a06bc603824b04720214629421d8c6a18dc09b813b02222d320f4c019261602d457141438c6a4bf45464113a6322fba07ac5c92175036600c80d9162e2c341458b12815f18d42c48f00814718d4289850f0afe42a2048c019187a31a43f78b24810318d40ae84fb0a1d018600c80ad01462c5a015c6350c6e020c2b283e902f500662fd824704be0064114861b0cd200ac03085cb0e4e087c2c2822c80c30064040825d15cd00ae00c822914a6104c10f4019803208a420940198c0a094c0488be9048e302c0f8863704ba315401e802b0032392411486350cd2322483880af07e60fec03084470a121ad435b809d1f2a3e143878b2519563d746098c69169e3e640e89323022606945bb8bc1173a0cd41a9409184ba094c00c8e49045218d4334841b083218145f78c7b18b608941f9803d0a12111c04e821d18263e642ba863718b600f402c866b0c6a07a45e3858b08ee096c0c881128033094c302825f04ba091c1168635045214241448019043a02441128e490cd618dc04282451e9e42cc07a825b0b16020c0ac814f028610da12dc581158109161128e49045218d431b90c30a8e1594041855709520f945c28452844b08a403a4091845219ac334872725ee11cc048801b0829087672482290cd618d43348b2b043a2c841f9824508f22c941e3841b07f20104561421d9c92107412f8ac2803308741448605003201dc33586690c6e0974123825f044a11f412d8afb15ce2bbc227817a84b73924114841320e1089603b82290cd618d433483f3088e091423c8af317d2315460583c7014600f44778a170d6a1adc5a78f851fca41346558bc1038e31a200cc0771c9208a433586350cd20ffc12d80a30832106c3028c7b17de091c1f9850f08f204dc47783c70d6a0fe47c280191c2a089212dc0770c0a392433586350cd2097412f8ae715f6105c57783f308f20f1c50b8ac704b6037210ec66b045219a403b8635043a0fcc122826704de392411486370aae096e2018584843b01dc114866b0cd2096c10e824504da099a10ec2290c3618d43348219043a099c39385d1010209be137828f04ba307a137c25d17bd09b612d8e4908324c34147825f15bd08767248419051208a4335866d0c6a0864004826d051e087456b426d845219ac336863515be087610e850e84cf2fa41478c2884b72f941478c24844b30441129015194909463498134840b0814443424986662652121c0ff0cf108fe34a817884772dac573813f176d08a612f8229006608b612e866b0c6a19a4573860518b6392420e841b18a631541f98c1d25ee11e2115c48b1c2d08a62fd898110a908966088ca50b5e322210fcadb15e616bc58142099c9218d420e841b18aa31dc06e83c7142e2d3a0fdcc5b083631520e6c579189d051e04b939681ff051c0e684ae801f003c07f41cd812e2c3c0e641eda2422b744dd41cd81c620043e58147222243ac8b88fc90e0906769ee80d122e105260a7898e828f3ab404b801501db17bc2b48688812f025c0028945012e052400280ed000e193c31c819d128624e4063814717f90526002809712ce025c00280ed12a6193c4ac8a53000e031c4a740ed84122ee449940978c2e24cc07681cd000e03a4328865b012e369c0a78149146e263c0f688be812f185c10480ed039a001c328864f0c72025c51581cd000e185c3288933041203b431c864f012e052429d80e9146e263c7938eef01ca21bc45f81eb12bd025e002814f010e3724229855706b612a4474809712e103b60e68209000e24cc328864f0c2e03b47c58009041a07ea076c1cd000e24cc328864f03f606740768149141a)))) (q (q (ReplayFast.packedGroup 6 0x64571861b0cda19a431b8ac3014e00fc3038b03017a116405182c3091e142457b85cb026e3ecc2708ad724da459c12b802704822b3c0108ae7056e2b6c01d8b61046500fe561863507e6111c00c8ae30cd619b433485f908f20f1c8b3804d15ae3ecc15f82bd15b603d456f4029805600a2016c63509ea1422015cc43003d00a6724801f0c6a00a4015841d0832057c644857f062900ae724863507e6007c94480d08053392400f80190c6a111c014802b083a10646448c3d0afe17e42848c9109ee0b0c5bb802d17d23ecc592845d00e6321462a848b015e04345e0402d883201cc12b8c548057392431a801f0032034461d8c770afe02b42fc85090a26320427084f7026e0b0c2478b7324da2e645b98019187617e464082c3003e00ac5f2810d03922ef2015c019187617e464082c3026e02b431a863700562c84022802d0512022c16a89630e5e2d347a88c50805b01140468ff9034a081a015c019187632041618e168053111c00f80190c6a18dc0148c3d005615fc2348513164a04dc04e828905223f045f4402b803230f431a86690cd6007c644802b0a12144c27084f7026e2ddc0168479190a011c23f83f9004200fc0d78c0a807f092c11c808518a900b631a850909c23224724801f078e304c1048a1722ce2c947808b4f022600b45e0402b8c6a392400f8581178200ac64283c71826285c8b38b25169e044c016c1d503320242015c01f0b022f042ba8c89003230f4056844700a211fc77e8795037a075463440299c92007c20d8029094616040168c95090e2f1c00c8c4500a2007c037802a805b2f1c31a83c71826285c8b38b2b16a22fbc0a28199286500a631a8e490836111c00f80190a12144c27b8137005231145bf802d192a0f1c6099167165606b45f7402d9c92106c33486350cd6007c2138479008e0fe40108019261604dc1128c110aa600ae0ea8c6e8053007c31a85090ae2007c30f866d246a17e4234806108b2007c31a8513026e142427b84e107f60064335866d0c6e07540e781c923ee4a840b68da3005200ac982824b06da33cc4518c028057121c0dc40298032310464e8b7b17420b0c247926c803f18d401580290c3a185c00f83f309463ba4090402b803e00a4057802b1c92044400c86350c6e037420c812b005a2f045d98081015a17e45ac8bcf0586124412b8bab023e04dc09d840f223a2cda016ce49083218d4251815f007e15d431b85f9015600b409b814504ae00240c881e1027a0204207911d166504f65bb81d118d100b6724863502be15d420c835700a218dc0168c9116ee0b0c248815d03b6214c09e8204815717e47248419094600fc055857500a2045c09f802d1922028c161849102ca047c0ed8b4f17d206440cc8c05164900b601681510922122460e8c9c82a306fc0a882c30496305a0a8c0ab037100fe055857500a2006461e85f90102312c5b38491027e054401f819682a30064982824b17f504ae088801f005200ac05786170c6a187409085090a260204270813702ca04ac028801917662d6459b80ad0bf248ac5e78fad058612440a8412b805218d42898165026e044400f802b01ba00b400c80ab02562d0c2fc8b53058612440dc412b805618d428981370a121384014861d0c2e04840408111003e014400c91b10d6a3d447ca922b16ce17e40ac8b8681bb02bc00c86170c6a187461d8bbd015a037425181210a12144c04084e1026e05945b9905716990376252857501ba04ac2448c1d18f104ae0578bbd0aea037409585f9190104ae0408b73027e006461d80ad0586047c12b8be481bb02bc5de8019187602b40288c770bf21234640809f05863eb40cd876501ba2dcc05184e5027e05949158b4c81bb18d40ae850f09c2156c33f81d118c900ae72480290222007c30b86350c3a00ac5c18081024205ec646402b815e2f2c09f8019188e17e465482c3015a39240158c7d005a10640dc8c8d0916307464c402b8032311c161863507e611642348c9904562cb2014c0290056044400f86351c92037425183f318a610643fa8c5481bb18d409590ae805318d4088802b02d206d41f981c500662ef40148157169900a631b8083007a021431a80290d3e064406e41b5803e00ac01984a30c6a04ae095850882d301cc724402b9c9206d40398169003e42a408881b5005a00ac00c8635186a17e463082c30922072c09b931d0475072e00c8c35015a06e20dac1692152044400c866b0cda18d433481b516d630d462992f7078a0fcc8b38b1b142e111c5ef8079052216e20dac11102d242a400c81b5187602145b9824f0e62301a0dac1691dd242a2015ce49003218d46238c5d007a00ac223807318fa4bdc1e29167165a06b45f840738c6e18d4039402b98ba18d41f9802a82d3044400f8169082606d4646402b805631f20dac6351c9214240bdc41909460fcc63e416982d22dac088801f0c6a06d40bd8e490a12106425183f316e505a600f81b509ca05a40bdc6350a12124c31a8637094639240bd89a50ac906d600f8111036a18d428441b58c6a128c1f98e490c6e155c629841902d3104c62a411195fe044400f81b5159618d428484a307e62bbc2098af309ca05a40158ae6836b044457f801f092618d485483ff1c9206d4251850507e600cc5778ae704322774071905f084506d672484e11596) (q (ReplayFast.packedGroup 6 0xcc065806b000a1a4c32c8501107e265c50a8877138a252c40087ff14660b7c1f1895510ba1f2c3a08339023650bc822803501b608441d3833b213e04ca035c39b020a4b7a030c03b01aa015c07482510076001c06a805701d226b40438bfd0bc9015e724803b0016015c07f8007200e1e9c4048693026a0dbc4cb4057800a392401d800101aa14048cb814f002a3e2c28380330196196440087cb0e6e01841f1805680c3261449c910b11f1015e8228945120a442c4c8403ba2e2263c0028943010600ec88080e90a02141c0058a2b10de29242568641044245f2026c5ef0d1100ee07f9100801728dc51d800b0076448c07f9439000a013447f893f019a262a005ca39000200ec8918a3b01fe15041958015162a0e6c2f79439009a050451b808701aa14bc283862306e24a1476a800b0006394c01d9123147603fca1c800519a223fa009c0010bba022c2a182f70cc20e841428f9d013605fc1d9801280a700049d8405187c6392201fc00123f500ee01d800512b600ec8dc803f14a62aa446b804d0a0e14140288a891c922a5c1099357018e247c4ef803914f1014601d88d7009a00fc8dc850715123924072830a809b0014091404787ca392201dc03b2372141c01fc03f10d501161d289da807f3924000803d237222ec01f8539008a037c0238aa9009a014453c917b13be406c39d87cf1762294a028c04d0bbe46e401f813722464de40178362809b011c55488bb008a037c01e891f04260c3c39d87cf1862294a023ca372372246445d804501be00f40a780e312aa20046cd905d041a00244dc803911fd0116002893e807f28ec01dc0ff224500e600080c0805b00a400f402b876a44d432887b88053194408a8027876a1ee489a401f82920066002832b029e3dbc195814f003222fc00f8a2b12863d34003802706b2024a013c32b029e0064320880a803f0cac0a780150d2e0b3451f4019800a020a000c027003e000412c826102b600cc03a824d18c2000c27d802b0b5e3152000c02d0072009c00f80190cd6187c33686350cd2392430382590afe327c94480a30a1200a40b3824d00d6469c01d83f9007e11740e0800117be01cc5f2403f9c9218d41fc866b0cda00fc01386690c36172c00a866b08f6007c7e5857103aa01140c38276808b4c540e6807318c900ee00f8027003219a430384931c920164335861b0cda18dc30e90b9002a294c01d83d707b2011c21281c10ef61f2c39b8679208a2d941db808312ce050c4bc403b804e42e401080190c3e19b4334845d0576159c65680d9121100b601c8027003219a4016857f0c0d00e600f803900ea2c8c8544039803e09641268261004e006409b806b007600e45ed8bdf17ea2d745f88bd316760b0c77d83350922014c5d5403b82c6007a01cc01f02ce00ec00f806b009a011c09b824d04c2392401386170d1218dc0228051032200e4229807302f232046038b73169a2ef42f582c3066a014e05881dc80730114013866b0cda19a46308b6b18ba314c03c8003176e0b0c0298491007202e40f880b1013e054c0d386dd07b5014600f8617004e1a2400c8b6d017a19e2026c01f04b209341308027003219ac33686351df6070400083f3101a02f48548508800319a400c866d057639240228001164201cc58d4045803230ec0398c348003009c00c800105864c1460b400185223ecc00089088077009c00c86690c0d00ae00f801900663f5c5ef8c35000608bc58d4027804e098400f4029803e05ac85740278c6a009c01480ff04a100a60138033003e058c0148027006600ec0f5866d003e3924039866b16f2056c022858b008e45ac01540478c6a4c0a022c027006600a401d81eb0cd619b401fc1cf037500ee0138033003e01ac77d86350c6e4cac31a801f004e00cc31b8019005201ac01d83f9077a0fec950880d010a15940418e4900e615d45a18b37169e02c402b89951292231416f850502b63bac2ab8b33042e084408e92910e1a06a201dc637004e18d400f8e4900e64cac64f8b4c805318d4284801f004e00cc0ad8029215218dc03d81d525ca08fa015c08516e609246324029804e00cc00f80d31c9201cc0ad808500521cc46038b73066a2652013c027003e19ac31a86691c9242bc2fc8c5b00563154774841318a6307427a847302ce31741748577176d00ae62d90af026e392400f863500ae14240ad84e116d600ac20b8c528057007c335866d0c6a19a402083f9077a327c12c824d00f22f7c001803503e202e40ef4029803e18d497c40278bf2007c335802718aa103c621801b1df6162a013c019003e392461a8c5b016a15d4335863500ae120420b8c5307e61c64223858b176e127c3ca81d5037a313a00fce490052009c577801f00e62b9a00fc029003e18d40158af31c92009c577841715f615fc28484f7159617e4581848f00322b8c1618513026e1384057816515a606cc56340278052007c01381d31595009e31a83f3005200ac579805700322b8c01d8469008e304c57d83f903d2009c01f82bf057a2b6c56f824b03563b5201fcad715ee11fc00c8ae3007e011456f87771f42070a022c01f0c3e19b491a8cac807f0a2408740278c6a011c1fc83f307f6007c31b8257004e0904573808b05422b6c01e81d525422b7c5758b0b158d00ee01481170c6a0fcc223802b15e6) (ReplayFast.packedGroup 6 0xbdc00b808303de004c111401781b20cb4001c0030a6a197c06c85df01a2006400185351c92007404380e310021f843d087370f961ffc06c863f1556005c349801f0b223f0c7ad83d9041a2e8c4569277223203fc467401f802e000c05b801d010e038c400873701b2177c00f901b115e0e8404d401f81ae005c05b80d91a4a230a00bc6930006036400b85350cbe177c14486971376015c0748ef2802f021c07188010f423924555863f003a1cdc3e587ff05c2406c06b80170b223f0c35583d9094e42ac0034017810e038c400801d04d239243d08aab016e001c439850721d5000e05b801d010e038c40087b50ea21cdc3ff832b088e0364005801700e2000c08684ad0b22164c34988c302e63c8c5d390190a3e153c16383af08621e0c3ae40038006021c06c80370031000e04380e310021cdc00e80172036035c3a880d900e2000c3d08e490016401c07f88b701be1a4c4458a8706da04b400f816c802f008c05b808701b2005c00e80e31002030c01083010d261a5c4dd85070216271432d86510181008e06c808701c6200440380b7002e00dc72487db0f96008c1ec8fc313aa18fc34989ed13d229b42c784030251008e00e8017242600c406c808701c6200405b80210a7e177c85591910c4a18a43168631097a022401180410d2608dc4f680ab0546028a020c6310c5a021c06c80e3100208dc34b92b7087626ea018c0d9010e038c40080b7002e14fc3e585df041a3d6c93183d90d2646444f682ad0145008629f83a10116409c04583a10a7e177c06b905d041a40d401084dd2321000e64f8002802f021c07188010f423924005900701fe078a001c003002e01b4043800306da049c1268762800701640058e49010e038c403877d10021f2c06c800307b201047e1926300aa00841fc80370842007405b8e49010e036401889d5080627a2018c23705f2083407188010ea21cdc3ff8031203602a4105858d0c46043446980df02e622340229018815309945d3817311a6100c46e4055810e038c40087cb1f861e84724800b200e02dc51092130045000e06c81110116063c06c80870656038c4008737003a392418080b701163f5c1b6825f0016201c3be8751017209947cb800303ee02a491e83a515ba02d41848da905ca015205ac36d02b6434c85589cd08761422054c139050d015609b805900aa3a442128421057e120405a815b1f7237ea02ac055026e0f741f381a701521b8c15f878702b637da05cc0871fae0db406c80e31002392400e87370f960cac144824d000601540fb80b91cfe371473d8e1d07ba0f9c15f80bb015102e602a80ef058a20e47e18713285e0f9c7ec81a72072406c0ba80b902b63772088c01d060204442a1853b0a7e088a088c0d9016e177c04380e310021e84724800b200e46449098006816f021c0718801003a02dc1068d4e821f401c00340b79c92021c07188010f42036405b810f0312002c8038507000d02de05b80d9003a0c040438111048600dc288411185b64dac9b6814b0cba39242518083031200ec17a82a3082602247eb83271432008c906850f1a8604bc08840b7803a0c0406c82db26d64db4043814b0cba16dc72480e310021cdc19585df0512092c130810f0a76128c041818900760bd4151841301120c9c011920d0a1e02dc09782d30222035c26e905d05c60f2c670821701de0afc0928d0707ba02a2088c4bd064616fc433410f810e2eb4894403b8bbe4d7a00ec087000a043c89280e310021f2c0028193041a03642ef80ff0a7e447c01d8507003a0d8a087c005010e2eb4892410d8c7e09ca06cc10d2286001406c8035010a366c87a810d806a3ab40ce40d990020362082cd4d0325007e282801f010a041428180050445007e00f810583d6140c12140f78a7a01aa052c105014a196c04640a58602041422d8085074214f40c8808d0102038407b844101490416180845b010a2934086839b020a05e44e1899505c2191c72484530a0e15942c791cb0a0a155a082c30108b6141c2b28a4d0a0a025c0828556821b04340298a4c821b0c0422d8a4d0a0e159408680850602116c1dd93150a0e159429e8a4d1c920f94087805725b2319a087ca4d0602021422d85070aca39241f2850507764c540f5866301060fcc7d58181039e383475a410d8a0a025c2ab8301020b392417e845281eb12b479186491e5903ce346868b14a6151c2f08ee281c31c0406ec5dd0135036e01c867881b3038c01a40d186f2015a066c213061d032e3378154818f002c32f8072803328c4063801910d21a5c2838a28818f031c5184071a012406c1068070803328ac00c800512790066518907d1462006401e80cb002a28bc071859110021f2c3f08d9b1f863d6c47e83d9041a2e8c0288a06819728c400c803d0cba023402993df11fa0ea44db40c781fe4bd200cc137006622e43498a33000a24f400c802d01be26244db902b01c500060008f8a818300049e640b180023c82057c001069102b6000906a8157000407940a38002038204fc0010a5d02760008a10813700041974093800247a2048c00121a1023600090b6810700045ec408180022c5203cc001169501d600092c280e700046d3406f800249aa035c00122f50186000820280af000433a403b80022dba01ac03b01aa39240a7801500ae03a44d680610a0e))) (q (ReplayFast.packedGroup 6 0x2ec000826b0032104c2018e4a803b3924120810d1daa004400285d50bb617fc0119121003a084c05d82e104d602b48ee8e4d092e01ea00ec5dd03ce0046074804b0132196c04181f9000a0044724802501d20264025810d0016008c07c80bf095a3dd449d850708b614ec209801d0cb6020c2518fd700ca06c492c4025800a012c07c8011015e02fa008c0e90016007402580f900a6009401a84ad0132128c011810d015e17ec72480b707b2097c7e187c90fa21eac3d390a50112141c26e8109030a091c08284130022192420181fd20e902de724804b094602640748b3d1e1e062a057c04b013204340118591087602f43eb85e1020a19242d880a588063922029c0e90132012c07c8023021a001422d85071c9225ac7ba8564804b043404c802300a6009417091dc80a7084c8ef80cc804b012c251853b004a025c0ca40259d5a0264011810d0a0e042406f92030096011401f80248053014c086401d805202b404c865b01060d8c2b481c7003a025c34640998bde012c0ff8362809702b4014c04b0132025c08680e90016008c2c88429005225ac05286890a8e14643db87c71f623922052c0e90016008c214810d0bc22f3405281048053008c08687f90052178467f409981d2002c08680990bc217bc082802308522f34052c7e30f8e211a04ec613095a02fc8ee8034813302640258022813303a400584290a7204340828e491f52124c2b4868f038e162a025c10d0cb617542f78099272e041431180970b9650ac7248427009644aa04cc099012e03b204cc5ef0baa111c074865b184602643458ab1013d02662ea844701d202bc2f7810d0c46172c08284270a0e3c4401983711c923ea424980c504be404c50c409381ba50aa000c0010026392404980e902321fe428080f90016008c2f080e32732479405b40938002004c7248501220614140848033231613c2021c5a70f521844870400180263924021865d0baa0464077806d06f21404000809d0106440c8a2800b01c613c4072923b0f4a02466da81048087008c10680131c9200a4077806d0bba0de404e800b05b60acc15d826500ee026405680830e8e02f2014c023041a392400280e90ff2140400585e1005203e40719399016a084c47c40299c921fe42f08501004617741bc809101c62f0c13285fb0565004e7248679000a193c89080290426079c021911107ca28f401185711b8e1a241d28039020a178405d904518321f24213874f0196004c80c4029893200a2037c7c7186100a60738093001639240118591005217742ed81e70d5205dc8a683e3019100a6011867901ce024c00580052242193c724810518621f4c39f806f0d161784088803f229a0294014810e80df008c33c80e70126002c00291211c920ed401c806f229a0294087c10f01be140c084410f800a448418682df0141039e33c80e7147a008a073c0bb01ce0412065c679000a448405d82e10cb609e4919914d03ce01ce03980ca81cf19e4002912105c2024c005864f1c9230c43e487d10e9e1f543d380fd200e079c0218006812719e400291212642039c2b5939d0046178404983a5020a02ec61887c919fe1d3c213901902de35ca049c023000a4484049805b2506043c8a640ef842613c2075c6d90fb21f7c3a980fc8197064405d81770cf20014890943901ba038404b9111001612ac08a8023022610a407983a5021a19e4002807b0cb6177402b912101760b840bb80ef1572083416d80cb056601dc132845501d607b208acb5f020a04349c283a504ca373c7c08adc822719e4a1c911103220384005817700461e3c72440fb8bba0b6c9e740a5a2f2444201cc039014a0edc02c40998b2210a478983e307f900e616d85dd073202740868661285600e41db8c7504ca09ec07d80231f861f243ea80991735044667f842902ed043e077915d222101c639b875100e1029634a80b88007000c052410d80062932079c00301e5038600180e08217000c0fa409980060262084c00310e9018e001806280d3000c03441058006294a07fc00312d903ee001821881df000c18940e38006057a06ec0030e010366001932a81ab000c6c540d38006207a068c0031075030e001899e8183000c4eb40bf8006256205dc003138502e60018a44816f000c53a40b58006254a056c003142502ae00189488153000c49a40a3800624ba050c0031329022e001899a8113000c48b408780062482036c003121101660018a5a80ab000c4e54045800625fa020c003118900d6001891a8063000c473402d80062352012c0031155008e0018a56802f0f8c05f4003806a005c75680028043175c22c8bf68007000c880401d91c6141c0124017800645c200ac3b90f99004e0b792d1001500262a2805680070364001808501a6005c00a40038026000c00e80090a8203641d080ad0bba0b6c8f192df08823fd4050401d841a008406c801301f6083400e814f01c620043e580510b510086002801501c620043e587370209007e1b68108803b000c2f280130006036400289392872007c00e89b2803f0364a1c802c803b000c0a7800909d2038a009c0d90026005406a80178002053a009c0ff2206038c40087cb0026083407f82ed00061792009c0e310021e847248013021e002a009c0d9000600241d080dc80070364043801d060202dc00186610732) (q (ReplayFast.packedGroup 6 0x6000800f002a01aa000c01b02de002c0118039021a0e64330802b1f6e099406d80ad0b223c4c00780010fce50ac06a80948057006c0b7810d0016008c015802d01b2036c01880d5220602b40678f351db100b61cc86610059006e01c8399072209941c782dd203a043400580230b221984007800101b650ac03180d5015a10a487f400b807200ac1cc827b230e40c45d4839105fe002c07d832717b9002e13d83990cc225f41188c3f00f2006c005402da856003a00dc08f00364dca014c029001d00ae07b800e804f084c7b680cc804b011c08640218a0e003a00fc41b1c91007620e8e488017148400540178ac6002a00ac5310015004e32f800a8023141c019400f8cf200260048011000a02ac009803f07360bac0568007001e01b435485d5021a026c10991d30015003e004801100260bac0038097007e02b40c880e10072003c0058023095603ca009c0090022196c0398013010a02ec00280ab001b0414036810d0b1e08f2004c105002a004c006805b0012004403680b9008202b403e8e49002e0432006c01500260edc006868f1b8e1784004801d1c910036018800d0042151c00583570012001400a8011020a008c086810b013a3924890801f1eb63e343e482df0f563d040614021802a004c00885d50bde2d7c28d86230ce60dc42e5825d00423b9c062400d839e002c00a801300120044002800d0baa17bc5af804b19ba146c03386250c4624cc339827d020a172c1a3842703a63924086858f2242007c19b898d0f5e030a006c1cf0016002400280150026004401286270c9e0e5400681051e2a042c0e98027066e0282012c1cf002a004c004868b1e5217842fc85f30ce6500c0058009000a00540088105004604340858025004f392400f9120804b044415a8cfe803f0434034821305be021c3e18034802b005432d801f01622eb40048651000a009c1d1401f975a00243288085002240441da8005004601140864015806239243398bad0012194404280110a12007c288853f0a6617841b6800b242a005200fd011076a00140188e49175a00243288011020a008c08680bb003e44448ba8fc9006a02fc3f5802c803f14fc2998049006d0056011810d06ee0092004c009272e19440f9801280131774008865b0012189c3288933002600e401183991c9e2a64132810d0bba004416d8e49002a17843de401580922f0a004c5dd0012004c1cc82db00720414011810d0216392434585e124e61f5c000805f007a16c2004c01500460434082810b000a00ac04285dd0022196c005804d041a002453685f90bf600ec920801f08de0ee402b913501ba151c05d912105c205cc07a8018803f00240028011005602140868023009a083453685f90bf600ec920801f04c23f5c126818280130044015810d0046041401b83d9094a002201bc00b208a02ec8a681770f9205cc21493991e6646d2004c65b00221774004804f003f104c00f4009806e0de4004401f9c92021400f8a18809f11040428b6d002209840274025800a23e402a80250169013605d935b2241011605d81e7004a4482018c00102190086499862527d90076082810d0022001489081e702020062009c0130046007401080310c4615bc0264031806215bc1384031a50a17542f785cb02fa196c01886850a4601d2018c011009a24cc29993ba8043007400980230bde1754010809f0c461dca010c01d0026008c2f790b90baa0044002865b00ba28f49cb893315320e8c0108907046a35440db81e50a21008600e80130046040c0088759028d00760098023003a004432d82db018a00c49cb86250c46193c499928500424fbc29f829f00c100c600884a4804b084c804873b0e6a1f7c3a782e101f9004e05080bb004a004c082801103ce0344086821300de084c13582e10e4a1d4c3f190df052648cc8f38d91014e0e9c57e4025800a004489040139c9204340088013004a017c08681050bba004432d8057006202ec17380451bea0cc41f281770a7e4442022c5dd003204340089175095a002c96f911080632634061836b22ea261429f808a804b017c00e801901760284002801122420434082859505ce472c06e82db00220094615820d01720b9c2ca87c300a6002c25c8006804b0434082859505ce472c339800505b6004425384ad001600c422d807b0aca0dac05690f7008a009410d80f08063129c2ca82e7239619cc7c6820d222200c41ec8061804a1442029c6730b2a05340848007004a01161ec80318e721682012c4df02c60594131401d800a0414008865b044e3b54086858f049a091c1208e49003a012c012831f05121434159867306f2037402f8413224200c411c8061094e006420185b50fae1fcc17082df008900c60028e49224218944998031007b100c00c40319c92163c2da87d70f961bfc39b8bb1186250bc8228211042e0f6426f851101ae05840ab80b305a601dc0d0819f017605dc0b981712036002c098807b020e1cbc2bd845d05b23a6a012c04b00463924120824b048e0934082810d0b1e001476a8227004a034c05180a9006203fc32582e700a6193c05f8413080616d47258e7d1d0234243eb8215041e00f412a87cb0fe61ad4a1784b10345014e32d823900c2129c075402580960094011404b9daa4a142cd8238804b0434008810503ce084c72482411daa) (ReplayFast.packedGroup 4 0x50036002c0868009000602b4006800100a2010405d80ab05c2001c08480df0612024439d40078012016400386950a0e02e2006c00b0012003c00180ad00b200c400c801d0742001c2a08645011a020400986af0045002e007800b0052000c056810d000e004400280ab00a2007a005c00500060434056800f00da02ac003804100a2141c084803301be41ba001c00f000e141c00680090002008400180070a7e00740868031021200cc0029125031a002c0c285e10df202c40498105005e037c2c7807f0b62238c3eb87dd0a8e1cdc3d8801720360054060400b8066042425180070062009404980df082a373475584dd1cee3f5c0054025a846315a010c1c7069d003600280070a0e01b4055810d006604240018009020a163c01380df2289000e00484f10052007400480310032016405d800f0006003403887ad09ce031a006c00f000600a400680ba803f02ec170806d04260bcc183401d8062041405280188037001c0108032802b02946624007802a0014004800700b202ac00d80bb006200642548645021a00743cf92770b1e041200ec0311e36006200dc007001200040188019095201b400280ab002a0434014821301b244fc02184d0802b002401291028017002c68a801f1d45002e0fd801d1a2d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38840 : (runProg 6 (evenMask 217) (s38840,get4 s38840 0) p38840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h32 h64 h79 h84 h96 h108 h116 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z6412,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7257,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z269,Z4849,Z269,Z269⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5748 u124 124),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z6626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3254,Z7645,Z3254,Z3254⟩⟩,⟨⟨Z482,(R (R Z5240 u32 32) u96 96),Z482,Z482⟩,⟨Z1288,Z6020,Z1288,Z1288⟩,⟨(R u108 Z2269 108),Z6813,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3454⟩,⟨⟨(R u79 Z629 79),Z5430,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1476,Z6216,Z1476,Z1476⟩,⟨(R u108 Z2487 108),Z6965,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4317 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R (R Z5613 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6456,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2954 121),Z7356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4939 u32 32) u96 96),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1108,(R (R Z5809 u115 115) u124 124),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z6678,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3321,Z7736,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u15 15),(R Z5296 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1336,Z6070,Z1336,Z1336⟩,⟨Z2330,Z6851,Z2330,Z2330⟩,Z3524⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5480,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z6270,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7044,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4467 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6510,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z3022 57),Z7463,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R Z5871 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6731,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩,⟨⟨Z552,(R (R Z5345 u32 32) u96 96),Z552,Z552⟩,⟨Z1372,Z6124,Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6891,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨Z704,(R (R Z5517 u32 32) u96 96),Z704,Z704⟩,⟨(R u1 Z1666 1),Z6322,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7101,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3754⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4824 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5670 u100 100) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1959,Z6566,Z1959,Z1959⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7578,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z453,(R Z5052 u124 124),Z453,Z453⟩,⟨(R u57 Z1242 57),Z5984,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,Z3422⟩,⟨⟨(R u108 Z585 108),(R Z5401 u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6182,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2430,Z6912,Z2430,Z2430⟩,Z3610⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5565,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1723,Z6364,Z1723,Z1723⟩,⟨Z2825,Z7193,Z2825,Z2825⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R (R Z5600 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6420,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z7267,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R Z4866 u124 124),Z292,Z292⟩,⟨Z1076,(R Z5766 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3258 u128 128),Z7660,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z486,(R (R (R Z5245 u32 32) u96 96) u124 124),Z486,Z486⟩,⟨(R (R Z1311 u30 30) u58 58),Z6040,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6822,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3470⟩,⟨⟨(R u79 Z638 79),(R (R Z5434 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1484,Z6232,Z1484,Z1484⟩,⟨(R u108 Z2498 108),Z6982,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R Z5618 u32 32) u96 96),Z932,Z932⟩,⟨Z1879,Z6466,Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z7383,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4962,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1116,(R (R Z5826 u114 114) u124 124),Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z6706,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7747,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z5314 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1340,Z6080,Z1340,Z1340⟩,⟨Z2344,Z6860,Z2344,Z2344⟩,Z3534⟩,⟨⟨Z686,(R (R Z5497 u114 114) u124 124),Z686,Z686⟩,⟨Z1566,Z6292,Z1566,Z1566⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7058,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z6524,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7492,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5000 u100 100) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5960,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6739,Z2136,Z2136⟩,⟨Z3378,Z7824,Z3378,Z3378⟩⟩,⟨⟨Z560,(R (R (R Z5350 u32 32) u96 96) u124 124),Z560,Z560⟩,⟨Z1387,Z6132,Z1387,Z1387⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,Z3581⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5530 u100 100) u124 124),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1694 65),Z6332,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,Z7127,Z2761,Z2761⟩,Z3775⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4829 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1027,(R (R Z5691 u100 100) u124 124),Z1027,Z1027⟩,⟨Z1963,Z6574,Z1963,Z1963⟩,⟨(R u126 Z3204 126),Z7591,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z461,(R (R Z5209 u32 32) u96 96),Z461,Z461⟩,⟨(R u57 Z1250 57),Z5992,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),Z6784,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3428⟩,⟨⟨(R u108 Z591 108),(R Z5408 u115 115),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1422 84),Z6192,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u79 Z2437 79),Z6924,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3633⟩,⟨⟨(R u79 Z791 79),(R Z5577 u115 115),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1729,Z6374,Z1729,Z1729⟩,⟨Z2839,Z7204,Z2839,Z2839⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R (R Z5604 u32 32) u96 96),Z873,Z873⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6430,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u57 Z2946 57),Z7297,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4881 u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1088,(R Z5784 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3263,Z7689,Z3263,Z3263⟩⟩,⟨⟨Z490,Z5268,Z490,Z490⟩,⟨Z1315,Z6052,Z1315,Z1315⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z6834,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,Z3498⟩,⟨⟨Z652,(R (R (R Z5438 u32 32) u96 96) u115 115),Z652,Z652⟩,⟨Z1497,Z6248,Z1497,Z1497⟩,⟨(R u57 Z2512 57),Z6995,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4441 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5623 u32 32) u96 96) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,Z6484,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z7444,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4977 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1123,(R (R Z5841 u114 114) u124 124),Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6716,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,Z7770,Z3337,Z3337⟩⟩,⟨⟨Z535,(R (R Z5327 u32 32) u96 96),Z535,Z535⟩,⟨Z1346,Z6100,Z1346,Z1346⟩,⟨(R u126 Z2377 126),Z6875,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3548⟩,⟨⟨Z692,(R (R (R Z5509 u32 32) u96 96) u100 100),Z692,Z692⟩,⟨(R Z1579 u15 15),Z6304,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2634 u52 52),Z7069,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4782 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6536,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3057 121),Z7522,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5021,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5968,Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z6749,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z573,Z5369,Z573,Z573⟩,⟨Z1391,Z6150,Z1391,Z1391⟩,⟨Z2413,Z6903,Z2413,Z2413⟩,Z3591⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5550,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1701 65),Z6348,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2770,Z7137,Z2770,Z2770⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4833 u32 32) u96 96) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z5707 u100 100) u124 124),Z1044,Z1044⟩,⟨Z1969,Z6584,Z1969,Z1969⟩,⟨(R u126 Z3208 126),Z7597,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z470,(R (R Z5222 u32 32) u96 96),Z470,Z470⟩,⟨(R u121 Z1268 121),Z6000,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2217 108),Z6794,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3441⟩,⟨⟨Z605,(R (R Z5418 u32 32) u96 96),Z605,Z605⟩,⟨(R (R Z1443 u96 96) u124 124),Z6200,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u79 Z2446 79),Z6936,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6390,Z1756,Z1756⟩,⟨(R (R (R Z2877 u87 87) u103 103) u115 115),Z7210,(R (R (R Z2877 u87 87) u103 103) u115 115),(R (R (R Z2877 u87 87) u103 103) u115 115)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4201 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R (R Z5609 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,Z6448,Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z7301,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4903 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,Z5795,Z1103,Z1103⟩,⟨Z2043,Z6662,Z2043,Z2043⟩,⟨Z3317,Z7707,Z3317,Z3317⟩⟩,⟨⟨Z497,Z5278,Z497,Z497⟩,⟨Z1320,Z6060,Z1320,Z1320⟩,⟨(R (R Z2316 u46 46) u61 61),Z6843,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z663,(R Z5462 u124 124),Z663,Z663⟩,⟨(R u126 Z1535 126),Z6262,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z7015,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4453 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z5627 u32 32) u96 96) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨Z1905,Z6500,Z1905,Z1905⟩,⟨Z3018,Z7448,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4982 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R Z5859 u114 114),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z6721,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7777,Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R Z5341 u32 32) u96 96),Z547,Z547⟩,⟨Z1364,Z6112,Z1364,Z1364⟩,⟨(R u126 Z2386 126),Z6887,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨Z700,(R (R Z5513 u32 32) u96 96),Z700,Z700⟩,⟨(R u79 Z1598 79),Z6312,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2735,Z7075,Z2735,Z2735⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R (R Z4800 u32 32) u96 96),Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5649 u32 32) u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1951,Z6548,Z1951,Z1951⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z7539,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨Z441,Z5035,Z441,Z441⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5976,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2173 108),Z6756,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3403⟩,⟨⟨(R u108 Z579 108),(R Z5388 u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1397,Z6174,Z1397,Z1397⟩,⟨(R Z2425 u15 15),Z6907,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3596⟩,⟨⟨Z758,Z5558,Z758,Z758⟩,⟨Z1712,Z6356,Z1712,Z1712⟩,⟨(R u126 Z2807 126),Z7162,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3787⟩⟩,⟨⟨⟨Z262,(R Z4838 u100 100),Z262,Z262⟩,⟨Z1056,(R Z5730 u124 124),Z1056,Z1056⟩,⟨Z1974,Z6606,Z1974,Z1974⟩,⟨(R u64 Z3219 64),Z7613,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z478,(R (R Z5236 u32 32) u96 96),Z478,Z478⟩,⟨(R u121 Z1276 121),Z6008,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2223 108),Z6801,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3447⟩,⟨⟨(R Z621 u15 15),(R Z5425 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6208,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),Z6940,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6404,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7248,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z6414,Z1773,Z1773⟩,⟨(R u120 Z2920 120),Z7258,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z270,Z4850,Z270,Z270⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5752 u124 124),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z6628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3255,Z7647,Z3255,Z3255⟩⟩,⟨⟨Z483,(R (R (R Z5241 u32 32) u96 96) u114 114),Z483,Z483⟩,⟨Z1290,Z6026,Z1290,Z1290⟩,⟨(R u108 Z2272 108),Z6818,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3456⟩,⟨⟨Z631,(R (R (R Z5431 u32 32) u96 96) u100 100),Z631,Z631⟩,⟨Z1478,Z6222,Z1478,Z1478⟩,⟨(R u108 Z2491 108),Z6974,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4319 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z904 84),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6460,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2955 121),Z7357,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4950 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,(R Z5810 u115 115),Z1110,Z1110⟩,⟨(R u120 Z2070 120),Z6680,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3322,Z7741,Z3322,Z3322⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z5301 u114 114) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1337,Z6072,Z1337,Z1337⟩,⟨Z2332,Z6855,Z2332,Z2332⟩,Z3527⟩,⟨⟨Z680,Z5481,Z680,Z680⟩,⟨(R Z1547 u96 96),Z6272,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7046,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4505 u100 100) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z5634 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1922 u69 69),Z6512,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3029 57),Z7469,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4987 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1139 7),Z5954,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,Z7809,Z3373,Z3373⟩⟩,⟨⟨Z554,(R (R (R Z5346 u32 32) u96 96) u114 114),Z554,Z554⟩,⟨Z1373,Z6126,Z1373,Z1373⟩,⟨(R u126 Z2394 126),Z6892,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3574⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1672 1),Z6324,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2755,Z7107,Z2755,Z2755⟩,Z3756⟩⟩,⟨⟨⟨Z163,(R (R (R Z4826 u32 32) u96 96) u100 100),Z163,Z163⟩,⟨(R u84 Z1017 84),(R Z5671 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,Z6568,Z1960,Z1960⟩,⟨(R u126 Z3197 126),Z7588,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z456,(R (R Z5195 u32 32) u96 96),Z456,Z456⟩,⟨(R u57 Z1244 57),Z5986,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2200,Z6769,Z2200,Z2200⟩,Z3424⟩,⟨⟨(R u108 Z587 108),Z5402,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1418 u20 20),Z6184,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u79 Z2431 79),Z6919,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3611⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5570 u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1724,Z6368,Z1724,Z1724⟩,⟨Z2836,Z7194,Z2836,Z2836⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5601 u32 32) u96 96),Z859,Z859⟩,⟨Z1791,Z6422,Z1791,Z1791⟩,⟨(R u57 Z2940 57),Z7273,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,Z4867,Z293,Z293⟩,⟨Z1077,(R Z5768 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3259 u128 128),Z7662,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z487,(R (R Z5246 u32 32) u96 96),Z487,Z487⟩,⟨(R Z1312 u58 58),Z6044,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6824,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3471⟩,⟨⟨(R u79 Z641 79),(R (R Z5435 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1487,Z6236,Z1487,Z1487⟩,⟨(R Z2504 u128 128),Z6987,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4427 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z5619 u32 32) u96 96) u114 114),Z935,Z935⟩,⟨Z1885,Z6468,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z7413,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4964 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R Z5831 u115 115),Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z6708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,Z7749,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z526 79),Z5318,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1341,Z6082,Z1341,Z1341⟩,⟨Z2345,Z6862,Z2345,Z2345⟩,Z3545⟩,⟨⟨Z689,(R (R Z5501 u115 115) u124 124),Z689,Z689⟩,⟨(R (R Z1574 u15 15) u32 32),Z6294,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2626,Z7059,Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4749 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1928,Z6530,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7505,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5010 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5962,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6740,Z2145,Z2145⟩,⟨Z3380,Z7834,Z3380,Z3380⟩⟩,⟨⟨Z563,(R (R Z5351 u32 32) u96 96),Z563,Z563⟩,⟨Z1388,Z6136,Z1388,Z1388⟩,⟨Z2404,Z6896,Z2404,Z2404⟩,Z3585⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5540 u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1695 65),Z6338,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2766,Z7128,Z2766,Z2766⟩,Z3776⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4830 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1032,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1032,Z1032⟩,⟨Z1965,Z6576,Z1965,Z1965⟩,⟨(R u126 Z3205 126),Z7592,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z462,Z5213,Z462,Z462⟩,⟨(R u57 Z1251 57),Z5994,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2213 u44 44),Z6785,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3430⟩,⟨⟨(R u108 Z592 108),(R (R Z5410 u115 115) u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1423,Z6194,Z1423,Z1423⟩,⟨Z2439,Z6925,Z2439,Z2439⟩,Z3635⟩,⟨⟨Z797,(R Z5582 u124 124),Z797,Z797⟩,⟨Z1734,Z6376,Z1734,Z1734⟩,⟨Z2842,Z7205,Z2842,Z2842⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R (R Z5606 u32 32) u96 96) u124 124),Z882,Z882⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),Z6432,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4892 u114 114) u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5788 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z6652,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7692,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z491,Z5269,Z491,Z491⟩,⟨Z1316,Z6054,Z1316,Z1316⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z6839,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,Z3500⟩,⟨⟨Z653,(R (R Z5439 u32 32) u96 96),Z653,Z653⟩,⟨Z1498,Z6252,Z1498,Z1498⟩,⟨(R u57 Z2515 57),Z6996,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4443 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z5624 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z6492,Z1897,Z1897⟩,⟨(R u121 Z2964 121),Z7445,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1124,(R Z5842 u114 114),Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6717,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z7771,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z538 79),Z5333,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1347,Z6102,Z1347,Z1347⟩,⟨(R u126 Z2380 126),Z6884,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3550⟩,⟨⟨Z695,(R (R Z5510 u32 32) u96 96),Z695,Z695⟩,⟨(R u79 Z1591 79),Z6306,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2635 u52 52),Z7072,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4786 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6538,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z7524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5025,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5970,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6752,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z574,(R Z5371 u124 124),Z574,Z574⟩,⟨Z1392,Z6166,Z1392,Z1392⟩,⟨Z2415,Z6904,Z2415,Z2415⟩,Z3593⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5551,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2771,Z7146,Z2771,Z2771⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4834 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5710,Z1046,Z1046⟩,⟨Z1971,Z6592,Z1971,Z1971⟩,⟨(R u126 Z3209 126),Z7598,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z472,Z5225,Z472,Z472⟩,⟨(R u121 Z1270 121),Z6002,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2219 108),Z6795,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3443⟩,⟨⟨Z609,(R Z5419 u100 100),Z609,Z609⟩,⟨Z1447,Z6202,Z1447,Z1447⟩,⟨(R Z2448 u103 103),Z6937,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3645⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6392,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7217,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4203 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R Z5610 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z6450,Z1825,Z1825⟩,⟨(R u121 Z2951 121),Z7322,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4924 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1104,(R Z5800 u124 124),Z1104,Z1104⟩,⟨Z2052,Z6664,Z2052,Z2052⟩,⟨Z3318,Z7713,Z3318,Z3318⟩⟩,⟨⟨Z503,(R Z5283 u124 124),Z503,Z503⟩,⟨Z1322,Z6062,Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),Z6847,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5471 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z6264,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2551 121),Z7038,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1914,Z6502,Z1914,Z1914⟩,⟨(R u57 Z3019 57),Z7453,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4983 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,(R (R Z5862 u114 114) u124 124),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z7781,Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R Z5342 u32 32) u96 96),Z548,Z548⟩,⟨Z1365,Z6114,Z1365,Z1365⟩,⟨(R u126 Z2388 126),Z6888,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3568⟩,⟨⟨Z701,(R (R Z5514 u32 32) u96 96),Z701,Z701⟩,⟨(R (R Z1601 u87 87) u96 96),Z6316,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7076,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3739⟩⟩,⟨⟨⟨Z152,(R Z4811 u124 124),Z152,Z152⟩,⟨(R u84 Z1013 84),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1953,Z6550,Z1953,Z1953⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7541,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z443,(R (R Z5045 u114 114) u124 124),Z443,Z443⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5978,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2175 108),Z6757,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3413⟩,⟨⟨(R u108 Z581 108),(R Z5395 u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1398,Z6176,Z1398,Z1398⟩,⟨(R Z2426 u15 15),Z6909,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3606⟩,⟨⟨Z771,Z5559,Z771,Z771⟩,⟨Z1714,Z6358,Z1714,Z1714⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7176,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3789⟩⟩,⟨⟨⟨Z265,(R Z4839 u100 100),Z265,Z265⟩,⟨Z1058,(R Z5732 u114 114),Z1058,Z1058⟩,⟨Z1975,Z6610,Z1975,Z1975⟩,⟨(R u64 Z3220 64),Z7633,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z479,(R (R Z5237 u32 32) u96 96),Z479,Z479⟩,⟨(R u121 Z1277 121),Z6010,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),Z6808,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3449⟩,⟨⟨(R Z623 u15 15),(R Z5426 u115 115),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6210,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u64 Z2474 64),Z6952,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3653⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5592 u32 32) u96 96) u100 100) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),Z6406,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7249,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5598 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,Z6416,Z1782,Z1782⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7265,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z290,(R Z4857 u124 124),Z290,Z290⟩,⟨(R Z1074 u69 69),(R Z5759 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1987 7),Z6630,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3256,Z7652,Z3256,Z3256⟩⟩,⟨⟨Z484,(R (R (R Z5242 u32 32) u96 96) u115 115),Z484,Z484⟩,⟨Z1302,Z6028,Z1302,Z1302⟩,⟨(R u108 Z2275 108),Z6819,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3458⟩,⟨⟨Z635,(R (R Z5432 u32 32) u96 96),Z635,Z635⟩,⟨Z1479,Z6224,Z1479,Z1479⟩,⟨(R u108 Z2493 108),Z6975,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3666⟩⟩,⟨⟨⟨Z35,(R (R Z4371 u32 32) u96 96),Z35,Z35⟩,⟨(R Z915 u114 114),(R (R Z5616 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6462,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2956 121),Z7362,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4953 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1113,(R Z5812 u124 124),Z1113,Z1113⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6686,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5305 u115 115) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1338,Z6074,Z1338,Z1338⟩,⟨Z2336,Z6857,Z2336,Z2336⟩,Z3530⟩,⟨⟨Z683,Z5487,Z683,Z683⟩,⟨Z1553,Z6276,Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),Z7048,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6514,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3030 57),Z7474,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z410,(R (R (R Z4989 u32 32) u96 96) u124 124),Z410,Z410⟩,⟨(R u7 Z1141 7),Z5956,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7818,Z3375,Z3375⟩⟩,⟨⟨Z557,(R (R (R Z5347 u32 32) u96 96) u115 115),Z557,Z557⟩,⟨Z1379,Z6128,Z1379,Z1379⟩,⟨Z2396,Z6893,Z2396,Z2396⟩,Z3575⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5520 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1689 65),Z6328,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,Z7108,Z2757,Z2757⟩,Z3757⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4827 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z5685 u100 100) u124 124),Z1023,Z1023⟩,⟨Z1961,Z6570,Z1961,Z1961⟩,⟨(R u126 Z3198 126),Z7589,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z459,Z5204,Z459,Z459⟩,⟨(R u57 Z1245 57),Z5988,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R u108 Z588 108),(R Z5404 u114 114),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1419 u20 20) u32 32),Z6188,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2433,Z6922,Z2433,Z2433⟩,Z3613⟩,⟨⟨(R u79 Z785 79),Z5571,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1726,Z6370,Z1726,Z1726⟩,⟨Z2837,Z7202,Z2837,Z2837⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5602 u32 32) u96 96) u114 114),Z864,Z864⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6424,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2941 57),Z7278,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4872,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1079,(R (R Z5777 u114 114) u124 124),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3260 u128 128),Z7668,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z488,(R Z5248 u100 100),Z488,Z488⟩,⟨(R (R Z1313 u30 30) u58 58),Z6046,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R u108 Z2291 108) u124 124),Z6831,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3472⟩,⟨⟨Z644,(R (R Z5436 u32 32) u96 96),Z644,Z644⟩,⟨Z1495,Z6240,Z1495,Z1495⟩,⟨Z2507,Z6993,Z2507,Z2507⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4431 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5620 u32 32) u96 96) u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,Z6472,Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z7434,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4966 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1119,(R Z5833 u124 124),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,Z7754,Z3328,Z3328⟩⟩,⟨⟨Z529,Z5320,Z529,Z529⟩,⟨Z1343,Z6090,Z1343,Z1343⟩,⟨Z2346,Z6866,Z2346,Z2346⟩,Z3546⟩,⟨⟨Z690,(R Z5502 u115 115),Z690,Z690⟩,⟨(R (R Z1577 u15 15) u32 32),Z6296,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2629,Z7060,Z2629,Z2629⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1931,Z6532,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7507,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5019 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5964,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6742,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R Z569 u44 44),(R Z5356 u100 100),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1389,Z6138,Z1389,Z1389⟩,⟨Z2407,Z6898,Z2407,Z2407⟩,Z3586⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5547,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1698 65),Z6340,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2767,Z7130,Z2767,Z2767⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z4831 u32 32) u96 96),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1038,(R (R Z5697 u100 100) u114 114),Z1038,Z1038⟩,⟨Z1966,Z6580,Z1966,Z1966⟩,⟨(R u126 Z3206 126),Z7594,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z467,(R Z5220 u124 124),Z467,Z467⟩,⟨(R u57 Z1254 57),Z5996,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2214 u44 44),Z6786,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3433⟩,⟨⟨Z593,(R Z5413 u124 124),Z593,Z593⟩,⟨(R u84 Z1428 84),Z6196,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u79 Z2440 79),Z6926,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3641⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5583,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1736,Z6380,Z1736,Z1736⟩,⟨Z2851,Z7206,Z2851,Z2851⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3999 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R (R Z5607 u32 32) u96 96),Z883,Z883⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z6440,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7299,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4896 u115 115) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5792,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2035,Z6654,Z2035,Z2035⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7697,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z492,(R Z5272 u115 115),Z492,Z492⟩,⟨Z1317,Z6056,Z1317,Z1317⟩,⟨Z2295,Z6840,Z2295,Z2295⟩,Z3501⟩,⟨⟨Z654,(R (R (R Z5441 u32 32) u96 96) u124 124),Z654,Z654⟩,⟨Z1499,Z6256,Z1499,Z1499⟩,⟨(R u57 Z2518 57),Z7001,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5625 u32 32) u96 96),Z943,Z943⟩,⟨Z1902,Z6494,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7446,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4980 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1125,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z7773,Z3351,Z3351⟩⟩,⟨⟨(R Z543 u67 67),(R Z5338 u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1349,Z6104,Z1349,Z1349⟩,⟨(R u126 Z2382 126),Z6885,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨Z696,(R (R Z5511 u32 32) u96 96),Z696,Z696⟩,⟨Z1592,Z6308,Z1592,Z1592⟩,⟨(R Z2637 u52 52),Z7073,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6542,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3069 u115 115) u124 124),Z7530,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨Z436,(R Z5027 u124 124),Z436,Z436⟩,⟨(R (R Z1205 u20 20) u56 56),Z5972,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2164 108),Z6754,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3388⟩,⟨⟨Z575,(R Z5380 u124 124),Z575,Z575⟩,⟨Z1393,Z6168,Z1393,Z1393⟩,⟨Z2418,Z6905,Z2418,Z2418⟩,Z3594⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5555,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1704 65),Z6352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7152,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5715 u124 124),Z1049,Z1049⟩,⟨Z1972,Z6600,Z1972,Z1972⟩,⟨(R (R u126 Z3210 126) u128 128),Z7605,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z476,Z5227,Z476,Z476⟩,⟨(R u121 Z1271 121),Z6004,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2220 108),Z6798,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3445⟩,⟨⟨Z618,Z5423,Z618,Z618⟩,⟨Z1461,Z6204,Z1461,Z1461⟩,⟨Z2454,Z6938,Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z6398,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2907 120),Z7227,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4263 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,Z6452,Z1831,Z1831⟩,⟨(R u121 Z2952 121),Z7333,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4928,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5805 u114 114) u124 124),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z6670,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3319,Z7733,Z3319,Z3319⟩⟩,⟨⟨Z509,Z5288,Z509,Z509⟩,⟨Z1326,Z6064,Z1326,Z1326⟩,⟨(R (R Z2319 u46 46) u61 61),Z6848,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5474,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z6266,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7041,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R (R Z5631 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6506,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3020 57),Z7461,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4984 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R (R Z5864 u115 115) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z7790,Z3357,Z3357⟩⟩,⟨⟨Z549,(R (R Z5343 u32 32) u96 96),Z549,Z549⟩,⟨Z1368,Z6116,Z1368,Z1368⟩,⟨(R u126 Z2390 126),Z6889,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3569⟩,⟨⟨Z702,(R (R (R Z5515 u32 32) u96 96) u114 114),Z702,Z702⟩,⟨Z1659,Z6318,Z1659,Z1659⟩,⟨(R (R Z2741 u54 54) u61 61),Z7084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3741⟩⟩,⟨⟨⟨Z156,Z4812,Z156,Z156⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5655 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1954,Z6558,Z1954,Z1954⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7547,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z450,(R Z5047 u115 115),Z450,Z450⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨(R u108 Z2177 108),Z6759,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3415⟩,⟨⟨(R u108 Z582 108),(R Z5397 u114 114),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1404,Z6178,Z1404,Z1404⟩,⟨(R Z2427 u15 15),Z6910,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3608⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5562,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1715,Z6360,Z1715,Z1715⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7178,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3791⟩⟩,⟨⟨⟨Z267,(R Z4842 u100 100),Z267,Z267⟩,⟨Z1067,(R (R Z5741 u114 114) u124 124),Z1067,Z1067⟩,⟨Z1976,Z6618,Z1976,Z1976⟩,⟨(R u64 Z3221 64),Z7636,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z480,(R (R Z5238 u32 32) u96 96),Z480,Z480⟩,⟨(R u121 Z1279 121),Z6012,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2225 108),Z6810,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3451⟩,⟨⟨(R Z625 u15 15),Z5427,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6212,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2482,Z6954,Z2482,Z2482⟩,Z3656⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6408,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u120 Z2914 120),Z7251,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5599 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6418,Z1787,Z1787⟩,⟨(R (R u120 Z2928 120) u128 128),Z7266,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z291,(R Z4862 u114 114),Z291,Z291⟩,⟨(R (R Z1075 u69 69) u87 87),Z5760,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z6632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3257,Z7659,Z3257,Z3257⟩⟩,⟨⟨Z485,(R (R Z5243 u32 32) u96 96),Z485,Z485⟩,⟨(R (R Z1310 u30 30) u58 58),Z6036,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2281 108),Z6821,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3469⟩,⟨⟨(R u79 Z637 79),(R (R Z5433 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1481,Z6230,Z1481,Z1481⟩,⟨Z2495,Z6977,Z2495,Z2495⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4421 u32 32) u96 96) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5617 u32 32) u96 96),Z917,Z917⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7377,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4958,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5816 u124 124),Z1114,Z1114⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,⟨Z3325,Z7743,Z3325,Z3325⟩⟩,⟨⟨Z522,(R Z5312 u124 124),Z522,Z522⟩,⟨Z1339,Z6076,Z1339,Z1339⟩,⟨Z2342,Z6858,Z2342,Z2342⟩,Z3531⟩,⟨⟨Z684,(R Z5495 u114 114),Z684,Z684⟩,⟨Z1564,Z6284,Z1564,Z1564⟩,⟨(R (R Z2585 u54 54) u58 58),Z7055,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4738 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5637 u32 32) u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1924,Z6522,Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z7491,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4990 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5958,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6738,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z7820,Z3376,Z3376⟩⟩,⟨⟨Z558,(R (R Z5348 u32 32) u96 96),Z558,Z558⟩,⟨Z1384,Z6130,Z1384,Z1384⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5524 u100 100),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1692 65),Z6330,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,Z7122,Z2758,Z2758⟩,Z3763⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4828 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1025,(R Z5686 u100 100),Z1025,Z1025⟩,⟨Z1962,Z6572,Z1962,Z1962⟩,⟨(R u126 Z3199 126),Z7590,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z460,(R Z5206 u124 124),Z460,Z460⟩,⟨(R u57 Z1248 57),Z5990,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z6783,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3427⟩,⟨⟨(R u108 Z590 108),(R (R Z5406 u114 114) u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1420 u20 20) u32 32),Z6190,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u79 Z2434 79),Z6923,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3620⟩,⟨⟨(R u79 Z788 79),(R (R Z5575 u114 114) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1728,Z6372,Z1728,Z1728⟩,⟨Z2838,Z7203,Z2838,Z2838⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,(R (R (R Z5603 u32 32) u96 96) u115 115),Z871,Z871⟩,⟨(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),Z6428,(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115)⟩,⟨(R u57 Z2945 57),Z7294,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4874 u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1082,(R (R Z5781 u115 115) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6644,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3261 u128 128),Z7688,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z489,(R Z5266 u124 124),Z489,Z489⟩,⟨(R (R Z1314 u30 30) u58 58),Z6048,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z6832,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3489⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1496,Z6244,Z1496,Z1496⟩,⟨(R u57 Z2509 57),Z6994,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4439 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z5621 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6476,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z7437,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4975,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5834,Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z6715,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z531 79),(R Z5325 u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1344,Z6092,Z1344,Z1344⟩,⟨Z2347,Z6869,Z2347,Z2347⟩,Z3547⟩,⟨⟨Z691,(R Z5508 u124 124),Z691,Z691⟩,⟨(R (R Z1578 u15 15) u32 32),Z6300,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,Z3719⟩⟩,⟨⟨⟨Z87,(R (R Z4771 u32 32) u96 96),Z87,Z87⟩,⟨(R u84 Z1007 84),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,⟨(R u121 Z3056 121),Z7517,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5020,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),Z5966,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6743,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R Z571 u44 44),(R (R Z5361 u100 100) u124 124),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1390,Z6142,Z1390,Z1390⟩,⟨Z2412,Z6900,Z2412,Z2412⟩,Z3589⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5549 u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1700 65),Z6346,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2769,Z7132,Z2769,Z2769⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4832 u32 32) u96 96) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R (R Z5703 u100 100) u124 124),Z1041,Z1041⟩,⟨Z1968,Z6582,Z1968,Z1968⟩,⟨(R u126 Z3207 126),Z7596,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z469,Z5221,Z469,Z469⟩,⟨(R u121 Z1265 121),Z5998,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2216 108),Z6788,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3437⟩,⟨⟨Z599,(R Z5417 u124 124),Z599,Z599⟩,⟨(R u84 Z1434 84),Z6198,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u79 Z2443 79),Z6933,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3642⟩,⟨⟨Z811,(R Z5586 u124 124),Z811,Z811⟩,⟨Z1743,Z6382,Z1743,Z1743⟩,⟨(R u120 Z2853 120),Z7207,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4071 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R (R Z5608 u32 32) u96 96),Z884,Z884⟩,⟨Z1819,Z6446,Z1819,Z1819⟩,⟨(R u121 Z2949 121),Z7300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4899 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5794 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2041,Z6656,Z2041,Z2041⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7705,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z493,(R Z5275 u124 124),Z493,Z493⟩,⟨Z1319,Z6058,Z1319,Z1319⟩,⟨Z2310,Z6841,Z2310,Z2310⟩,Z3503⟩,⟨⟨Z657,(R (R Z5442 u32 32) u96 96),Z657,Z657⟩,⟨(R u126 Z1533 126),Z6260,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2522 57),Z7010,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,Z6496,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7447,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4981 u32 32) u96 96),Z387,Z387⟩,⟨Z1126,(R (R Z5858 u114 114) u124 124),Z1126,Z1126⟩,⟨(R u121 Z2112 121),Z6720,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3352,Z7775,Z3352,Z3352⟩⟩,⟨⟨Z546,(R (R (R Z5340 u32 32) u96 96) u100 100),Z546,Z546⟩,⟨Z1358,Z6110,Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6886,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨Z699,(R (R Z5512 u32 32) u96 96),Z699,Z699⟩,⟨(R u79 Z1595 79),Z6310,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2719,Z7074,Z2719,Z2719⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4799,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6544,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z3078 64),Z7531,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z440,(R Z5034 u124 124),Z440,Z440⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5974,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2166 108),Z6755,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3390⟩,⟨⟨(R u108 Z576 108),Z5382,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1394,Z6172,Z1394,Z1394⟩,⟨(R Z2423 u15 15),Z6906,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3595⟩,⟨⟨(R u79 Z754 79),(R Z5557 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1706,Z6354,Z1706,Z1706⟩,⟨(R u126 Z2806 126),Z7158,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3786⟩⟩,⟨⟨⟨Z247,(R (R Z4837 u32 32) u96 96),Z247,Z247⟩,⟨Z1054,(R Z5723 u124 124),Z1054,Z1054⟩,⟨Z1973,Z6602,Z1973,Z1973⟩,⟨Z3211,Z7607,Z3211,Z3211⟩⟩,⟨⟨Z477,(R (R (R Z5235 u32 32) u96 96) u100 100),Z477,Z477⟩,⟨(R u121 Z1274 121),Z6006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2222 108),Z6799,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3446⟩,⟨⟨(R Z620 u15 15),Z5424,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6206,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z6939,Z2463,Z2463⟩,Z3649⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6400,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u120 Z2908 120),Z7238,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4305 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6454,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2953 121),Z7355,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4935 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,(R Z5807 u115 115),Z1107,Z1107⟩,⟨(R Z2054 u56 56),Z6672,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3320,Z7734,Z3320,Z3320⟩⟩,⟨⟨(R Z514 u15 15),(R Z5290 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1331,Z6068,Z1331,Z1331⟩,⟨(R (R Z2320 u46 46) u61 61),Z6849,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5479 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z6268,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2570,Z7043,Z2570,Z2570⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4465 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6508,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z3021 57),Z7462,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4985 u32 32) u96 96) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),(R (R Z5868 u115 115) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6726,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3359,Z7800,Z3359,Z3359⟩⟩,⟨⟨Z551,(R (R Z5344 u32 32) u96 96),Z551,Z551⟩,⟨Z1370,Z6120,Z1370,Z1370⟩,⟨(R u126 Z2391 126),Z6890,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩,⟨⟨Z703,(R (R (R Z5516 u32 32) u96 96) u115 115),Z703,Z703⟩,⟨(R u1 Z1663 1),Z6320,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7097,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3753⟩⟩,⟨⟨⟨Z159,(R (R Z4813 u32 32) u96 96),Z159,Z159⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5661 u100 100) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1957,Z6560,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7568,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z452,(R (R Z5049 u115 115) u124 124),Z452,Z452⟩,⟨(R u57 Z1239 57),Z5982,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6764,Z2187,Z2187⟩,Z3417⟩,⟨⟨Z583,Z5399,Z583,Z583⟩,⟨Z1410,Z6180,Z1410,Z1410⟩,⟨Z2428,Z6911,Z2428,Z2428⟩,Z3609⟩,⟨⟨(R Z780 u15 15),(R Z5564 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1718,Z6362,Z1718,Z1718⟩,⟨(R u126 Z2818 126),Z7192,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3801⟩⟩,⟨⟨⟨Z268,(R (R Z4843 u100 100) u114 114),Z268,Z268⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5742 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z6620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,Z7644,Z3231,Z3231⟩⟩,⟨⟨Z481,(R (R Z5239 u32 32) u96 96),Z481,Z481⟩,⟨(R u121 Z1280 121),Z6018,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,Z3452⟩,⟨⟨(R u79 Z628 79),(R Z5429 u124 124),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1475,Z6214,Z1475,Z1475⟩,⟨(R u108 Z2485 108),Z6961,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3658⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7252,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38840 ok38840)
