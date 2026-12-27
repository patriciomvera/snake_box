import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s23130 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810731504266543128) (lf 155653) (lf 155653)) (node (lf 11216124835161333678096) (lf 8043744288718243676218) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098999269653364932) (lf 138000118300714) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293443) (lf 891813885987242040) (lf 3293443) (lf 3293443))) (node (node (lf 112160656171140) (lf 9150359765465805717532) (lf 112160656171140) (lf 112160656171140)) (node (lf 12416622745) (lf 1117021358502264896) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 630578718783406088) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 10330573028832560988168) (lf 7822320301741961707564) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412634141899923931268) (lf 9150639020528540401750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 76971719737356) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539301)) (node (node (lf 15503646887) (lf 837769590544482358) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 137998105034764) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 91265370996762) (lf 2056403) (lf 2056403)) (lf 125351036977159))) (node (node (node (lf 1089541) (lf 900803493190172696) (lf 1089541) (lf 1089541)) (node (lf 6863008549520194945170) (lf 963880277192015936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254360342726) (lf 134701986332720) (lf 135254360342726) (lf 135254360342726)) (node (lf 3326221) (lf 1071957873766629432) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 837755301054070812) (lf 1812111379) (lf 1812111379)) (node (lf 12685107357) (lf 9150566955237920948296) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 7231862342004387381256) (lf 15772459235) (lf 15772459235)) (lf 3522881)) (node (node (lf 10537312397) (lf 8264961099116549947444) (lf 10537312397) (lf 10537312397)) (node (lf 126458200129735) (lf 1035953267077333092) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906726061) (lf 8781532961585907662860) (lf 15906726061) (lf 15906726061)) (lf 3391859)) (node (node (lf 1400875) (lf 1008906378532094006) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 16844537878) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 882795692824231972) (lf 8523800663) (lf 8523800663)) (lf 112158642372619))) (node (node (node (lf 11074117765) (lf 900803496814116888) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1026937269984591936) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 138002265882686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 936856480538820676) (lf 3490073) (lf 3490073))) (node (node (lf 117110136283283) (lf 8043735265026314502172) (lf 117110136283283) (lf 117110136283283)) (node (lf 1597507) (lf 1117004866230616140) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7231952413996934955016) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)) (node (node (lf 12013838499) (lf 1026919677798383668) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1103463281693196296) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567638062) (lf 7674674278363839266836) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 774704900767711243)) (node (node (lf 24741897609229) (lf 963870384271835190) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 138000118136858) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905708437688) (lf 7674674288259443916838) (lf 136905708437688) (lf 136905708437688)) (lf 1080989262411497483))) (node (node (node (lf 10268778629) (lf 963853891597418520) (lf 10268778629) (lf 10268778629)) (node (lf 31339772813337) (lf 119855223881792) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558295504352788506) (lf 1130534361642156102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244331)) (node (node (lf 10256632912558071889926) (lf 9150395803058917769260) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55530236715075) (lf 9150639019429028773972) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974503) (lf 7674755336560062316552) (lf 1974503) (lf 1974503)) (lf 3277145)) (node (node (lf 11611185285) (lf 9150539922645040398388) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 1130512367248523272) (lf 129207314768067) (lf 129207314768067)) (node (lf 1085498367919390896) (lf 936849882931986454) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 954862082686615563)) (node (node (lf 8707709974640019669132) (lf 1116992771602710582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 134701181026340) (lf 14295916739) (lf 14295916739)) (node (lf 8523604031) (lf 909820589526040618) (lf 8523604031) (lf 8523604031)) (lf 9150287705672744402968)))) (node (node (node (node (lf 548875) (lf 7822239225953552613400) (lf 548875) (lf 548875)) (node (lf 3691421747) (lf 8634058113476532584506) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 1130514568553513002) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3514795) (lf 1071957873766416440) (lf 3514795) (lf 3514795))) (node (node (lf 139275) (lf 8043591149838238384156) (lf 139275) (lf 139275)) (node (lf 1531963) (lf 136347898544192) (lf 1531963) (lf 1531963)) (node (lf 12913288357932669026390) (lf 666607513118081032) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3309881)) (node (node (lf 101165338624136) (lf 9150539918246993887276) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 130307900137643) (lf 828739301411323916) (lf 130307900137643) (lf 130307900137643)) (lf 3457383)) (node (node (lf 1368229) (lf 8043618185729653817398) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 1103496267310956556) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 5906087962) (lf 1728691) (lf 1728691)) (lf 131948912050183))) (node (node (node (lf 4630585349) (lf 981868287690801176) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112869908) (lf 1080973869248479296) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106603593) (lf 138001057824824) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 1071964470836232254) (lf 3260687) (lf 3260687))) (node (node (lf 115460667506835) (lf 981870486714056732) (lf 115460667506835) (lf 115460667506835)) (node (lf 851282596235411612) (lf 9150666034429723279432) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772442787) (lf 738665111987978248) (lf 15772442787) (lf 15772442787)) (lf 3342661)) (node (node (lf 121506572181645) (lf 9150404814656219037748) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 9150666049822886068324) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 1071933684510818316) (lf 15906676941) (lf 15906676941)) (lf 3375481)) (node (node (lf 102815948431523) (lf 1080963973643763766) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 138000520839190) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 891802892481642532) (lf 7986667575) (lf 7986667575)) (lf 116556688949259))) (node (node (node (lf 13221798021) (lf 8265096191712208519192) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 1008923970718318656) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 138004682096702) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 909835982688829510) (lf 3375389) (lf 3375389))) (node (node (lf 117110136316053) (lf 8855392004271011168284) (lf 117110136316053) (lf 117110136316053)) (node (lf 5570650179) (lf 8855401042256591503444) (lf 5570650179) (lf 5570650179)) (node (lf 15504007367) (lf 882780298319216648) (lf 15504007367) (lf 15504007367)) (lf 3342673)) (node (node (lf 15235113123) (lf 1116991671687970868) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 1103472077786349576) (lf 13490512009) (lf 13490512009)) (node (lf 16108085482) (lf 81369766543380) (lf 16108085482) (lf 16108085482)) (lf 1080949679992307723)) (node (node (lf 1351106279510409228) (lf 9150593966940080570422) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123159329734856) (lf 138002265882650) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056429) (lf 891803990382592038) (lf 2056429) (lf 2056429)) (lf 1117021358502264843))) (node (node (node (lf 106507) (lf 9150593950447406153752) (lf 106507) (lf 106507)) (node (lf 66524279136281) (lf 1080987063388209216) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453719216330) (lf 134704133767248) (lf 137453719216330) (lf 137453719216330)) (lf 3457325)) (node (node (lf 10256777044238822162438) (lf 819749698637578284) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042086981) (lf 1117009264277127252) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081637) (lf 1071931485487562760) (lf 16712081637) (lf 16712081637)) (lf 3473755)) (node (node (lf 15369281669) (lf 9150566944242804670516) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173263995074) (lf 134699301928968) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 6308741142) (lf 811059) (lf 811059)) (lf 1080962874132037643)) (node (node (lf 4228259887) (lf 981886979388473402) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1130496976098770982) (lf 14430134419) (lf 14430134419)) (node (lf 1040481) (lf 7674674293757002055728) (lf 1040481) (lf 1040481)) (lf 9150359763266782461976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855256894083166552088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550840499) (lf 1008908579568877626) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 138000118562858) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 882806687940509752) (lf 3227913) (lf 3227913))) (node (node (lf 9961593105863934033926) (lf 9150395794262824747036) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1414164371814563866) (lf 7896161336625625464904) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338129) (lf 828737101985136648) (lf 6510338129) (lf 6510338129)) (lf 3506491)) (node (node (lf 10404369013426299748362) (lf 1053936879261270060) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 56630687948871) (lf 1117012562812010586) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234498250) (lf 828739303156154380) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457387)) (node (node (lf 1368201) (lf 8633913996089433210934) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007253) (lf 6789149506826970382372) (lf 2007253) (lf 2007253)) (lf 918844280247222283))) (node (node (node (lf 2483200005) (lf 1053925882802470936) (lf 2483200005) (lf 2483200005)) (node (lf 103915996995733) (lf 1008918473160097856) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 1103496270263746616) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 1071965570347876414) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 1053928081825726492) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705591) (lf 9150539935839179931724) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 747672310840082440) (lf 195719848542244) (lf 195719848542244)) (lf 3260743)) (node (node (lf 15100780697) (lf 9150422829054728552500) (lf 15100780697) (lf 15100780697)) (node (lf 48933166964745) (lf 9150666050922397696102) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 828743699054936084) (lf 1957999) (lf 1957999)) (lf 3473785)) (node (node (lf 102266125508770) (lf 8855355989767643299894) (lf 102266125508770) (lf 102266125508770)) (node (lf 53331750395977) (lf 138001997414422) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1071946878650351652) (lf 16577781975) (lf 16577781975)) (lf 1053962166686400523))) (node (node (node (lf 319495) (lf 8855392002071987912728) (lf 319495) (lf 319495)) (node (lf 101167352135846) (lf 1080981565829988416) (lf 101167352135846) (lf 101167352135846)) (node (lf 103972048137830297584173080) (lf 134703328460868) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3162407) (lf 1071965570348023878) (lf 3162407) (lf 3162407))) (node (node (lf 6641530511650192507012) (lf 981870489130188828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 14161584323) (lf 1008922873220038740) (lf 14161584323) (lf 14161584323)) (node (lf 15503777959) (lf 74773099429896) (lf 15503777959) (lf 15503777959)) (lf 3473749)) (node (node (lf 55528894341157) (lf 9150485879449511854132) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399305) (lf 1103475376321282056) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 891794095985967124) (lf 62129856716849) (lf 62129856716849)) (lf 1008900880973791243)) (node (node (lf 103915460059277) (lf 1026920779055136822) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 138004682096666) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 909818390100131878) (lf 2007261) (lf 2007261)) (lf 6641530511643681980440))) (node (node (node (lf 1155085) (lf 9150620972045170425880) (lf 1155085) (lf 1155085)) (node (lf 66524816023577) (lf 1080989262411497536) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 16845095000) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 48929945346069) (lf 9150422824656682041388) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289283) (lf 9150593984532266614870) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712081609) (lf 6124985642184786214924) (lf 16712081609) (lf 16712081609)) (lf 3318163)) (node (node (lf 1368103) (lf 1008905281033994292) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1103512759717183496) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 936857579513495574) (lf 2056437) (lf 2056437)) (lf 102258876825611)) (node (node (lf 7449468971) (lf 1053944574500143162) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1103489671985922086) (lf 48933972254741) (lf 48933972254741)) (node (lf 991297) (lf 96762929332272) (lf 991297) (lf 991297)) (lf 7379508360984463310872)))) (node (node (node (node (lf 1335443) (lf 7822257240352062128152) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 9150639005135377612858) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215052822) (lf 1130512369932877872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178765) (lf 7674755362948341383224) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 9150404801462079504412) (lf 3288473609) (lf 3288473609)) (node (lf 1126003273486450858) (lf 954873080621727816) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6913040483) (lf 74772696449032) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 156132597514260) (lf 7527091336166825705524) (lf 156132597514260) (lf 156132597514260)) (node (lf 127008023044291) (lf 1117015861346893920) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444022773874507946) (lf 7305793435686459179020) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3342703)) (node (node (lf 1515697) (lf 918834384642506806) (lf 1515697) (lf 1515697)) (node (lf 8707854109071898083468) (lf 1130504671472320532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 891802890870964260) (lf 8121147495) (lf 8121147495)) (lf 1026932871938015243))) (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 112158642372672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 1103512762938409016) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 130849266401342) (lf 3227927) (lf 3227927))) (node (node (lf 83418980840614172431630340) (lf 7822320292945868685340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11732696719070832541742) (lf 8855464088253328293964) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15906676933) (lf 7231916385199915925512) (lf 15906676933) (lf 15906676933)) (lf 3490121)) (node (node (lf 2885984291) (lf 954862082686713908) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1080992561886003306) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 747678907909849108) (lf 69826438324327) (lf 69826438324327)) (lf 3219847)) (node (node (lf 128655344099490) (lf 954863185017077814) (lf 128655344099490) (lf 128655344099490)) (node (lf 101553310987325458780586000) (lf 16845094934) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 828753595062485030) (lf 2039929) (lf 2039929)) (lf 1053965465221333003))) (node (node (node (lf 79791760533807327459983364) (lf 8265105198911463276568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135252279746726) (lf 1026940568519524416) (lf 135252279746726) (lf 135252279746726)) (node (lf 52232909840411) (lf 1130517868967493702) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 1071967769371279434) (lf 3309863) (lf 3309863))) (node (node (lf 7822230220957683957892) (lf 1053928083168247836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15235342531) (lf 8855473099850629562452) (lf 15235342531) (lf 15235342531)) (node (lf 16711999717) (lf 882780299661443080) (lf 16711999717) (lf 16711999717)) (lf 3408215)) (node (node (lf 15369281699) (lf 8265096207105371308084) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 1130504670667014152) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 828753594659684374) (lf 132507191877809) (lf 132507191877809)) (lf 94566456066059)) (node (node (lf 103915460010125) (lf 9150639002936354357302) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 137999715647524) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 93464394448938) (lf 1810621) (lf 1810621)) (lf 8412417942723020161048))) (node (node (node (lf 81000834017446539126980612) (lf 9150666008041444212760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136901614297269) (lf 1080990361923141696) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 5460866824533992112136) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 31337759285257) (lf 1053936877918748716) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 1026938371241181270) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664420122824) (lf 666609714825691148) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3391845)) (node (node (lf 10847144907794593103878) (lf 1053941277307781172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 1130493675819008012) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056439) (lf 130849266401302) (lf 2056439) (lf 2056439)) (lf 116553870213131)) (node (node (lf 1450033) (lf 900822188511789114) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 137999850127398) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 891809489148756016) (lf 3187075) (lf 3187075)) (lf 8486313005409049673752))))) (node (node (node (node (node (lf 286725) (lf 6863008534118911098904) (lf 286725) (lf 286725)) (node (lf 16174686381) (lf 8634040099078023069754) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269653364884) (lf 1103489672254357546) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3318163) (lf 909828284765159480) (lf 3318163) (lf 3318163))) (node (node (lf 112161729912964) (lf 774704906270769180) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622837) (lf 128651317035072) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 7231754255613330292744) (lf 69825498701911) (lf 69825498701911)) (lf 3408183)) (node (node (lf 10268876937) (lf 9150485875051465343020) (lf 10268876937) (lf 10268876937)) (node (lf 8412670170696942895236) (lf 9150666042126304673878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545428901930) (lf 7305649320498383061004) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359079)) (node (node (lf 126456052375714) (lf 7379535399074901999670) (lf 126456052375714) (lf 126456052375714)) (node (lf 121509793849541) (lf 1103489670241091596) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056371) (lf 909820588183601178) (lf 2056371) (lf 2056371)) (lf 125351036977163))) (node (node (node (lf 872488965) (lf 918817891968090136) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 981894675969933376) (lf 1482805) (lf 1482805)) (node (lf 16510542022) (lf 138000521216048) (lf 16510542022) (lf 16510542022)) (node (lf 3162383) (lf 891820483057057854) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 900805692213428252) (lf 1812127763) (lf 1812127763)) (node (lf 12685058221) (lf 9150593976835685220424) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 7305649318299359805448) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 12684861589) (lf 8486322028001467220020) (lf 12684861589) (lf 12684861589)) (node (lf 126458200121538) (lf 8855491123045232099428) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177957) (lf 891789697939456012) (lf 16175177957) (lf 16175177957)) (lf 3424627)) (node (node (lf 58827831877675) (lf 1026920777310011446) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 134701180551190) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 882795693226885156) (lf 8523800631) (lf 8523800631)) (lf 1008922871206674443))) (node (node (node (lf 13221601413) (lf 7822338305145354944536) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930791) (lf 1080980466318344256) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972287513) (lf 138002668585022) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 107758448476228) (lf 3195163) (lf 3195163))) (node (node (lf 99516339658901) (lf 8412670146501176623132) (lf 99516339658901) (lf 99516339658901)) (node (lf 4765294659) (lf 8265105231896812109908) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7305739390291907379208) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490125)) (node (node (lf 15235063971) (lf 1035926877187342388) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 134699301388296) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090855) (lf 828743701202665492) (lf 132507192090855) (lf 132507192090855)) (lf 810733698323546123)) (node (node (lf 26941055082509) (lf 9150566945342316298294) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 138000520839194) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056427) (lf 828753596807315494) (lf 2056427) (lf 2056427)) (lf 125352782102539))) (node (node (node (lf 13490004101) (lf 8265123213309972791320) (lf 13490004101) (lf 13490004101)) (node (lf 66524279136309) (lf 1026943867054456896) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765570287405265141786) (lf 138002265997386) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309867)) (node (node (lf 10256777027746147745798) (lf 6863008545114027376684) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 46734412161093) (lf 1053958869493825620) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999689) (lf 909801897425715208) (lf 16711999689) (lf 16711999689)) (lf 3342681)) (node (node (lf 15369347237) (lf 954862085505450036) (lf 15369347237) (lf 15369347237)) (node (lf 119860459299010) (lf 1103492968507588616) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 101160975794198) (lf 974931) (lf 974931)) (lf 981883680853491723)) (node (node (lf 8707709976289488437388) (lf 900822184887844922) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 137999715909668) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 93464797315114) (lf 69826438225983) (lf 69826438225983)) (lf 702645113209454616)))) (node (node (node (node (lf 286739) (lf 7896026202248525037592) (lf 286739) (lf 286739)) (node (lf 3959857203) (lf 981886981804605498) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130517867088445482) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7305793459875714990136) (lf 3547567) (lf 3547567))) (node (node (lf 385041) (lf 8412526031313100505116) (lf 385041) (lf 385041)) (node (lf 34638576050203) (lf 8265060189303468556360) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026382) (lf 6789068426640514777096) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3359035)) (node (node (lf 50031738724379) (lf 8855401020266358947884) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 9150612001129799385178) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 7231952416195958210572) (lf 131407411962059) (lf 131407411962059)) (lf 3359083)) (node (node (lf 11879637129) (lf 8264979114614571089974) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301325) (lf 134699570364428) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 108857557303322) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131948912050187))) (node (node (node (lf 1409392645) (lf 1008889885857677336) (lf 1409392645) (lf 1409392645)) (node (lf 1387137825643986964) (lf 1117002666804314176) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 1103489673193881656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 936857579513495614) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 1008892084880932892) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1080973870188331080) (lf 35738356244535) (lf 35738356244535)) (node (lf 8634112179769926238370) (lf 8781388844198808289288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439)) (node (node (lf 990895282651824268) (lf 819754096684089396) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 40136939708425) (lf 1080989263351119972) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 828743699054903316) (lf 15906676909) (lf 15906676909)) (lf 3408249)) (node (node (lf 129204227498147) (lf 1116992771199598646) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 134702522892310) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 8781541981979301953572) (lf 16712130791) (lf 16712130791)) (lf 1053959967663112203))) (node (node (node (lf 7231862348606289805445) (lf 8412670144302153367576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638307581975) (lf 1026938369496236096) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 1103490773510832196) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440925) (lf 8781560015069509140550) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670533) (lf 9150539909450900865052) (lf 117108525670533) (lf 117108525670533)) (node (lf 6644392003) (lf 9150548947436481200212) (lf 6644392003) (lf 6644392003)) (node (lf 16040911047) (lf 891787497708175368) (lf 16040911047) (lf 16040911047)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 98964502741044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1130493675550572552) (lf 14027399365) (lf 14027399365)) (node (lf 16108085478) (lf 7305793440084505690132) (lf 16108085478) (lf 16108085478)) (lf 85770362912779)) (node (node (lf 103915728511147) (lf 1008906380545622070) (lf 103915728511147) (lf 103915728511147)) (node (lf 131955422757064) (lf 138002668584986) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056413) (lf 91265371193382) (lf 2056413) (lf 2056413)) (lf 131949851967499))) (node (node (node (lf 221195) (lf 1008889887871205400) (lf 221195) (lf 221195)) (node (lf 35737953542169) (lf 1117015860944044096) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305051) (lf 138002668699728) (lf 15101305051) (lf 15101305051)) (lf 3506477)) (node (node (lf 1253401) (lf 837764092986343468) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 8634058128869695373398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974501) (lf 666609712141336588) (lf 1974501) (lf 1974501)) (lf 3490139)) (node (node (lf 99517413499013) (lf 981883683269722164) (lf 99517413499013) (lf 99517413499013)) (node (lf 128657491845314) (lf 137997836812296) (lf 128657491845314) (lf 128657491845314)) (node (lf 679987) (lf 891820483057057814) (lf 679987) (lf 679987)) (lf 98964502642699)) (node (node (lf 7449485359) (lf 1008908577555349562) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1103483074916057126) (lf 14698569923) (lf 14698569923)) (node (lf 1040449) (lf 828759094365454384) (lf 1040449) (lf 1040449)) (lf 6715425574329711493144)))) (node (node (node (node (lf 1204357) (lf 9150404799263056248856) (lf 1204357) (lf 1204357)) (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1130534359763107882) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 8781532985775163473976) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 810733703289798684) (lf 1140957193) (lf 1140957193)) (node (lf 1414162721943142426) (lf 8265096218100487585864) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305041) (lf 74770951618568) (lf 15101305041) (lf 15101305041)) (lf 3522875)) (node (node (lf 1286173) (lf 1080958477025542188) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 9150612004428334268512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498218) (lf 882782497342472204) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506539)) (node (node (lf 1450149) (lf 9150422830154240180278) (lf 1450149) (lf 1450149)) (node (lf 8707854109071898132676) (lf 137998641610772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 7674674287159932289060) (lf 2007221) (lf 2007221)) (lf 1053952271081603083))) (node (node (node (lf 4630683653) (lf 1080947480969347096) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447573) (lf 1035940071326974016) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 134702523154488) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 111056580591678) (lf 3326229) (lf 3326229))) (node (node (lf 46732801187861) (lf 1080949679992602652) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893935570990) (lf 9150548943038434689100) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1603336999258325028) (lf 6494019600652427411464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511)) (node (node (lf 15033663640) (lf 837768495193604148) (lf 15033663640) (lf 15033663640)) (node (lf 48933703852101) (lf 1080990362862747750) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 81369766248468) (lf 62129856929895) (lf 62129856929895)) (lf 3506553)) (node (node (lf 128654404575394) (lf 9150503894947532996662) (lf 128654404575394) (lf 128654404575394)) (node (lf 62127843418185) (lf 138002265882646) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 6789167522324991524902) (lf 16577781943) (lf 16577781943)) (lf 1080983764853276683))) (node (node (node (lf 581639) (lf 9150539907251877609496) (lf 581639) (lf 581639)) (node (lf 1107986675685277862) (lf 1117010363385823296) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103972048106303450790821912) (lf 134703328510020) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211559) (lf 1071965570348073030) (lf 3211559) (lf 3211559))) (node (node (lf 7822122132367603810436) (lf 9150593952646429409308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15235326147) (lf 8855464092651374805076) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 55528894275589) (lf 9150503893848021368884) (lf 55528894275589) (lf 55528894275589)) (node (lf 936859236700815496) (lf 1130496974085505032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792661942320) (lf 909808494495481876) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053936877918584843)) (node (node (lf 130303739125901) (lf 8855473083357955145782) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1103473179177041956) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 91265774059558) (lf 2007229) (lf 2007229)) (lf 6862891440528599253016))) (node (node (node (lf 42334217805837) (lf 1035911485635477528) (lf 42334217805837) (lf 42334217805837)) (node (lf 11511308765289750364184) (lf 1117018059967332416) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101305045) (lf 134706147213400) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 31337759301641) (lf 837764097147093036) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377182403) (lf 1008923972731666518) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040049) (lf 6272559594774731063308) (lf 2040049) (lf 2040049)) (lf 3342687)) (node (node (lf 56628540137507) (lf 1026919679543509044) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 1130534357481406472) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 108857557303318) (lf 2007267) (lf 2007267)) (lf 1080966172666970123)) (node (node (lf 4228243495) (lf 1080966172667019322) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1130512369261789222) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 925793) (lf 7305793455477668479024) (lf 925793) (lf 925793)) (lf 7527082313574408159256)))) (node (node (node (node (lf 1597587) (lf 8633913979596758794264) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1053944575842664506) (lf 12282388627) (lf 12282388627)) (node (lf 135254360342726) (lf 1130514568956166192) (lf 135254360342726) (lf 135254360342726)) (node (lf 3195149) (lf 909828285704781880) (lf 3195149) (lf 3195149))) (node (node (lf 5435957257) (lf 819740902544556060) (lf 5435957257) (lf 5435957257)) (node (lf 137451504287914) (lf 8265105225299742343240) (lf 137451504287914) (lf 137451504287914)) (node (lf 7181475939) (lf 6272631650169745866760) (lf 7181475939) (lf 7181475939)) (lf 3326271)) (node (node (lf 156132597514252) (lf 7822239241346715402292) (lf 156132597514252) (lf 156132597514252)) (node (lf 117661167575234) (lf 8634112179761805312100) (lf 117661167575234) (lf 117661167575234)) (node (lf 16175177963) (lf 7453367388276404027404) (lf 16175177963) (lf 16175177963)) (lf 3408241)) (node (node (lf 1450121) (lf 954863182198341686) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 137998641905684) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 90165859565604) (lf 8121147479) (lf 8121147479)) (lf 1053954470104891403))) (node (node (node (lf 11074084997) (lf 7896107267041817853976) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 963886874261880896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1130534360702631992) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 7674737355146901635140) (lf 3277079) (lf 3277079))) (node (node (lf 99516071190675) (lf 8265042150715703230492) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356228145) (lf 9150611993433217990732) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369543845) (lf 7305703361494888349704) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 2886000675) (lf 963869282075672628) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 1117021358905032810) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076833871) (lf 765693306419363860) (lf 61030076833871) (lf 61030076833871)) (lf 3416479)) (node (node (lf 1417261) (lf 8486466144289054965814) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 138004682096662) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8120901689) (lf 7231952430489609371686) (lf 8120901689) (lf 8120901689)) (lf 1080987063388209163))) (node (node (node (lf 9740205138888510980100) (lf 8486466127796380549144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135252212596902) (lf 1035947767908483136) (lf 135252212596902) (lf 135252212596902)) (node (lf 1558297154224275530) (lf 134703462678598) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 130849266450520) (lf 3326247) (lf 3326247))) (node (node (lf 7822230220957885309060) (lf 1080949680932519964) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 8781532959386884407304) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 99517413499043) (lf 8412670159695316156468) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 137997836599304) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177937) (lf 91265370996758) (lf 16175177937) (lf 16175177937)) (lf 837768490630152203)) (node (node (lf 6936768500368374268044) (lf 1053942376819408950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 1103489671851704356) (lf 5839151123) (lf 5839151123)) (node (lf 1126034063100707004) (lf 7453367404769078444074) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 8486204919017992585240))) (node (node (node (lf 95118293049477) (lf 1080947481909264408) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639129) (lf 1117019159478976576) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 6051162634893771505672) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 48929945329673) (lf 1080958476085624876) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289221) (lf 8634112172065223917654) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 666609716570521612) (lf 1925227) (lf 1925227)) (lf 3424613)) (node (node (lf 10847144912193109417990) (lf 9150666023434607001652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495237412451287052) (lf 1130496974353940492) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 909817289648668698) (lf 2023651) (lf 2023651)) (lf 117653516058635)) (node (node (lf 62126769446957) (lf 9150503897146556252218) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330785941) (lf 1130500274902138922) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195139) (lf 909823887658270768) (lf 3195139) (lf 3195139)) (lf 8633886957998994522136))))) (node (node (node (node (node (lf 548869) (lf 819738699360550936) (lf 548869) (lf 548869)) (node (lf 16107577516) (lf 9150548933142830039098) (lf 16107577516) (lf 16107577516)) (node (lf 1098995421161226388) (lf 1103490771766001706) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326211) (lf 936849882932035640) (lf 3326211) (lf 3326211))) (node (node (lf 112161730035853) (lf 6715425576528734748700) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622809) (lf 1117024657037197376) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 7453115184498247565320) (lf 69825364451415) (lf 69825364451415)) (lf 3424567)) (node (node (lf 12416393365) (lf 9150503889449974857772) (lf 12416393365) (lf 12416393365)) (node (lf 8412670172895966150788) (lf 1080981566769725526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 6789149493632830849036) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408231)) (node (node (lf 11879637157) (lf 7822257256844736544822) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 1103490769752735756) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 96762929217562) (lf 1859795) (lf 1859795)) (lf 126450682822667))) (node (node (node (lf 1409359877) (lf 954846689523925016) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 1008916274136809536) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342726) (lf 1130534360165761072) (lf 135254360342726) (lf 135254360342726)) (node (lf 3211535) (lf 936856480001851454) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 954848888547180572) (lf 12013707411) (lf 12013707411)) (node (lf 12685058205) (lf 9150611991234194735176) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 7674584199774221926408) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 12684861581) (lf 8633895980591412068404) (lf 12684861581) (lf 12684861581)) (node (lf 1646665) (lf 9150639028225121796196) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 909804096448970764) (lf 16175177933) (lf 16175177933)) (lf 3506547)) (node (node (lf 90068884478223274941366282) (lf 1035927976698970166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 137999849668630) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7674737337554715590692) (lf 7986798679) (lf 7986798679)) (lf 1053958868151468043))) (node (node (node (lf 11074183301) (lf 9150503878454858579992) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930775) (lf 1117009263874179136) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426865689) (lf 16845045822) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 1071964470836396100) (lf 3244315) (lf 3244315))) (node (node (lf 117108525703317) (lf 8486457122796149047324) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033730115) (lf 8486466160781729382484) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 7674674271766769500168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211601)) (node (node (lf 11476983971) (lf 1053941275965259828) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 137997836271624) (lf 14027399367) (lf 14027399367)) (node (lf 131957436268774) (lf 882786895388983316) (lf 131957436268774) (lf 131957436268774)) (lf 85766202163211)) (node (node (lf 1351106279510458404) (lf 981884782781349942) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353737) (lf 138001057775642) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056411) (lf 828753597209968678) (lf 2056411) (lf 2056411)) (lf 126452293746699))) (node (node (node (lf 13490135177) (lf 9150566928849641881624) (lf 13490135177) (lf 13490135177)) (node (lf 35737953558553) (lf 1035951066443415616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820241098) (lf 138002266046538) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3375405)) (node (node (lf 84023517546404981246148614) (lf 819749694476828716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55530505183301) (lf 9150666041026793046100) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040039) (lf 936823495189987336) (lf 2040039) (lf 2040039)) (lf 3359067)) (node (node (lf 12148056197) (lf 8855401024664405458996) (lf 12148056197) (lf 12148056197)) (node (lf 128656552321218) (lf 1130514566271811592) (lf 128656552321218) (lf 128656552321218)) (node (lf 974899) (lf 108856349278230) (lf 974899) (lf 974899)) (lf 1026919677798285323)) (node (node (lf 3288719403) (lf 954865381221597242) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1103512761596231716) (lf 14698602707) (lf 14698602707)) (node (lf 1040505) (lf 1071950177185234986) (lf 1040505) (lf 1040505)) (lf 7379472332187444281368)))) (node (node (node (node (lf 548883) (lf 8264961083723387158552) (lf 548883) (lf 548883)) (node (lf 3959873587) (lf 8634085135074296856634) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 134701583630378) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 7453367412465659838520) (lf 3178761) (lf 3178761))) (node (node (lf 385035) (lf 8486313007608072929308) (lf 385035) (lf 385035)) (node (lf 1414164371814629418) (lf 8855355999663247949896) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 666607515802435592) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 10404224881745549475850) (lf 9150593961442522431532) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 56630151028807) (lf 1053962168028708954) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 7453313345080875483148) (lf 131407411962027) (lf 131407411962027)) (lf 3391851)) (node (node (lf 1450151) (lf 8412553067204515938358) (lf 1450151) (lf 1450151)) (node (lf 130306155323533) (lf 134699570413580) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 6308954138) (lf 2040053) (lf 2040053)) (lf 136347495432203))) (node (node (node (lf 2483134469) (lf 1026904284635594776) (lf 2483134469) (lf 2483134469)) (node (lf 1387139475112755220) (lf 109959619084352) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603545) (lf 1103490772705525816) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178773) (lf 108857557303358) (lf 3178773) (lf 3178773))) (node (node (lf 29139004497941) (lf 1026906483658850332) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956091) (lf 1117002667207360584) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 1843357) (lf 837768491032854580) (lf 1843357) (lf 1843357)) (node (lf 48933703852103) (lf 1117018060370149476) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 81368021385236) (lf 15906480301) (lf 15906480301)) (lf 3424633)) (node (node (lf 129205167038635) (lf 100064014368822) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 16844832790) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 936838888352776228) (lf 16712130775) (lf 16712130775)) (lf 117656200593419))) (node (node (node (lf 73735) (lf 8486457120597125791768) (lf 73735) (lf 73735)) (node (lf 65424633159703) (lf 1035945568885194816) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426767385) (lf 1103492972534120516) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 936857580050448454) (lf 3490077) (lf 3490077))) (node (node (lf 117110136348821) (lf 954848891365916700) (lf 117110136348821) (lf 117110136348821)) (node (lf 13356277955) (lf 963886876946251860) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 936823494652968968) (lf 16040911015) (lf 16040911015)) (lf 3391829)) (node (node (lf 1351717) (lf 7822320306140008218676) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 1103473177297993736) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040935654) (lf 7674728321559367811092) (lf 16040935654) (lf 16040935654)) (lf 900814488306286603)) (node (node (lf 97318390292621) (lf 8855464076158700388406) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430988) (lf 16845045786) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056381) (lf 882796792335859750) (lf 2056381) (lf 2056381)) (lf 136347898544135))) (node (node (node (lf 352267) (lf 8855464059666025971736) (lf 352267) (lf 352267)) (node (lf 66524816023605) (lf 123153758814272) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853205) (lf 1130534362313244752) (lf 14832853205) (lf 14832853205)) (lf 3522861)) (node (node (lf 13745439023113) (lf 8043618180232095678508) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943859833552900) (lf 9150566962934502342742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2040037) (lf 666609712409772044) (lf 2040037) (lf 2040037)) (lf 3539291)) (node (node (lf 125905692565637) (lf 8855446060660679245876) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 134699301978120) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 936856480001851414) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080963973643681803)) (node (node (lf 3154468903) (lf 1026922976333267002) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130504672680280102) (lf 14698569875) (lf 14698569875)) (node (lf 991345) (lf 882802288551772208) (lf 991345) (lf 991345)) (lf 6862999526919656341528)))) (node (node (node (node (lf 1335429) (lf 819738703521300504) (lf 1335429) (lf 1335429)) (node (lf 12148170899) (lf 1026922978078392378) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1103483075587145776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 7674737348549831868472) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 819740898383806492) (lf 3288473613) (lf 3288473613)) (node (lf 137451571470514) (lf 8855392028460266979400) (lf 137451571470514) (lf 137451571470514)) (node (lf 15101296848) (lf 882780298318888968) (lf 15101296848) (lf 15101296848)) (lf 3162431)) (node (node (lf 15944730714125) (lf 1116987274044571692) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 9150666047623862812768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 891789696731430924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539307)) (node (node (lf 1515685) (lf 837769594705231926) (lf 1515685) (lf 1515685)) (node (lf 8707854109071898132620) (lf 1130496974890811412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 828752497295687716) (lf 2023543) (lf 2023543)) (lf 954875276826345483))) (node (node (node (lf 4630814725) (lf 1116976278525181976) (lf 4630814725) (lf 4630814725)) (node (lf 103915996881045) (lf 1080976068271767616) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882121) (lf 134702523203640) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 114355115524158) (lf 3162391) (lf 3162391))) (node (node (lf 83417800140907063963435012) (lf 1116978477548437532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11732696719620923932718) (lf 9150566957436944203852) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 195719848296484) (lf 765686709349597192) (lf 195719848296484) (lf 195719848296484)) (lf 3342663)) (node (node (lf 1335331) (lf 900818886352961588) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1117019159881777254) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 738671708655091732) (lf 69826572574827) (lf 69826572574827)) (lf 3539321)) (node (node (lf 128655344107691) (lf 8855392018564662329398) (lf 128655344107691) (lf 128655344107691)) (node (lf 62128917192781) (lf 138002668584982) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 7453250308979743342630) (lf 16577650871) (lf 16577650871)) (lf 119855223881739))) (node (node (node (lf 40133852209157) (lf 954846692342661144) (lf 40133852209157) (lf 40133852209157)) (node (lf 135252279746738) (lf 117656200593472) (lf 135252279746738) (lf 135252279746738)) (node (lf 103972048137830297584074776) (lf 1103512763743715396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227943) (lf 8781587038866296668234) (lf 3227943) (lf 3227943))) (node (node (lf 7822230220957885309074) (lf 9150611967044938924060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 13624729795) (lf 9150611997831264501844) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285)) (node (node (lf 11611185315) (lf 918833288486420532) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 81370169409556) (lf 16175194321) (lf 16175194321)) (lf 1080958476085461003)) (node (node (lf 97318390243469) (lf 9150620988537844842550) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1130496975964553252) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7453277332776530870314) (lf 1941725) (lf 1941725)) (lf 702645109048705048))) (node (node (node (lf 80999653353768227677749252) (lf 9150638986443679940632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416639157) (lf 125352782102592) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 138004682096728) (lf 15101305037) (lf 15101305037)) (lf 3326257)) (node (node (lf 48929945346057) (lf 963864884029161516) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747322053) (lf 8855464093750886432854) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974473) (lf 6493920523659648335884) (lf 1974473) (lf 1974473)) (lf 3514795)) (node (node (lf 56628540203047) (lf 8855473082258443518004) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 137998104707084) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 111056580591638) (lf 2007251) (lf 2007251)) (lf 102263037575179)) (node (node (lf 7449468967) (lf 1116994970222854202) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 1130514568285077542) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925761) (lf 7674728336952530599984) (lf 925761) (lf 925761)) (lf 7822230218754297856024)))) (node (node (node (node (lf 1597603) (lf 9150422813661565763608) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 1116994970625966138) (lf 12550824099) (lf 12550824099)) (node (lf 14430126278) (lf 1103496269726875696) (lf 14430126278) (lf 14430126278)) (node (lf 3244301) (lf 936849883469054008) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 837755296893321244) (lf 5436219409) (lf 5436219409)) (node (lf 12685107381) (lf 9150548940839411433544) (lf 12685107381) (lf 12685107381)) (node (lf 6778806339) (lf 6493992579054663139336) (lf 6778806339) (lf 6778806339)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 7896026217641687826484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 126457260597442) (lf 8855473108646722584676) (lf 126457260597442) (lf 126457260597442)) (node (lf 15906726117) (lf 7674728317161321299980) (lf 15906726117) (lf 15906726117)) (lf 3482023)) (node (node (lf 1515657) (lf 963870381587300406) (lf 1515657) (lf 1515657)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7305793448880598712356) (lf 8121147447) (lf 8121147447)) (lf 1080976068271767563))) (node (node (node (lf 13221568645) (lf 8265042148516679974936) (lf 13221568645) (lf 13221568645)) (node (lf 9002857884217955877012) (lf 981901273039798336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 138001863180350) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 891820484265033796) (lf 3293463) (lf 3293463))) (node (node (lf 117108257235091) (lf 9150485866255372320796) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592305) (lf 9150639015030982262860) (lf 4362592305) (lf 4362592305)) (node (lf 9003074083391570215076) (lf 792708307113869320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195211)) (node (node (lf 11208532131) (lf 981883680853590068) (lf 11208532131) (lf 11208532131)) (node (lf 12101460469257547055112) (lf 1117024657439916144) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076833839) (lf 792714904183635988) (lf 61030076833839) (lf 61030076833839)) (lf 3383707)) (node (node (lf 26941055131685) (lf 8634040096878999814198) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 137999715434522) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693419988264353848) (lf 7305739406784581795878) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 123153758814219))) (node (node (node (lf 9740205143286557491204) (lf 8855401009271242670104) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515577) (lf 1080983764853276736) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275482) (lf 134703462727750) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162411)) (node (node (lf 47830433718291) (lf 1116978477951549468) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235375299) (lf 1035944470984310868) (lf 15235375299) (lf 15235375299)) (node (lf 16712081639) (lf 7674737322161552801800) (lf 16712081639) (lf 16712081639)) (lf 3490135)) (node (node (lf 125905692565667) (lf 8486457135990288580660) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 1103489669972656136) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057660081) (lf 909820588183601174) (lf 132507057660081) (lf 132507057660081)) (lf 98960341893131)) (node (node (lf 8707709976289488486564) (lf 9150666024534118629430) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1103490771363348516) (lf 14430150867) (lf 14430150867)) (node (lf 8523735135) (lf 882798991359115306) (lf 8523735135) (lf 8523735135)) (lf 8633778871607937433624))) (node (node (node (lf 112711552835717) (lf 1116976278928293912) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 126452293746752) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 6272523563778688778248) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 48932092846101) (lf 1116987273641459756) (lf 48932092846101) (lf 48932092846101)) (node (lf 8412670172896167502018) (lf 9150621006130030886998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 666609716973174796) (lf 61030076604459) (lf 61030076604459)) (lf 3457381)) (node (node (lf 88859811120685952352403462) (lf 1080962875072053300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1130500272888872972) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 90165859352602) (lf 2023635) (lf 2023635)) (lf 119852807749643)) (node (node (lf 11215908654132681342992) (lf 9150539925943575281722) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 1103483075184492586) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 96763332198448) (lf 3227907) (lf 3227907)) (lf 8855247886883911794712))))) (node (node (node (node (node (lf 286727) (lf 7379517368183718068248) (lf 286727) (lf 286727)) (node (lf 1466419) (lf 963872583295090746) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130512369530224682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 101160975843384) (lf 3449251) (lf 3449251))) (node (node (lf 918828892453707908) (lf 810733699129049116) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1116994424628740248) (lf 131949851967552) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12913153249393756520526) (lf 7674476113383164837896) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522871)) (node (node (lf 12416393353) (lf 918828890439909420) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167501956) (lf 1117010363788755030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355938164155175485482) (lf 7305676342096147333132) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424615)) (node (node (lf 12416508069) (lf 7896044233139708969014) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323589) (lf 1130512367516958732) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 891813885987192858) (lf 1859763) (lf 1859763)) (lf 128649974513675))) (node (node (node (lf 2483101701) (lf 963853888912883736) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112869924) (lf 1026930672914726976) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332287348821) (lf 134702522941496) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 107758045659198) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 963856087936139292) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 9150620998433449492552) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 738665111585325064) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 14832345229) (lf 8855256909476329340980) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453701) (lf 1053967665586847844) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 76972122898444) (lf 16175177901) (lf 16175177901)) (lf 3252619)) (node (node (lf 90068884532267569981440010) (lf 1053942375476887606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 138000118136854) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 891802892078989348) (lf 7986798647) (lf 7986798647)) (lf 1080980466318344203))) (node (node (node (lf 13221666949) (lf 7896161310237346398232) (lf 13221666949) (lf 13221666949)) (node (lf 31339772698647) (lf 116556688949312) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 16845094974) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 909835982286176326) (lf 3293467) (lf 3293467))) (node (node (lf 99516071190661) (lf 8634031075386093895708) (lf 99516071190661) (lf 99516071190661)) (node (lf 5033746499) (lf 8634040113371674230868) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 828737104132898824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244369)) (node (node (lf 12013887651) (lf 1080962874132135988) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614601) (lf 137997836304392) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957436268774) (lf 891794094777942036) (lf 131957436268774) (lf 131957436268774)) (lf 1026906483658555403)) (node (node (lf 1351104630041640972) (lf 8486511180285328752694) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898653896) (lf 16844832794) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056379) (lf 8781478932684030279718) (lf 2056379) (lf 2056379)) (lf 1080992560946429963))) (node (node (node (lf 109961364447364) (lf 981868290106933272) (lf 109961364447364) (lf 109961364447364)) (node (lf 66524816023607) (lf 1053965465221333056) (lf 66524816023607) (lf 66524816023607)) (node (lf 137453719216338) (lf 1130534361910591562) (lf 137453719216338) (lf 137453719216338)) (lf 3440941)) (node (node (lf 10256777044238889312262) (lf 8855256905078282829868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 55531042054213) (lf 1080980467258097748) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892553) (lf 74773099642888) (lf 1892553) (lf 1892553)) (lf 3440987)) (node (node (lf 15369412773) (lf 9150548929844295155764) (lf 15369412773) (lf 15369412773)) (node (lf 128657491853515) (lf 1103496267042521096) (lf 128657491853515) (lf 128657491853515)) (node (lf 811091) (lf 5906087958) (lf 811091) (lf 811091)) (lf 1053941275965161483)) (node (node (lf 3288719399) (lf 963872580610555962) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1130534359360454692) (lf 14430134467) (lf 14430134467)) (node (lf 1040497) (lf 7305739412282139934768) (lf 1040497) (lf 1040497)) (lf 7822194189957278826520)))) (node (node (node (node (lf 548899) (lf 8412535036313332006936) (lf 548899) (lf 548899)) (node (lf 12282405043) (lf 9150593969139103825978) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 138000118513706) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 7674728341350577111096) (lf 3211529) (lf 3211529))) (node (node (lf 647179) (lf 8855247889082935050268) (lf 647179) (lf 647179)) (node (lf 1414164371814629402) (lf 9150503904843137646664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 666607517547266056) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 10404368996933625331722) (lf 9150611975841031946284) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 56630687899719) (lf 1080983765792981082) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 7674674273965792755724) (lf 131407411765419) (lf 131407411765419)) (lf 3441003)) (node (node (lf 1515687) (lf 8486340043499488362550) (lf 1515687) (lf 1515687)) (node (lf 121509793800333) (lf 137998105296908) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 130849266401306) (lf 2007269) (lf 2007269)) (lf 8456241163))) (node (node (node (lf 4630618117) (lf 1035911484024553496) (lf 4630618117) (lf 4630618117)) (node (lf 103915996995749) (lf 963882476215304256) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348809) (lf 1130514569493037112) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 108857959956542) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 1035913683047809052) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956087) (lf 8855392030659290234956) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542276) (lf 747672309095251976) (lf 195719848542276) (lf 195719848542276)) (lf 3227975)) (node (node (lf 1843353) (lf 7822257255745224917044) (lf 1843353) (lf 1843353)) (node (lf 44535120453641) (lf 9150639029324633423974) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855504637150434525356) (lf 81369766215700) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251)) (node (node (lf 129205167022243) (lf 900819989488533558) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 138001863180310) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 90166262431780) (lf 16712130743) (lf 16712130743)) (lf 1008926169741606923))) (node (node (node (lf 188423) (lf 8634031073187070640152) (lf 188423) (lf 188423)) (node (lf 93696104730989123407855638) (lf 1053959967663112256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 1103496271069052996) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522845) (lf 108857960104006) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283269) (lf 8412679153700431380508) (lf 117110136283269) (lf 117110136283269)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 74772696776712) (lf 16577781959) (lf 16577781959)) (lf 3424597)) (node (node (lf 55528894275619) (lf 8265042163909842763828) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 1130494775062216712) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 882786896731209748) (lf 1974385) (lf 1974385)) (lf 918828887084204043)) (node (node (lf 103915460059301) (lf 9150611981338590085174) (lf 103915460059301) (lf 103915460059301)) (node (lf 131956429430984) (lf 16845094938) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007277) (lf 891803991590617126) (lf 2007277) (lf 2007277)) (lf 136347898544139))) (node (node (node (lf 614411) (lf 9150611964845915668504) (lf 614411) (lf 614411)) (node (lf 66524279119897) (lf 1035953265466703936) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 16442441816) (lf 14832853197) (lf 14832853197)) (lf 3178801)) (node (node (lf 31337759301653) (lf 8633913990591875072044) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111478853827) (lf 981902374967394390) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876169) (lf 6051198665889813790732) (lf 1876169) (lf 1876169)) (lf 3211615)) (node (node (lf 8412526040113556504708) (lf 9150593965840568942644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 137997836861448) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 107758045659158) (lf 2023669) (lf 2023669)) (lf 100064014286859)) (node (node (lf 4228243499) (lf 1035930175722225722) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 137999849865254) (lf 1744981) (lf 1744981)) (node (lf 991329) (lf 891809487940730928) (lf 991329) (lf 991329)) (lf 810731500105793560)))) (node (node (node (node (lf 1597573) (lf 837753097870065688) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 1035930177333149754) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 138000520953904) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 891813887195267128) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 8855256896282189807644) (lf 5435957261) (lf 5435957261)) (node (lf 137451571470506) (lf 9150539933640156676168) (lf 137451571470506) (lf 137451571470506)) (node (lf 1859683) (lf 891787497707847688) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 1279038238836817932) (lf 819754092523339828) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821735768159698950) (lf 1080987064327864416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224435015574619766954) (lf 76971720032268) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3285391)) (node (node (lf 1351817) (lf 900819985864589366) (lf 1351817) (lf 1351817)) (node (lf 8707854107422429315212) (lf 1103483073708097556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 882795691482005540) (lf 8523817079) (lf 8523817079)) (lf 981896874993221643))) (node (node (node (lf 9463472261) (lf 83571339952152) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759972) (lf 1117004865827602496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 138001058086968) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211543) (lf 6308954174) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 85770363207708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732696719620923899950) (lf 9150593979034708475980) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15369789637) (lf 792708305369038856) (lf 15369789637) (lf 15369789637)) (lf 3457353)) (node (node (lf 2617548835) (lf 918833285130879028) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 9150666053121420951658) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 6789149498030877360148) (lf 69826572574823) (lf 69826572574823)) (lf 3187075)) (node (node (lf 1053944578930204834) (lf 9150539923744552026166) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192777) (lf 16442392598) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 6789194543922755797030) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1026943867054456843))) (node (node (node (lf 9739988966106397196292) (lf 8043744270026546003992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1107986675685277862) (lf 1008926169741606976) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794139) (lf 1103496271203270726) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 111056983359562) (lf 3260711) (lf 3260711))) (node (node (lf 7822230218758660702340) (lf 1026906485403975708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (node (lf 16175128805) (lf 7674728314962298044424) (lf 16175128805) (lf 16175128805)) (lf 3359063)) (node (node (lf 12148056227) (lf 8043735278220454035508) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 1103483072902791176) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194289) (lf 1071938082557329428) (lf 16175194289) (lf 16175194289)) (lf 1116987273641295883)) (node (node (lf 130304007577741) (lf 1035927978309894198) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1103483074781839396) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 909820588183765034) (lf 1941693) (lf 1941693)) (lf 7822122132363240767512))) (node (node (node (lf 81000833945388945089052676) (lf 1053925884144992280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107974297) (lf 1053968763756265536) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 138004682096734) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 48932092846103) (lf 1035922479140831276) (lf 48932092846103) (lf 48932092846103)) (node (lf 117111478853765) (lf 9150611998930776129622) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 6789068428839538032652) (lf 2040009) (lf 2040009)) (lf 3375461)) (node (node (lf 10846928735012479320070) (lf 9150620987438333214772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104516) (lf 137998104739852) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007219) (lf 6308954134) (lf 2007219) (lf 2007219)) (lf 112155286831115)) (node (node (lf 7449600047) (lf 102263037624378) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 134701315194918) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 794689) (lf 882802289893998640) (lf 794689) (lf 794689)) (lf 8412526029114077249560)))) (node (node (node (node (lf 106663500726404) (lf 837753102030815256) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824083) (lf 954873077803057216) (lf 12550824083) (lf 12550824083)) (node (lf 16510542034) (lf 134701986283568) (lf 16510542034) (lf 16510542034)) (node (lf 3293453) (lf 101161378709560) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 7822257242551085383708) (lf 1543675923) (lf 1543675923)) (node (lf 12685107373) (lf 963880279876485192) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 738665109840494600) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 156132597465100) (lf 8043600170231632674868) (lf 156132597465100) (lf 156132597465100)) (node (lf 1035945575462789314) (lf 9150621013826612281444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726093) (lf 882782498684698636) (lf 15906726093) (lf 15906726093)) (lf 3359091)) (node (node (lf 828759099600830600) (lf 981884780365217846) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 137998642167828) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 7674728330355460833316) (lf 8523800679) (lf 8523800679)) (lf 1117004865827602443))) (node (node (node (lf 10000375941) (lf 9150485864056349065240) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 1008922871206674496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 138001997414462) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 8781541999571487998020) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670547) (lf 9150503880653881835548) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047669808) (lf 9150666036628746534988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 828737102388068360) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 11476967587) (lf 1008905279020466228) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 1103458883646619656) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324303) (lf 828743699457835028) (lf 69826438324303) (lf 69826438324303)) (lf 1080947480969019403)) (node (node (lf 26941055131661) (lf 9150548930943806783542) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 137999849668634) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130745) (lf 7453313359374526644262) (lf 16712130745) (lf 16712130745)) (lf 1053967664244621323))) (node (node (node (lf 9740205143287027277830) (lf 9150548914451132366872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737953558581) (lf 1117012562409111616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224209946) (lf 138001997611078) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195179)) (node (node (lf 47832447000599) (lf 810742495222071340) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 8855491114249139077204) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 891787498916200456) (lf 16175128777) (lf 16175128777)) (lf 3178841)) (node (node (lf 12148121765) (lf 8855392017465150701620) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 1103490769484300296) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174948529) (lf 101159230963734) (lf 16174948529) (lf 16174948529)) (lf 918833285130780683)) (node (node (lf 8707655931444491223180) (lf 1080963974583681078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 134701180977188) (lf 14698586323) (lf 14698586323)) (node (lf 8523735103) (lf 909820589123387434) (lf 8523735103) (lf 8523735103)) (lf 8855139800492854706200))) (node (node (node (lf 94568470126724) (lf 7895981168451274506268) (lf 94568470126724) (lf 94568470126724)) (node (lf 136901614297241) (lf 1080992560946430016) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 6493884492663606050824) (lf 53332690034775) (lf 53332690034775)) (lf 3506485)) (node (node (lf 48932092846089) (lf 94566456229932) (lf 48932092846089) (lf 48932092846089)) (node (lf 7822338331541218279556) (lf 1035945570495938646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 909804095509053452) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506533)) (node (node (lf 12282290339) (lf 1116991672091082804) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323595) (lf 1103483073171226636) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 828753594659684378) (lf 2023603) (lf 2023603)) (lf 123151745286155)) (node (node (lf 11216124826914795126800) (lf 954865384040333370) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 1130504672948715562) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 882806686598283320) (lf 3260675) (lf 3260675)) (lf 9150395792063801491480))))))
set_option maxRecDepth 524288 in
private def p23130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c44d812d139611fc79bc41f13813cc62bc85c70b0226545f9c485083e261a5f4c5c50b0615e42e185c70b022efc12d8bef17f23cc479a845917ea3a841b58bf3084a007420981b917d20a2c4c382af140d3cd62e285c71e560aac1578a0a9e632fe45f785830af2096c5df85c50b86171c7988be9037200741b58bf508b23cce2e285c7133e298415889e89e632fe45f78bbf0b8a15e42e185c70b020a2c4fb89e908b212145fa8ecb13cd3cb60268f2c9e5f18443384c3d8042008c0148b811e5e30f2488c5c30b8e04d409d89109e5f0e24040405f809a017a796c02700ad3b8e0f781e5182d3b66269854c97ab3ba45ff818717a930ee2e285c318823a841b58c3f003a0b042098ee303052f9e6248be7048a061c61d400b8b8613342a64001809a0004378865902ee002c0018ed88003013430a863d00013cae2e285c7138a0ab44c44f2981220adc31487170d313c9e78e8b749e4b17142e183a507522ecc7508bb09e47305c1258ba89e4318e43224edb8022024476d85fa8a8f155c2a34f1f97a20a2c60946b58d3a1ad278ec5c30b8e07340da4f1b8aae152230cc61901213c66026809300ea016478bc6110c393c5605180e09e271b2434e8620918f1bc430f484f8bce2a0a3eec7dd015a02c446347dd909e02cc3ee46638cc60044788c6f10c013c2e2ac85489de70d141e5472d8e5e1cb2366c73b0d992ef610582289407082c1474925833a2d6a488c1b9180123e62e185c7177a3c5450148ef922224947858bc70b86171c7748ef311f223ba779c5cd0b9206240ee4ec780a2170c2e38ec702ee3bcc5e04f0b977e2f1c2c185790b86171c5d0825b04962ef44c849119e26160c2bc8bc7177a066478848f992220ab447c4bbd8b863c2c2e189db055a269a59cc5f5167124965de89251e2706647894f15855e2642789cbc70b86171c4f88a030b0615e42e185c7055e3c444c84bbd924a170c2e38bc717862ef45e282bb13e12ef65de8bc29e1f0f0c2b04bbd8b8e170c0dd81b5178206f40ca8bbc9e1b082c1134925978e24940dd85c30b8e06d45e049259e1a3c3c1568925032a24942c185790b86269c5c9c18904a524960dd85cd0ae2160c2bc8bbd037a07045e18b77033208dc7888bc50b8624941128b929e1f170c4ed8f0f177a06f45e181990b0615e4788c18d04a53c3e2c185790b8606541298bc5030a2f0c15d8a829e1b170c785c2b105562a0a784c5f116752e4e7758b929e0f0834158828e9e0b2f0427e8bc89d033a045a34f038b86153427085489dff17c447f4b799dfe2de45bd4c078b8a170c6048ea1180d3c0639386549dff070c0df8bd48c231c9c3084b618b8a170c5b28ea116c13bf602780911dde03a2345c73d0d152e1e2e285c31d420d9c5c3838118b13bee54085e515053bc62e18a771de214dc5414ef9881e2baa5bcc1bd16f13a6601c8e988c371ce430d4ed38ada3b4c37b45dd8bba2c3232fc7390cbd186631187370c31197604a81c303fd180e01b807e8bf3194432c85f90c061834359865d00b53bde39386ae9deb196437886b29de704d40dc4ed18b8a170c7684c5f9d42317a000c0570002038231cc7270c713bc62e18a8714fe14e453c4eef8c721c9c31346738c0619ca32ec0050629001e0f585c50b8607f4762866f000e013c02985f9174e2ec432e8ea1034a13f45d94eed80d601b45e04eeb82423b0231ac7370c693b0e02b80911d861832774c5c70b863b9e0a281b89dcb0cfc1804ee3897e0c5a76aced50ca13b867628ebf18ed3b7e39b86509dbb1ce432146ab8e6e1aaa76dc7390c493b3e0488ecf0c5518ee31d87170cad3b6607080571daf18d476ac7370c1918be39c862e9da71cf438f4ed187020d9a767c1771d9b180c32c4ecb9d421092386c73b0e193b2632c80910c0618aa763c13b02ed3b160fe80910cde3b0e39b86229d8300fc03f4ebf8b8a170c1d483a518c331847508c668d0f164417a84790801182e30586869d6b3ad43454ebd8216046233cc73b0cf13ae62c98eb89d77169418784149d73083c11c4eb78b220f7423d80c508053ad639e86768e470f541fa424f81be093a372c7230ad9192e32586cf8e5e1b3a320c6e50e7a1922304c6090c813ace22e828f0dcf1bac37a86908db71cf43724607882a0d5c36d845b0c0e1b9a36bc73d0dad3ac6325867b8e5e19ea757c019003612aa756c51f08de0d7c1c94eab88523aa61e983f29d4f004c00d82fe9d4b347c0e18df69d470b541b14ea185aa0daa74fc1ff1d3b194439b866e8533171c14f82989d37171c14c46958e6e1a5274cc10300cd3a5e3588e958e2e18ea749c31d1d231324267858a9d1f0a741088236828305040a1858a9d1b11d41ca4e8b8af6161420f4e8987360ef2743c47507313a1647e829f13e9280e2e185c71435108e2bc841f14051076211857d08393a0e24985da9d032d9422c8b6e9407170c2e38a029cff107c20e85b11cf939de1678e769cfb0cfc73dc2cd063939e61a680669cef0df41b14e75868e0c6a739c347079d39c623e82a70bb539be23e85da9cdb05140d84e6b8e561be639d86f89cd316042ba852d1ccf11d42ed4e658b1215f413d818104ad398e1ab84609cc30f841f1801e9cbf0834155828c9cbb05140c143b788fe0f5c22d41fb83f607121d9c3b3076e2ada19dc30f0675) (q (ReplayFast.packedGroup 6 0x95413f8a1882f7170c2a4820102f63162045c0070136024c0108ee90b8a15e42e185c70b020c24212824d011607b4160828b1412280450582c909fa178c0c281a717710b2663b841317750b062c08579061210942e285c3188e2eb46248c431702104c768853f15d507b62c08579061210942e28c01174e304460984130bc62bba045c24d0b0215e41848425000e026c049809900423ba4315862505920a2c0d3818508b2022c61141a7834e07b45c78ed118d507b62e381ec834f2e447688c6c830b319c63285e30581022e0108ee9000e024c04d862b05920a2c31280a3049a022c77682c708b231dc27e81a7030a2f8a164cc4718862e0422c82c88c4b18945ba8ed1176918ae6088b7b181611647688c0882f715645be8c231da205ea0d3c04d004e04e433181a684930a2c2e185c7049118965dc84591765188e63b84590b8a170c63046018b8a170c61f8c471d42116462045dd980e1164608453f89fa310215cc5e30571001e010818d000d0b062c08579061210942e285c71416281c22c841317650ade0108ee911de3c145e8400b8c221b1a003c007182e0084774800717f62f0c14585c50b86171c0058c191d42306c1008c25049313f42ef8a1a8403170c76c400b800e2f0c0108ee917f60a2c0058c25061215e42e385811752109461181ed8826178c50340078042002c0108ee91dda01342e285c30582001c5e38c491802311c5d680a304020922003c53f00423ba41608601000e0e9c0f6400780423ba4160853f0c023bb402680910c4618a439b87170cde1a6400385e3179e30445dc828b0566091461b81870bba2f8a003c0211dd23bb4160804d012218a438b86990a7e0ad40038ba705162e82003c0211dd23bb4160804d012218a438b86990a7e0adc15a86230e6e19bc30686010b9a1724122800717fe2f540c3802703ba07f402b8b7901da3bac5ca400780423ba4776828b11de068c003460180423ba4776804d18263c7c5dd8c771d7e024431186290e6e1c5c337869905662f9c2eec1bd03f914fe02680211dd20b0415e853e83db17142e183ad075607b229fcee91dda17142e18bc7189230046238bad0146092427e84590bd62c32124c2490122189c39386af0b8a170c6208c3b1d42090461f84131df90b267688c4085833b8c0f48c00849b002c01042498b8a170c1d283a918823a8461f41ed98be31920bdc459183504d627e8a088043008402685c30b8e2e845d28bb900d604d4792817b174e06e400e8249177607d412681ed0132024c7938ba8849b15e42c084bf09822ec420f8322849300845d08bb90b86171c0bd8ba7174a06d4792813500d601342a68549097e09240f681e704062ea20f6cec902f105ee0108bb91e4a2e9409a8ba100d601342e181ed02f62eec2a68549097e05e432c86f10c560244124c09901362ea42ac8bb482f700845d281ed17723c945d085c50b8605ec5d9820188b213f42ee417b826a01342e285c31d420dac5d882c1059e13045d7832b062a1acc378865902f104d62e185c7026a04ec0dc8ba68043160c2bc8be90042093412d817b0496080430085c718463ccc463898082f72fa4010824d0496160c2bc825b040207cc026809902f6092463b806b03e6170c2e382c918220a2c4ca853f13210b262e285c30b8e06e40da801d03760dac76283a718c9092602681f3049602640bd820100d60b2412485e3075a3ca2124c5c30b8e3b8478f81bb036905ee2e1854d0a9212fc2a7824902f508060f985c3179e3b1c32886550e6e1c9c3378697056e178c5e885490a9e0b2c5e18099040118061648f33135a042c2408895025a2682164c5c50b8e3cc44c4424d978e2fa44888c47004201345e682c918920b2c791809904990b2e2e18f1a8593091c6148bc700d624441d682c903323c8a164c1f5009a026404886230c4e1cdc393866f0caa08040bc854f0a6612fc778424d83ce170c2a68549097e153c0bc82499d3a0802010c89b178e226c6238be90b86171c5e6802103ce07b40fa8b9f1e45008648880a300d601342e285c30492310c04d839f0122188c31286270e6e1ce4393860d0bf6190c35e865502f212fc2a68c49098230fc7508c4108b2043c08980210582001418e832500b50086026801106b20084011836d01022e02124cbcd048e093412489110146013416581790cb21bc4359860118820e9422c82c88c0317142e18ea106d630fc160841307520c5a165c5790b86160425f854d1892130461f8345083e0c82164c06b009a18ac30086470122043c04c8113187a0afc008869f05920b2c390c73b0e4215b25e6c911009a2f340bb86590de218f478a80f518892f362e185c703ce07b40fa8c17173f300462481b50406152244dcbe9009a17342c185790b92170c2e381f30496096c79588f9179a2f3c0358bf31846026400080ed173e14fc4ca828b0216304444d81b9036a048409f81e28a7f3c740bd86590de218ac048853f1e0631da78ec5c31e392fce12581f3009a170c2e388c7132a2fcc378865902f63c7625f85390a9a31da5f9c04d0c7a3c5407a8c70918f01ac0f9804d0b86171c145810b182206e40da8f1d026a06ec5c781770126008c03a88c70cb12f361258f2b0af2171c2c08f39179a0ab45f94bcd9e6e103c5e64f378af2160479b4f399e5615e42c08f31055a) (ReplayFast.packedGroup 6 0x10c0404b4f862a109402d4b4b894a14425a3c03701012d16296839695df155c1024aeb87ca286623584648e6f147439b4a0d80d601440f98ece8ae312a42b84a0988f6176a500c2d905ae162a4f8c2a5046d271623a839287170e2c09380809323096417f498987ba10020efc1d703bd26061078236924b0d0418e49119e2e01da47cc51f0a2d15762ae85da91df126425948ed8126008c02b48c78abe081244dc0d301b6029411b48958a961524252851690370f74343473d85860c4a39dc34f05fd1ce612c83028e6f128428b472f8a36145a393c20b05191c961ba80768317062c38fc55b0bb504a6094838b01011c7600e83008e3316342ed47178c6a18b2388c3f1016d1c2e16683228e1311e42ed4707828205ba381c61100b51bf630286768df70b0c18a41df871a020a0edc1df0bae076a37ac2cd06820c0a379c04103b21b06092807e8adb1b042b646f18c22017a375c61100ad1b96166830285a707fc2fa81fc85a3049409385da84b30b4c168858a83170f3c0c583ca84a309442bf82588dc73bd418a461980d218622fcc0530bf11b8616a8e92849b026c126420183e6080236ec0691e3104d61ce8134834f01a40d3405b809a016a02bc04d00ad0176026805c80b3013402c410d80d604320bbc05102ed01e60348078834b01b40d2410f80d6043a088c06b02210c56029831480eb01a403a431380a60c4a18bc053062d05f6028817c81d3013c07440e3809e038a072c04f01c9039e02780e686b301bc1ac407780d201da369c72f0dc91b2639787068d0b1cbc34246bb8e5e1bea2fec7270bf918c639386308d471cdc35d46a18d461a82349c6a30d251a0635186808cdb1a8c336464f8d46193a361c6f50dd51b0637a86dc8d7b1bd436946b98dea1b0a35bc6f50d71193637a864c8d5f1c7438846a98e3a1c22353c71d0d811a7e38e86b68d3b1c7437e46058e7a181234cc73d0e151a5e39e87028d131a7438c466f8d3a1bca334c69d0dc5198e34e86c88cb31a7435446558de21a22328c7170dc117ee39c85fa8c8f1ce4353456d8e4a15b2302c71f0ad9004630280108bff17fc00845fd8bfa00422fdc5fb00210386051804f01c108ee2c9823a847b164c11e45138b86144a14ac5c70529100e2c8840288cf171423345178b86145a234c5c508d111962e28464897b163c25e44098b221022202c591080910062c88400880f164420345158b86145228cc5c30a3114462e185108473164c11c423f8b2608fa11bc593046d17062c685c08537171c14d42978b8e0a5a321c00716c118ae2c98e8e8c530b5418d4627800e2daa300c00716b515c6253801e899b147c2ed42cb8cfa092638e866883170e34741418780223c4432c4091800e02440c38191168d061e0488007059602440c882490516062c0488ee9000e17142e38b55084613340c38b59057627a2266c00716aa17342e285c90b8e2d2c0ee862a8847001c740424981223ba4003819116a5062e04884cd0846062c0038b6504922dca266c4cd0121151e00e8304899b170c266854688470244774800703162d4a165c19116b5024604882cb179e2f0c5df8bc70b0615e42c0842304a62f1430082bb048626b4242841f1339108e003819d168d024616584231882001c5ad8c1717de17342b885c50b0615e462384590bba094c614809106a2065c74c8bd9046e2e6c112891f048e2eb2048cc4703ce01440358c430122189c3938655175a091c48881768c4700f473c45dd800e2492211cf030596001c2c1857908462d9460d8c6718ca178c0ce8253185e177415d89ac88473c0c16580070b0615e4321862308462dbc5fc819d04a630dc15d82430c51108e2c185790845190e2c1857918ee108e22c825b084518ae0de88ec8c53177c4d6417980a205e2311c0070c462d52048c09d073e0242312c6290121188e6118459033a18062c1857904a6108a165c2cb000e1802165c5830af2096c165819b000e17145a78b4516e63a045b7824b0c45186630c80788c47178c4e2460183362d6a2eecbf5048630ba29fc55107751096355860c88473cd479942c989861c8438242c18e721af215bc0911dde038a15ac5c50b860daa126c3350771080603582008003092c00042018146092c77e41ed837200741b541a7804601e20c2c7170d320af415a417b831a1582045c39b009a0b1c0454135809a022e19783148043171c2e181b9003a17141b540078b86001c04c8093013600845e18b7717963b4478582b68043001c04d8093013200842e285c30b8e022c5c3817b030a07b40d38c4718ca31dc1458134834f07b40bd80070126026c0458b870b8a170c2e382011412282c0d385e30a7d069e0bd85c70b8a080401080070132026c04581851776069c500840f18e908060f68021000e026404d808b030a05ec0498b870b8a15e42e1858105162eb46248c4109fa107c77c8c4483db008400380990136022c0c2817b1dd217146008ba71822304c2f181a715de103c60741a78af2160420f41858b8615241008c190ab231620bdc0070126026c0458b870132008477485790b8e160430085dd0c4a0a2c0bd8623030a31942f1841f18c6103c50341858116008400380990126026c0bd86231dd21774300828b0c4a160c2bc85c30b8e160422c84fd18e2108c07a881b025e27c450688f90862))) (q (ReplayFast.packedGroup 6 0x1d4a3a7c5e70bea1e3a1dbc06f0f560edc3d8474d82a2071a38ac4e30baa01bc034806d0f72148428e87510f6e05440e386650cd61b6c35c837b05be0ba43d1840100d601bc1e883df08c21eba271c4e30a4614a43ce85e70f41138e27187990a4a1f042f387c289c701a403684e30e9a1d3c292851f0f8e1d545b0815116d61c523a7c74d00d201b43ce874f0a3605443cd81c7173e2d823a6c5270a5a1e72271c75909c61d34296879109ee17b43cf44e38eb201a40368151038e199434c8b610ece12643c285ed0eae138c3c8851f0f251d9e036806902a2071c3b0c7610ccd1d5e3e4851f0f3d1d363ac874d09ee17b43ab4217842e094a3b2c0b1186d1d663b285e70eb214b43d0476580d601bc034806d02a2071c33386650cf61aec36d8699096212d45b085670ad20b9c230822b01561d9428f87a5176a1ec23b2c797176a1e523b1c2df17951d7e3af8f630ed11d8635d84b08ebf148c3b2851b0ece2d8438786bb093614943af84af0e261b0c2ea806b00de0b7c17487610ec610027b1c5e70ed51d8e1e883df08c21d8a7b0c2471e55146628c85128bf3084414e82948007000c2fc47ed84e209b43f64c11982236227afc0b30fe211043ff4f5d88e6100a644c5a50b36168459a40fd81fa32227adcf5b126a09bc4104f5b84da09c43f84075804601d27acc13703e605da7abc2cd06350d66162836f06b13d56265831c828b05140d94075812601d402b4f5381f2015a7a8c51f094e0d742884ce188ee0a9c670413d827a060a7a7c1ad03b93d36021807e9e97323c0798d2e8d8b0ccc1ba802f012e0e7416186c51d8e1ab477b86470d8e0bac21f83b88d8b0ccc1ba802f012e10b421982eb0d8a0ee27a4c42d086610e45674f47807a0d3c0334ebf89823afa7a2c479080d0fce1ea83f29e8704940c54f418afa162412d4f3f8826038a79ec37d1cee3cee5da82fe9e730b9c2148e3c9e6f11ec5d24f358056045405b4f338b0a101a78ac5bd1e2a0cf203cc1c300f13cc6337863e9e5704dc0bb4e5f8346397a6b7c32b1add3ca61978e1c9e4f0ce470a4f2598ae0cd46254f2382a208b478fcc450969338629385da8c33079c09b81c30c3201e4186861d1e0205e2643cce106e6321a78ec2330bb53c6e26d83029e3316f430287289cdf164c7374f158d6e1cca000c1f300013c4633c822c9e1711e45d246eb8656383a2b2c6eb00ed10562b5856508293c1616383589e0706642b04efd82a212d25a7c5250a360d92007cef51985000e0078003169d3be624c84ae9deb0cbc19a8e0a9de317cc1dd4eef8a56176a776c6bd1dd302c41fc4ee38b5e09fc2e04bbb97762f42770c64705d53b662d785c09cdf0a94737447188e2176a75dc0b1177a19fc35e8c36983330645de456d8b4a15b475d4ed18c261ac41978313000a01622fcc5f902f13b3e10b8ec9853e0a52763c2c306520c4a762c1371d7f07d40bc4e9d88f61002381c3b90e061b1a747c03700cd3a063f087d504da1f424adc38511870b3c1b1488b88b2044215cc1f7057103a605180e890970f9c3fbc2dd0b151f6635786e88e6b1a0439a85bc8c8319043fb87d90162230a3fbc0ad0166212a320c7f7111602bc4ad411b8c82046a631c07318c539e61ee8dd78b6a162a6dac5af04fa17026aec2e71847126c25745638ac615946114c7784ee2f6263ac2e5095d31c61ef846698db0b9c5d94c6b893212bc1bb8c678d721bfa632c5b50835318e08f864b07ed31866568dbb065636f262fcdb31b7e13f46e34c59893612c45ddcbbb0e01101616f8404989315f42e04c478d7a0fca622c69d0cf9310e10480ad045131061048228987b11cc5d24c3b893612c2127c5a9049d30de1e9842d07e930be0d183571bae35741258db49853126c0d18c2586ae1412611c3f5183708a460cc6810da90a161428c0e982f1abc3474c138d3a12ba608cd49022a345a32ac6550c29182e3058734981f16b42e04c0b8086020a0a4c1470292162a604c083054e0202492c2cd1249301e2af83ca980304fc0d84bff8076019a5fdcbf517f6179c2f58a8497f72cf42fa8a8897f3179442a4bf58bda17942f88a8697e711dc5adc3dd16b52fbe24d84b297d31b3c3874be799f603d467545198a32147c1b14be388b20d62086c0a302191bae375861c80eb3c5c03a471180661c4215bc04f056d07960f28139037a06925ecc20f054a08e213cc5af04f217025eacdc3048a356a5e8c49909612f3e34b86f6979b11cc2ed4bcb88e6100206dc3e508cd035606d801301a92f1e1ef8400978b146c2ed4bc385aa0c7235fc22b0ad212ca183c6bf06f50bf617e8017060d2efe0218385059e0bfa5ddc681044d2ee637486a706f52ed623683df08052ece36686f9095e159c1f94bb185d20dea231c48508c52ebe1ef840685230ab41484bad8aaa14425d4c16704752e9e1ee8404974b0f742014ba1841e08ea5cfc6990cc92e6e17c84bc972b3ad45de4b918b6a09525c7c3af0929140e29a8502970f1b3c3464b81894214425bec47108cd1afe34c86be96f716d420f46c58c8e1b125bcc3df08c92dde14f85da96eb033411e4b73818a100a5b7c0b302392dae33681c696cb059c11b46498d161922149c20b05252d86037806d0f8b126c28247858f0a17ac3e24b5b819a100a5acc3d508c12d56237846496a7) (q (ReplayFast.packedGroup 6 0x1fbc13387fe9237258449c8267123527267e889c88f2b3f5c3ca8bc11fbd3f5e7ec8fd71fc13f665618acf086a2a4a7ebc42b08822a6a7eacfd51fb23f5a7f0caa308522bc27efcacb085e2a5a41dc5970b3a16644eb4431889610c4223883a9fbb3f7421c844d15353f7641e843510b1087e10e821f003d3f6e2ce859b13393f66136825f04d6204a7ebc9ab04c220d27eac26304de09b44024fd386d60e5a4e4c9c904be29aa63bc2cf06c915ae1e8856b18ee101a7e8c26304da268279ac3d71e693f3e15082949f9b0b3c1b44fcb8a4e2dda7e4cc4517a12f1e2368bc69f8f0be4200467b82a219ea7ddc48509022bc233dc67b0d7608ac7dd84b29cd739ac2de4fc588da0f7c2008bb51f870b3c023830091a717dc4694fc1947201cc47f4fbf85be10027dec5b10b153e667cc8bee9f770b7c05584069f7302ac5da46c98e1e1b242624fb787a6311e1738d5d188e1bfa7dac3d507a62bb27d9c26b0fd13ec62f785f114c53ebe0c1819e9f1b3e344494fad955a17a45514fab9ece11dc24a4fa9965a17ac5394fa785d22eca10bc181042d3e9608a837a9f4701cc08f4fa1815e200260dcc1b07f13e7e2f88a389edf3dbc37f495592aa17944a94f9d893e169e10485a70c0925b624f853912d93e6e10482269f333114116476598361d927b9cf7312953e5e104825f02a2089a633c37b18ce12ca7cac37b18ce308a7c9c3af0a6215827c8c041010d3e3e2dc87989f1b17944484f8b912617ac4434f8988d61c623fbc2db0fed3e1e2dc8e7892f325e42f589449f0b0f1424a4eff8bca3bfa7c1c49f0a7213fa7c0c07306f53dfe0a88073038d3df62f28ae29ef71a041154f7985d2308a7bbcb2d0bd22c4a10bc5b3042d3dd6622822a9ecf3d9c5b5c5f116d53dc637f87010d021af47b8822a9ee714e44a14f718ad60fda7b7c6bd07f13db62cd8a549ed713cc3cc4f6985d212ba16ec2dd09553d9e46e85eb11692e3e5c783769ecb28dc2f58ac08f5f02cc3d74f639c6a38b41938e269ea717dc2f4878e96ef171c5bb4f4f8406158279ac48508b53c2616784008c33025430c4efb9bc21e82768ced10bd6179452f4ed194c217c4588479b8f36179c2f28ae48f372b9c2f68ae88f331e6c2f587988f37291c2f88ae88ecf1e6c3b34a6994d217d42f885f7162929a676885ef0bda29a2768ca850be629aa755c4750f5539e677d85eb1e1137862798dd59baa377e2f785f10bca29b26eacdd50bd617dc58c4dd5951217a45354d7b9af6360e2f887249af725fc2f589488ebf35ec2f7875e9af725bc2fb894898ef02ac1144a7f8be229fa638c4750e3131ae1fb8c378d7a1bfa56fc72b0cf21b34114856b07e92b5e56f853715ad2b6629a853915b12f2605980b10fc51e4e21f8792978310c42238a90973f007c10f8b8187d2162a5b5c5e5116d2ce62c68bfa962f17ac2f88a1c95a32b4452385e714852b462f585f515cd2a1e2998adc92fb25f42f585f715a125f651f85e9148d25c62f5893892db0c3c2614507893e14e428345058da61c3c28247a192da17d42fb87a092db25b42f485e714d125b654385f314d9213e1568a128f9325c42f5893e8f870b9c75547bf8bea17dc4b647bb927e17cc4a347b98f7217ac59c47b9909e29fa3dbc3c109291ece12e85c08f63097c62047af8d0231023d5c3c309291e9e3d385e70bea252a3d3c97d0bd6251a3d2c97f0bce25ea08cc0b302311e8e50885eb13d51e8658b85eb14d11e7e21d843d15491e76758822c8f3717dc52387998bca29123cbc5e514e91e5621d843d084e2a723c9c43b084e20ea3c8c431108d1d9e56785e515a11d7e2f289708eb317944004753887610f44a8475192921c962f2894a8e07026c381471581363b4236ec2e518d519d60128f528ccb14847a7452381423cd203cc02d00f114262398c7089c7164473c4491812e1c92231c3d708c5117e01186dc876f11b4638435987360d620d3c093034d0de6035806f179201b40108bc0825314745c040c3818631da047c03f02510226035806f00d2023c67f808f00de01b40358d83011e022428d874f0a3a1f043af806900de01b4290875502a2071c332868b05261dcc03581af06f235ea047c0890a12146c3a7851d0f821d7c290875502a213ec0474379808205ba047c06f00d2138c0368755038e19ac35c8379075e199434582930ee61b6c03587590e2a1d443d9849108bd0226035806f00d202240478cfe83af138427a831c83a70d9c1b283df059e101a047c5d50ebe138c1b6836706ca0b6c233408d89ea0c02001c4c1000502263af874f0a460edc04484e300d601bc0368d8306da020c00a81b28113138c044808f011a01bc034806d037614ac29381d703a61f046f08dd516c21c4c0ff86b90cea0dec1bc866305ca0efc2478dde8a471d7c3a784e306da148c041801706c91d462eb85d508ce162474d4523876e138c03780690a56149c3e08b610e261ae41bc83af0eb21eec03780690a4e14ac3e08b610e261ae41bc84910ea50ede27185d500de01a403687c70ea2148c3df8151038e199433586db0d720dec1bc82df05d20ebc3d287590e2a10041ee83df076d0a4e035806d05251d662ea84948eaf136c3c247538baa01ac03780690a56149c3e08b610e261ae4361837b08be0b7c17487b3178e1e9a3a8c7c70a4e) (ReplayFast.packedGroup 6 0x420e2f2883695fb2bf4438842d15b5420653e89ef05622692001c3ab000541fe23c8408a0fb009c02c507b8032034283cc5ed10f53cbe05180e283fb3cbc0fe50778822113a83ac33f1ead008e011805890f321f42f388788027004c83a428f841a0a3a83ac01b060141ce32c8620a0e30b5419149999d1e067a48cc35f16a9241e483899904da2462483c26704c624da482c0b318811d9610482630ec9151e483890482df01242a3816ea0df01240b7506d853a08f2835c0cd17b1241e2f28906a0d3161423346ef8b1215fc20f4487890e043c76e86eea0cf398420046e78bb2100a22ec6e708b939561d2839f075a39524eac9d514f6097c4bb453f813a14fa2ffc2c5006a17fa832c40f2069418e1d48ec6a0c30e8c1638312a0bf0b0c19483f105d541761c08081002e0d8a82dc24b1c0d05d60ba84c48dc70eac09b86e2a0b3082c30241018136040282bc2070c09061e09b81871eb11ede23a87b68e2b0e7438a4b818a362e025b9c47b16e507b628781ec973714a45cd4665853e199203cc09500f1301e1a28c06a0ab11ac06d4ab3853a2aca30cc0530c313d7e0578f5ea0a7090c7ac46e389821b8c75f5051866a00a402c4ea7808e3a9c069504f8072019a826c30f1c2d412e0598bbca0930a8c2ed5047808e0bfa822cebd1d622ef2325c3d5015e0fd43258ebc934f17c44d3504381de350c66380ed1ac540f681e89ad04c6252a322c645127a098c4cf464584da099c48f46398c8a18e4074504193c22a2412f897ea07f3f546bd50158bca3f8a7eac5e50be2098c4d64921939224823f5d0151faa1faa81ec26704da24aa3f3c7e7123540ee53e849f150540e62c3857b04a92b9657285e5143d3eee1ea83f6945728ac3cc4803855a200a06bc04701ad25667dd8959161140be8178a889fd316d47f450279912409a515ca2b0852294a0e2c1a303894096812842b0882288281bc5e50be220da7a5c36701210a862e382a11599375e1878b0699330bcc1f084069703150c2894b018b622e02471c2af055a238a576c2ab12550f961f28dd6892300bc248413f827e06da559c211047103be7a580f901de326234dcaed15662c02344c2cf003d15062a086890d3540d604f80e2834b13f40d25033856a024216dc2db06c524364868914a05f287415589e09fbb381c70f85e31c41215e42b8d489ee740bc7b94983855a260a218c4311fb9243659d81a31439086e0d88516842b084c10a801e8433086410d49039206243421d89088437086c00f4feb9fd620e42258a929fd7111421e883c9ee727d415889aa92b3120c576493992b224e47f58ace928b3dcc4a243e98b6a0fa410d858aa0632dec20e83e787ce0c72800c5b504ad3f8e8188fe3200225fa818c837151209bc4a54fe384da3f8a4c3c2ad055e261a42bc8571acd218e155881e90af03b4667484790ae218c24288588f271e4c42349e590ce11fc430499b93ca0ac44cd502f855e0ab44c9502d94be1204535502b814a029c2c550298a42170c2ed500b8b2e402a813c59915fd3d6e29082a70b862b3623b85da943f287c7ad84430852218250fcacd10aa10dc54c4825904a409c2218429104d209651d8a1f086e2092813c821085a28827adca9f085a210278fca2d086a29526b6cd6d0bea17ac43d4d6d9066179c41b4b0388722142572cf1f1ada110c2168a9c92032b9443c842d16051f9e7ad85b904c6246a3f2c7e7088211143f247e7920211343f35025943e10d451d4913922617ac2f388fa9227244c2fa88fea04721f42218aac9e3f2b2c4298437152d35b641f842910bd35ae78f8226992b35b464a832f1ad5408680788fea03f126c63a4fe3929609c44004a7f8bda29fa3f5c5b90fd609c4134891680eb070c03a4e639fc6398a80ec5eb12fd406e482815112a54066166831ea02b3f5480a5017893613fa80ac7eb129209944944ab386ae2aca809c2111f9d404639585bca01f082462c50079ffe08da555c2e9200d28a655585eb1451403647e85eb12293e6e55685eb145514be297871883933e6c0e4500b8b42168c4df4b0f8bd617d45874a5d94c2179c52e5009825a3bea803c2e7151d40161ea83d715951f663ec8e629feb3fd41134f7582a23dd45f74ffb8b3a3fea801c2f1080d4006544826b10f9270e52f825f13853ffe0ab8165003d3ff629283989ff708241318f189ff3111421588589fe71be43668c3b1fe60fd27fbc3550f893f8e7f18bee9fcb3f9433b4fbf87a23efa546c2e905ce2a327facc4517dd14be279852e9fe702ac0a6823c9fe311ec4c448578902120c42b4fef893614020e3c151038e0b2c1164fed82a23bf40e38f9b8cda1c0262cc15118b130de1fb8c3718450dde1ab83768cdf05447cd40118cde00427f1c6db0ded2a4627987a0908f211c548843310712a6e7f18a9b085a20f27f5c449152d3fa61f3858a9fcf0d5416f83928d5b18bc3564fe58db611727f1c42908862162423c42f0892211a7f0c6cf07e53f7e021812a8ecb02c43b24fd987aa11727ebc3d51cc53f4600a801d05fd3d6e136899a92b3256449c493f887a1104222883c924324fc133892092b310fc2218aa2929b2c241ea8ace8ea71d4c4a8896f087625823a9c9590ea6111c4a64959929e11044ac4bc19eb6254441f826b145524e6434883f0876214a3f5cfd50fd6)))) (q (q (ReplayFast.packedGroup 6 0xe54447c2cf06d5222600d801701a11fee3fd80af0162223a3fdc8c9015a257a225c44b118202b44ab444b815e02c4444443f9e9210fc222844b15851f763ee87fa887f3d2421f8af08f230f04743443f9e9210fc565443d887a21a4429842710bd03be82180ef0f2234ac07d8c908f2303d40788c8a887b10f47fc8848887b10f43c84cf58afa162412a4cf38b1e3bba364cf83093e1b22673cce719d2178c6674cf192720cd466f4cef8a4e14b41e54ced87ba27ba675c5932091339617a907e96eb0a945ba4cd98c6202da63cc35f11f12f9e0b580cf047903f603f839681df03bc07b80ff01f9200e4018863055e0ac440b4a15842241b202dc029066a016a49fc3450c511bee0dd81fe8d6713945fd4695869618f61be83ca8ab30cbc02d4245873a0c9c37d41fd894212f20f8c2cd127d06f61e58475079d05de1258176834b06e476481b281cf07c40d240e1864e1cf2000c1fd19f233ac5f380e719e2092c070863d1d9a039c678824b00023d6404c8cef032633d20bec559079d039e0be80e717ce31e20bec1bd02f907f60738c78837b07f40c88cf9031231e4359869519de06f41228cea8d671834359818d031233d467782b381323cb2070cceb01c233b20fec18f19ed06f604c82bb03d207f415981bb037a33cc1448e6c8c7711cc203417d831a33d2073ca15032e33bc67c819d19ee414c32b8e95048633ac67d8cf701ee039c2078cfc827704ec125817d0c7603a263bc55103fd285e1a2831a8d67064463c4317862e13043598ecd1d8928560c88cf080b7026c02d49d186fa31da18bc4c105860eac18b410d81d23c84086493f86823d5249cc93919b20cbc7204939864e0cac672444792723fac49f844d088e21224d1c2371d72011406947f38fe6268c137826b146d268e49b827112a5263e52389f714c2192c45b47d78a4e080c3eb498d9f623dda427c84f14e523ce8408a170556275a475c9d114ea0aac50a48e991d2268c15889ec91d30abc156898c91cb420415782ad131d238e47188e511d60ac447f48e391c623a415588f290c7200c43188369007200c40a4f179ee640ba4d0c9a1056227aa789ca45116a02cc4a44ed5912621523f9c8450fe609b44114eb3a0f231a2738cf2d1daa3b125e4c03f01b1231602380d8877f026c19c83bf001601621ddcf13077522360219098900b0b3c18147db8fb62314058888c9007200c402489397923e84449498b855a0abc4c547e38faa17ac3f14a07943e17ac4124983855e260a4dcc9b913fe0aac52349c1940e27041558a549967042c7594821908217ac4104c9d9ffe08ea64dc015003a0c0a63fc3dd1f790fd61e9842b07e931f61ea80af07e931ee2968e70912b225428a41bf98fa06fc63d81bd18fd06fe0df81c1193931f663e8c9b038632ca38cc5270e313b5e23c82f91e662e6a5aac3eb16a92e8e04081e08947128c0ae8b9a8faf0a8c0af81dc8f3f163c2b9856f0b1a13e40c684d4834f3c5c0d340e58fae2e8c2c685910f3e0394429826b148903963cf80eb044a2e8c853825d0ade15dc2c685910b2629143f3825f01c91e7e5d180b10166163445c858d0f3e30760988f6681cb095c0c4819101c92e8e76b85f10b261c92072cb49183a2d240728ba29daf09b47ea90a904ba15dc5c8467589aa13e2072c675013e3b5c07250a98bca2952853cfc7214e089412e856f0aee16340c9818d1746095c5e9905f048e26fa853c25d0ade15dc2c6859312ce24ec133818d04ae247283cc32f18b5417e131826d13392c4e5898af0983b026c04c8c1c97f3027c0724b138bee294a465c569044d1e9635586de8f371e6c58987a50162232c2f2879b16261e9405888cb0882210427a9078884b109483048cb8b1a22e643e85eb10691fc61c083ca8f4b16342c987f120be13d43d247f18b26110422290a90fe11f463fe85e710011e6e58985910f361f4442a858d0b22179442947d18fa22c4c05580f101f622e47478b42917317442e9812a8feb07cc1698f588f3713d42c685910f351f46589858d0b221f4485388cb089a1f5c05688b909ea1e6a3ebc5930b1a35ea3e8cb130b22164c2c687d10fae42ac3fa47d796261f442c880b317f2232a3e8c5910b2616343eb87e10fa217945e450ad9da612ba855cf5f2153164c2c687ff09ea17b43fe50a78b1a164c22280b1015e2242852c1511775428e19b8339189d05e60f38178a1430e2417e509f891a0f3284ec6ab0d4941461c48b528c37186c03b491b813641423f3c7e7123626dc12f8a4496271e7c2c681311ece16342c885931af6240e05987988f3f16346ea47538b2616342c887530b1e240c0a88ad50f3e2c4a84dc03d0dc942662c785910dc9417e2c685930ffe110c4a84fc78ade15d420f48cb8b1a16442c9896110a602b44654da5919602c444849e58bd62c1a435c03320bd211e42389e510d528262d9825a853316441538a08835306a414c4ca5994a0cc46d2471d802a1c7253bc03f010d27be23c8fc691ef23dc53b81a313dd325e026804f00a6325a0fec1fd1e5931961ee8c64a12f16442e2846d0bb5425601b8082a12740cc1678090a1230f745bd508f987a11cc846c0470801422e158820d05192e062528b8085a7070c04a8f010ce20b4a844c0a708cd421e23d8406930309d44c049c587862712842c5431695) (q (ReplayFast.packedGroup 6 0x6ec22e81d916f6399481841d9889607b422089e3126a265c0ec8a2c83db07b4544445d8bb231fc24a427f8bb21254454893d08ba09fc52f844118fe288a13fc0b313d216b4607827f04ba0414083899f14c2412c20e841f056219fc1a283d1191a1af4511833707ed117624a8829088610741a28a22889722d422088a28517042c1ea81ef88ba0a3a0f6ce85116a252452f8a451356076608581190c923c1a051c12f0145055602484bb0de904ee2f589dc827326b42f289aa822322141368898821b05540b0801e8147028c2ec80e99a221252051c2a3054e0354074810d113e102c14f85d90ba6173424a811103da01ac09d8d671822013c0518f2f20ba07440ec90511d2a38cc6ec8d9b1c4e04e42ff413b8b9a174c14f80e90bb2125415382a3113e043408881ed1d161bbc20e80d50bae200c12085b504b63fa409d81ef1cb6355408a8d2720ba074472b85111bc613f43ee41ef913e102c15385e31aae35e408a809f17f234a431b905d03a23b7472c8de50516222a0f6ce8b0dde10746c68d890bc6200c6c785b504b63fa409dc4d3063a0f142a5411181aa044469980ad015e25c2088c5d9083a125406a840b0222042c2258d490bc23552088c1ed1a9234bc09d80a313d20444157863883db02b4057892e8277355469785e308b2355c6a981ed1d463a841ae8d3b07820c740f784bf09a604ec69c40e9821a123444f840b054e0a8c14f85d90b9a1f4c24a841d0dde3a2c27180ad1a2203544c78d331a9234bc6aa80e9141627fc22c87230be2354c36a8a1d1d463a841ae86810b5a1edc18e87b109a2096c4ca40e98556042c0748f310911138e433881f021636244318b9109c6097466e88548fc70f745e547d3821a227c151829f0b9a1bbc745894b12d62004499864b0216258c6c484e315d9043615382a31f16176414f82a3054e227c45087e3092a344420580d5021a17ac45488a51ece33f4607825d1831043644e87d31a5e352469982af021922863f188d11142125445b826b19ba2334688c3dd1cfe2f2a66ec8931831335e3f68930983330643914cd399a6369405780ad12c1334e42987e101661ffa44fd055113d31fe1e28bfa913f227c6ea4aed95da24ca61fc2ab051d227e82a8a909123228c21d88aa84df3a04137889104e2221a137ce8104de09ac45a48198bb2175c83484bc8fa7206444f80b10fa5206605980ad10312f9e03e80d0936706e40ed4953831a3b9c0ed4907920e254c51b825f136523ae0f3813705a605da474c8e911d5280e1568a028b53402c2d489e08c0f0f5c2428606898b256458841f38b3e13120bbc1f302ed2d562c88c7e86b70d6c5aa453f874214fa5bcc3a31e0903861ce80e0966f0a8c5f349c588f2400a4e1c5251389008e04980228df703c483246e3881a418a09ac5b90269196e2368b788c8b04844b745598a3642121f2c3dd211d0c5661f85c50122170c75042c788e6102210dc51b043509162e283e4826b165c813408b859a0b5c2034053867e0f22018c645138625a2004c0d101aa011c5e34005826e3afc76f860d0cb61ad426083ab048a38440188d1100120c9418a80050ab20d3c6634031826e3afc76f860d03ea00b42ac8cc705a6066c6f54009826e3afc32d86b5098209147088f010ce207d40a681710012386c1c281351bd6067c04e85510df64252004c1371d7e196c35a84c10012194c02982c7011600c46634009826e3afc32d86b5098201a403780090f0a344470d86e309b6138419287f11c3a09147088043059e0e1418040319d32350c6b18031013e17ea09ac4c11d8a3b7c3068135000a156459b413589823b1432d86b5026a2cde0cd8cc692732cdc49c8331065a0ca466b4b37966e334c19b833319b9334e71d833919a52cde59b8e3c801f003c70a4f7788e61252772c2cd1dc93dce0648ba49eb3149c14c4f4988fa1192127c20d049d1f0e79687c29e8b14b45bb4eef9dde2f2a5e6c59117993cce17e8e449e5b304c3684cf18932130a59ec2e907a602bc6314b3799e23932542c3cb09292776588810b11b925ee4ee894712f6099c49349dd950a26a413689dc950b097c1318a8496632cf45988539166d2cf629a8537165d2b0e81e904095372cd459e85331675131624f853909892a4e52380b3116d21262a585108f271e4c54d8a93109210dc5614f2188f2100278ec12302653bbe73f8494835f06bc0a54ecd82160aac75e8649051d3b2611b8ec38afe17021fdc58d0afa16041fd8f1d0b8113fe1ab87d909fd14761ee8ba50802011c18082cd083507f628e81fc9ccf08343904d6b805e0bac839807698f3054437c86791197232c2584aaf98f2161448c427f84fe303a54ac5710e5d2a365468a9505ca2aba695c5b914d133f605680b1114933ee1058d6a99ab335c1b88cd492bb280418d47f9802a006406947db8fb6257405780b30ff1257642680ad12b928ee4c38a3a99f30aac1588a2c99ef0d141e44be3874a2f8a026c04d03ce3b0a61bc2e9186d327614084730192305e201899d8b120f841f18c9c8a03140460b828c92df00fc040495b930e2672490c92112dd078628b895b03c132464ac8b1892df27244b74c8b803a06c20e4c1c909612f162928e669597170c5e2495f85f63d1213bc20f04ee031c11d4957841e09dc5c848c98546057c4c048c18732) (ReplayFast.packedGroup 6 0x20ca138c9a904e22042327c0cd0c9d0c6618c8ace8427084c4f1895f04292ca61f0900685df0bdc17789e3163339847ae4b099cce1caa582ca4b07ea2902581c47b16b52b260648c3c8ecb1d944a3485d8f8e2d843e047658eca29420eac1d5010510ae21583d31ff51f4e3e98ac9088a21724ddc209153d269629a8b2091e7357c07a8cbe91cb239447949238b3226ea136c26d04c6099c4a1426d934a09b44914aed935a29544fb824f106d2b3e2c48420958b17c48544ab78be22aae2f289ac9377166c2ce89ba94b301cc52c4a9f8166306a384c52d0e112a76179821313c52a6e44f87d7004300840484a6393f20c642104a5b84ce09a44164a59815e000252bc5eb153d28fe2f58a70947b098c1338940944b17c44f94a23a056034a0b4c167130105660b48159003d035e05380d6941f0a945664a0b8be23f045b5485b8be21e5a426c85b158a10e442648938b8e224a42dc4450856216a4d1c20f13460fa675783e88ccb080c3324a0388d6176a500c039080d278e06789e293ff423420149f987ca0c043f1423d847a2ef24f1c0c1003d25ce4b9826d14e909de0b282768c9f193c20149af931e3e6a4cbc3dd08e63bba305c60b0b79263e2f285f11459260e23a898e87cf0f9c4cb83e719f2278a1f3c3e70556260c4d744d589aa2d2a3ecc10b07ae1f62230c2091775046e08d84608fb31f64614423d82163f92004d089001105ae0d187c482b70a8c203823d07c60f840b5815b003d27a64f489f906e20dbc68549f99c1a0dd468641f583ea321c1b78375190927a66878e1906e6383a4eec0cd0d2d27267e2865a9127164c449499f832615824cacbe907ed263e2968cea92c72aa4547894912c62a8a26ac62909a925c62c982a5159525ae7d3901092c70ed4720494d9f5a17c42f78a248d83042c63e8b87051d092602186c083f7092434e81fb0962068424b851292932a5c5558aa48c7311bc2664433886618e249ec0c9176924ce2928e86925f0bc479041f599aa320a001c1f500050b0e16182ea91a7385c6e184c11c4123462928708847b22a411e48cd888a02bc32447c385ce12643e148c18b123d72455c46d175d22a62c48406902f205c6b448a58932304a451c4111b85228666f80f31ae5227e2938cea9133205c6b34893853a2f12448c0471fbd222e1eb8cb2910b11ec2044867815e0fd2431c5d1092920fe034806f19fd20a653985f51651207e29a8ac0887f3984203443d887e10f240bc8170826103c71648179c5e104471b43ed8b8a162c1f5c3ed07d6007a3c8c52d0f2120062f28f128fdb29442f58b04871f0e3c5a947dd9cda094a3e9c42b16051efe2078f2e8007024c0014481890211fc54f47098b221c223ddc7fb0fbe02cc3fe47b789ee2fea3d8c41120c11cd674b8f2e8e4703c470e4433881610c45518433107d00167108d951c3a385c0028dc28d9f2cc454d469784ea2f62327c58907c20f8c7ff8b748c930ba47b78f688c7310c442f8a9d08922bc22ffc40d081e35922f9c3951e9a0e4a27fc3d7021613fa278c44b09323b4a271ce770929112e24c8c7484b70f8c5f341ed93de16145cd4119861e16942eb86f70dfe1a5c35b8cf11f260cea051c2a70146112c08c84f111a6028c225889f09e2046412d829f0bb217cc5078b09021607b44e49091159e253405984e30d1a1a44367864d0d860fdc5b78b5905be0dcc0388355168a2ada271c10b14062c620f6c5d903da17fc05584e28bff411458441ed83da2c222f9c5f7023113c605182a7050a04ca08cc25b0c72112c051889f054e046452b88ab14d629940ec8a3f07aa02cc27884ed14c513c624c84f7144a0b9c79683f68233227c153825b0c72112c08c8a5f1152296c0ec8a3d09e229642f984f7144517ce24c80b308760fe61738f2d07f113c608c889f089613b452f41198bfe17cc08c81d909e6290a08cc25b08960a9c14f81bb0be6046427888b509e622ca278c5f301661c8c36a864f1d7a3a1427989f2823317cc12d80a3054e0a7c21d8119181e097432481ed13c613c44f94649912213c4459411984b6112c051889f054e06ec74288b5021619247ec86ed0c9e046212dc0a30546096c3dd82a304b6028c3df425b89e6096a37ac5d90bae2302324d02d151118e627285ff814637522f0c7b11d6a30fa271cba5159d122639a8bbc8897028c6ef43e7930627e212dc0a305461d7a09dc68d05ce3f82051c2a70546028c225813b0be202ac61e8d7b0bd62ba405988dc82770f9c051825b05560834225889f054e0a8c244901d04be08a433b868b02760a3a244c5f10145096e14f844b04b50f9e05183e7089617ac2f889e087cf122427084890b6a0f9c20e44d3991a03d469643e78bb2125420f83c507cd12262258bfa88bb224c76a88cd015a258a225c5cd0ba6176424a86ef0912107213fc01b002e036212dcb17014503a63f68cd704d62072051c5d901d2028a0ecc3dd0b5a107a051c5d90ba6173424a80a303b216b420e86ef068a280418e84dd15a107663cc80a38146176424a889f054e0a8c14f85d30b9a09fc0ec80d5083a1bbc745845d091231fc225810b1ebe134c2da8fe904b6060418e44d38fd60a1c69844898b5a28041a284e50639117640b8443068a278a0ecc28503b107b6085904b1d6204620ecc29f05460a9c44f80a304fe))) (q (q (ReplayFast.packedGroup 6 0x14ee29d8cc5065a330a29dc3311e4d05e609b82d302f114d62f389e0895f12bc708452d834624221d8c3b1157d14a677a832719810b2618782c8895f331c1958e168947226c11f443f90ee236450d864b16190f0676b82f908f214a464c8fd3008210fc251807e857701941e082ba89131be43868c231fce405a238c5350a72274a15dc3530a5a139c83883928023004455b41c585760712215c6f90d9a12bc2b383f6802300447c344059bbe3aac5fa416b88f23dca008cbf500223aac6ef401197ea17c40b58ddf002210140989055159213ac238440597ea17c420284eb0b721794561853c880b17c42dc8bfb0022377c20284eb0b7210ac5fd8131083211c62f285b90f3229d45b58a391da23de417483d506ae1bdc37f8c370db61ae47d28fd6885716e409885ed08e2251c4bd8a43085622cc3d7870088e316e42f2813109ea263c3cc894b158629d45b5844105ce26ea215ca4314e23de451a44059bbe265c0b543f58b8a11c20b5c5f102d509a6775893284c70a045d4416b97ea13ac42d85b917f617940b58a550c120fd20b5cf8f02d6377c64e801082d716e4134816b04c628f43f3893b0c1224d427a856a82d709a4327816b128222b45208405016619fc35e8b0482d709a42ce85b902d640944c785bd0e5631b43cc416b84d217b42dc8d7b093605ac21584f514a110164a088ad120a2902134c5b904d2098c6bd42699bbe16742dc86a9131e09a429d84350b7a1cac33c848901561c84202885a891316e436b42698bda11cc2ce8269091202ac7ae840907a20b7c399448984d211cc2c8859d0e521bf43028a4b128229c421a8fcb091227b2302c49b095e3efc30246fd8b3a1c0434e86810e621bf2394c59d0cee1ca437ecc410b7a10d449d46a98c9e377c2f684730b3a16e437e86a91eba10241e882df0e421cce399885a8e4308246bd46a98eca02ac24d87210d521bfc38082f50c9a1a04620888711be3e8c49b46fd8bda11cc2ce86fd1eba10241e882df04d21ccc3b2c4f514e11cce24d90ac84d311cc2c8820904d23f2c4a346fd8bda16742dc80ab0dfa216c390c49b18460b7c35446fd8e021a0436bcc411af51aa6055847308020f4427a894704121bf4620469f85f222aa202c49b0df21c8461183d10809193e00881311bbd182621a8fb68b4f16e481f456b8bda25ea29ec5e50b7235ec810885a8a7724ec47a900f1495004681b8011089a131e453898e893f11ec3274269841209a224ec4f517f5122e1878f1488331714235889e802317c455580111f0d105e3dd87fb10a100462dc8bfb09d600445fa4269841a24b2008c85b002217c42ce82690b7a1cac37c8d5d07eb13d44c742718bca28e2008cf8f0be20044134c2692105004600887970b3a16f439586f904e10cf63f18dd484e3308c16f87e31bbd06962d883dd14c505ce1018527133100460b989a71662248c0b980111efa17c40d285bd0e561b344188a4f10ce402445841a584ce09a441841738be205ca0bac1a5053505ce2f28a5502e600442dc8bfb0f320f4c275898f188e216a0b9cab70bda05cc27a827082e7139c2f28a551fb616f4394872b0d9a17b400885b902e61e641e983f5015613d453c8833093e219c73389f302ea28545cd816714e105d6152829d113905ce2f6816b07a605cc27a876482e720bc7ce87ee82d713d452141018b26283a008c5b91cf2004455b85e50be209a441b4011802201462dc803589d62fea008cab71662248c2de872b0df2229c4158101131e216c61182df1662248c2de87290dae1cc4354872b0e1a1be42f285ed0bde17c461d8c23203e127401a801114f22a6c47b401196c2126c028883314a21e2429d830f098e05cc008405196c2126c54d805111ea28bc4e1889306aa05ac4f340518a760c3c26384c300a205cc29880111466208a008c0df082e10641ed83d70022122a080c9230b7a1ccc30487290e621aa434f872b0df217c429e82df1846289c4168a4b14de1e0c3c08941061e0cec06f849f02ea14ec2d384c7067a04041ed83d902e6015476d453d924616f441584730e5619e42f888270936402429e856b128622bc5cf882e8ad71cc4354856b128a24d2413ca6f104e25024a2c30f128a130a415c7290dae1cac37c85ef0be216e44a68fb1105629245328c23203e037c18782df1462105c1e88f20914f13d45fa4827893e15aa29ec82712762e7c453453b893e14ec18884c282eb127c29e8174933307740f18e5d133115ae39586790e5215ac2d34a339266270c1e185250ac23a3c3148199001d23de5198893138623dc7fb4a9b88e62a6a31cc31f05ae1002109c589042516a62e286388b37166c2d440d787fa035a5cfc261188524ce1e1893295fb041478e483f80d620fa4e2c3e113890b4e0f382d293ab171c5cf418780a2061a28ec5ad0a39013604c804c8d9314e43644619805a1862426c84d15f909b613689d4893b0b8424e84ae975f13845fd489b808e226a5cdc49b1735299e2f78a6697370f4c82b8ff2970f149c5e64b75802e01f40238fd296b739046fb85511c890d961b2865a968b011c182484385ce0b944214b3189c22fd2177c2ef179525ae4b5898e90ab1104226885492d716e42f885e50f32216c55b8837147211042ce826912d521864c7844d086a21824afc2691cd509c6138826704d2) (ReplayFast.packedGroup 6 0x10be4c4842e8d6713840db4605807a019a07cc211117233246ff80f91a8906de3db81b6880f1bbc203815702ca398229ec011122a004459d8a1d1512397c4f0453b819e419a0dbc1b705b328a4117c5e70bea28b20dbc6b3001e0a74151853b02ae059c0b28797045e15140db84f9181e1d9416c8303059e1ee429e84d085b3003c14e86b30a76059c3cb84f9181e1d940cb83210d9d08be3cb800f0a7608bc0b281670d660a7415185cd0bae164c16c860517f6303c3b281970d9f201c367881c8c0b1ce430282fc8f2f14ec0b3800f046a1acc3d084f918923d7229dcbfb0f5e2fec359879709da003c151853b0dfa007474c87e08a7b1fb42fa85e70a791fb63f6842915a114ee14e8c0f2032032474c853b0f8723942648803061e10dc4508e168f2f2fec3d78e99001e0a743598bfb09da1e8460783fb0eca1e5c19088070f860c62403ce2319920cc471347c38a8a1b3c17384af1c711e5e5fd87970f5f3b0c11d479797f61acc007829d0546175c74c854b0f2e15ec2e047978a2639b4102819e8ecb23a4472828b0f8613221fdc5d707f62f2a2b5c9d10eca18a4572856a8ecb415476546ef915208ea367c3370652332a34dca130346243a302c3030af614622e4c30100261a2425388488ab73d8c2ad8e25065a388a2adc329066638aa16ccbc3063a0b64424453d94aa29d452387c314f914ee0d28d6c801f3bec096800e8a5f2b8456d853915d1130e24c84c3179e12c2296cae10a5a27f2257c4af15b22b5a0fec16703f91466645835c8557284453682ab139513f6253821a899313244e044cd832e24e2264c95b0562261c4f344af95ce2a1c57144a389ee37521d9c3b31a3d124e53d85eb166911a66078320801f003c224c12f1df508e652b8a208423084411c8ad4887f216c7d443b5921a0ece7b385eb11fa01cc51b431986322cac1bfc5f514e90c662f38a3e85df3c5c220828b9372266c15682af130908fe5e88bef165d08e617182e71575084617282e7156106c61d983b4834b14ec07b88f282e73984177400f801e057e27b849c801f112400740ff8bce26a2007c00f04220a52007c00f02be05cc0d2400f801e08e42bf85c1001e08e411f8165042a15fc2c4816702ae03fc0d882fd0eca1b941ad801108423c5c077828a8363003c11f8167135e08e40b282150b06055c07f8efb0b2606c45e280ef10060c645728e271c0e210c40743199062004445c41b182ce26bc077880303622b947138e07101e06241738243101106c618c84f8801f03fc354800f09da059c11b84a309d616242bf84db03fa2114008854508423c5c3678ae51c71003e07f86a90ff23bec2c986fd001e303c27284f31d92170418f8fff031215e42bd846909263a0c0d8854b150a422428c837f087e281c29d8d6c887f200c1f3843f143e110c21b8a3a887f12bc302843e88d31aa418f86fd12720f9c50382430a76201a007c0ff0d523bec2c9800f092640cc2ed84c915ca156c1e584cd06fe00442348f170a760a2a264c593099113467198dd909fa38e2264c6ef1d1610748038b010639003e4d780ff0d5224e40eb8eeb0b92164c27c82050992133c0078165144513362e184cc837f171450140ff9df603fc0af8a9b034b3b245fd40ff9df603fc460823881ff3bec23985930182033c2688401037e14f418089c90e3a0b34167809101fe06942978011135e1f6478b853b086e03dc34d8e028a77359c66780f31c0d06965658a8481ff06c44e48473181e069468889af030613e456580111e2e15ac29d87af01ef03dc07f8c928ad738d4667832f1c5914f654e8b6489a3162459441bf85e214f2007c9af033e13e473684d10f2e003c40188e30ad606fa18cc57f06312116377831e82e7057c27081729063006c25380d304722acc2bf821b05aa2b3a407c86f14b6203a417c46d105b0d84232481d999e0cac71647e983622e0428c818315de067a3f0c2051f5d1f6643a87e110be219440e886f108a1f643f4481386b6007a398c1b10e611b0658889e10d822ba2218cb0715822cb45748b3d11b90a2e3f0843110ca204c429828b10391b0646e86c114390d761ae88f8898b14cc4d2447f92b23244262847f160d1b5e3f182cd13f117262e585c50b92170c04890930dad20ae6b08e0504963702413cb03088e189a325c86d05ce214221fc64b19ce10fa411c5c51e951e5e411879706560cd471548239c4a33241978e228ff7230c42447ef8b8612945aa47e58fca242422187e888932ffc22441b5836a052a3ddc3c712c50ed65548a8f076a2a8a3d7c7e910ea204c422881d185e21923cbcccb064e3332399c51f0f1110ce29d87328863217c432848510f910be2198431085d1e2623c83968f031e046e180f51ab11e0607f80f31ab51d9617e8303059e147c00d84a70a2e06c40698ab28e6f07f434487368e67385c7948cc68e63152c28947298ae2144a390cca71b5a0cbc6d346fd808e0c0a375cd911a0a07046d9464f8c9e32c2121c6eb0486416c6b14243848e090c6b346eb97aa372a21fc43f15c51b5e1cc83668d53006c00b80d28c9f37341958dce8c9732d467484fd19c518160798d6f1ae515ae0798c95066a0cac6b842c987ae0b22294c3e10801112674c823e801f003c29486eb198910be2b58449085e217a2b5c869086e2bc229ec213200d)) (q (ReplayFast.packedGroup 6 0x1a5c055860b0bca17c41774245848a0b7457546838002182404689570b723d9c42d85e50be21e6481d8a39119a20da305c5b910b617942f887992076192451c4609811a16e4453898f10b617942f887991cf2182452a45dd8b7217942f88ed11cf20d5c51c459d831216722d1ceab1ba9167610790008b0f224c6ea455b9cc20fea27ec30100261a2427e408d8002023409d851583120942046c08d0ab600044c085d9041e04ec4f8862b17422fd428a80cf018213d428c817f0872157c24a81328a2b02342ad8001041e04ec4f88ba117ea145427a83f88a2b09a4099408d80020234107813b1721144e28d83630a29142e5d083df105e142c4f1408d800204ec5d08513019e083c4c085d917ea161c00e817f04a615f404684008b0f000409d8ba10a260304067857113022fd42ec862b1cc214f600f8f090435144e2ad8001041e04ec4f8862b17422fd428d86a906c22d1429e80390a260c8c27a8939131d14f609d8001174218ac10789f10ab60d84354898117ea146c2c3853d06c6155428a453d8bb214f2289c5552072144a2c3c00102762e8410789f10ab6034c4c085d9211114662b88519003d156e09d862b17ea00045d089810bb209dc05d851b06c21ca42aa853d892a377a1b0ce6d04a10a062b882810afa11941b0801f0a1705fc12844ab803e0d8454a4439a09e067a1fdc6e71d710fb606080cf0b26007c12c853a86b70d6c255824485df20dc2228a46851f029c5bd428382ae0fac4168ffe85030fb4127c17f04ad08ce2e6801f0bae0bc43fb807f0f1108362f68a24827709d400040af87863c0a000c50b09d600042fc800f05063c5c2f8800f0bf200041418f1711d2142c27085e5050202bc51c84f5135e0b941fd40af935a17e44fb844d000223a4285855b001e0a0c78b801109c2239424c883b0b860a0412e859307862f1411980af14c23ab416f84f507f626ba057cf17100602bc3cc8c3d05de13242de83d7161102be22283d51e3100062ad85f90a16003c140828302760834000852708322a6c27a859d0bd6161c8118ae88003083409d850b0ab617e400782810506097421c8a1d10fa2cb44f08915000211dc2ce89710a4a243429e8b3b15821a3434786850d5e093c3e28c29160e0d545758b108003003c14189e1050221f42fc8a1d04ba2374000890d0a7a2cec346868f0d0a1abc12787c5160e0d541478aeb1da100060078281050621f446e891513c217e450e850b04ba164c28d85a3158201cc1478ed1037e08cc00080af176a1e62000c08500010a3e76680ab051d168e28d85c310fa23744f0825d0b260f0c23a8bc504660a3c768835f0be50a3e766810b015e0a3c3cc868d187a1a141278b068b3b177408044398bd604ea106c5f10277156c2fc850b001e0a041418439106a29cc4d589f5041a16743eb8419153613d40d08a5f148a26bc1468443027516762ad850b0b46170c28d81010b39168e0078283087229cc47e89ab0bf227d41068a890a162a0424d81a30a0214e42708a7a8b3b10e40078283116a29cc2fc89f513560a0441a850b0ab609742e1851b09c229ec24c859d1da2168c3468685049e415452945a393ea2a244d58a73106a422c0d09055155e294c51b824f0d061be422584f5135d16761068a890b460974085828f0d1a1a14369824f07aa294c3cc8bcd046630f221cc55b0bf2142c00782810506097400885c30a3604042f28a75135a167445b89f7106e138453e86b30d1a0a3c0858ed120aa295457684390c151ace4d6859d106e1cb435d86850b7a3be4576844505be16de3f1879885570aac4c589a08b0f1b0443e456b979a37522adc00f05063752285c00f05062fea226c9f7041a26b2218c2e918d63da2177cf17100610e426442498fa62402118c87d0862245210ac81f157906de44785f282870f0c74388050be5003e007812f0ddd03e600e84fc801f06dc27a81b709e6050c0db84eb05de03e400782a3054a175c6ea83c3042a180c01e88051d1908560db823109d60bbc6ea83c3001e0a7415186b3028626bc22680f90bae092474682cf060600540b2823b0b1215fc2c3856b12321fa20a1c1b709e603e40db823109d60bbc17d89c50d66003c2ec85cd0bae164c6ea8c3d078616dc4ce82150b1608ec0a184ab133e142c379839485df06dc27a80f9046206dc00785d909d6305c17e40f9836e13d40db84eb09e60bbc11886b3036e003c14e82a3054a26bc6ea844d01f20f0c4e18bc30ab503e64d7844d01f2180c4d7819703361ce47138d131b2e37b40e187e481f326bc22686cf17860c7400e84fd002203e239cc9af12d60842226c28b11d20b9c1fd42ef8462003c2ec8408846306dc27a81b709e6003c15282ef036e13ac1fc800f036e1acc17784eb1baa08c42e6844d1d561c72226c0c1008e164c4cb85b704b2007a1fdc8e51e2e200c4748ef9107611344af8ab687f31aa437e42ef836e13d40db84f31d32003c14e81b709d626bc15283fb0d5202ac35982ef135e0c7436742ef91ca0a2c17788e909320fe21fdc6ef001e0fec14e82a5036e13d427580cf05461ce40088f1700ce1f8c1348bc7034a1f6239cc1b709ea3a6435986ef0fc6003c1fd829d0bb206dc27a89af019e030411885cd0b261ce420086cf07c20c7239cc5b7135e15c42c583e1063a1f0a377cde1036d) (ReplayFast.packedGroup 6 0x4ec00788c9041e021c15281690186277434b80ab130205340ab813f093a0bc405480bb048a375205dc3ed1f5102a617e8ae505e23774296824f1ede08fa046c087054a04ec046800f0b3a2602046c087054a04ec01f808d0152003c1078169018626046f087b705fa0f1c3c98321099a094c3dd40a9810e0a9409d859308ee2b2c007820f051e2602046c49f010f17e404384f7093a021e09d800f1b6a04ec043800f041e2e42043c03f01fa04ec00788c9011a09dc0438231046e0bc405d80a9029a055c09f823b028a0fac50c414585e21e5412c898c815302ec04680a9007e08c409d800f01fa08dc4648277041e088c4c0826304aa05140b885d90bae13e40558087048215f4232835520e2086c2a6817b03220ebc17882fd01d609cc297842b0e0a124c73c8f6503e6074a131c13b04a2003a05dc08d015202ec09d800f119203f413b826302ae2fec60084aa85030c3c2614263811a02a405d813b001e03f413b820f0b2626042ec8280815300fc09d800f119203f40468231046e0bc413b80871d722e842ec814d02ae02a409f823b07d6119211dc35520e2086c11f86f70d32124c1da8e788153003c5d081571d72176413b820f05060fac054423784ee1714107859302ce05a413180bb103208dc4c84231927a03f2046c03f0276003c464808d15ca08ec17e82f104620b7453b83b285bb023409d800f119200fc11d823105e20bf45728ba11f220eca11dc08d01fa04ec007820f02ce05a411d8ea71031023607e808d1391086e55d88d5121e2bdc58f824f154a01cc1878d0683a71b74556408d81fa04ec00788c902ce02340b4836505e620620b9c1d3143103f607e84f7093a03f607e813b181e04ec00780fd12ae00fc13c817305fa0bc410d813b001e232407e85b5041e1f741ad8a770d520da416e421b8276003c46480fd02e609e41ad803f17f6255c3fc86a90436125c17880ab1ece1e647688f6507aa10c4631890e86b704ec0078ba10b3a03f213cc4ed006905ce09d800f212203f609d800f04f200fc0b980fd0276003c4648361015600d424e835a84e7384c66d8d2104e61954476435b9f520d9c3cc83e91f6a26520b9c361019e0d6c0ab83fb02e637521fdc03f01fa0d6c0b38fa90276003c464814d06ce0fb611f86f70d320fa62498e791da23d941ab83b59f0624343e2435b97f613d401f813b001e0d845fd84eb13021764064835b06ce0ed423f842f1c850ed609d800f06c22fec1ad89810bb20ed40bf853a876b0d8406480cf0276003c4c080670bb2177424a43679f523d941728f9a86b7375409d800f1302173401f80fd11920d845fd84eb0e3a176410780c907da165416f87d91d3212542ee8171034a0d6c7b384931cf23b447b283571f2a01cc364891486c304ec007827901fa04ec00788c91742059c01f8bfb046a13d409f8f9105fa0bc41b382dc85e308444a442dd9cf23b447b283571a360ed46ed423582760fec00740fd81fa13dc24e80fd827603f428a800e81fb04ec00788c901fa08d4046803f13020bc400b803906c209e418e82fd05ba144c2aa89391f350bc609d800f04f204ec00789810bb2175c464823501fa0bc41f480bb06c21ca42038dd4897b155449c44078aaa12521f4c00f11921fe4354903904370d8c10d42f18276003c464808d09f10b762ec8a8514d103f609d800f11922e8401f808d046a083c1298f9101fa065c08440fd81fa17ac118428f97f6094e2d78b92846b08d427a813b001e164c107828f019e03042b882530b5e2fea147c2350276003c5d0815702ca13dc7308f5d1ba908d609d800f0b86083c2c9828f0182033c2b882dd0a3613cc12982f1046a15aa129c5c304a6162c0bf8e6085e304ec00789810bb2232404682dd051e033c06085710afa0bc429e435b909e2cb2178c71d08010b7614780cf0276003c0608571119202342e1820f0b260b740ab8e6105e2162a16ec00f041e23244c085d705ba095c178c5af09f10b760bf8730851f04ec00788c9011a3ae45d085d70bb2055c0b2840709fa172211bc57d0afe15ec11b85d70bb212f42328fd10d11096611f86ff0ece1af47548b12849f1a6c59240fd81fa20d20fec1ab174505ae1748e6281fb23f445a8a3714b22912069c49907aa10c201fc03f1192000201fc051007d02360b38275174207f402384ef0c56023406480bb1fa20d8439b408d841e059c13a8ba102d207f427784a109d6175c4f88ea70a161fea01fcbf509c202340008bf502760b74304803f02d641ac27a85b5041e034c06780c101fa413c127801d04662e4c4c0424f803e3ffc0bf85dc81fb034c06080cf08f241ac07e82f100fe3ff207ec5b5041e093c00f40d3938a0fa201fc2dd17ea3aac000860917ea0b74292820f027616e401f80c313e213d47378197104d00fe3048bf505ba149404680010276182c27a803f0b26172c2ec89a2807f16d41078593007e3ae45d083e90b9a0594425825901f900fe35487f907f20d6c1478fd3007e034a1f4c5931d722e842e683e91ffd182e3048957000118265fa82dd0c1211e43d58dde87f726741fd42338b26033c06082328bbb157c0cf42ef88ea050e27a807f02850b76046800102760b748358bf50b72375442d85e50be239e450584731f0a28e451682e51f2a0d5432d85dc85bb023400086830186))))) (q (q (q (ReplayFast.packedGroup 6 0x41c418f82d708c9095e12e8ed917f508fe031823f09e63ea211fc06304ba3b6441442338bca25ca10bc537164d07261e186f4829724240598880823317ac579408b9112022a074c8891389032e23d80cb1122421a031c0630b5e1eca031c063047e03a45fd84e109ea00041338fe304b22f041738d7b0bd63be441a86ff08863bb2074d09101d2018c000823f04d2375423985911fc616840a5826717f63f2c139811904b614e46bd8151050213d45e04119800211cc2c88fcb04d2146c56582a104de09dc000826704e612647f187f3023201cc6bd81f90391052e12e821681d3375411f8063175e00041348267093203a47f1823317f6052c131848507ae35ec2f584f5041620d45e084370ad9052e000825b17f63f8c29c85a5093203a423985910b8a0f7c0a581a31fde35ec13a870e8467000413482670b4a03a4119826307ae2fec27a8bc104ae1fcc13bc3c31eed095e12b84f0846700047f1826708e616441ef8bfb159609dc08c82330fe509de000820316fa0aa208cc00109ea2f0422582e50bd6046421b883484af082c6bd414b84e613d467085271782052c4b683c304ad09d6105867a84670d7c1198f49055109ce47e8fb311c103a607489f484d3259c42f826b14a5099e4388a7b04d625da131c96910ca09ac52f425b92f221d41358a8084b3214c522826b12c1095e244870484a72794529424f8c523d5c1cb41c982a2072211fc12f047d06c60d88b1507622aa2043c087166908fe7718dd48477165c7b641699d562fea095d09d058501ee03d812a80c700040b4812f1bbd012e03d816100c60bdc065804a843b11cc000881b05ea1a1c67287910576096a0dbcddf025a04d20b9c1b718b504d609a85e50b720004561413580022fd42dc8dd502e60874008851f0b8616e423a8233047608fc41d81350e12028c27a898f048a14c476885e50be229f42268a5509320b22122c3c31e9d08fe1e1851f0a863d3a11dc29f035a3f2c2bb8e9a84670f0c23a851f06be08cc1ca81d1155d05ce2f284e102e508ce237835f0b5215d4232421d8002087207ec2e701f908762f885a70bca1c94003814d0b722adc5fd8209177608362708a7c83ab1c7483741af843a06ba003c051000e216a0abc0a30551001e11d8ddf0bca001c119823f0b7601440ea85b917f613d40ab85b917f617c44c784e114aa29f422586ff0d6e0cec1d78f7683ab1f8c0ea820c847f17c42f280070b7216ec5d780010b721e6453e849902e2192211ac2e907ed083636b8c64800f08ec0008006823b3ee408e4007800e16e42f281350b22360c2f88bfb1baa2dac2398fcb11fe282c0ab8f231dfa3fb405586ff03421ae47ae8bb51f02161476883550e5e0d5c73c41578b720b9424e898e826b17942f88156800f17c4119820d1b0608d42dc85e513ee2a0c1058c5911fe2fec29384f5047e263c2709091000e0b9453e8a55026a3c7c24542358be217944fb88b7148e2a0c7bc8c45209508362f885c3041a148411a823f8bca16e45fd8dd5179a13d410180a309c2263c78f8a5514fa0b9408c844a846b17940abc5b9148e2fec0ab84f50882263a106c5e5055208fc10685b91296082c5d78234841b170c2f7820d13d6146c5e6423f8bca252c47f8a4702e20ba479142339bbe08cc5fa4237a0be24ec133891c846716e4000903f046e08ca11dc5e51f3d08de27085e5002219940008172846b29f485288fe82e716e42f88ab71af629f40b988fe846717947cf84f5131e13840008d83107608cc2f8820b14fa112c278870107a21a045de80ab1eba2a4a119c5b904632c5c4fb421b8002360a107c40313fe100400980d0835f12a40d741f38816166a0f7c4a706b907861f0892e83ab0d0463241d380021c1a0c4c18912a500262368009176906de1958c5082e70544230414b88e60f7c0a58172836b311477e41a785d212d20bdc00102d105c6549894a82d316e480a41578b7235ec3cc815716d5059e32d8bc7059e0d92095c47b019604aa0b2c34b0929055e059856315be16f20a5c88906c905160d388ec828713241f3830f11c904fe09b82d31d7d04a62658ea3025104ee42a8a99088a210207ec44107e5033e158810b03dd031e0d581e08187162c0a58e608183129426a40bb946e2a041ab8a5e808301040ea408d80e60d5c633400f8d3e0f02000c00109ca2ebc000c0011b6a003a01fc7df0bea1f52007cbfb001e161c007803f00022fec6ea8525054a26041078275020206242bc8256807f00fc5fd80011192003c046816702ca375429282ee811b030401f8bfb0002260401a8dd50002232400784f5011a031c05d40c1807e003c5fd8001119209d475c8ba109d605946ea80bb8bb214940a1408d87f209a201fc00f007e055c0b2808d0182204c046803f02ca02ec00088c917f6003c23c852501860f0c03f81b70731030e0648132811b000401f8275011900fe05d800111922fec00784f508f2083c13a8ba11302030406780c90b9a00fc2bd8e99018603f4292854d02f60f0c09940fd8a4a177476085f30d120e62061c17f036902ee00088c917f6003c27a8275046a030406780c90a32055c0bf84390abe02a67bb8132811b055c0b2855a810f375c556403f841e003c468825702fe08ca007c00f2026021a007c087054a04ec007820f1302094c2c9803f011a) (q (ReplayFast.packedGroup 6 0xcc438a80231b820e2468240c580022312047c08f005e011c37284b717d62fb481584cf1cf5023e01780470dca0b3417f8e99011e07c46c88dc306da32b401384eb09b60f3c5e18dc51b823954247815a811f0b340ac402f815600ec1f7808f1b82370c017824d1b7a356417a8365195a026c1ba82cd074220f406480c5129e22ec1d5844f0dbe194431a86131e5e008c83e879d022d0eae205831a8743023c6e0812b1b850dd61b28cad011e37046e1802f049a36f417a83ef1b7604ac01d891b0c2e198c3098651089e0a0c20583aa86cb00bc74c42f586720d9a126c24d07ba370c0478dc1065a0c2401784210b5a2532126cdc3011e3704196802f076a08e2017cdc3011e370401782f51b762f1c1268dbd076a0d92126c03b069232b448d86170cc604ac1418dbf20e23a8c265836d1b8e0e84126436585ea36ec1928dc3011e37041f7803b06ea36f41a48cad06ca246a1bac2f51b760c946e1808f1b820fbc01d80e106ea1ac217ac3251b86023c6e083ef05ea0d3c1a08cad1b7a0ecc1e0c3b50076008c1b2c3750c2500be1928dc3011e37041f7803b08160f741b28dbd005e2dcc7f88f47078100be04783651b7a206c20583251b8637041f7803b12de34140178dbb069e0f06656871506eb1944227812b891e3712017c0e1005e0dd4095436590360c946e083ef00760d241a08cad1b762f1c7f8802912363a8c4b7860f1b7e27a43238364875718a46df40f192360dbc1628ee10c1d023e078808f07910e6620e8238811f0e646dd83ab1b7e0b1407883ef00760c946e1808f018a25bc682802f06e60bac35286590d56185c0118cad068e36f41ddc7b11ab1023e1cc83ab1b7e023c5e383ba811f0c946dd82c507de00ec2058989011e3414017837305d61a9432c86ab0c2e41840118dbd068e32b21d5c3ab1b850eee01d88471b890eae07883c9079a0e645e382db1d4610046de83ab076b10446ac43ab811e34146de83251b7600ec1a88555195a371c01183ab0c1a1aac763439986960e621d9c6451a090ec63d28452873303c41e443679d3232b2078c0f11b7a0d9c17a8e7d09c20f3a0e1c1c302890d9e0f08f2107ba285a1b2c2c505d50c7e198831e86c33cbc6bf40f19b8600ec078838905ea0df46828dbf1d320d76656835b9ab20cee1988411063f109401140f19b8600ec6dd8dc51afe356420787350dc500ee18f803b1b8203ac0788d3706a2413a10ec0d501a2029c200403b86b60cec01d80eb04a20c7c7478b470c0613dc10e84ef000208d406a8d3686b70cec0758132867700ec0908d3701e335640788dc2863f1e04656403b807636ec07587811e8e32b217bc097077601da03cccad00b70ce46e1403b9a0a025c075837500760c9419383351b7a32b40cb80670336364400b8db7038601e47aa861f1b8e19cc0f58c768077341401d8cad06ea00bc04b82ef00b61c0c30b86631de100ee682833b002e00ec6c88375063e066c6db80790c42198c29f8dc71eaa0bda19dcd0501d6019c18fc34905ef370c3628dbc85df0e7c6e242dd86ea35aa16bc00101a90a061cd8dbe82b70ce438140cd88f603340ad42358c8206dc669422b9e2e06dc4744225968e04c474740d39d56125423b80d3000e13d47bb84bb05f907d603187e681a713cc069814d09ea125423584771eee3aac0fa84ad05e235ec11288bf156a2ac41ea80b307ee1b54340812f0fe608b2112cd7b1eee3aac27a81f5095a0bc4069814d092a11dc11289031ecd0896112822b046a159c7b884b284572a5c14087010d0208b41158063041226da140cbef08962b842a18ada844b1b4436a869d0d021afa0facd7b1eee034c0a684f5092a11ac23b8eab09d60bc446a8b0b15aa0f5405983f70daa1a04116822b00c608244e7414b85022262069c4eb0aae13d47558f7705fa125423584770bb2175427984e105e2034c11281f51b420b5c49c8b471d32078c752814b1a9d0b5e7bb8eab09ea0bc417e849508ee3d5413f8d4f025e334a112c4f309c2034c17882fd1bea089425e8f5504fe353478982bd1c4908966fa8d9f168e3a640ce81e31a3a35341128e0e83eb3aac7bb849508ee11ac27a85d509e6138406982f105fa176419c832d03ea37cc49c8d9d168e3a640ce81e31a32352c70582258386089447041f5892a13d423b8eab1eaa005c04084950baa13d47aa801708d63aac7518f7705e20bf42ec81e305ae07d4650901b15750b5e27a812f00cd034e4a88aa5151e22f454b8aa1154e02cc06942d38ffa097c419423780c608dc4b389bf04be294a06fc0df1ae60c9419042c9800235ea161c01520f50ae606a8fdd08ba350a0a5c14b11c107de0fb83ad0572178c2a042bb8e42329419c832d194505b609182a8827721843f1813a82bb05b40ae801e856320542f4880c854b079c79540039b7232fc7008d0900063822146c0630fd509b6031826c838b054447741a382a2082c0d18bef1fea1bdc380868b0cda0714146428f89960c82141c39b06de0932140c5ff102d09de47a85f5121509d61f38269104109ce2e3809106aa18040a1864281f703ec137c437099109a642b80fb89a603ec0788c9284cf36f41d48dc484c7105c22e85370fb5096e0338f471401095e53985eb12e62cb211fcaf90bce2bd2031c25709d608fc031885a847f08fc275825684b3) (ReplayFast.packedGroup 6 0x1241e4832500b21834355834b1b8636ec3718cf71b79012600d8d37004a00ec1b6838106fa34146dd833700ea017a015c48d1b86006c69b8cad004a00ec02b860d0c261aac328802b1b760cdc1f886e3089e36f4205893e80571a54011ccad0046364401d854f0abe0f0c2aa8db71b8e02640f582b30c2a19cc32e81ff1a0a06ec60540238976012400d834b0056008c17e402b803634dc1b683891a0a00ac03ac1151afd00ae049801b1a6e009401d856480471c7458c400d803634dc006809f1ab1003600681171b82006c69b802b0076370c095805300ee32b402f802308be0db430781bb0c5e02dc05a83ef044605bc102807482df12ec0b74077801a04ac00d803d00ee0d0c0acc6291786025c785814789b61b9204bc2cf1e763a8a03bcdc1001a370c0958053003634dc015803b1b7a01dc05b86330cd23714206848f089d01de03b836d001a00f409582cf07de1cea03bcdc11b7a0e740068dc30256014c04b801b1a6e00ac01d80770c3a18843188663016e0ee4213834f0731014e19680531b7904ae6e1800d1b82025c00d8d37005600ec6df837100ee187431086310cc602dc0958cad028e0cb421d8dbd1d12066c0f88db70aa2371a0a3c01b1a6e00ac6e08dc31b7e0dc404b80770c42198c1cd815a82570ce402f400d9b8236ec00683331b8500366e08dbb0076006c69b8dc309221874318809707e21c4400682dc822f370404b801b1a6e00ac01d8dc3022e36ec19983f109220b7430e800d19b1045e6e1854f1b82025c00d8d370056045c6df8371073601dc310866302560ef208bc117059a370c2a78dc1003634dc015803b00a63714247839f05ee0efc1b68cad1d4600f41a18f3a822f006c69b802b083a37046de839d1b860cb42a7803b1b8a10342478239077e0d3c6564075995a364401d80751b6d01e61c28b5300363cdc00d807900860e1416784ef060901e61c28b531e6e2efa029c3250c522f0c167801b00a601e41c18ba5007a3c6a03cc32500a60df403c4053978618a47519055076e014c17e8dc109b2014426b81b081c70b3c01e834d1e79036622b8e76818b006c69b80a1075200ec206848708ae39dc6dd80a78dc61ab4388402f86da0dc417f80431a0900a616683410635002e48d800b0505006e6ac80c51b76370c01d80d91afe006c0178cad0052093430686350f7e3712017c0d9005e03140538bcb05ad006e05380a50036045c6de8beb17da0c9474940d9822e36f40628dbb1b86038c017814706660cdc6e08cad0072000406c84730fc610041f08a16828f37146bf8dc301c600bc246803b081e1efc31f8e950cd2184c22783ef04fe038c017803b17da008c6828ec112de260c5e44117861235641338dc3018a36ec194803b08220bd439e40c5805e031423a846b028e36f408b88c31b7d051e01780c508ea0ffc1668341208d045e07180c507fe09fc07180c5071e34146e1803b06b503166e180e3007603146de81171b82414468281471b7e0d7408b8dc1069a3a620a3c1171b8203146de8dc3028e32b419881171b82051c65682cf06fa038c8288d05018a36f401d80230c2619440ac83ef0696411a0accdc3005e123401d90771ab1051e167837d1cee0d348238fc509d618f208bc0c51b7a370c071803b065a045c0ac86c70c22051c6df82811a0a008c13fc27f19590a061c2896e82b303146de811702b2370c196839d008e038c017848d00760bbc656809b05020ee4682836d00460c1430986510976001c1da845485df031408b82d781c609fe08182d682b3038c000827e828f370c1968ef70775045e1f78dbd1b860cb420e8147195a026c08b8dc3065a0a041e08d04828f36f46e1832d076a036e1a78238818b03141b08cac818b0564682831f059a011c071803b17d62fb406d8dc120ea39f42d880c507fa0bbc1b689ef028a06ec0e986eb1d22051c00f42ef867e39f40238ee509ae0f2a06dc1591a0a0b34177836d06e236fc751834101b60c6a177c03b1b860ce401186170cc6024c017848d05de0ee20accdc301c600ec8288dc106c232b404d833902b20a021b0c3431d310a0607190511b8225bc6e1802f091a026c19c8280863f0b341a080a7014a2fac5f68e92822f045c3634313866e370a140c36d070a0a041dc40e3825a00ba03cc0791b81023e6e381eb1b6d017e0118093122100be804831300be00bc1c0896e805f038c656802f05ae019404740e381c636ec047805f068a36f41928d050076008c30686ab1b861b8c6e243139b7e017c0478325007635641a28dc31b7a104483082f58d623a541b0424d995a00ec02e40e380be0d2c047405f80be3712064c6ab0c6a0c4c00680e280bf35646e08dc3011e0324656824d00bd03266e1840f1b82123c0648dbb011e00ec1a18103083a216202fc3250076017a126c03b0c6a1efc6bf405f8136183402f41598de21b1a064cd7f1b8a370c6e08d59081e023c01d87bf01923a546de861312360d246564117995a00ec37840c98e6a0382047c08f1b76370c0648e99195a0cdc4a640c99b8a303c6e1808f1b763a646568d59066e103c11c408f811e36f40648dc31b8a103411c833106cd0326205808f1b7a370c74c8cad022e032474a815882b704ac1dc4159807635fc7978d58822f023c6de802f0076411c1678dbf063e0eca064c6130076))) (q (ReplayFast.packedGroup 6 0x36e401826f07cd0326472814b09a22bea063c29f031103164d7822b008502ee2ec816481732bfc2f58a4c816f175c2e68299015102d62eb85cd053204cc05a85d70b9a0a64099807d016e41447bb40b78bae173414c85d919d6025a05ac96f16a60b1a057cac5086a131a053cc3b12f1028600e8f510365003e17c800f03da011404b409f80020a1a04ece47082635d204bc21d0811023e2798d6c8103110c4be407f89921b3c11c407b80c6044203cc2a700f501de29280ae80eb018c56140418b32010202fc2d5056a1b8202dc521018d0166031892080af02c432440538fa21d6427987fe80a311d47a2404f809e0e941d68e4a809f39241d38e528063004405d8031120e0d5c4bc825f13b1012673c8f6506ae3b42021ce071c020cc465f40418b3e1694583403b91e2245415688fc806f03ac01440338002249a017cd7301e63a6466f402b923a24ac242891e80530004146402585a62042011c06312f5006e2fa89de801b277c4eb853313b5002e0058041001a0d046dd400d803634dc6e183f1007600cc656802b1b7e01040058025064a03c41a28dc0801700cc656800d1b760c4c005800d1b7600cc00d8d370076370c5d383f1021220e2005c02300163712011c00d1b7600cc1898cac8017006c69b8033195a0094126802b1b7e002c0068dbb058a18343518be31afd002e0058dc100820c6c00b800d1b7600ac6df8beb17da0db41b980531a09002e0158dbf001a36ec0198cad00760cd448d800b0c1a1a8c1ac84811b89003602082cd075600dc014800d004637040158dbf008207c46e383a7059a00cc656803b1b860ce46e2848f151620f40248eb7005d00de0198cad0046370404d802b1b7e01040f88dc7074e006c69b802500760db46e1833900b2185c331815a8053008c6e08033195a016c11c400d808200a4011801b1a6e00dc0068d04806f006c61e803708ea01045f58bed00860e4437282d117da01fc0518cf2806f008c6e0804103e2371c166802b1b7e006c18d892515d630f4607802f05fa014409484d7042a2afa011c033006e0f2401183ca806f0db46ac8bed17d600dc6828033195a024c00d8d37004a00ec81a8d7f0c6e045430d40378712010c0294033808200cc1a182cd1ab20eac00d8d37013e00ac6df80371b820e6c037803b03e2066c6e38db703d6027415b4033803634dc6dd8033005636fc16280371b820dbc6e183f106660bac352863500be356201bc041068e006c01b90751cfa00f40a38f0b187a0f2201bcd5900ae006c69b8dc31b760fc4020834700562fac5f681971b22013c6828037168e180c1c5800120fe062c0e8829f02ae0c6c1478dc503de317c2078ac6809f006c69b809f009e00ac6df82c5006601bc03a85fb0c6e017a03ac02b1b7e0b141b9801b1a6e0fc4019807705da027c01d814f017201d43164077803634dc35280758c6a017e37d8dc480af00ac020834717d62fb402b8131079239cc23e85251e860e5a02bc01b110a34dc6e18dbb07e201041a3803b00ce20e400b831d09ca136c0eb8853088e192c2f3813a809300ac6df801b1a6e00ec012809b001601646dd86170cc60ee41b6837116a63412020c041005636fc6de80490c6e0b045bc8dc508b235fa024cdbd1ab2006c02f8d368083006c69b8d59013e00ac6df8dbd074600ec1b680491b760dcc682805718c201046e24057803634dc04f802b1b7e0e8c01d8b470226370c19484110e22032431640499ab201d46e0836d1b7a01dc6828079195a012404a8056809301e46568dc308220d3400d8d37013e00ac6df83a300de00ec15b8049079501e60158dbf00760cec6e140779ab201d46e0836d005636fc6de83a3003634dc01d8beb17da01dc6db8079195a009404c8dc30662104402c80c90c1901e68288125024e0d34112871f078d01de828804303be0b4203ac36d005636fc1b8836f1a0a36ec5a981131afe006c69b809f005636fc03a86371dba043c22c8dc480eb006c69b8dbd00bf00ec451903480a7014c1e4808118122b32029c38d19de020a024c55f0aaa023a020cf3f082618fc35a873c8057006c03a8d05005600dc02080491b760e141a180968093014c0898d7f1b8a006c69b80a11b8600ec38880490c59014e03a8d05005600dc6e28dc3003634dc01d808107020e146e08dbb0666123c1f88053089e103c6ac4053803634dc02486de808301d4682802b006e37146e1801b1a6e36f4206804101020db41c083851b8236ec070909d10d501066e28dc31b7a1034015801b1a6e35fc05080751a0a00ec08980a71b7601e40718dc100a6036a015cdc51afe01d46828dc306aa2fac5f68cad005601dc04c8dc11b6e0e0402f80411b7a0cc405a8113024e0494062855d213d02d6206801b1a6e00ec82880071b760fc41d886e280ef32b404d802a80eb0d5403a80771b8901d66e1801b1a6e00ec05a82d5016e36ec1f880751cea102c6ac8d7f0a461c5c79740b780360d0c01e8158816b006c05a8dbb01c601d205acdbd1b86356400d8d371b8a1bec74b86e280eb006c69b800d80ea003203bccad012600aa02fcbeb17da0d141c08ea305aa18a43f883c9169e06fc16880a30109015e0cd8db68057370c6df801b1a6e32b4012803b0056370419c80590c1a012631a86fb1ab100ae6e1801b1a6e32b4012803b0056) (q (ReplayFast.packedGroup 6 0x10643a787ca80bf025c048805f012e1dd414f822301320de40448f8880bf025c047874b012e02d404c858d06f202dc05d846d0f7a2ed4055805f0ed60a8c4c1902902cd017e035805f0bc2018c3b740bb812e01ac03487a9017e1a443268b6f017502fe04b8293017700043b540b78bee02d6047806b00d21d1400080b4812f3d4c04b852101321634047837900d601a42f587450efe11ac5bb8ceb0ee202d63ae82930d2219345b7811d0ef1025e04b80a58bd61e1a04bc0970e9e029405a80bb1ea602da05dc06b00da1dcc148878a816f01ac03680b705221dfc20c875c816f1d6c20c87a2816b029404b82930bd61dc2052c74f00de01b434786af16c2141c3c2809909b613743e0409f86f21dc43bb877f0526260c3ae40978bd60a7c04c83790e9e1e2c38c846b012d02663c685eb0f9d023e096808e812f3d4c3bf408f9ea6023a049cb5905d22ee2048cf530f79023e3bf85eb0f7901e62fa84f30ed101de27984ed0f81017e5ca829280b3179c53c401f87c60f7c1f0804d00f2007a01bc5b9000217bc02c403384ba00cc1308037181e099427984f709ca0b6402f893b086e0c3c06f405f8066098401b84e504ca250a019c0370066017c13580631359017e279826b00c603fa02dc5251e1d00ce03180eb0052245c27985f5006500fe2c880a300be1f8c61e83e5007e14ac67682f309d6016c2e184a100ee029458090550ff501de295815d03fa007a02dc473007e028c67687e320aa3f340488cf2807f00fc7559055011e016c750841c80b700fc0f0905507ca30f43f1909101460f742c885c300ee16c425287ef00b640ac4ea8213044101de03b84f8811f00fc05180910e1100fe01f8077067a3f0c6ea8bfb014602445c3407f8466095a02fc07f187a017c6ea407f814611ec2c8902900fe023c03b8eb71d32017c848809f002221e478b81a480ff0f7474e80bf0146032c03f82cd084215fc7e7408f9eb20f742e285790b863b2c048405f80ee0f742c885ad0842023c2c1805f0121023e23d808a80b70504254805a8117028c384807719e6147203bc4f700ee028c2518b8717f5013600e8521095206ac026407f803e087c0d440779036170c2e285cb00ed01f62e28369012101de1ee84011f9a0242026c3630a2d010e29085c3053100fe61e8dd48073089c3e4402f8132079c74f82a4805b2e5c5cc85da8057402c0f98b06803306d433740098642393a001c5d70b9a0a6409985d9014633ac01f802f0012010c74c80030072006427582f9150900662ec85cd0bae33ac14c80a3007e00e402380d100320a7c32d8f7720a220fc444859106020db41e18895039e072c03b8b4b1b6a060c01584c9005a372c65783311b9100b603e804d005a36641988c9e809b34541988c80805b00b403f804f1bde332c6b280f5009901fe30c8331196d01f66cd8df11a2e1864716402b829623a4472880301b60c3c06f8da71a46337c6c58e4f009e373c015814f0126283203bc54b0a1a16ac81540398bae173414c8f770bb233ac5e580390b0a2eb4542400980863a642ec85cd0bae33ac14c80a3026600fc017829f092a002482e8e771796025c2be80450b820664272827d031e01fc0a583e711ca200c06d830f0c9e037c6d38d230fea37e2021c5d70b9a0a642ec80a319d600fc01785d70b9a0a640998f5d0b0a0b1c5da80031eee39dc28884e50aaa152a01fc08b063500be2eb85cd053204cc2ec8ceb005e2fec01f89c30786034c122403f8bae173414c81331eee00bc5fd85550bae173414c84eb0006176467585110b0a083a01cc09700fa1cca017c0350146175c2e682990266000c01c850f03a200fc0d5802f00520a7c021818f00ee060406240778bae173414c81330bb233ac27c8183048a33d410740438146175c2e682990266000c28781d1007e072c0cf809f011e13e403b8fc50085023e2d980c08087000c28785d70b9a0a6409985d919d601dc16d820e807f17642eb825b03223d1c2be83df05b6030449984f8807302dc01785d70b9a0a64099829f0a12417473b81db1796066c0c68f4101c500be01485d70b9a0a6409985d919d62ffc0b08195005e142473b8096805f10cc4d740038006175c2e68299026600bc7ae83e107c60432017c03900061bcc2eb85cd053204cc2ec8ceb0146011404b80b70c4641d401f85d70b9a0a642ec8ceb008a034404b888906d6058c00981c9053e073c051854917f613946da813d032a010c16c802f01b60694047403f8bae173414c85d919d601140b280968073175c2e682990a1204ca001c3b7016e00fc05a85d70b9a0a64099829f0bb233ac04b82c70802005401c8b750372001c0ed80bb079615240638f4109ee3bcc0cc80291e2e000a05dc29f0372080c0ed403f816a175c2e68299053e04cc05b80bb018e00fc2758eab04061c744d9403f853e39dc05d85d70b9a0a642ec80a320ea188c6758591079603a417c82fb01c2038c27280c9033216fc0ed81b90292035c13a80f1007e200c26488e5061e35cc66f80ed1aa100fe1348c11007d03c613a80fb1ad903262a484e5053e028c0cf85c1039615f47ae804305b200bc06d80f71ad900be12180c9005e052c0d2880a805f200c264830f005d010e00183e70992239406d904c8007010c00140e38052027c06240e184a20864504827d09f1) (ReplayFast.packedGroup 6 0x1dc59c856f0b1a164c2ba8b6d16862da420f840f00fe1e6c5a08105046e2d5a041c4f5167101fe2c68591087a0f14572407780fe2da403f8c69167201ac00b8b390b9e1584041807f0ade15d419a807718a1020e59c807f16d2005c2e7856109ea0a3c75980b680ff2ce42e8856f0b1a16442ba8495083e13d43ca407783e2106a035c4f5016d00c643d80b115cd009e81b88b8804702dc2c880b50ea500762c7858d068a01da00bc18d003a005c013858f0b1a155c27c401d803a06640cd84e116ae2d34031858d0b26008c2f68535003a091c5a14017831a066c00b801d004e3f1c2c785730b1a173c018807f0a2218a405d84f900d602fa03fc01d01c606645ab4031802e00740138fc70b1a124c19080ba802f007400b80271f8e17442b7858d0b9e12fc0c98199031a066c2708b57013203045b88b49169a18a409b8ec516c6194c32f80e716a2038c018824f039a028418d4031803a009c2c7858d0b220bf41788b5c803b066401380b700fe0cdc00e85d11f8e173c018824f111a18a4041839304060f3c097802c810700740138fc70b9e18a42e88031049e2234463839280ff007401385d11f8e173c018824f111a18a41c983210332138461583cf025e0322018cfc7004e007431485d10b1e15cc2c685910b9e164c17e8193033206341478c070a22020c6268c2b00c600cc03f84bf04b200c2041c58f0b22009c17e80b7003a301c851833518d101fe6278bdb17e2315404d8e70803b009c0cc801d185a032403f855f0f3e04bc0be407f803a009c06d80b6803b009c05b832f066231a401380b706560cc41978199002e07e42c7858d0b22164c2af879f0a620f2c1b6801d028a017403f802303ea154c5d9871a80bb30ac1c48b7e805b16340148c32803b164c07580330059005e0c981bb118e06ec00e805d0336005c0418199004e02dc49c8f4d02420422041c0271f8e16342c880c915ca06646194017804e3f1c2e885cf0c5222341c98083002e0c6a02ec027016e3f1c2e8858f0b22173c5c4805d17060bf41278395170a0b3c1978303007a2cfa02ec027016e0cd40cd8b3e803b06ec02e88c701a2009c05b819b01be00745b38b5d06662da200ec027016e3f1c2b985cf1e4a18a414785110366007418d40df80e2009c05b8fc70ba2163c2c885cf05fa093c5af80db98ae0ce462d40d1804e02dc068832f0662231c63440d180e2231c1848027016e17442c785910b9e06640cd8b5716ce0c9c5ae82fd072a0b3c37e83031682005407281b3061e143c035879e80bb17440138fc70b9e01c42c7859100ba0bf412780d101c2097406480db0ba2009c7e385cf0b1e164417e824f01be009c2a4879e81bf009c05b8fc70b1a164c11b830f00d5036e013858f0b220bf40f786fd060600f4084405d80e2009c7e385d10b9e017406d824f01be034206dc0271f8e163c2b9858d0b22173c17880db01a218a428b80e101c7018c00840e181c207040cc8bfc81c306645eb40df80ba036e01380b7065230340e08bde81a32f740e08c0480bb2f6c0e08c02804f035c06880eb064a0664032818d03262d5c0058bd7026e009c02e860d1dbe309c0bb8baa81af13d42c9858d0046179c03a40d382060222068c0c91f8e16342c8819b033213d45ab8c3301a209242f688b881a303d45d5402d9f8e17442b785770aea095461a8467005a04b4065c58d1bbe11fa064c593006616340bd88b8805b17442c785d30b1a16442e7859301aa00b2062c0c50a7214cc59540c79636131458e40c5842e2c8a016c235005902fe0cc8b570abe13d461880b7067230ca05dcb4d16be13045b840b7935e08bc2798a28816b11044be40af8982002a01cc5ef007102967b58ad0813f018c04f85f1047602bc2de409f8be217940529091013e291a052cbf500c617942f885bd0b32083204fc441098d02662b9858f0ce9017e02f8186812f017c312409380be17f2044c089186502461048f74811f2cdc730408b9da213cc58740898f362e5a03cc80102e101de26584f880df1614397406d80fe0b9c0fa406b80021384279826c80d30c34188823880bf017c2f8805f0bca1e3a02fc05f013213cc048405f80d2017c2fa875509e60262034c09900de01ac2fa807900ee01a4036874d05963e5a03cc07909e61db203cc4f31dc61cfa035c06f000201ac04c806900da00cc05685f5038e01da037c00100f20262035c08f00d600043a1406b811e1d14035805f011e1d0404c806900da13ac26e87470f0a1d340a884990ec101ae2fa874880bf017c047806b00de01a404487b50e96022c3d483d50235022e04c8f5301121ef4047874b00be1ed41bc806b00de01a4239808b0f5a0f5c08d40899ea602242f5877e8113022427585eb01231d3c3c5408980be025c0488f53013e02942f5806b00de01a43c180930111029604c858d00d601bc03484630dd21a9c052902908e617ac3c18bb10ef10296035806f08c61bb434982a3053e17ac3ae82930ee1027e290809906f201ac03785eb0eee31c414f80a3013e1dec34886c308c50246035806f01221c4c36180a516b2118c2f5808981320de43bc80890ef5029602f80978bd61df2048c09900de01b404880a50a06141c42e84dd0f09024627580910f0e17d43e3409180de01b42838756811311cc045405f812e024404b805f0ed6)))) (q (q (ReplayFast.packedGroup 6 0x12b403580131cf22fbc37f86b900e200b42d180e9000e0ddc1d7807f0f321f8c01f8c3d0dae03c474c8f8105763d9c5f981d480ff01ac00b8bef0dfe1ae41bb83af0936319c35e8dd51f7603fc08a8faa80e3004c6ea8eab1baa2bac1aa846b00d6005c73c8bef0dfe1ae45c780e8802701ac6ea9055002501ae6ea849d016e0b7c17385b68027005c0388799096a3754380866d1d56375401f80f10b86146c5e683e508e61f8c24e84ad01d2138c4fc801301f22a5414e806b034235ec7bf8f6680e300b428d80171baa00046bd807101663d9c065806b096a1c043408f0d162e0332038cf711f76008625986d50ad23dea00bcdd5093a02dc25680210b862fec28d810101e2028c01f8017013601fc3cc8f67005a039c16480b31f76138436888a501ed00865fd8e79029a375424e80b7020203c429380a3013600b410181dd03c6068403880fd01d2008403f41098262009a080c1510591037e1ab80de81ff0f540b540fd89360d5c61282e5060d03ee04785e9018d012627080f6800f001c024402b800e00aa01dc007007503de0038492810f001c04340f3800e28aa078c007201903b6003825281d3001c7b240e7800e0842072c0071e2d038e003900481c3001c3e640db800e114206bc0071409033600389f4818f001c53540c5800e28da053c007126102860038928813f001c47e4099800e2452047c0071511016e0038ac0809b001c583404b800e27ea022c0071325010e003897e8073001c45a403791ba001e5fa84eb000d007e06280c680230f7c016400790b6016c0038063006e0384008400780b616e4202809900721624026809f0e561be433c801f000e053425a84b105be15a40258043011e39840228227058e1d7a025c04d013e1cac37c8405003e001c0a684b10ad219e40008227014d007e026809f0e561be404c8039080a016c00f804b187612d416f80cd01b6029a025c14d01c6013404f872b0e1a1be404c803907be00b42c485850b0215f406b805b0936407c61280b70342012c730817f0141038e01c809900b6038c2938405003e29fa071c05b0072160414c809881b73c442f880ab058e299a026c0990072101402d8011003e04d2021cbc7009900e60db8099080a00e4003847b00b60a9c04f872b0df202bc02185271eb2425c7a54043813229fc6958763184500e60a680db00b60264021814d013204d404f872b0df212d416f8bcb026a027c39586f9096215a433c80010071036e0008011013e1cac37c867901b5026602d80990022377c070c017026902665fa85b90f32027c39586f9013205340d380d78be210141384099813e1cac36684f5016e026406b802c8133016c2028007054e026206fc3b70059016e5fa80df1dfe000402d80e100c631e46c140e180b616e40088ddf0262170c28d80290202360c63c8efe80b712b4395809f00b5037e06f821b02a23bfa06fc001026a027c39586790df2018c2dc84b10ad2089c6bd40db9196029a06bc0fd0149034e17180b681a310a405b40cb844604c414640c98bd601d204cc5270131030e0118dd48183054411640bf92720d4c05b40bb8bea02d605d80b509e6294205dd0a914a502d62f38a54802f005c7ad40af802e40a2050c0170185026e00b81be8133005c1fa408b802e074a044c01719c1020600b895c80ff005c5e24077802e2b2a036c01718f501ae00b82a080cb005c7e54061802e176a02ec46f0059016e0db885a80a30b94035403d85ce02da016ced1011613cc52e4023802e014200ec1511f923c3200bc077002e0194064802d003a15bc2c685910aea06741a484e7032230e46168421015e213200bc061003a01dc00b858f0b22173c011856100b6022401e86e50131016e050806d016d008e05080b70046020404d4023814202dc011806d0111008e03b819700ba163c2c882fd005a007400b85d30b9e078c03f802300b6026203fc0b7005a007403b80170b1a16445f28bdd01320644270805b17a602d403f4089811200b403b879b02062e72050c08901a601da044c07701923a64044402d814200b405b80770132067404080ba814300b405b801d18e6005c60f81eb176e01dc2e7854f0ac2065c5ef819d032230cc5fb8f611e0219c432e8b8b00ba0282016c077033a01940164099803a01dc2b7858d013102ee61980a180da314204cc1910131007600e8061833a01da02ec58f0b22428200ec05d0b1a164c00e8591019207d403b8061016e163c2b7857501421b9421082370852316c5db841318dd028602e801d016e026e03680771d32026a02ec0d7003b017400e80770ade16342c88575069230cc0508421087902860328076810301dc2c785912135007605b801d186202042c7858d09f2132c616832d18650176431801d80ee0d4403b8081002e30542c7858d016e0f2c0cb801d09f22f5c6168191097e002c0bc805d065230ca040c555186230cc05080811859028603b81f1069230ac041c333016d0206196806a80ff13042494077967217442c7856f0b2215d403b807f010602dc04080a1083602ec17e837d0786119406540bb82e60cdc1988c4a8143020c59c8fc709c20c82040cc6f002e308404180b700fe01dc59c858f0b220cdc1988c5318ba0bf41c4815506da0f0c5c68be10102070a04dcc510f362e72036c58f0b1a16442c9806c80ff) (q (ReplayFast.packedGroup 6 0x2d40738e4d203200e4720803d0149010e60780068083057c0038c0f016a0344052803f9eee3bea006c00d08e226f2005c00709ee001c272800b0642001c142803e80770a14003401f803e00f4257400b9c3a38540888cc50322065c6c9882b1c3a0444662819b1bd2002c01f82a50cae3a5401d81031ac235042088bf8807f387401f8e15022203f466286051c1d00fe003801d08d100ee0008033007633146b080f51c3900ee0038001006603ac27b904f1ac21c8c6a04039802e04a480c8638806f004c3d340358b82001a016c0191e4602b444b402b8172271c24189d6805301740164027804e00a4665810f1c5900a607e8113199d009e7138cc90222388a010ccbf1c0e04440878e01203237fa00ec4e5000d005e00384731521003e001800e802713cc003400f800e11cc0078bcb017e160473487190795003e2398001015e004c0078cf305e601f2009c0070002004c2e0801709ca09f41394017800e11cc38c87091509004e239857d0af21c241074007806a12746ea8017009a0124010812917f6001c00980e500c60074013820310462e1c15e84e1064200a40928de6804f00845fd801d08e601dc014812f004d00a60758002803b001c00980e500c609040218017005600045fd854f004211cc0268049087e00ec0a8802909f601dc1548131004e03e427080f7006e010400e8c790e0200fc36c868119f6089c0fb84148053001c009803b002e39e42f580070026010c00b804d087e016c118803f0345004e0008d7b002600e40988029002e013421f80e90bd600fc022807119f501165fd80130042012418a8f588073001c01c4013800e000400b8d7b162e000400b80c9000e00045fd802108e6005c026843f01d217ac01f80130552026403b81a31cf1004e00b8bfb0bd6038421f804d01d200fc010812901da082c00984fb09c203dc644849919f63be4856814f02a61bdc38083db07b21a2c35080930e4e19840f282be80272fec293843f009a03a401f8f67004204a4076820b1cf2126c7fa814d008a14c427080df00250116101850109fe068400881db12de2d4c31d4039962e005a003c0011af6005c064843f0072001c804804d1ece03a4039803f00de06847f64039800e03c200bcbfb0002005c028843f009a031403a8007093a00fc01c80cd0ea2082c0228027015a08a433e869d09c20192022c0750072023c0288007009a03341058021025202d424e85e9018e11cc03c8f5d080202ac7e1804507ae121411e4079893a01d401c8051000e03340478021025202d4024857d0b0216240088081090a042c4458d8704f6039200bc05100ea001c000801680eb1274010805101f604c4013804d018a023c09480b5009203e45fd82a7004211ec2d0808900ee01fc3038e7880a34024000843f009a031404f803900e61d440a88bfb00a201d40d08f7f0cce19ac35d86b9038a2fbc093837a80eb013421f80c51baa027c3a88021007201cc5fd8051010a0544024812900de018c09c80751cf22e0427a83211a06075468c4075809a10fc010808d02420242037c021087e2fec0288151009a01bc73c808d02423e62037c02100a205445c080f70932046c63380ab06aa01bc7ae404d82d23752015c0210252013415680d6802f005c0154041809210fc010812901ee010426140659df203da01bc037087d00ae03180a70056033200bc0210252000411b807500c60a24072807900ca121403d8017111501e66ea8021002200a45e58f5d017a011405189ff0d122fec03c837d092901e627a871c80932fec010812900f202d427a804880f32fec01081290bd613d4270808680e3026421f8151026d01260738048808700040218751055a029a032c3d70086029c7c680a1090a033a022c0a3005900de5e880f680432fec010809b000235ec3cc85eb008a13ac03a86d5087e1a040328b17000e40240788037018101966ea807101da3aec8258c1d004d008604d8001014a023c3a88021019a01c407683d30b4213ac21f80450d961b6c34590590932126c07b8e790a86156426f8b8106aa03cc0d08f350e4e032c2ef8f32808b375403880ed008a3aa40328f6680430294003812b016a0f4c04f80010ea2026c275843f2012054403c8f7100420fda04dc79909d610fc27a803c80cb10b4084404581660402015c25f0089001e5fd80071baa026c032400797f60a7c14b81a1052a081c7678035087e04ec73c849b0b8e375400380c3170e00ac07180e906ae141209dc29f035a0a5a09bc001008504ae5fd8071800e01c2094c1d9025213ac095413589720182095c1d917f504a6003843e80f700e412f807a824f03dc1aa85591cf1049613d802682030f4c1fb4037808602cc01b408d893603c408080e9011a3d9a090c0ab023b004405184028237030462281c4816f0c2c05b4117864e02da08ac32d016d044e19580b682230cc405b405580aa02da087c337016d043617080b681ff110c05b40fd865202da07cc437016d039e18780b6805b119401640cb86be00b2051c46d0059026e235802c80ff17140164003800602da012c06300660092038c4eb087d01ae71c8e271b36372c18b8e2c809702dc264814305163ce4474401d8096255400e8546807f0b9405b401784160824022401381ee13ac21f80b70dba0ebc7a7400797f6005c6ea849d016e) (ReplayFast.packedGroup 5 0x9a002c0050c09011600e8059029500b607380f919bd005600a802c8087005408d4019802a006201fc015183500ee00a8a9e800b041c0024035833a0012019c015045900a60ca8004804b0414002400380060be417980250b8601f2012c003000e0be40128123002e04d2012c005020a0f2c0544003807e00140128e99025200041fe8047020a02ac00b82df003a0e241be83870052108c022806100062bf43d581990116152c0c7802b001600dc01980f91ad900ce00a80b904ee046c11f402b809e02dc03480b8804b001400083fd020a005c107803f025a0f22005c0090046009422c8d751bf637446928e330016025410040259b02363c6c28d7d027e3402011cdaf1aee37f471b8d2711d6374a004c0091c8d00860cc8004803f063c002401584ba0012006c5e714f9002600484591b150016224804302be007400980010642003400a801f0a961e4c02480050306090c15880331c3e234c015401f802a003400e815f064209e402680350afe12542ec8475052a0bf40314015807e00360af801d002600041e783cb037a00d42be85790afe15ec00f800d0802100c1c3863d00a221240b68123058605d2006c01d02be004c026854b201200040068015057200cc6b64015904a287c15780a501fe0344405400da012057c009804d003a0c840a580150a96007c01a857f04f20004102829b1cba00343118c9b20de067a006c01d0172057c0098027032e003200ac01302be0f3c096815f0026013400e83210002005200fc15f00260f3c01a8579009a0f2c00e8321000233bc036802300a2000c00ac54b01aa007c0c881970029007e00080ef00a6200c0a58021016a097c405401582be09e400e80130c0a012c0a580b9001b01ac50f800d1c6203f4714400d800203541318537004a34fa005c09d1cad00160328015017e019c0cb8279033a064400281af00ba010c0254005817e067400581910026066c0008545003e00340028b5b1c8a38f46e684c113a629e412f8974801b151408a8e0b1be638fc2a884af01a200ec00680b504be259200fc545022e020c00f8e5080c7012c02ec05d1c5a38d408b8e2680bb017471580fd1c49017604181151c45016e02d805d00c632f2032c2791935018e0898df880bb03f40878cba80b732e46f981111bed016600b812906461c2c294400789d2001a028cc71000d013676c8006809336d400340458b7e001a020c4d9000d006e2f58b328017001c020801b0002002c12f84f30f4d006e00380410016018c02284f3003501162f58041800e13940038c0f008a057c0208013016a0c8472680e700b10116003815f008229f42768a750086))) (q (q (ReplayFast.packedGroup 4 0xe405f800b015604a422480130002001400782c31dd60f2c013829b0a9606cc28f873306aa35b40948001006a007401c8bcb00220f44010805b0052007c0098279002e008c00a803702a2002200ac87f002a220a011c8d7002a233a004c009006619f401185e311b622dc0fd88d68047368c65481131b51005e0f48001006a007401c8c97005200141448037002e002401986770cfe1b6c326845b023e0eb42f18095030a025a00bc01304f20c640a889128007007401c80030017005c2018589000a3f3c005401581f21214011400b802e102416f811d003a00e40948449009200a400f8021002609e401a8001004a003c24a8f4d0c7a152c015800b1ada03e413b823f0176005401b4025889204ca002c049000900266558dab022236c2002c005091a3bea002c15f003a001401c81290286239426480091d3200940018803003e00a413c80f9005a01544748d731c7a369c6e7824b01ba043402f4009800a0aac022801d007204a40a184730992047420480d9001203e42248802808b00147bb82aa800b01140af8047003a0fbc23980391eee009c08e840901b201340028269009501367198e3708b23622025c0db0dbe18d402581111c5e359437d8d468097334464986fb1919009e00e80390006009a023c129008a046405a40279d32) (ReplayFast.packedGroup 3 0x2c401e8649008626c4473806d01aa34f469a8c8f005e34e2004c003000a003c01a800b0c4e004c0af8279006e08240088009014a29c401e8019007623ec03688b2801308242f58b2b001202c400ac03d007d0046001803704120014007800b0026057c13c801115a62ae405880d3007d00460018005001e002c00980370932004405280571469004600180370026057c0078a8d0412002c22485eb15ce00c401f400580260012007c5e70016004c0af8037001e09e41bf400f8006029401e8ef90dfe1af477480048017004c0af800901fe0012004c003014900162248d6c8007057c77d812d00062f2c2c48035003a)) (q (ReplayFast.packedGroup 2 0x6c53c40098006010400285f50019000e00e800b000a00242f580028013012400585eb089200dc0028b2113ae0024439400380062b72005c01d00160014006400b800a004c00e8a78801302c407f82090029001600182790092112401b815f002600d4010801f0052002c313800f000a00244e689b50932) (ReplayFast.packedGroup 0 0xaf8001000a000c00380410012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23130 : (runProg 6 (evenMask 217) (s23130,get4 s23130 0) p23130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h96 h108 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s23130 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4798 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1207 u20 20),Z5551,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2183 u108 108),(R Z6460 u95 95),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3325,(R Z7734 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4935,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u84 Z1434 84),(R Z5648 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R Z6722 u95 95),Z2404,Z2404⟩,Z3570⟩,⟨⟨(R Z571 u16 16),Z5248,(R Z571 u16 16),(R Z571 u16 16)⟩,⟨Z1761,Z5812,Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6928 u77 77) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3783⟩,⟨⟨(R u84 Z952 84),(R Z5418 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,(R Z6068 u95 95),Z1954,Z1954⟩,⟨(R u121 Z2959 121),(R (R Z7328 u77 77) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4445 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4826 u96 96),Z35,Z35⟩,⟨Z1282,(R Z5589 u96 96),Z1282,Z1282⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6522 u111 111),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3380,(R Z7765 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R Z4978 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1536 126),Z5685,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),Z6798,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩,⟨⟨(R u80 Z689 80),Z5320,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5856 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 Z2807 126),Z7015,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3835⟩,⟨⟨Z1023,(R Z5436 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z6172 u75 75) u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z7542 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4848 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,(R Z5611 u96 96),Z1341,Z1341⟩,⟨Z2256,(R Z6580 u95 95),Z2256,Z2256⟩,⟨Z3437,(R Z7808 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z476,Z5013,Z476,Z476⟩,⟨Z1659,(R Z5752 u127 127),Z1659,Z1659⟩,⟨Z2632,Z6840,Z2632,Z2632⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z5346 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1847 116),Z5958,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2849,Z7132,Z2849,Z2849⟩,Z4055⟩,⟨⟨Z1082,(R Z5480 u127 127),Z1082,Z1082⟩,⟨Z2067,(R Z6248 u77 77),Z2067,Z2067⟩,⟨(R (R Z3120 u108 108) u128 128),Z7592,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,Z4683⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4875 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1397,(R (R Z5631 u96 96) u127 127),Z1397,Z1397⟩,⟨(R (R Z2320 u46 46) u61 61),Z6652,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R Z514 u15 15),Z5206,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1715,Z5784,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6869,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3729⟩,⟨⟨(R u84 Z902 84),Z5380,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1914,Z6004,Z1914,Z1914⟩,⟨(R Z2928 u128 128),(R Z7252 u75 75),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4275⟩,⟨⟨Z1127,(R Z5508 u127 127),Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z6390 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3221 64),(R Z7675 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u108 108),Z6472,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3337,(R Z7740 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z302 7),Z4944,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1447,(R (R Z5652 u96 96) u127 127),Z1447,Z1447⟩,⟨(R Z2424 u15 15),(R Z6731 u75 75),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3586⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5275,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨Z2755,(R Z6992 u95 95),Z2755,Z2755⟩,Z3789⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5423,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R (R (R Z7366 u77 77) u95 95) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4457 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4830 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5595 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2244,(R Z6536 u95 95),Z2244,Z2244⟩,⟨Z3386,(R Z7775 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R Z4983 u96 96),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R Z1547 u96 96),Z5705,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2551 121),(R Z6803 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩,⟨⟨Z696,Z5325,Z696,Z696⟩,⟨Z1820,Z5860,Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R Z7033 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3858⟩,⟨⟨Z1054,(R Z5440 u96 96),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z6192 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7549 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1355,(R Z5618 u96 96),Z1355,Z1355⟩,⟨Z2260,(R Z6600 u95 95),Z2260,Z2260⟩,⟨Z3451,(R Z7820 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z482,Z5018,Z482,Z482⟩,⟨(R u1 Z1677 1),Z5758,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2642 116),(R Z6848 u95 95),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3696⟩,⟨⟨(R u65 Z856 65),(R Z5350 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1854 116),Z5974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R Z7141 u95 95) u108 108),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,Z4111⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5492,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6272 u77 77),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3197 126),(R Z7598 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4715⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4887,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1404,(R Z5635 u96 96),Z1404,Z1404⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6674 u108 108),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,Z3531⟩,⟨⟨(R Z519 u15 15),(R Z5221 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1729,(R Z5788 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2703 116),(R Z6880 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3738⟩,⟨⟨(R u84 Z906 84),Z5395,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1922 u69 69),(R Z6014 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),(R (R (R Z7262 u75 75) u95 95) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4303⟩,⟨⟨(R u7 Z1137 7),(R Z5513 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6404,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7692,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1268 121),(R Z5571 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6484 u111 111),Z2198,Z2198⟩,⟨Z3353,(R Z7744 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4950,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5663,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),(R Z6754 u75 75),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3595⟩,⟨⟨(R Z625 u15 15),(R Z5309 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1782,(R Z5837 u127 127),Z1782,Z1782⟩,⟨Z2766,(R Z6997 u108 108),Z2766,Z2766⟩,Z3806⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5427,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1969,Z6100,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7491,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4471⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4834 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1320,(R Z5601 u96 96),Z1320,Z1320⟩,⟨Z2248,Z6550,Z2248,Z2248⟩,⟨Z3415,(R Z7781 u95 95),Z3415,Z3415⟩⟩,⟨⟨Z456,(R Z4987 u96 96),Z456,Z456⟩,⟨Z1566,Z5715,Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6814 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R u80 Z797 80),Z5338,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1827,Z5866,Z1827,Z1827⟩,⟨Z2825,(R Z7058 u77 77),Z2825,Z2825⟩,Z3862⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5461,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2041,(R Z6208 u75 75),Z2041,Z2041⟩,⟨(R u121 Z3058 121),(R Z7563 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4865,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z5622 u96 96),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2265,(R Z6614 u108 108),Z2265,Z2265⟩,⟨Z3498,(R Z7829 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z487,(R Z5035 u127 127),Z487,Z487⟩,⟨(R u65 Z1694 65),(R Z5773 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2649 116),(R (R Z6853 u95 95) u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3712⟩,⟨⟨Z882,Z5361,Z882,Z882⟩,⟨(R u116 Z1863 116),Z5982,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2888,(R Z7154 u108 108),Z2888,Z2888⟩,Z4227⟩,⟨⟨Z1110,(R Z5498 u127 127),Z1110,Z1110⟩,⟨Z2083,(R Z6292 u77 77),Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z7619 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4735⟩⟩,⟨⟨⟨Z247,Z4896,Z247,Z247⟩,⟨Z1413,(R Z5640 u96 96),Z1413,Z1413⟩,⟨(R u126 Z2384 126),(R (R Z6692 u108 108) u111 111),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨Z550,Z5233,Z550,Z550⟩,⟨Z1743,Z5800,Z1743,Z1743⟩,⟨(R u116 Z2709 116),Z6888,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3756⟩,⟨⟨Z917,(R Z5402 u127 127),Z917,Z917⟩,⟨Z1928,Z6026,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z7273 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4371 u96 96)⟩,⟨⟨(R u7 Z1145 7),(R Z5517 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6418,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7701 u95 95) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),Z5582,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2214,Z6508,Z2214,Z2214⟩,⟨Z3372,Z7754,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),Z4964,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1498 u77 77),(R Z5671 u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u57 Z2509 57),(R (R Z6760 u75 75) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5316,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1805,(R Z5852 u127 127),Z1805,Z1805⟩,⟨Z2771,Z7009,Z2771,Z2771⟩,Z3825⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5432 u96 96),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1976,Z6132,Z1976,Z1976⟩,⟨(R u57 Z3020 57),(R Z7532 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1337,(R (R Z5607 u96 96) u127 127),Z1337,Z1337⟩,⟨Z2252,Z6566,Z2252,Z2252⟩,⟨Z3425,(R (R Z7793 u95 95) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z464,Z4992,Z464,Z464⟩,⟨(R Z1579 u15 15),Z5740,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u116 Z2598 116),Z6831,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3658⟩,⟨⟨(R u1 Z817 1),(R Z5342 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z5870 u127 127),Z1836,Z1836⟩,⟨Z2836,(R Z7103 u108 108),Z2836,Z2836⟩,Z3868⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5472 u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2052,(R (R Z6224 u75 75) u111 111),Z2052,Z2052⟩,⟨Z3071,(R Z7588 u95 95),Z3071,Z3071⟩,Z4659⟩⟩,⟨⟨⟨Z163,Z4869,Z163,Z163⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5626 u96 96),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2310,Z6636,Z2310,Z2310⟩,⟨Z3505,(R Z7839 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z491,(R Z5053 u127 127),Z491,Z491⟩,⟨(R u65 Z1701 65),Z5780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2694 116),(R Z6859 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3718⟩,⟨⟨(R u84 Z894 84),Z5375,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,Z5992,Z1893,Z1893⟩,⟨Z2914,(R Z7217 u75 75),Z2914,Z2914⟩,(R Z4251 u127 127)⟩,⟨⟨Z1119,Z5504,Z1119,Z1119⟩,⟨(R u57 Z2097 57),(R Z6368 u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),(R (R Z7656 u95 95) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4745⟩⟩,⟨⟨⟨Z270,Z4901,Z270,Z270⟩,⟨Z1424,(R Z5644 u96 96),Z1424,Z1424⟩,⟨(R u126 Z2391 126),Z6713,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨Z560,(R Z5243 u96 96),Z560,Z560⟩,⟨Z1755,(R Z5806 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2713 116),(R Z6892 u95 95),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3776⟩,⟨⟨(R Z940 u20 20),(R Z5414 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6048,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R (R Z7289 u75 75) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4431 u96 96)⟩,⟨⟨Z1182,(R Z5531 u127 127),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6440 u111 111),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,(R Z7714 u108 108),Z3318,Z3318⟩,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1221 84),Z5555,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2185 u108 108),Z6462,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3326,(R Z7735 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4936 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u84 Z1435 84),(R (R Z5649 u96 96) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,Z6723,Z2407,Z2407⟩,Z3574⟩,⟨⟨(R u80 Z583 80),Z5256,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1762,Z5814,Z1762,Z1762⟩,⟨(R (R Z2743 u54 54) u61 61),Z6952,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3784⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5419,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1955,Z6070,Z1955,Z1955⟩,⟨(R u121 Z2960 121),(R Z7337 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4827 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,(R Z5590 u96 96),Z1288,Z1288⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z6524 u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨Z3382,(R Z7769 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z4979 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1544 126),Z5691,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),Z6799,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u80 Z690 80),Z5322,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5857,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2809 126),(R Z7018 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3837⟩,⟨⟨Z1032,(R Z5437 u96 96),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z6178 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z7543 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4849,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1346,(R Z5614 u96 96),Z1346,Z1346⟩,⟨Z2257,(R Z6584 u95 95),Z2257,Z2257⟩,⟨Z3443,(R (R Z7812 u108 108) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z478,Z5015,Z478,Z478⟩,⟨(R u1 Z1663 1),Z5754,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z6841,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z5347 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z5962 u75 75),Z1848,Z1848⟩,⟨Z2852,(R Z7133 u108 108),Z2852,Z2852⟩,Z4059⟩,⟨⟨Z1088,Z5486,Z1088,Z1088⟩,⟨Z2070,(R Z6252 u77 77),Z2070,Z2070⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7593 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4876,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1398,(R Z5632 u96 96),Z1398,Z1398⟩,⟨(R Z2321 u61 61),(R Z6660 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3524⟩,⟨⟨(R Z515 u15 15),Z5208,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1723,(R Z5785 u127 127),Z1723,Z1723⟩,⟨(R u116 Z2700 116),(R Z6870 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3732⟩,⟨⟨(R u84 Z903 84),(R Z5381 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6006,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),(R (R Z7253 u75 75) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4283⟩,⟨⟨Z1128,(R Z5509 u96 96),Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z6392 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R (R Z7682 u108 108) u111 111),Z3231,Z3231⟩,(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1242 57),(R Z5565 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6476,Z2189,Z2189⟩,⟨Z3339,Z7741,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z305 7),Z4946,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1461,Z5656,Z1461,Z1461⟩,⟨(R Z2425 u15 15),Z6738,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3589⟩,⟨⟨Z609,Z5282,Z609,Z609⟩,⟨Z1770,Z5826,Z1770,Z1770⟩,⟨Z2757,Z6993,Z2757,Z2757⟩,Z3801⟩,⟨⟨(R u84 Z1002 84),Z5424,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1965,(R Z6086 u108 108),Z1965,Z1965⟩,⟨(R u121 Z2964 121),(R (R Z7379 u77 77) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4831 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5596 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2245,Z6538,Z2245,Z2245⟩,⟨Z3388,(R Z7777 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4984 u96 96),Z440,Z440⟩,⟨Z1554,(R Z5706 u127 127),Z1554,Z1554⟩,⟨Z2556,Z6805,Z2556,Z2556⟩,Z3642⟩,⟨⟨(R Z703 u77 77),(R Z5326 u127 127),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z1822,(R Z5861 u127 127),Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z7043 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3859⟩,⟨⟨Z1056,(R Z5441 u96 96),Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R Z6194 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7551,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4607⟩⟩,⟨⟨⟨Z87,Z4862,Z87,Z87⟩,⟨Z1358,(R Z5619 u96 96),Z1358,Z1358⟩,⟨Z2261,Z6602,Z2261,Z2261⟩,⟨Z3454,Z7822,Z3454,Z3454⟩⟩,⟨⟨Z484,Z5019,Z484,Z484⟩,⟨(R u1 Z1678 1),Z5759,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2645 116),(R Z6849 u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3707⟩,⟨⟨Z859,(R (R Z5351 u96 96) u127 127),Z859,Z859⟩,⟨(R u116 Z1856 116),Z5976,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7145,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4119 u127 127)⟩,⟨⟨Z1104,(R Z5493 u127 127),Z1104,Z1104⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6276 u77 77),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u126 Z3198 126),(R (R Z7601 u95 95) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4888 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1406,(R Z5636 u96 96),Z1406,Z1406⟩,⟨(R u126 Z2377 126),(R Z6680 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3533⟩,⟨⟨Z546,(R Z5222 u96 96),Z546,Z546⟩,⟨Z1734,Z5792,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6884 u75 75),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3739⟩,⟨⟨Z907,(R Z5396 u127 127),Z907,Z907⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6016 u108 108),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7265 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z5514 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6410,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7693 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6492,Z2207,Z2207⟩,⟨Z3355,Z7747,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),(R Z4951 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5665,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u80 Z2495 80),(R (R Z6755 u75 75) u95 95),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3596⟩,⟨⟨Z652,(R Z5311 u127 127),Z652,Z652⟩,⟨Z1787,Z5841,Z1787,Z1787⟩,⟨Z2767,(R Z7001 u95 95),Z2767,Z2767⟩,Z3808⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5429,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1971,(R Z6108 u77 77),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7526,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4499⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4835 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1326,(R Z5603 u96 96),Z1326,Z1326⟩,⟨Z2249,(R Z6554 u108 108),Z2249,Z2249⟩,⟨Z3420,(R (R Z7783 u95 95) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z459,(R Z4988 u96 96),Z459,Z459⟩,⟨(R Z1574 u15 15),Z5723,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6818,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R (R u80 (R Z810 u72 72) 80) u96 96),(R Z5339 u127 127),(R (R u80 (R Z810 u72 72) 80) u96 96),(R (R u80 (R Z810 u72 72) 80) u96 96)⟩,⟨Z1829,(R Z5867 u127 127),Z1829,Z1829⟩,⟨Z2826,(R (R Z7064 u77 77) u108 108),Z2826,Z2826⟩,Z3863⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5462,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2042,(R Z6212 u75 75),Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z7568,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1389 u95 95),(R Z5623 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2266,(R Z6618 u111 111),Z2266,Z2266⟩,⟨Z3500,(R Z7831 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z488,Z5040,Z488,Z488⟩,⟨(R u65 Z1695 65),Z5776,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6856,Z2658,Z2658⟩,Z3713⟩,⟨⟨Z884,Z5371,Z884,Z884⟩,⟨(R Z1866 u108 108),Z5984,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7159 u108 108),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,Z4239⟩,⟨⟨Z1112,Z5500,Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z6350,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R (R Z7627 u108 108) u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4737⟩⟩,⟨⟨⟨Z267,(R Z4897 u127 127),Z267,Z267⟩,⟨(R Z1418 u20 20),(R Z5641 u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u126 Z2386 126),(R Z6698 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨Z554,(R Z5234 u127 127),Z554,Z554⟩,⟨Z1746,(R Z5801 u127 127),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6889,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3757⟩,⟨⟨Z932,(R Z5407 u127 127),Z932,Z932⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R (R Z7274 u75 75) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4411⟩,⟨⟨(R u7 Z1146 7),(R Z5518 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6424,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7705,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),(R Z5583 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6512,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3373,(R Z7755 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z341 7),(R Z4965 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1499 u77 77) u95 95),Z5673,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u57 Z2512 57),Z6794,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3612⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5317,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5853,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u126 Z2800 126),Z7010,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3827⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5433 u96 96),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),(R Z6136 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z7535 u95 95) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4539⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1338,(R Z5608 u96 96),Z1338,Z1338⟩,⟨Z2253,Z6568,Z2253,Z2253⟩,⟨Z3427,Z7798,Z3427,Z3427⟩⟩,⟨⟨Z469,Z4995,Z469,Z469⟩,⟨Z1611,Z5741,Z1611,Z1611⟩,⟨(R u116 Z2602 116),Z6832,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3661⟩,⟨⟨(R u1 Z823 1),(R Z5343 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),(R Z5871 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2837,(R Z7114 u108 108),Z2837,Z2837⟩,Z3875⟩,⟨⟨Z1076,Z5476,Z1076,Z1076⟩,⟨Z2053,(R Z6232 u75 75),Z2053,Z2053⟩,⟨(R u64 Z3090 64),Z7589,(R u64 Z3090 64),(R u64 Z3090 64)⟩,Z4663⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4871,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5627 u96 96),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6638 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,(R (R Z7850 u108 108) u111 111),Z3506,Z3506⟩⟩,⟨⟨Z492,(R Z5055 u127 127),Z492,Z492⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6862,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3719⟩,⟨⟨Z895,Z5376,Z895,Z895⟩,⟨Z1902,(R Z5996 u95 95),Z1902,Z1902⟩,⟨(R u116 Z2916 116),(R (R Z7223 u75 75) u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4259⟩,⟨⟨Z1123,(R Z5505 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6370,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7661,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4746⟩⟩,⟨⟨⟨Z290,(R Z4902 u127 127),Z290,Z290⟩,⟨(R u84 Z1428 84),(R Z5645 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2393 126),Z6717,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3566⟩,⟨⟨Z561,(R Z5244 u96 96),Z561,Z561⟩,⟨Z1756,Z5807,Z1756,Z1756⟩,⟨Z2719,(R Z6897 u108 108),Z2719,Z2719⟩,Z3778⟩,⟨⟨(R Z942 u20 20),Z5415,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6056,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z7314 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4435 u96 96)⟩,⟨⟨Z1197,Z5540,Z1197,Z1197⟩,⟨Z2169,Z6452,Z2169,Z2169⟩,⟨Z3319,(R Z7719 u108 108),Z3319,Z3319⟩,Z4795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4800 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5557,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2186 u108 108),Z6466,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3327,(R Z7736 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4937,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u84 Z1440 84),(R Z5650 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2413,Z6725,Z2413,Z2413⟩,Z3575⟩,⟨⟨(R u80 Z584 80),Z5266,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1763,(R Z5815 u127 127),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z6961,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3786⟩,⟨⟨(R u84 Z997 84),Z5421,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6074,Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R (R Z7349 u77 77) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4828 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1302,(R Z5591 u96 96),Z1302,Z1302⟩,⟨(R (R Z2241 u75 75) u111 111),Z6532,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3384,(R Z7771 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4981 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1545 126),Z5696,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2544 121),Z6801,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R u80 Z692 80),Z5323,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1818,Z5858,Z1818,Z1818⟩,⟨(R u126 Z2812 126),(R Z7023 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3840⟩,⟨⟨Z1046,(R Z5438 u96 96),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z6184 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7547,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4857,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,(R Z5615 u96 96),Z1347,Z1347⟩,⟨Z2258,(R (R Z6588 u95 95) u108 108),Z2258,Z2258⟩,⟨Z3445,(R Z7814 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z479,Z5016,Z479,Z479⟩,⟨(R u1 Z1666 1),Z5756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z6843,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3690⟩,⟨⟨(R u65 Z849 65),(R Z5348 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1850 116),(R Z5964 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7137 u95 95),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4071 u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5487 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2073,(R Z6256 u77 77),Z2073,Z2073⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7594 u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4881,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1400,(R Z5633 u96 96),Z1400,Z1400⟩,⟨(R Z2342 u111 111),(R Z6664 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3527⟩,⟨⟨Z517,(R Z5209 u96 96),Z517,Z517⟩,⟨Z1724,Z5786,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6874 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3733⟩,⟨⟨(R u84 Z904 84),Z5387,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6008,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2941 57),(R (R Z7258 u75 75) u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4291⟩,⟨⟨(R u7 Z1132 7),(R Z5511 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6398,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7684 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1248 57),Z5568,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z6478 u108 108),Z2194,Z2194⟩,⟨Z3351,Z7742,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z309 7),Z4947,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5660,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,(R Z6739 u95 95),Z2454,Z2454⟩,Z3593⟩,⟨⟨(R Z620 u15 15),Z5296,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1771,(R Z5834 u127 127),Z1771,Z1771⟩,⟨Z2758,Z6995,Z2758,Z2758⟩,Z3803⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5425,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1966,(R Z6090 u111 111),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7392 u77 77) u108 108) u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4832 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5597 u96 96) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2246,Z6542,Z2246,Z2246⟩,⟨Z3412,(R (R Z7778 u95 95) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z452,(R Z4985 u96 96),Z452,Z452⟩,⟨Z1557,(R Z5707 u127 127),Z1557,Z1557⟩,⟨Z2560,Z6808,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5327 u96 96),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1823,(R Z5862 u127 127),Z1823,Z1823⟩,⟨(R u126 Z2818 126),(R (R Z7044 u75 75) u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3860⟩,⟨⟨Z1058,(R (R Z5442 u96 96) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1997 7),(R (R Z6200 u75 75) u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z7557 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1361,(R Z5620 u96 96),Z1361,Z1361⟩,⟨Z2262,Z6606,Z2262,Z2262⟩,⟨Z3456,(R Z7823 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z485,(R Z5020 u127 127),Z485,Z485⟩,⟨(R u65 Z1689 65),(R Z5760 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),(R Z6851 u95 95),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3708⟩,⟨⟨Z864,Z5353,Z864,Z864⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7147,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z4207⟩,⟨⟨Z1105,Z5496,Z1105,Z1105⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6280 u77 77) u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 Z3199 126),(R Z7608 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4891,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1407,(R (R Z5637 u96 96) u127 127),Z1407,Z1407⟩,⟨(R u126 Z2380 126),Z6688,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3534⟩,⟨⟨Z548,Z5227,Z548,Z548⟩,⟨Z1737,Z5794,Z1737,Z1737⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6885 u77 77),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3741⟩,⟨⟨Z909,Z5400,Z909,Z909⟩,⟨Z1924,(R Z6018 u111 111),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7267 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4359⟩,⟨⟨(R u7 Z1141 7),(R Z5515 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6412,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7697 u95 95),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4812 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1271 121),(R Z5576 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6494,Z2210,Z2210⟩,⟨Z3357,Z7749,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),(R Z4953 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1496 u77 77) u95 95),Z5669,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R (R (R Z2501 u108 108) u111 111) u128 128),(R Z6756 u75 75),(R (R (R Z2501 u108 108) u111 111) u128 128),(R (R (R Z2501 u108 108) u111 111) u128 128)⟩,Z3606⟩,⟨⟨Z657,(R Z5312 u127 127),Z657,Z657⟩,⟨Z1788,Z5850,Z1788,Z1788⟩,⟨Z2769,(R Z7002 u95 95),Z2769,Z2769⟩,Z3809⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5430 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1974,Z6124,Z1974,Z1974⟩,⟨Z3018,(R Z7527 u108 108),Z3018,Z3018⟩,Z4515⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4836 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1331,(R Z5605 u96 96),Z1331,Z1331⟩,⟨Z2250,(R Z6558 u111 111),Z2250,Z2250⟩,⟨Z3422,(R (R Z7787 u95 95) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z461,(R Z4989 u96 96),Z461,Z461⟩,⟨(R Z1577 u15 15),Z5730,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6825 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3651⟩,⟨⟨Z811,(R Z5340 u96 96),Z811,Z811⟩,⟨Z1831,(R Z5868 u127 127),Z1831,Z1831⟩,⟨Z2827,(R Z7091 u108 108),Z2827,Z2827⟩,Z3864⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5470,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2044,(R Z6216 u75 75),Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z7572,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨Z156,(R Z4867 u127 127),Z156,Z156⟩,⟨(R (R Z1390 u75 75) u95 95),(R (R Z5624 u96 96) u127 127),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨Z2267,Z6626,Z2267,Z2267⟩,⟨Z3501,Z7836,Z3501,Z3501⟩⟩,⟨⟨Z489,Z5045,Z489,Z489⟩,⟨(R u65 Z1698 65),Z5777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6857,Z2665,Z2665⟩,Z3715⟩,⟨⟨(R u84 Z891 84),(R Z5372 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u116 Z2910 116),(R (R Z7167 u108 108) u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4243⟩,⟨⟨Z1114,Z5501,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6356,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7637,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4738 u96 96)⟩⟩,⟨⟨⟨Z268,Z4899,Z268,Z268⟩,⟨(R u84 Z1422 84),(R (R Z5642 u96 96) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),(R Z6700 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3551⟩,⟨⟨Z555,(R Z5238 u96 96),Z555,Z555⟩,⟨Z1749,Z5804,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6890,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3763⟩,⟨⟨Z935,Z5409,Z935,Z935⟩,⟨Z1937,(R Z6036 u75 75),Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R (R Z7279 u75 75) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4419 u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z5519 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6428,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7707,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),(R Z5586 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),Z6514,(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨Z3375,(R Z7759 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),(R Z4966 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1533 126),Z5678,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2515 57),Z6795,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3613⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5318,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5854,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u126 Z2803 126),Z7011,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3830⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5434 u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7539,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1339,(R Z5609 u96 96),Z1339,Z1339⟩,⟨Z2254,(R Z6572 u95 95),Z2254,Z2254⟩,⟨Z3428,(R Z7799 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z470,Z5000,Z470,Z470⟩,⟨(R u64 Z1615 64),Z5748,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2611,(R Z6835 u108 108),Z2611,Z2611⟩,Z3663⟩,⟨⟨(R u65 Z840 65),(R Z5344 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u52 52),(R Z5872 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2838,(R Z7124 u108 108),Z2838,Z2838⟩,Z3881⟩,⟨⟨Z1077,Z5477,Z1077,Z1077⟩,⟨Z2054,(R Z6240 u77 77),Z2054,Z2054⟩,⟨(R (R Z3095 u52 52) u58 58),Z7590,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1394,(R Z5629 u96 96),Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6642 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z497,(R Z5056 u127 127),Z497,Z497⟩,⟨(R u65 Z1704 65),(R Z5782 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2697 116),Z6864,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3722⟩,⟨⟨Z897,Z5377,Z897,Z897⟩,⟨Z1903,Z5998,Z1903,Z1903⟩,⟨Z2920,(R Z7232 u75 75),Z2920,Z2920⟩,(R Z4263 u96 96)⟩,⟨⟨Z1124,Z5506,Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z6374,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3219 64),(R Z7663 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4747⟩⟩,⟨⟨⟨Z292,(R Z4903 u127 127),Z292,Z292⟩,⟨(R u84 Z1429 84),(R (R Z5646 u96 96) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),Z6719,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3568⟩,⟨⟨Z562,(R Z5245 u96 96),Z562,Z562⟩,⟨Z1759,Z5809,Z1759,Z1759⟩,⟨Z2735,(R Z6898 u111 111),Z2735,Z2735⟩,Z3780⟩,⟨⟨Z943,(R Z5416 u127 127),Z943,Z943⟩,⟨Z1951,Z6060,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R (R Z7316 u77 77) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4439 u96 96)⟩,⟨⟨(R Z1203 u20 20),Z5549,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,Z6454,Z2171,Z2171⟩,⟨Z3321,(R (R Z7727 u108 108) u111 111),Z3321,Z3321⟩,Z4796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4801,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1235,(R Z5558 u127 127),Z1235,Z1235⟩,⟨Z2187,Z6468,Z2187,Z2187⟩,⟨Z3333,(R (R Z7737 u95 95) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z298 u69 69),(R Z4939 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1443 u96 96),(R (R Z5651 u96 96) u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2423 u15 15),Z6726,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3579⟩,⟨⟨(R u80 Z589 80),(R Z5267 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1764,(R Z5816 u127 127),Z1764,Z1764⟩,⟨(R Z2745 u61 61),Z6975,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3787⟩,⟨⟨(R u84 Z998 84),Z5422,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R Z7355 u77 77),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4829 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5592 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2243,(R Z6534 u95 95),Z2243,Z2243⟩,⟨Z3385,(R (R Z7772 u95 95) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R Z4982 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),Z5700,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),(R Z6802 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R u80 Z693 80),Z5324,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1819,(R Z5859 u127 127),Z1819,Z1819⟩,⟨(R u126 Z2813 126),(R (R Z7031 u108 108) u111 111),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3854⟩,⟨⟨Z1049,(R Z5439 u96 96),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z6188 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7548 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1349,(R (R Z5616 u96 96) u127 127),Z1349,Z1349⟩,⟨Z2259,(R (R Z6592 u95 95) u111 111),Z2259,Z2259⟩,⟨Z3447,(R Z7819 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z480,Z5017,Z480,Z480⟩,⟨(R u1 Z1672 1),Z5757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),(R Z6844 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R Z5349 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1851,(R Z5968 u77 77),Z1851,Z1851⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7138 u95 95),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4099⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5489,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2077 u103 103),(R (R Z6260 u77 77) u95 95),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7596,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4711⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4882 u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1401,(R Z5634 u96 96),Z1401,Z1401⟩,⟨(R (R Z2344 u77 77) u111 111),Z6672,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3530⟩,⟨⟨(R Z518 u15 15),Z5219,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1726,(R Z5787 u127 127),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6878 u108 108) u111 111),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3737⟩,⟨⟨(R u84 Z905 84),Z5388,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6010,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),(R (R (R Z7261 u75 75) u95 95) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4299⟩,⟨⟨(R u7 Z1135 7),(R Z5512 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6400,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7690,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4807,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1265 121),Z5570,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,(R Z6480 u108 108),Z2196,Z2196⟩,⟨Z3352,Z7743,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z310 7),Z4949,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5661,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,(R Z6744 u108 108),Z2459,Z2459⟩,Z3594⟩,⟨⟨(R Z621 u15 15),Z5301,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1773,(R Z5836 u127 127),Z1773,Z1773⟩,⟨Z2761,Z6996,Z2761,Z2761⟩,Z3805⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5426,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1968,(R Z6092 u111 111),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7394 u77 77) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4833 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1319,(R Z5599 u96 96),Z1319,Z1319⟩,⟨Z2247,Z6548,Z2247,Z2247⟩,⟨Z3413,(R (R Z7779 u95 95) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z453,(R Z4986 u96 96),Z453,Z453⟩,⟨Z1560,Z5714,Z1560,Z1560⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6809 u95 95),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3645⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z5330,(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1825,Z5864,Z1825,Z1825⟩,⟨Z2821,(R (R Z7049 u75 75) u108 108),Z2821,Z2821⟩,Z3861⟩,⟨⟨Z1067,(R Z5453 u127 127),Z1067,Z1067⟩,⟨Z2030,(R Z6204 u75 75),Z2030,Z2030⟩,⟨(R u121 Z3048 121),(R (R Z7561 u108 108) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1364,(R Z5621 u96 96),Z1364,Z1364⟩,⟨Z2264,Z6610,Z2264,Z2264⟩,⟨Z3458,(R (R Z7827 u108 108) u111 111),Z3458,Z3458⟩⟩,⟨⟨Z486,Z5023,Z486,Z486⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2647 116),(R (R Z6852 u95 95) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3710⟩,⟨⟨Z873,Z5356,Z873,Z873⟩,⟨(R u116 Z1860 116),Z5980,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2878,(R Z7148 u108 108),Z2878,Z2878⟩,Z4211⟩,⟨⟨Z1107,Z5497,Z1107,Z1107⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6284 u77 77) u111 111),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3204 126),(R Z7614 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4892,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1410,(R Z5638 u96 96),Z1410,Z1410⟩,⟨(R u126 Z2382 126),(R (R Z6690 u108 108) u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩,⟨⟨Z549,Z5231,Z549,Z549⟩,⟨Z1740,(R Z5795 u127 127),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6887,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3752⟩,⟨⟨Z915,Z5401,Z915,Z915⟩,⟨Z1925,(R Z6020 u111 111),Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R (R Z7268 u75 75) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z5516 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z6416 u95 95),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7698 u95 95),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4786 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4813 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),(R Z5580 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,(R Z6500 u95 95),Z2213,Z2213⟩,⟨Z3359,(R Z7750 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),Z4963,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1497 u77 77) u95 95),Z5670,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2507,(R Z6757 u75 75),Z2507,Z2507⟩,Z3609⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5314 u96 96),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1791,(R Z5851 u127 127),Z1791,Z1791⟩,⟨Z2770,(R (R Z7005 u95 95) u108 108),Z2770,Z2770⟩,Z3823⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5431 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u57 Z3019 57),(R Z7531 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4523⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4837 u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1336,(R Z5606 u96 96),Z1336,Z1336⟩,⟨Z2251,(R Z6560 u111 111),Z2251,Z2251⟩,⟨Z3424,(R (R (R Z7791 u95 95) u108 108) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z462,(R (R Z4990 u96 96) u127 127),Z462,Z462⟩,⟨(R Z1578 u15 15),Z5736,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u116 Z2589 116),(R Z6830 u95 95),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3656⟩,⟨⟨(R u1 Z814 1),(R Z5341 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z5869,Z1833,Z1833⟩,⟨Z2830,Z7097,Z2830,Z2830⟩,Z3866⟩,⟨⟨(R Z1074 u69 69),Z5471,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2047,(R (R Z6218 u75 75) u108 108),Z2047,Z2047⟩,⟨(R Z3069 u127 127),Z7578,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4651⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1391 u75 75),(R Z5625 u96 96),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2295,Z6634,Z2295,Z2295⟩,⟨Z3503,(R (R Z7837 u108 108) u111 111),Z3503,Z3503⟩⟩,⟨⟨Z490,(R Z5046 u127 127),Z490,Z490⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2693 116),Z6858,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3716⟩,⟨⟨(R u84 Z892 84),Z5374,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,Z5990,Z1879,Z1879⟩,⟨(R u116 Z2911 116),(R Z7169 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4247⟩,⟨⟨Z1118,(R Z5502 u127 127),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z6362,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R Z7654 u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4741⟩⟩,⟨⟨⟨Z269,(R Z4900 u127 127),Z269,Z269⟩,⟨Z1423,(R Z5643 u96 96),Z1423,Z1423⟩,⟨(R u126 Z2390 126),(R Z6708 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨Z556,(R Z5242 u96 96),Z556,Z556⟩,⟨Z1753,Z5805,Z1753,Z1753⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6891,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3775⟩,⟨⟨(R Z938 u20 20),Z5410,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6040 u77 77),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R (R (R Z7287 u75 75) u108 108) u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4427 u96 96)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5520 u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6434 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7708 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4825 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1280 121),(R Z5588 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R Z6518 u108 108),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨Z3378,(R (R Z7763 u108 108) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),Z4969,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1535 126),(R Z5679 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R Z6797 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5319,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1815 u67 67),Z5855,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u126 Z2806 126),(R Z7012 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3833⟩,⟨⟨(R u84 Z1017 84),(R Z5435 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),(R Z6160 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z7541,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1340,(R Z5610 u96 96),Z1340,Z1340⟩,⟨Z2255,(R Z6576 u95 95),Z2255,Z2255⟩,⟨Z3430,Z7802,Z3430,Z3430⟩⟩,⟨⟨Z473,Z5010,Z473,Z473⟩,⟨(R (R Z1627 u16 16) u30 30),Z5750,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2613,(R Z6839 u95 95),Z2613,Z2613⟩,Z3671⟩,⟨⟨(R u65 Z843 65),(R Z5345 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z5954,Z1845,Z1845⟩,⟨Z2839,(R Z7128 u95 95),Z2839,Z2839⟩,Z4039⟩,⟨⟨Z1079,Z5479,Z1079,Z1079⟩,⟨Z2055,(R Z6244 u77 77),Z2055,Z2055⟩,⟨(R u116 Z3106 116),Z7591,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4679⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1395,(R Z5630 u96 96),Z1395,Z1395⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6644 u111 111),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3519⟩,⟨⟨Z503,(R Z5195 u96 96),Z503,Z503⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R u116 Z2698 116),(R Z6865 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3725⟩,⟨⟨(R u84 Z901 84),Z5379,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,Z6002,Z1905,Z1905⟩,⟨(R u116 Z2923 116),(R (R Z7248 u75 75) u95 95),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4271⟩,⟨⟨Z1125,(R Z5507 u127 127),Z1125,Z1125⟩,⟨(R u121 Z2115 121),(R Z6386 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3220 64),(R Z7674 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4748⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4928,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1430,(R Z5647 u96 96),Z1430,Z1430⟩,⟨Z2402,Z6720,Z2402,Z2402⟩,Z3569⟩,⟨⟨Z566,(R (R Z5246 u96 96) u127 127),Z566,Z566⟩,⟨Z1760,(R Z5810 u127 127),Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6926 u77 77),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3782⟩,⟨⟨(R u84 Z945 84),(R Z5417 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1953,Z6062,Z1953,Z1953⟩,⟨(R u121 Z2957 121),(R Z7322 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4443 u96 96)⟩,⟨⟨(R Z1205 u20 20),(R Z5550 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z6456,Z2180,Z2180⟩,⟨Z3323,(R Z7733 u95 95),Z3323,Z3323⟩,Z4797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23130 ok23130)
