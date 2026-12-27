import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s42323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872528070710259515448) (lf 7231844334202947633172) (lf 57349)) (node (lf 88255274414894044026257412) (lf 3482023) (lf 129757136912476) (lf 88255274414894044026257412)) (node (lf 106115691323553) (lf 8265006123018195828766) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699579599) (lf 16577052686) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 149538950479904) (lf 141304358985919) (lf 9445804903823055896596) (lf 149538950479904)) (node (lf 131404458762415) (lf 878294296917508126) (lf 8117504250012521594950) (lf 131404458762415)) (node (lf 647235) (lf 7084387488397454164012) (lf 647235) (lf 647235)) (node (lf 130307497681061) (lf 936838887815667748) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1319065) (lf 3383707) (lf 103364830920736) (lf 1319065)) (node (lf 516119) (lf 1026919677798408244) (lf 516119) (lf 516119)) (node (lf 101553901350691461298487368) (lf 8855301945472603127860) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68726792429613) (lf 1112510067527876678) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 122606352326799) (lf 3522881) (lf 8781442902787499622436) (lf 122606352326799)) (node (lf 68723570810909) (lf 1117018065000661092) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711753881) (lf 9372062987713613070400) (lf 16711753881) (lf 16711753881)) (node (lf 141303419363537) (lf 7231862345302922264590) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1597603) (lf 17114816699) (lf 8781388850795878055956) (lf 1597603)) (node (lf 1026919682631073957) (lf 3416479) (lf 8781532981377116962864) (lf 1026919682631073957)) (node (lf 9445602263833815416992) (lf 9371954882630858309662) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70925010313297) (lf 12013699092) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 83418980732527781374738436) (lf 70927023808625) (lf 120956614574106) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 878296496611885096) (lf 8781641085360360095824) (lf 4362477615)) (node (lf 1925315) (lf 7084387489496965791790) (lf 1925315) (lf 1925315)) (node (lf 6912794663) (lf 13960110160) (lf 6912794663) (lf 6912794663))) (node (node (lf 981886983952621714) (lf 3473689) (lf 7231970441589584003104) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 1116999922454822970) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569875) (lf 9150666023434607001652) (lf 14698569875) (lf 14698569875)) (node (lf 9298240007368015970476) (lf 1071977669606621276) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 18144022470681) (lf 3293515) (lf 8191291207615796346916) (lf 18144022470681)) (node (lf 139101174472885) (lf 9297870665461944008728) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846151899) (lf 9371981927318366765128) (lf 16846151899) (lf 16846151899)) (node (lf 111830139851395718072385586) (lf 7231916388498450808846) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 13490135175) (lf 114852565098911132447113276) (lf 8191147083631627206676) (lf 13490135175)) (node (lf 3288670245) (lf 878294296514854936) (lf 8781713125362212110384) (lf 3288670245)) (node (lf 1026937276696404162) (lf 8855301938875533361192) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025113761) (lf 891811142845382682) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 954862087519273109) (lf 116061638510497148122693696) (lf 7674728324857902694426) (lf 954862087519273109)) (node (lf 106114751766697) (lf 878300894926897196) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679557) (lf 9371846805035894243374) (lf 1679557) (lf 1679557)) (node (lf 8121016361) (lf 1112497971423395888) (lf 8121016361) (lf 8121016361))) (node (node (lf 121506840682651) (lf 3227941) (lf 8781541979780278698016) (lf 121506840682651)) (node (lf 12953526441) (lf 1026930679290298440) (lf 12953526441) (lf 12953526441)) (node (lf 14295802005) (lf 9298167921729048674362) (lf 14295802005) (lf 14295802005)) (node (lf 140203773485231) (lf 8117234003248553295886) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6510092321) (lf 3539287) (lf 114361021104176) (lf 6510092321)) (node (lf 8523358271) (lf 8412426952121298173980) (lf 8523358271) (lf 8523358271)) (node (lf 105181121531399715726917660) (lf 9150621006130030886998) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9224480056518695862450) (lf 8781532962685419290638) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1171471) (lf 139104664395965) (lf 8707754996888236507156) (lf 1171471)) (node (lf 130304007577765) (lf 878288799225069596) (lf 9445624786226239815748) (lf 130304007577765)) (node (lf 5436416071) (lf 9150611973642008690728) (lf 5436416071) (lf 5436416071)) (node (lf 15369789603) (lf 990879885126164512) (lf 15369789603) (lf 15369789603))) (node (node (lf 10330428900450345598996) (lf 141304224555201) (lf 8707854079378573721626) (lf 10330428900450345598996)) (node (lf 33538930286613) (lf 954870335063883822) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966989007) (lf 9372026949020989390894) (lf 14966989007) (lf 14966989007)) (node (lf 7315742819) (lf 1071960077420576828) (lf 7315742819) (lf 7315742819))) (node (node (lf 1302559) (lf 3424567) (lf 9445804910420125663264) (lf 1302559)) (node (lf 35738222026805) (lf 1008923977362178134) (lf 35738222026805) (lf 35738222026805)) (node (lf 14430150809) (lf 8855446067257749012544) (lf 14430150809) (lf 14430150809)) (node (lf 70926084202577) (lf 9445426598155821203470) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1008911880453079192) (lf 3514795) (lf 120959433146436) (lf 1008911880453079192)) (node (lf 17114325151) (lf 8412471989217083588638) (lf 17114325151) (lf 17114325151)) (node (lf 53332690001951) (lf 9150621013826612281444) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549861) (lf 8707863079980758712334) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 548869) (lf 1153058410315284664) (lf 8191075026037589147668) (lf 548869)) (node (lf 125905424130211) (lf 3252619) (lf 130856782774366) (lf 125905424130211)) (node (lf 106115557105825) (lf 9150449838557864919070) (lf 106115557105825) (lf 106115557105825)) (node (lf 8265145767599913156766) (lf 882803942785318926) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5570207763) (lf 140204578824415) (lf 7674566195271317061658) (lf 5570207763)) (node (lf 855780697969049742) (lf 878307491057238046) (lf 9445669823322025230406) (lf 855780697969049742)) (node (lf 745539) (lf 8855301941074556616748) (lf 745539) (lf 745539)) (node (lf 130307497435301) (lf 990890335318802468) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 85232590831888008332066826) (lf 3260687) (lf 120957017227296) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 1116999922052169780) (lf 1515687) (lf 1515687)) (node (lf 1008921229322191048) (lf 9371846808334429126708) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 110016824881924623630434348) (lf 1071965574978715718) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 105014032031887) (lf 3227973) (lf 7305793448880598712356) (lf 105014032031887)) (node (lf 106115557187765) (lf 1117019164512288870) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117010369560772760) (lf 9371909869724328706120) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141303419347121) (lf 8191093037137563779086) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4630814725) (lf 2072701) (lf 107762072190996) (lf 4630814725)) (node (lf 6912598055) (lf 3359103) (lf 8191246178216592326704) (lf 6912598055)) (node (lf 1630403) (lf 9371972897029367824414) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 1112492471986126868) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 86321931657363) (lf 70927023743041) (lf 7231916395095520575514) (lf 86321931657363)) (node (lf 4362477613) (lf 878307491728326696) (lf 9445732879214366670928) (lf 4362477613)) (node (lf 5436448837) (lf 7379562416274619760686) (lf 5436448837) (lf 5436448837)) (node (lf 1108016365720846502) (lf 14899634270) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 51129505521691) (lf 3195163) (lf 8781496943784004911136) (lf 51129505521691)) (node (lf 3825639449) (lf 954870336271843392) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045637) (lf 7896071256936496496698) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826572574823) (lf 1112519965682810988) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214846489) (lf 3244369) (lf 8191345250811324891172) (lf 2214846489)) (node (lf 103915996946589) (lf 9297969744653746339864) (lf 103915996946589) (lf 103915996946589)) (node (lf 9224371956933029675162) (lf 9298276015816687157320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007251) (lf 8191147080333092323342) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13423018118) (lf 141304224768189) (lf 7305757411287486660628) (lf 13423018118)) (node (lf 101716705222821) (lf 878304192119652376) (lf 9445615774628938547260) (lf 101716705222821)) (node (lf 56630687899719) (lf 8855337967672552390696) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101304993) (lf 1062947928685772826) (lf 15101304993) (lf 15101304993))) (node (node (lf 5838725143) (lf 141304359002305) (lf 9445615755937240875034) (lf 5838725143)) (node (lf 864788446912544936) (lf 963877534184423468) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1695823) (lf 8855446057362144362542) (lf 1695823) (lf 1695823)) (node (lf 7584129065) (lf 999897535378866224) (lf 7584129065) (lf 7584129065))) (node (node (lf 14832345243) (lf 3408175) (lf 8707800039481580060704) (lf 14832345243)) (node (lf 16711622825) (lf 1135017070347386952) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856248672278) (lf 9298194943326812946490) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8855513644349823500462) (lf 9445399576558056931342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 123705863954589) (lf 3277149) (lf 130853695766576) (lf 123705863954589)) (node (lf 4228243487) (lf 8265006121918684200988) (lf 4228243487) (lf 4228243487)) (node (lf 121510733455517) (lf 8855464099248444571744) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121131093) (lf 8191246159524894654478) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 96217938911367) (lf 9445872513900345000124) (lf 8191291198819703324692) (lf 96217938911367)) (node (lf 12684992677) (lf 878304192388087836) (lf 8781587035567761784900) (lf 12684992677)) (node (lf 13490512069) (lf 9150666016837537234984) (lf 13490512069) (lf 13490512069)) (node (lf 8634112179769926238370) (lf 1062947929088426016) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10268893333) (lf 141303419248833) (lf 9445795899922336022554) (lf 10268893333)) (node (lf 93091568007182266614972436) (lf 1035935128356700206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040714439) (lf 7896044232040197341236) (lf 16040714439) (lf 16040714439)) (node (lf 16846266603) (lf 936856486645727300) (lf 16846266603) (lf 16846266603))) (node (node (lf 17044242358287) (lf 3391803) (lf 108862657576996) (lf 17044242358287)) (node (lf 33539064504365) (lf 1117010368419266646) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711868617) (lf 8486529200181396406336) (lf 16711868617) (lf 16711868617)) (node (lf 7584194641) (lf 6936696425724523053070) (lf 7584194641) (lf 7584194641))) (node (node (lf 15235063971) (lf 3309929) (lf 140750642741316) (lf 15235063971)) (node (lf 70922862567473) (lf 8264916051025648255006) (lf 70922862567473) (lf 70922862567473)) (node (lf 105784551419033653416149022) (lf 9372063007504822370404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16443547829) (lf 9445795893325266255886) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286739) (lf 8389615675) (lf 90169885884436) (lf 286739)) (node (lf 99517413531813) (lf 3449251) (lf 140753461313646) (lf 99517413531813)) (node (lf 141300197695665) (lf 8855337962174994251806) (lf 141300197695665) (lf 141300197695665)) (node (lf 9371950412022486253726) (lf 990890333842407438) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14161240211) (lf 9445881521099733975230) (lf 7305649328194964455450) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 1008893184392585246) (lf 9445723866517553774662) (lf 8781505959783715618958)) (node (lf 1695949) (lf 8855464070661142249516) (lf 1695949) (lf 1695949)) (node (lf 1062975421309026468) (lf 1071955128611618852) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 87421711769747) (lf 3195157) (lf 140748226822176) (lf 87421711769747)) (node (lf 1466535) (lf 878307492936286266) (lf 1466535) (lf 1466535)) (node (lf 1080987069898653896) (lf 9298122882434240004148) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 130307900350637) (lf 999913478498795600) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 122608365592719) (lf 3211591) (lf 8707745998485074772004) (lf 122608365592719)) (node (lf 103916399665325) (lf 1135039060579942512) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376104027) (lf 8486529204579442917448) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011731837104) (lf 107761669537806) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1237127) (lf 70926889492573) (lf 122055723565076) (lf 1237127)) (node (lf 15503532199) (lf 3473791) (lf 8191291214212866113584) (lf 15503532199)) (node (lf 55531042054213) (lf 9372026940224896368670) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 1112518860265586708) (lf 15101321437) (lf 15101321437))) (node (node (lf 99516339658901) (lf 70926889590849) (lf 8191147086930162090010) (lf 99516339658901)) (node (lf 7583834161) (lf 1008913530189774888) (lf 8781650099156684619868) (lf 7583834161)) (node (lf 7315497029) (lf 8855301942174068244526) (lf 7315497029) (lf 7315497029)) (node (lf 7584145509) (lf 15972810803) (lf 7584145509) (lf 7584145509))) (node (node (lf 33537319477269) (lf 3326235) (lf 8191237162221244547104) (lf 33537319477269)) (node (lf 8120705081) (lf 1035935129564659776) (lf 8120705081) (lf 8120705081)) (node (lf 12544308434414017740820) (lf 9298023806540972556346) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 110621361578709332567834702) (lf 5903624714399380570126) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6509830175) (lf 3375445) (lf 8707863092075386617892) (lf 6509830175)) (node (lf 7084401006900703232156) (lf 8855337958876459368472) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 51133398294557) (lf 9150593983432754987092) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023635) (lf 7305757407988951777294) (lf 2023635) (lf 2023635)))) (node (node (node (lf 122891) (lf 141304224719085) (lf 8117450179329202356244) (lf 122891)) (node (lf 828759099802173604) (lf 963877532842246168) (lf 8707755018878469062716) (lf 828759099802173604)) (node (lf 8486466157489772093634) (lf 8265096200508301541416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15101206689) (lf 16577200160) (lf 15101206689) (lf 15101206689))) (node (node (lf 10671546515) (lf 141304358904033) (lf 8707755000186771390490) (lf 10671546515)) (node (lf 1080969475564863656) (lf 1080971124496269356) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5436465167) (lf 9150611976940543574062) (lf 5436465167) (lf 5436465167)) (node (lf 8121098313) (lf 1071955129416925232) (lf 8121098313) (lf 8121098313))) (node (node (lf 121506840682645) (lf 3309873) (lf 8707854082677108604960) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 963886881576763476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430134471) (lf 8412616123096857378880) (lf 14430134471) (lf 14430134471)) (node (lf 1974385) (lf 6936669404126758780942) (lf 1974385) (lf 1974385))) (node (node (lf 106113677893785) (lf 3211615) (lf 114361826410556) (lf 106113677893785)) (node (lf 12953575599) (lf 9371846795140289593372) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976811344076) (lf 8855473106447699329120) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389566517) (lf 8117504219226196017166) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 113261375774854) (lf 2089087) (lf 8191345242015231868948) (lf 113261375774854)) (node (lf 1062952877965025444) (lf 963877533110681628) (lf 8781641078763290329156) (lf 1062952877965025444)) (node (lf 1646791) (lf 8412499018511429255212) (lf 1646791) (lf 1646791)) (node (lf 6778806309) (lf 12013830180) (lf 6778806309) (lf 6778806309))) (node (node (lf 1253527) (lf 9482770506746634698944) (lf 6936714450018637217824) (lf 1253527)) (node (lf 134702859460773) (lf 1135014320159031342) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040714383) (lf 9150422829054728552500) (lf 16040714383) (lf 16040714383)) (node (lf 1941613) (lf 1112518863486812228) (lf 1941613) (lf 1941613))) (node (node (lf 86441664369572614550765582) (lf 3277117) (lf 129753378816036) (lf 86441664369572614550765582)) (node (lf 68723570860061) (lf 1035951072684589152) (lf 68723570860061) (lf 68723570860061)) (node (lf 16711950549) (lf 9371972915721065496640) (lf 16711950549) (lf 16711950549)) (node (lf 62129722499121) (lf 8117288046444081840142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29140078370853) (lf 3260781) (lf 129755660517446) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 8412499010814847860766) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202833862875) (lf 9298276037806919712880) (lf 140202833862875) (lf 140202833862875)) (node (lf 1040503) (lf 7231817312605183361044) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1335431) (lf 16980599003) (lf 7674584206371291693076) (lf 1335431)) (node (lf 810742502202319010) (lf 3187075) (lf 7674728336952530599984) (lf 810742502202319010)) (node (lf 9445602264933595545776) (lf 8412724190796216795166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690051105) (lf 1112518859862933518) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 46731190542357) (lf 70927023841401) (lf 96767358402586) (lf 46731190542357)) (node (lf 35737416622125) (lf 1080971123556745246) (lf 9445795924111591833670) (lf 35737416622125)) (node (lf 1695939) (lf 8412526041208705155118) (lf 1695939) (lf 1695939)) (node (lf 1892455) (lf 13154803780) (lf 1892455) (lf 1892455))) (node (node (lf 837756402579759250) (lf 3326229) (lf 8117360113933724549152) (lf 837756402579759250)) (node (lf 2023615) (lf 1008913531397734458) (lf 2023615) (lf 2023615)) (node (lf 14430150867) (lf 9298167918430513791028) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 1112519963803762768) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8191210140627843104910) (lf 3162443) (lf 8117459195324550135844) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 1144052856904466556) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832853203) (lf 9371972920119112007752) (lf 14832853203) (lf 14832853203)) (node (lf 1007733) (lf 122055320911886) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11208351879) (lf 114852675792889672658419804) (lf 7231916391796985692180) (lf 11208351879)) (node (lf 15503581351) (lf 3211649) (lf 8707854091473201627184) (lf 15503581351)) (node (lf 97926681115943859833552900) (lf 7084360464600666636328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 16577151002) (lf 15101321425) (lf 15101321425))) (node (node (lf 810733705035423890) (lf 70926621089889) (lf 7305757414586021543962) (lf 810733705035423890)) (node (lf 132503030849709) (lf 1116999921246863400) (lf 8781713150650979549278) (lf 132503030849709)) (node (lf 15906513101) (lf 8412616113201252728878) (lf 15906513101) (lf 15906513101)) (node (lf 8121098343) (lf 846775148047990832) (lf 8121098343) (lf 8121098343))) (node (node (lf 10478164998020239958042) (lf 3490079) (lf 7674737335355692335136) (lf 10478164998020239958042)) (node (lf 12953526453) (lf 1144021520621748288) (lf 12953526453) (lf 12953526453)) (node (lf 14832804037) (lf 9371846811632964010042) (lf 14832804037) (lf 14832804037)) (node (lf 132507192090799) (lf 6936642382528994508814) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4362346525) (lf 3359063) (lf 9445804912619148918820) (lf 4362346525)) (node (lf 1564735) (lf 8486529178191163850776) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 9298239993616737894484) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056371) (lf 7674728318260832927758) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1671324) (lf 141304224653501) (lf 9445615752638705991700) (lf 1671324)) (node (lf 59927477755949) (lf 1080971123154092056) (lf 8117459212916736180292) (lf 59927477755949)) (node (lf 8486466157489704943750) (lf 8855446054063609479208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 1112496870838009888) (lf 6913040483) (lf 6913040483))) (node (node (lf 14429642887) (lf 141304224751841) (lf 8191291202118238208026) (lf 14429642887)) (node (lf 1532083) (lf 878300895061114926) (lf 1532083) (lf 1532083)) (node (lf 7449862223) (lf 9150620984139798331438) (lf 7449862223) (lf 7449862223)) (node (lf 13282160192310947151912) (lf 990895284127760444) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 14832345237) (lf 3506485) (lf 8781650066171335786528) (lf 14832345237)) (node (lf 9224227824150620029082) (lf 1080980471888609364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798001593970114710) (lf 9371846814931498893376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946225) (lf 8117261024846317568014) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 864779649745649816) (lf 3342687) (lf 130854501072956) (lf 864779649745649816)) (node (lf 12819325087) (lf 9298185919634883772444) (lf 12819325087) (lf 12819325087)) (node (lf 9298154428528259072156) (lf 9298276029010826690656) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980582645) (lf 8191345238716696985614) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 5436088335) (lf 115457138711704186634616894) (lf 8781650059574266019860) (lf 5436088335)) (node (lf 91277957943850287122137102) (lf 1080971123422527516) (lf 9445732872617296904260) (lf 91277957943850287122137102)) (node (lf 1712329) (lf 6862999537914772619308) (lf 1712329) (lf 1712329)) (node (lf 7852564549) (lf 882795694904606756) (lf 7852564549) (lf 7852564549))) (node (node (lf 12416393365) (lf 3318163) (lf 8117306070738196004896) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 900827139937992756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965263) (lf 7822284277342989189172) (lf 7583965263) (lf 7583965263)) (node (lf 68726792478765) (lf 1153057307447263300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 122606352326811) (lf 3408193) (lf 7674638258362913259556) (lf 122606352326811)) (node (lf 35738221912093) (lf 1144037463741677664) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711852185) (lf 9150666030031676768320) (lf 16711852185) (lf 16711852185)) (node (lf 70926083956785) (lf 9445453619753585475598) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88253503491431971867082756) (lf 3211631) (lf 129756331606096) (lf 88253503491431971867082756)) (node (lf 96718788228421268019740704) (lf 9150395795362336374814) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140202833862863) (lf 806229005224329230) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089207) (lf 6051252713483388846100) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 90117) (lf 17249018101) (lf 7305631310497920057364) (lf 90117)) (node (lf 88255274414894044227608580) (lf 3359091) (lf 130856648556636) (lf 88255274414894044227608580)) (node (lf 141300197744817) (lf 8412580075608140677150) (lf 141300197744817) (lf 141300197744817)) (node (lf 122609976598687) (lf 1112485874513608718) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1204243) (lf 141304358887647) (lf 87971265249306) (lf 1204243)) (node (lf 131403519221903) (lf 878297595452440606) (lf 8191291226307494019142) (lf 131403519221903)) (node (lf 745551) (lf 8412553061706957799468) (lf 745551) (lf 745551)) (node (lf 125909316706469) (lf 936847139790258212) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1515673) (lf 3162383) (lf 107762877497376) (lf 1515673)) (node (lf 93696104730989123072213014) (lf 1026927929504596020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 132505178579145) (lf 9298023803242437673012) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016824881924623630630988) (lf 1112511167039520838) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 122608365609119) (lf 3547567) (lf 7231970443788607258660) (lf 122608365609119)) (node (lf 95509714830349899919622172) (lf 1135032463510175844) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1117015867253227720) (lf 9372081002112122585152) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141303419363505) (lf 7305649321597894688782) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 106663500726406) (lf 16846250171) (lf 9445471637450629873684) (lf 106663500726406)) (node (lf 1368103) (lf 3441021) (lf 9445615768031868780592) (lf 1368103)) (node (lf 565315) (lf 8855464062964560855070) (lf 565315) (lf 565315)) (node (lf 53332555735073) (lf 16577101844) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 83418980840616371656237074) (lf 70927023808609) (lf 122056126218266) (lf 83418980840616371656237074)) (node (lf 7583703087) (lf 878297596123529256) (lf 9445723872015111913552) (lf 7583703087)) (node (lf 1925339) (lf 8412553062806469427246) (lf 1925339) (lf 1925339)) (node (lf 131407143526599) (lf 16577593424) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1286173) (lf 3490073) (lf 7305757417884556427296) (lf 1286173)) (node (lf 1515577) (lf 1135014320964337722) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 9298239976024551850036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 1112518865231642718) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2214846493) (lf 3342667) (lf 8707800041680603316260) (lf 2214846493)) (node (lf 106115557073053) (lf 6862999526919656341528) (lf 106115557073053) (lf 106115557073053)) (node (lf 14967070875) (lf 9150666034429723279432) (lf 14967070875) (lf 14967070875)) (node (lf 2023669) (lf 7305703364793423233038) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13490266247) (lf 114852675792886373586534460) (lf 8707655917696434176020) (lf 13490266247)) (node (lf 97318121824421) (lf 878296495538143256) (lf 7305793462074738245692) (lf 97318121824421)) (node (lf 1026937276964839618) (lf 9150449844055423057960) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141302345490593) (lf 936847139119169562) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1237015) (lf 141304359002361) (lf 8117450182627737239578) (lf 1237015)) (node (lf 132503030833321) (lf 878307491996762156) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906611405) (lf 8855392014166615818286) (lf 15906611405) (lf 15906611405)) (node (lf 6912811049) (lf 936847140595564592) (lf 6912811049) (lf 6912811049))) (node (node (lf 10537361557) (lf 3260709) (lf 9445624766435030515744) (lf 10537361557)) (node (lf 12953526425) (lf 1035937878545055816) (lf 12953526425) (lf 12953526425)) (node (lf 9003002017000365523092) (lf 8855464078357723643962) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773452463) (lf 8191020979543525720078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87046201075363972919820312) (lf 3178845) (lf 120958090969136) (lf 87046201075363972919820312)) (node (lf 4228341807) (lf 9297915703657241051164) (lf 4228341807) (lf 4228341807)) (node (lf 105181121517887267174711324) (lf 9298239994716249522262) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2007157) (lf 9445615749340171108366) (lf 2007157) (lf 2007157)))) (node (node (node (lf 3154370575) (lf 139104127525053) (lf 8781541973183208931348) (lf 3154370575)) (node (lf 12685025453) (lf 878294296783290396) (lf 8117504248913009967172) (lf 12685025453)) (node (lf 5436416069) (lf 8855473075661373751336) (lf 5436416069) (lf 5436416069)) (node (lf 15772475619) (lf 999887084515123232) (lf 15772475619) (lf 15772475619))) (node (node (lf 1261038683667218452) (lf 141303956250849) (lf 8781650062872800903194) (lf 1261038683667218452)) (node (lf 33538661720085) (lf 963877534318641198) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040730831) (lf 7084387492795500675124) (lf 16040730831) (lf 16040730831)) (node (lf 8255283307) (lf 1112519962461585468) (lf 8255283307) (lf 8255283307))) (node (node (lf 18144022454287) (lf 3506487) (lf 96768029491236) (lf 18144022454287)) (node (lf 35738222026797) (lf 1026938375871692886) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101255881) (lf 9150593972437638709312) (lf 15101255881) (lf 15101255881)) (node (lf 70926084202545) (lf 6051252710184853962766) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1008911880453062808) (lf 3539297) (lf 122058944790596) (lf 1008911880453062808)) (node (lf 9371810785588751483038) (lf 8486258965512056012830) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 9150666049822886068324) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549845) (lf 8781650056275731136526) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 155655) (lf 2056315) (lf 8707583860102396117012) (lf 155655)) (node (lf 99517413499043) (lf 3375481) (lf 140752387571806) (lf 99517413499043)) (node (lf 141300197728433) (lf 9298023791147809767454) (lf 141300197728433) (lf 141300197728433)) (node (lf 9371954918371161194654) (lf 891811142040076302) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10134659219) (lf 140203773386943) (lf 90170288537626) (lf 10134659219)) (node (lf 1071961176731410598) (lf 900827138461597726) (lf 8191345269503022563398) (lf 1071961176731410598)) (node (lf 876611) (lf 9298023798844391161900) (lf 876611) (lf 876611)) (node (lf 134705543946405) (lf 1112510065246175268) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 85232590957989897477251082) (lf 3326223) (lf 122056528871456) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 1135006070465912884) (lf 1515671) (lf 1515671)) (node (lf 1080978823360118984) (lf 8412670159695316156468) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 110016824868412175078228012) (lf 1153030368271532102) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 122606218076303) (lf 3260741) (lf 7674728330355460833316) (lf 122606218076303)) (node (lf 106115557187757) (lf 1135033563021803622) (lf 106115557187757) (lf 106115557187757)) (node (lf 1117015867253129368) (lf 8855446071655795523656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 132507057660081) (lf 8707601871202370748430) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1105927) (lf 70926889607277) (lf 108861583835156) (lf 1105927)) (node (lf 11342766243) (lf 3383707) (lf 8707755012281399296048) (lf 11342766243)) (node (lf 1728707) (lf 9150620975343705309214) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 936847138716516372) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 99516071190675) (lf 70927023611969) (lf 7305703371390492999706) (lf 99516071190675)) (node (lf 7583703085) (lf 900827139132686376) (lf 8781713142954398154832) (lf 7583703085)) (node (lf 6241787981) (lf 8265006131814288850990) (lf 6241787981) (lf 6241787981)) (node (lf 1108012517094375590) (lf 16577708126) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 33537051025429) (lf 3244315) (lf 7305793446681575456800) (lf 33537051025429)) (node (lf 8120639541) (lf 963877535526600768) (lf 8120639541) (lf 8120639541)) (node (lf 51132995510293) (lf 8265006138411358617658) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856897071) (lf 1153051258992459884) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 35736342749209) (lf 3260753) (lf 8707854084876131860516) (lf 35736342749209)) (node (lf 139100905971885) (lf 9297996766251510611992) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810525) (lf 9372062992111659581512) (lf 1810525) (lf 1810525)) (node (lf 2007219) (lf 8707655914397899292686) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13423149190) (lf 139105067180253) (lf 8117414150532183326740) (lf 13423149190)) (node (lf 11879653541) (lf 878307490654584856) (lf 7674737350748855124028) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 9150485872852442087464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474257) (lf 1112518860668239898) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671562903) (lf 141304358969585) (lf 7674737332057157451802) (lf 10671562903)) (node (lf 1080961229026328744) (lf 1008913530458210348) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5436465223) (lf 9298167915131978907694) (lf 5436465223) (lf 5436465223)) (node (lf 8121000009) (lf 1112511165563125808) (lf 8121000009) (lf 8121000009))) (node (node (lf 121508719730843) (lf 3440943) (lf 8781587015776552484896) (lf 121508719730843)) (node (lf 16711622809) (lf 1144024264971190283) (lf 16711622809) (lf 16711622809)) (node (lf 12618104419007622332438) (lf 9150666026733141884986) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372026984762365821102) (lf 6051225688587089690638) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 106113677910169) (lf 3293533) (lf 140749300564016) (lf 106113677910169)) (node (lf 8523341871) (lf 8412580074508629049372) (lf 8523341871) (lf 8523341871)) (node (lf 123709890928797) (lf 9150612004428334268512) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131061) (lf 8707754993589701623822) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 113811198828687) (lf 9445872513899808129212) (lf 8707800032884510294036) (lf 113811198828687)) (node (lf 130304812884133) (lf 878307490923020316) (lf 9445669822222513602628) (lf 130304812884133)) (node (lf 13490512069) (lf 9298239969427482083368) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 1112518861070893088) (lf 1876069) (lf 1876069))) (node (node (lf 10268893333) (lf 9482770506747171700960) (lf 9445804907121590779930) (lf 10268893333)) (node (lf 103916265447573) (lf 1080971124630487086) (lf 103916265447573) (lf 103916265447573)) (node (lf 13893165199) (lf 8264979113515059462196) (lf 13893165199) (lf 13893165199)) (node (lf 16040943843) (lf 1112503470323793988) (lf 16040943843) (lf 16040943843))) (node (node (lf 52228882915343) (lf 3440955) (lf 114360215797796) (lf 52228882915343)) (node (lf 33539064504349) (lf 1135024766928781398) (lf 33539064504349) (lf 33539064504349)) (node (lf 14430052505) (lf 8855464081656258527296) (lf 14430052505) (lf 14430052505)) (node (lf 7584194609) (lf 7231844330904412749838) (lf 7584194609) (lf 7584194609))) (node (node (lf 1017911383462019235) (lf 3178861) (lf 114362497499206) (lf 1017911383462019235)) (node (lf 70922862567457) (lf 8412490003615593103390) (lf 70922862567457) (lf 70922862567457)) (node (lf 105785658228184424664121374) (lf 9372081021903331885156) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16443416757) (lf 9445804900524521013262) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548883) (lf 8523833403) (lf 6493992585651732906004) (lf 548883)) (node (lf 125905692598437) (lf 3473785) (lf 7231970450385677025328) (lf 125905692598437)) (node (lf 141300197695649) (lf 9298059819944828796958) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 1112510063769780238) (lf 1843297) (lf 1843297))) (node (node (lf 7748434236364146507923) (lf 9445881518900173848766) (lf 7674584209669826576410) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 1008913529518686238) (lf 8707863110767084290118) (lf 1071961176664227982)) (node (lf 1679555) (lf 9298239971626505338924) (lf 1679555) (lf 1679555)) (node (lf 1099004218327990436) (lf 12013928496) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 102815008792731) (lf 3227925) (lf 7231916398394055458848) (lf 102815008792731)) (node (lf 1466519) (lf 900827140340645946) (lf 1466519) (lf 1466519)) (node (lf 1728595) (lf 8486511179185817124916) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 1062963873282097232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7010483411371519295630) (lf 3227975) (lf 8781532974780047196196) (lf 7010483411371519295630)) (node (lf 103916399665309) (lf 1144046259834699888) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241869851) (lf 8855464086054305038408) (lf 6241869851) (lf 6241869851)) (node (lf 1085498367919390896) (lf 108861181181966) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1368199) (lf 70926889492541) (lf 129752305074196) (lf 1368199)) (node (lf 11745419427) (lf 3506559) (lf 8707800048277673082928) (lf 11745419427)) (node (lf 97926681115943860034904130) (lf 6641611585233067819048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123710025212113) (lf 806234503587856410) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 117108525703317) (lf 70926889525345) (lf 8707655920994969059354) (lf 117108525703317)) (node (lf 91882494649641645491191848) (lf 1026927928699289640) (lf 9445732885811436437596) (lf 91882494649641645491191848)) (node (lf 7315628109) (lf 9150449847353957941294) (lf 7315628109) (lf 7315628109)) (node (lf 8121016421) (lf 15973376110) (lf 8121016421) (lf 8121016421))) (node (node (lf 51129505521685) (lf 3490077) (lf 8707745996286051516448) (lf 51129505521685)) (node (lf 3825541145) (lf 1080971125838446656) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 9371810782835944980538) (lf 14832804051) (lf 14832804051)) (node (lf 110620845065368920025317422) (lf 6051198666989325418510) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 53330676293663) (lf 3391829) (lf 8781650068370359042084) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 9298059816646293913624) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68725987057749) (lf 9298167936022699835476) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023603) (lf 8117414147233648443406) (lf 2023603) (lf 2023603)))) (node (node (node (lf 221195) (lf 141304224719069) (lf 8191237155624174780436) (lf 221195)) (node (lf 1417261) (lf 1008913529116033048) (lf 8781541995173441486908) (lf 1417261)) (node (lf 7896134315035445444742) (lf 9298113868637915480104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248821409) (lf 1112485875721568288) (lf 17248821409) (lf 17248821409))) (node (node (lf 14429642899) (lf 141304358904001) (lf 8781541976481743814682) (lf 14429642899)) (node (lf 434227) (lf 1116999921515298860) (lf 434227) (lf 434227)) (node (lf 6375989319) (lf 9298185929530488422446) (lf 6375989319) (lf 6375989319)) (node (lf 8121098281) (lf 1112519961656279088) (lf 8121098281) (lf 8121098281))) (node (node (lf 12684894365) (lf 3375413) (lf 8781641058972081029152) (lf 12684894365)) (node (lf 11585104751532957909018) (lf 1008922877850550356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967038151) (lf 8486403099391829803072) (lf 14967038151) (lf 14967038151)) (node (lf 7584211053) (lf 7231817309306648477710) (lf 7584211053) (lf 7584211053))) (node (node (lf 123705863938201) (lf 3277151) (lf 120958896275516) (lf 123705863938201)) (node (lf 12953575583) (lf 8412670146501176623132) (lf 12953575583) (lf 12953575583)) (node (lf 8265136760400524181660) (lf 9150666047623862812768) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 7852564565) (lf 8191291195521168441358) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 113261375897743) (lf 70927023726687) (lf 8707854076080038838292) (lf 113261375897743)) (node (lf 1433647) (lf 1008913529384468508) (lf 9445723865418042146884) (lf 1433647)) (node (lf 14027399365) (lf 8486285994806401679404) (lf 14027399365) (lf 14027399365)) (node (lf 59930162520101) (lf 16577232932) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10805780629) (lf 9482770504547611443392) (lf 7231862355198526914592) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 1144021519413788718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8781650092566125265038) (lf 9297996781644673400884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 1071964475467087940) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88521357615255) (lf 3326269) (lf 130852890460196) (lf 88521357615255)) (node (lf 35738221977645) (lf 1080987068958376032) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101239449) (lf 8855473088855513284672) (lf 15101239449) (lf 15101239449)) (node (lf 8657969233) (lf 8191075022739054264334) (lf 8657969233) (lf 8657969233))) (node (node (lf 55528357437477) (lf 3309933) (lf 130855172161606) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 7084360459103108497438) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123710025195679) (lf 9372063014101892137072) (lf 123710025195679) (lf 123710025195679)) (node (lf 974951) (lf 7305604288900155785236) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1597575) (lf 16980598971) (lf 8117306064141126238228) (lf 1597575)) (node (lf 1026915284316102818) (lf 3219847) (lf 8117450194722365145136) (lf 1026915284316102818)) (node (lf 9445602264933595545760) (lf 8855446048566051340318) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70925010329681) (lf 1071955127135223822) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 46732801155093) (lf 70927023841393) (lf 103364428267546) (lf 46732801155093)) (node (lf 3288719405) (lf 1116999920575774750) (lf 9445804931310846591046) (lf 3288719405)) (node (lf 1794255) (lf 8486313017503677579310) (lf 1794255) (lf 1794255)) (node (lf 6913024071) (lf 16577495108) (lf 6913024071) (lf 6913024071))) (node (node (lf 981871590655615122) (lf 3375385) (lf 8191147090228696973344) (lf 981871590655615122)) (node (lf 1368215) (lf 1026927929907249210) (lf 1368215) (lf 1368215)) (node (lf 14698586323) (lf 8855464075059188760628) (lf 14698586323) (lf 14698586323)) (node (lf 9298240007368016167116) (lf 1153035865829670992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8191210140627843072142) (lf 3195211) (lf 8707755005684329529380) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 8412417942723020161048) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846135515) (lf 8855473093253559795784) (lf 16846135515) (lf 16846135515)) (node (lf 958547) (lf 129751902421006) (lf 958547) (lf 958547)))) (node (node (node (lf 13355835527) (lf 114852675792889672658419772) (lf 7305703368091958116372) (lf 13355835527)) (node (lf 15503515783) (lf 3309953) (lf 8781641067768174051376) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 9150422822457658785832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821471) (lf 806241100657721370) (lf 17248821471) (lf 17248821471))) (node (node (lf 954848893111279762) (lf 70926621089857) (lf 8117414153830718210074) (lf 954848893111279762)) (node (lf 106114751783081) (lf 1135014319756378152) (lf 9445795937305731367006) (lf 106114751783081)) (node (lf 1712333) (lf 8486403089496225153070) (lf 1712333) (lf 1712333)) (node (lf 7584145481) (lf 882803945067020336) (lf 7584145481) (lf 7584145481))) (node (node (lf 88521223397525) (lf 3211553) (lf 8117459193125526880288) (lf 88521223397525)) (node (lf 12416622761) (lf 954873085252239432) (lf 12416622761) (lf 12416622761)) (node (lf 16443482325) (lf 9150548933142830039098) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735783) (lf 7231790287708884205582) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4362346521) (lf 3408215) (lf 103365904662576) (lf 4362346521)) (node (lf 4362592315) (lf 8855464059666025971736) (lf 4362592315) (lf 4362592315)) (node (lf 68725718556701) (lf 9372026969911710318676) (lf 68725718556701) (lf 68725718556701)) (node (lf 1859795) (lf 8117450176030667472910) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1671340) (lf 141304224522429) (lf 7674737328758622568468) (lf 1671340)) (node (lf 59927477723173) (lf 1116999920173121560) (lf 8191246189211708604484) (lf 59927477723173)) (node (lf 1646665) (lf 9371954888128416448552) (lf 1646665) (lf 1646665)) (node (lf 7181475939) (lf 891811143248035872) (lf 7181475939) (lf 7181475939))) (node (node (lf 7895918115861830975622) (lf 141304224751809) (lf 8707800036183045177370) (lf 7895918115861830975622)) (node (lf 1466531) (lf 878304193596047406) (lf 1466531) (lf 1466531)) (node (lf 6375989263) (lf 9298194936729743179822) (lf 6375989263) (lf 6375989263)) (node (lf 13282196226605524254760) (lf 1112510066856788028) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 121508719730837) (lf 3522869) (lf 9445732852826087604256) (lf 121508719730837)) (node (lf 1126003273486450842) (lf 1117009268907638868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101255893) (lf 8855401031261475225664) (lf 15101255893) (lf 15101255893)) (node (lf 8657969263) (lf 8191048001141289992206) (lf 8657969263) (lf 8657969263))) (node (node (lf 1008894837821505688) (lf 3375457) (lf 140750105870396) (lf 1008894837821505688)) (node (lf 17114325179) (lf 9298239962830412316700) (lf 17114325179) (lf 17114325179)) (node (lf 9298167940976408625308) (lf 9372063005305799114848) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16712114405) (lf 8707854072781503954958) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 5436219407) (lf 115457138711701987074490430) (lf 9445732846229017837588) (lf 5436219407)) (node (lf 97318524477583) (lf 1116999920441557020) (lf 8781713136357328388164) (lf 97318524477583)) (node (lf 647245) (lf 7084360466799689891884) (lf 647245) (lf 647245)) (node (lf 6778560549) (lf 1112496871106445348) (lf 6778560549) (lf 6778560549))) (node (node (lf 1253525) (lf 3416479) (lf 8707601881097975398432) (lf 1253525)) (node (lf 9002857884217955877012) (lf 954870335466537012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 8265006135112823734324) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930661) (lf 936857586157355078) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88521357582479) (lf 3440961) (lf 8117360116132747804708) (lf 88521357582479)) (node (lf 68723839311917) (lf 1035953265466703883) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711950537) (lf 9298239982621621616704) (lf 16711950537) (lf 16711950537)) (node (lf 141303419363565) (lf 90169483231246) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88255274414894044227608610) (lf 3244399) (lf 130855843250256) (lf 88255274414894044227608610)) (node (lf 96718788228420168508112928) (lf 9297969747952281223198) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 140202833862815) (lf 806232303759261710) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023655) (lf 87970862596116) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 155653) (lf 16712114361) (lf 7674566191972782178324) (lf 155653)) (node (lf 95119098552483) (lf 3391859) (lf 140752253354076) (lf 95119098552483)) (node (lf 141300197744801) (lf 8486367051903113101342) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202699579551) (lf 846775145766289422) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1543675923) (lf 141304358887615) (lf 7231844337501482516506) (lf 1543675923)) (node (lf 131403384938639) (lf 878300893987373086) (lf 8707800060372300988486) (lf 131403384938639)) (node (lf 876623) (lf 9297996777246626889772) (lf 876623) (lf 876623)) (node (lf 134706081079493) (lf 936838890433151012) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1269787) (lf 3211535) (lf 108862389141536) (lf 1269787)) (node (lf 1515699) (lf 1035935128759353396) (lf 1515699) (lf 1515699)) (node (lf 132506252353737) (lf 8412616116499787612212) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824881924623630630956) (lf 1062958375723958342) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 87421577519247) (lf 3178821) (lf 7305757420083579682852) (lf 87421577519247)) (node (lf 95509714816837451367415836) (lf 1144039662764933220) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1008923978503880856) (lf 8855392028460266979400) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 132507191877809) (lf 7674584203072756809742) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2483200005) (lf 16846119099) (lf 96766955749396) (lf 2483200005)) (node (lf 3154452519) (lf 3506557) (lf 7674737344151785357360) (lf 3154452519)) (node (lf 581699) (lf 9150611968144450551838) (lf 581699) (lf 581699)) (node (lf 70925010313249) (lf 806241100255068180) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 83418980840616371454885892) (lf 70927023808577) (lf 129752707727386) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 878300894658461736) (lf 8707863116264642429008) (lf 35737416605737)) (node (lf 1053962173398220994) (lf 8486340039101441851438) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 131407143297191) (lf 14765416540) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143888236565) (lf 3522841) (lf 8117414157129253093408) (lf 18143888236565)) (node (lf 4362543157) (lf 1144021520219095098) (lf 4362543157) (lf 4362543157)) (node (lf 1744981) (lf 9372026952319524274228) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 1153057309192093790) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 35736342749213) (lf 3178833) (lf 8781587017975575740452) (lf 35736342749213)) (node (lf 139101174472877) (lf 7084360455804573614104) (lf 139101174472877) (lf 139101174472877)) (node (lf 14698569883) (lf 9298239987019668127816) (lf 14698569883) (lf 14698569883)) (node (lf 2056437) (lf 7674638246268285353998) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13490266265) (lf 141304224768237) (lf 8781442893991406600212) (lf 13490266265)) (node (lf 11342766245) (lf 878297595049787416) (lf 8117450201319434911804) (lf 11342766245)) (node (lf 1630279) (lf 8412616109902717845544) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 1112503467505221658) (lf 15101305041) (lf 15101305041))) (node (node (lf 2080579607) (lf 141304359002353) (lf 8191237158922709663770) (lf 2080579607)) (node (lf 132504104607917) (lf 900827139401121836) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810637) (lf 8412724199592309817390) (lf 1810637) (lf 1810637)) (node (lf 8121098341) (lf 990890336124108848) (lf 8121098341) (lf 8121098341))) (node (node (lf 103914386186389) (lf 3309861) (lf 8117504229121800667168) (lf 103914386186389)) (node (lf 16711688377) (lf 1080973874818842696) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 9150611983537613340730) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017742) (lf 8707529813608332689422) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521357631641) (lf 3195229) (lf 122057602613296) (lf 88521357631641)) (node (lf 4228341791) (lf 7084333436405832597532) (lf 4228341791) (lf 4228341791)) (node (lf 105181121531399715324264476) (lf 9372081014206750490710) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389599349) (lf 7674737325460087685134) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 5301854223) (lf 9445872513900345131228) (lf 9445624759837960749076) (lf 5301854223)) (node (lf 130304812916909) (lf 878296495806578716) (lf 8191291225207982391364) (lf 130304812916909)) (node (lf 1477224663142154308) (lf 9150620980841263448104) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15504007331) (lf 999887086193197088) (lf 15504007331) (lf 15504007331))) (node (node (lf 1261038684137005078) (lf 141303956250817) (lf 9445732849527552720922) (lf 1261038684137005078)) (node (lf 93091568025198314593337380) (lf 1008913530592428078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448463) (lf 7379535397975390371892) (lf 14027448463) (lf 14027448463)) (node (lf 16040960235) (lf 891820490371940420) (lf 16040960235) (lf 16040960235))) (node (node (lf 52229017165851) (lf 3522871) (lf 103365099356196) (lf 52229017165851)) (node (lf 35738222026781) (lf 1035945575126450262) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711950551) (lf 9298167925027583557696) (lf 16711950551) (lf 16711950551)) (node (lf 62129856716849) (lf 87970459942926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1335331) (lf 3178857) (lf 129755526299716) (lf 1335331)) (node (lf 1581121) (lf 9150341752166807830558) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 9298240002412830916708) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980549813) (lf 9445732842930482954254) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 286727) (lf 8523849851) (lf 8781370836397368541204) (lf 286727)) (node (lf 125905692565667) (lf 3408249) (lf 130857722298476) (lf 125905692565667)) (node (lf 141300197728417) (lf 8265042151815214858270) (lf 141300197728417) (lf 141300197728417)) (node (lf 9371954918371161129118) (lf 936847138313863182) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10403094675) (lf 9445881521099734106334) (lf 6493992588950267789338) (lf 10403094675)) (node (lf 1071953480082833550) (lf 954870333990141982) (lf 8707854103567829532742) (lf 1071953480082833550)) (node (lf 876635) (lf 9371846803936382615596) (lf 876635) (lf 876635)) (node (lf 1099008066820260036) (lf 1062947929356861476) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 85232590957988797898440714) (lf 3457297) (lf 129753110380576) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 1135014320561684532) (lf 2023609) (lf 2023609)) (node (lf 1080987069898670284) (lf 9298113875234985246772) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110016824881924623227781164) (lf 990906279244038224) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 122608365592731) (lf 3293509) (lf 8117450188125295378468) (lf 122608365592731)) (node (lf 106115557187741) (lf 1144040762276560998) (lf 106115557187741) (lf 106115557187741)) (node (lf 1117015867118911640) (lf 9298167929425630068808) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141303419117745) (lf 96766553096206) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4764852231) (lf 70926889607261) (lf 114359142055956) (lf 4764852231)) (node (lf 11745435815) (lf 3408255) (lf 8781541988576371720240) (lf 11745435815)) (node (lf 1859779) (lf 9371981904228622581790) (lf 1859779) (lf 1859779)) (node (lf 12987084341976450596896) (lf 1112503467102568468) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 99516339626131) (lf 70926889590897) (lf 7674638252865355120666) (lf 99516339626131)) (node (lf 4362477609) (lf 954870334661230632) (lf 9445795929609149972560) (lf 4362477609)) (node (lf 7315529805) (lf 8412580084404233699374) (lf 7315529805) (lf 7315529805)) (node (lf 1108016365720617126) (lf 15839158380) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 51129237069845) (lf 3277083) (lf 7674728328156437577760) (lf 51129237069845)) (node (lf 4362543145) (lf 1008913531800387648) (lf 4362543145) (lf 4362543145)) (node (lf 12544308438262509879364) (lf 8486367067296275890234) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826572574767) (lf 1153057310131617900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 53328528793625) (lf 3293521) (lf 8781641061171104284708) (lf 53328528793625)) (node (lf 139100905971869) (lf 8412580072309605793816) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555817045) (lf 9372081006510169096264) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 8781442890692871716878) (lf 2056439) (lf 2056439)))) (node (node (node (lf 109962438312070) (lf 139105067180221) (lf 8781496937186935144468) (lf 109962438312070)) (node (lf 12416524453) (lf 900827138058944536) (lf 8117459208518689669180) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 9298059825442386935848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474209) (lf 10737836064) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10268893319) (lf 141304358969569) (lf 8117459189826991996954) (lf 10268893319)) (node (lf 1080969475564880044) (lf 1026927928967725100) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376005711) (lf 8486529190285791756334) (lf 6376005711) (lf 6376005711)) (node (lf 8120999977) (lf 1062947930162167856) (lf 8120999977) (lf 8120999977))) (node (node (lf 10805813397) (lf 3457327) (lf 9445669802431304302624) (lf 10805813397)) (node (lf 1531963) (lf 1144024264971190339) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248573974) (lf 9298239979323086733370) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9372026984762097385646) (lf 84671925010446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 123705863954585) (lf 3342685) (lf 107764756545596) (lf 123705863954585)) (node (lf 8523341855) (lf 8855301932278463594524) (lf 8523341855) (lf 8523341855)) (node (lf 139103322218653) (lf 9298185957018279116896) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566565) (lf 8781541969884674048014) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 95668115988614) (lf 9335178535360133824700) (lf 8781587009179482718228) (lf 95668115988614)) (node (lf 15906218149) (lf 900827138327379996) (lf 8191345268403510935620) (lf 15906218149)) (node (lf 14027399367) (lf 7084333445201925619756) (lf 14027399367) (lf 14027399367)) (node (lf 7315693667) (lf 1071955128343183392) (lf 7315693667) (lf 7315693667))) (node (node (lf 10805780631) (lf 9482770506747171700928) (lf 90170691190816) (lf 10805780631)) (node (lf 101716973625493) (lf 1116999921649516590) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845519) (lf 8486340042399976734772) (lf 16040845519) (lf 16040845519)) (node (lf 16846282987) (lf 990899682174271556) (lf 16846282987) (lf 16846282987))) (node (node (lf 86440483642843358226989070) (lf 3506491) (lf 120957285662756) (lf 86440483642843358226989070)) (node (lf 68723570860085) (lf 1144031966183538774) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711868569) (lf 9150611986836148224064) (lf 16711868569) (lf 16711868569)) (node (lf 70926084186193) (lf 7305631307199385174030) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1351717) (lf 3195245) (lf 120959567364166) (lf 1351717)) (node (lf 70922862534689) (lf 7084333437505344225310) (lf 70922862534689) (lf 70922862534689)) (node (lf 105785658228184424395685918) (lf 9150666050922397696102) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9298276040562678857908) (lf 84672327663636) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114833147) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 3506553) (lf 8707709976285125509168) (lf 125906229469349)) (node (lf 141300197630113) (lf 9371846796239801221150) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051153) (lf 999897533097164814) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1220629) (lf 9408965512754617893054) (lf 8707601877799440515098) (lf 1220629)) (node (lf 1450033) (lf 1026927928028200990) (lf 8781650087062056714310) (lf 1450033)) (node (lf 1794253) (lf 7084360467899201519662) (lf 1794253) (lf 1794253)) (node (lf 9003074083391570215076) (lf 16577331248) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 120407194837147) (lf 3277077) (lf 7305703374689027883040) (lf 120407194837147)) (node (lf 1564839) (lf 954870335869190202) (lf 1564839) (lf 1564839)) (node (lf 5839167571) (lf 8855446060660679245876) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 1112518864292118608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8191075032088930599054) (lf 3293511) (lf 9445615761434799013924) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 1135043458626453624) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087579) (lf 9150611991234194735176) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011731607728) (lf 114358739402766) (lf 1153054011731607728) (lf 1153054011731607728)))) (node (node (node (lf 1630343) (lf 70926889361469) (lf 130851816718356) (lf 1630343)) (node (lf 15503515811) (lf 3539327) (lf 8781587024572645507120) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 8412499016312405999656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490653) (lf 1112479278249050138) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 117110136316053) (lf 70926889525313) (lf 8781442897289941483546) (lf 117110136316053)) (node (lf 97318524526761) (lf 1035935127954047016) (lf 8781713149551467921500) (lf 97318524526761)) (node (lf 14027432133) (lf 9298023799943902789678) (lf 14027432133) (lf 14027432133)) (node (lf 6913040457) (lf 16577839214) (lf 6913040457) (lf 6913040457))) (node (node (lf 51131384602653) (lf 3408159) (lf 8781532972581023940640) (lf 51131384602653)) (node (lf 8120639529) (lf 1116999922857476160) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 8855337977568157040698) (lf 14295916741) (lf 14295916741)) (node (lf 110621361578709332567638062) (lf 81373390077966) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214830105) (lf 3490133) (lf 8781713118765142343716) (lf 2214830105)) (node (lf 9298023808194401697948) (lf 9371846792941266337816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332555767837) (lf 8855464092651374805076) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056419) (lf 8781496933888400261134) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13758734493) (lf 141304224719037) (lf 8707745989688981749780) (lf 13758734493)) (node (lf 33538393350181) (lf 1026927927625547800) (lf 8781641074365243818044) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 8265105207707556298792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345375905) (lf 846775146974248992) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10671546503) (lf 141304358772929) (lf 9445624763136495632410) (lf 10671546503)) (node (lf 483379) (lf 1135014320024813612) (lf 483379) (lf 483379)) (node (lf 7449731143) (lf 9371972905825460846638) (lf 7449731143) (lf 7449731143)) (node (lf 7583899689) (lf 882808893070671932) (lf 7583899689) (lf 7583899689))) (node (node (lf 14832378013) (lf 3391797) (lf 9445723845626832846880) (lf 14832378013)) (node (lf 855787295844221082) (lf 1026937276360065108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967038103) (lf 8855337980866691924032) (lf 14967038103) (lf 14967038103)) (node (lf 70926084202605) (lf 7305604285601620901902) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 123708011454621) (lf 3293535) (lf 122058407919676) (lf 123708011454621)) (node (lf 17114341567) (lf 8412724189696705167388) (lf 17114341567) (lf 17114341567)) (node (lf 9298167940976811344028) (lf 9298240000213807661152) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 7852564533) (lf 8707800029585975410702) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 927837191354310790) (lf 115457138711704186634747998) (lf 8781641052375011262484) (lf 927837191354310790)) (node (lf 61026184060943) (lf 1026927927893983260) (lf 8707863109667572662340) (lf 61026184060943)) (node (lf 14027399365) (lf 8855220876281263800364) (lf 14027399365) (lf 14027399365)) (node (lf 7315693637) (lf 846775147242684452) (lf 7315693637) (lf 7315693637))) (node (node (lf 101715631349909) (lf 9482761497348356702400) (lf 7305649331493499338784) (lf 101715631349909)) (node (lf 9002857885867424759972) (lf 878304193998700596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 9371783757939645825076) (lf 1712209) (lf 1712209)) (node (lf 68726792478821) (lf 1112519962998456388) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88521357615247) (lf 3350935) (lf 7231916400593078714404) (lf 88521357615247)) (node (lf 35738221977629) (lf 1117015865977405536) (lf 35738221977629) (lf 35738221977629)) (node (lf 16711852233) (lf 9150620994035402981440) (lf 16711852233) (lf 16711852233)) (node (lf 8657969201) (lf 8707583856803861233678) (lf 8657969201) (lf 8657969201))) (node (node (lf 55528894308389) (lf 3342701) (lf 120960238452816) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 8264952079822667284510) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140202833862871) (lf 9372081028500401651824) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 7674539170375017906196) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1335443) (lf 17114816747) (lf 8191093040436098662420) (lf 1335443)) (node (lf 1026919682362613922) (lf 3375485) (lf 8191237171017337569328) (lf 1026919682362613922)) (node (lf 9445602264933595480224) (lf 9150593953745941037086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332689952801) (lf 1153019920428040206) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 46732801187861) (lf 70927023841377) (lf 107762474844186) (lf 46732801187861)) (node (lf 35737416622121) (lf 1135014319085289502) (lf 8191345275000580702288) (lf 35737416622121)) (node (lf 1925327) (lf 9150395804158429397038) (lf 1925327) (lf 1925327)) (node (lf 6913024039) (lf 13289021510) (lf 6913024039) (lf 6913024039))) (node (node (lf 981886983952629915) (lf 3408153) (lf 8707655924293503942688) (lf 981886983952629915)) (node (lf 2023591) (lf 1035935129162006586) (lf 2023591) (lf 2023591)) (node (lf 14295916691) (lf 9298185932829023305780) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167084) (lf 1062970470351863900) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8191210140077751713934) (lf 3244363) (lf 9445624768634053771300) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 8264852997332330070040) (lf 106115557138605) (lf 106115557138605)) (node (lf 14832853147) (lf 9150620998433449492552) (lf 14832853147) (lf 14832853147)) (node (lf 958515) (lf 130851414065166) (lf 958515) (lf 958515)))) (node (node (node (lf 13355901063) (lf 114852675792889672658288700) (lf 7674638249566820237332) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 878287699444989976) (lf 8707863098672456384560) (lf 8486285992611741450374)) (node (lf 954875284611965122) (lf 8412580081105698816040) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101321377) (lf 1112485875318915098) (lf 15101321377) (lf 15101321377))) (node (node (lf 954862087250813074) (lf 70926620958785) (lf 8781496940485470027802) (lf 954862087250813074)) (node (lf 132503030849705) (lf 1144021519011135528) (lf 9445804944504986124382) (lf 132503030849705)) (node (lf 14832738501) (lf 9150485876150976970798) (lf 14832738501) (lf 14832738501)) (node (lf 7584145449) (lf 1112496871911751728) (lf 7584145449) (lf 7584145449))) (node (node (lf 10805813403) (lf 3326241) (lf 8191246169420499304480) (lf 10805813403)) (node (lf 12416622745) (lf 963880284506996808) (lf 12416622745) (lf 12416622745)) (node (lf 14832803989) (lf 9298122885732774887482) (lf 14832803989) (lf 14832803989)) (node (lf 132507192058031) (lf 7305577264003856629774) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6509830169) (lf 3424599) (lf 107763951239216) (lf 6509830169)) (node (lf 4362592303) (lf 9298239960631389061144) (lf 4362592303) (lf 4362592303)) (node (lf 105181121531399715726983244) (lf 9298276022413756923988) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1859763) (lf 8191237152325639897102) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13691617436) (lf 139104664527069) (lf 8117459186528457113620) (lf 13691617436)) (node (lf 103915728511141) (lf 1135014318682636312) (lf 8707755023276515573828) (lf 103915728511141)) (node (lf 44535120453701) (lf 8486529186987256873000) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 1112497970349654048) (lf 15504023779) (lf 15504023779))) (node (node (lf 1253401) (lf 141304224686305) (lf 8781587012478017601562) (lf 1253401)) (node (lf 1466515) (lf 878307492130979886) (lf 1466515) (lf 1466515)) (node (lf 7449731087) (lf 9371981913024715604014) (lf 7449731087) (lf 7449731087)) (node (lf 1925227) (lf 999902483382517820) (lf 1925227) (lf 1925227))) (node (node (lf 14832607389) (lf 3359031) (lf 8781713116566119088160) (lf 14832607389)) (node (lf 1126004372998078618) (lf 1135023667417153620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14430150857) (lf 9298122889031309770816) (lf 14430150857) (lf 14430150857)) (node (lf 7584211025) (lf 8707556835206096961550) (lf 7584211025) (lf 7584211025))) (node (node (lf 8265006124671624773784) (lf 3440993) (lf 108864805060676) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 9372026939125384740892) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 9372081019704308629600) (lf 1826911) (lf 1826911)) (node (lf 16712114389) (lf 8781641049076476379150) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 5436219425) (lf 141304358985967) (lf 8781713109969049321492) (lf 5436219425)) (node (lf 131403519221927) (lf 1135014318951071772) (lf 9445795923012080205892) (lf 131403519221927)) (node (lf 745549) (lf 8412526040109193527340) (lf 745549) (lf 745549)) (node (lf 59930162274341) (lf 891811143516471332) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 12416393365) (lf 3514795) (lf 8781388857392947822624) (lf 12416393365)) (node (lf 516153) (lf 963877534721294388) (lf 516153) (lf 516153)) (node (lf 7583965257) (lf 8412580087702768582708) (lf 7583965257) (lf 7583965257)) (node (lf 62129722662957) (lf 1112503470458011718) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 122606352326807) (lf 3473729) (lf 8191147092427720228900) (lf 122606352326807)) (node (lf 68723839311901) (lf 1035953271707844708) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101141145) (lf 9372026958916594040896) (lf 15101141145) (lf 15101141145)) (node (lf 132507192107217) (lf 6493992582353198022670) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274378863047984037892) (lf 3285391) (lf 140751448047696) (lf 88255274378863047984037892)) (node (lf 106115691421857) (lf 9150422816960100646942) (lf 106115691421857) (lf 106115691421857)) (node (lf 122610245099679) (lf 806234502782550030) (lf 122610245099679) (lf 122610245099679)) (node (lf 2023639) (lf 6493974571253223391252) (lf 2023639) (lf 2023639)))))) (node (node (node (node (node (lf 286725) (lf 17249018041) (lf 8117288049742616723476) (lf 286725)) (node (lf 99517145063587) (lf 3539315) (lf 129757271130206) (lf 99517145063587)) (node (lf 106115557171361) (lf 8855301933377975222302) (lf 106115557171361) (lf 106115557171361)) (node (lf 9371954918371161194702) (lf 1112492471583473678) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1812111379) (lf 141304358756543) (lf 7305631313796454940698) (lf 1812111379)) (node (lf 131404458745999) (lf 878304192522305566) (lf 8781587036667273412678) (lf 131404458745999)) (node (lf 647179) (lf 8412580083304722071596) (lf 647179) (lf 647179)) (node (lf 134706081079461) (lf 1112503468176310308) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 32437673631771) (lf 3244303) (lf 114359947362336) (lf 32437673631771)) (node (lf 1564857) (lf 1080971125033140276) (lf 1564857) (lf 1564857)) (node (lf 8855446076609906966728) (lf 8855337974269622157364) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 110016382146554406048989228) (lf 1112518863621029958) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 122606218076311) (lf 3195205) (lf 8117414159328276348964) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 1080990367493259366) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1117015867253227672) (lf 9371900862525073948744) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303419347153) (lf 8117306060842591354894) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4630683653) (lf 9372081034554964132026) (lf 103364025614356) (lf 4630683653)) (node (lf 6912548903) (lf 3539325) (lf 8117459201921619902512) (lf 6912548903)) (node (lf 1614019) (lf 9298185920734395400222) (lf 1614019) (lf 1614019)) (node (lf 70925010214945) (lf 846775146168942612) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 83418980840616371656237060) (lf 70927023743073) (lf 130852219371546) (lf 83418980840616371656237060)) (node (lf 3288703017) (lf 878304193193394216) (lf 8781650092559614853200) (lf 3288703017)) (node (lf 1679437) (lf 9150422825756193669166) (lf 1679437) (lf 1679437)) (node (lf 1108016365720846534) (lf 16577691740) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 33537319477275) (lf 3162395) (lf 8707709967489032486944) (lf 33537319477275)) (node (lf 3825639465) (lf 900827140743299136) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 9372080995515052818484) (lf 51132995625029) (lf 51132995625029)) (node (lf 1957999) (lf 1071986465699643500) (lf 1957999) (lf 1957999))) (node (node (lf 53328528793629) (lf 3211601) (lf 9445669804630327558180) (lf 53328528793629)) (node (lf 139101174472861) (lf 9150395792063801491480) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846119067) (lf 9372026963314640552008) (lf 16846119067) (lf 16846119067)) (node (lf 2007267) (lf 8117360104038119899150) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11275534470) (lf 141304224768221) (lf 7231970434992514236436) (lf 11275534470)) (node (lf 11879653543) (lf 878300893584719896) (lf 8781532987974186729532) (lf 11879653543)) (node (lf 47834058006599) (lf 8486403086197690269736) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248821469) (lf 990890334647713818) (lf 17248821469) (lf 17248821469))) (node (node (lf 5838675991) (lf 141304359002337) (lf 8707745992987516633114) (lf 5838675991)) (node (lf 132504104607913) (lf 954870334929666092) (lf 132504104607913) (lf 132504104607913)) (node (lf 1941709) (lf 8486511175887282241582) (lf 1941709) (lf 1941709)) (node (lf 7584129097) (lf 1112510066051481648) (lf 7584129097) (lf 7584129097))) (node (node (lf 12684861595) (lf 3326245) (lf 8191291205416773091360) (lf 12684861595)) (node (lf 12416524441) (lf 1117002671837872200) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470535) (lf 9298185936127558189114) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762366017710) (lf 8781316789903305113614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 106113677910173) (lf 3244381) (lf 129754184122416) (lf 106113677910173)) (node (lf 8523341883) (lf 9297942725255005323292) (lf 8523341883) (lf 8523341883)) (node (lf 123709890977949) (lf 8486529217773582450784) (lf 123709890977949) (lf 123709890977949)) (node (lf 8121131109) (lf 8117459183229922230286) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 81605370723245044522893318) (lf 9445872513900345131196) (lf 8117504222524730900500) (lf 81605370723245044522893318)) (node (lf 15906250925) (lf 878297595318222876) (lf 8707800059272789360708) (lf 15906250925)) (node (lf 114912455614661) (lf 9298194933431208296488) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772442787) (lf 1112511164489383968) (lf 15772442787) (lf 15772442787))) (node (node (lf 1261038684137005076) (lf 141303956119745) (lf 8781713113267584204826) (lf 1261038684137005076)) (node (lf 93091568025198314593337364) (lf 1026927929101942830) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966972615) (lf 7822257255745224917044) (lf 14966972615) (lf 14966972615)) (node (lf 15906726115) (lf 1112497972765573188) (lf 15906726115) (lf 15906726115))) (node (node (lf 52229017165839) (lf 3359035) (lf 107763145932836) (lf 52229017165839)) (node (lf 68723839311931) (lf 1080981571400237142) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101255833) (lf 9371954901322555981888) (lf 15101255833) (lf 15101255833)) (node (lf 8657969261) (lf 6493974567954688507918) (lf 8657969261) (lf 8657969261))) (node (node (lf 11208532131) (lf 3228009) (lf 130855037943876) (lf 11208532131)) (node (lf 35738221944865) (lf 9371702681051725103134) (lf 35738221944865) (lf 35738221944865)) (node (lf 105785658228184424664186958) (lf 9298276031209849946212) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16443547861) (lf 8781713106670514438158) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 548871) (lf 8389615723) (lf 9445453623052120358932) (lf 548871)) (node (lf 125906229436579) (lf 3424633) (lf 140753327095916) (lf 125906229436579)) (node (lf 106115288670369) (lf 8412616104405159706654) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918370892693662) (lf 1112503466699915278) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10403111059) (lf 9445881521099734106302) (lf 7231862351899992031258) (lf 10403111059)) (node (lf 1071961176731410574) (lf 1008893184392282123) (lf 8781641079862801956934) (lf 1071961176731410574)) (node (lf 99740291233317385855844362) (lf 9298167914032467279916) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1099008066820260004) (lf 1112518861339328548) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 85232590957989897410068490) (lf 3178773) (lf 130852622024736) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 1144021519816441908) (lf 1564851) (lf 1564851)) (node (lf 1080987069898670280) (lf 9150548929844295155764) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057873069) (lf 1112510068198965328) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122606218043535) (lf 3162439) (lf 8191237164420267802660) (lf 122606218043535)) (node (lf 139101174472891) (lf 1117024662070427760) (lf 139101174472891) (lf 139101174472891)) (node (lf 1794139) (lf 9371954905720602493000) (lf 1794139) (lf 1794139)) (node (lf 1153054011731837136) (lf 103363622961166) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1171591) (lf 70926889558125) (lf 120956211920916) (lf 1171591)) (node (lf 11342766215) (lf 3441023) (lf 8117504237917893689392) (lf 11342766215)) (node (lf 1613893) (lf 9298239963929923944478) (lf 1613893) (lf 1613893)) (node (lf 12987084341976316379168) (lf 1062947928283119636) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 117108525670547) (lf 70926889590881) (lf 8117360110635189665818) (lf 117108525670547)) (node (lf 7583703081) (lf 963877533915988008) (lf 8707863122861712195676) (lf 7583703081)) (node (lf 6241755205) (lf 8486367060699206123566) (lf 6241755205) (lf 6241755205)) (node (lf 9076870067985174806694) (lf 16577822828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 51131384569883) (lf 3293467) (lf 8117450185926272122912) (lf 51131384569883)) (node (lf 4362543129) (lf 1026927930309902400) (lf 4362543129) (lf 4362543129)) (node (lf 12544308438262509879316) (lf 8855301948771138011194) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826438291503) (lf 5682263785514463297550) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4362346527) (lf 3342673) (lf 9445723847825856102436) (lf 4362346527)) (node (lf 139100905906333) (lf 9298023787849274884120) (lf 139100905906333) (lf 139100905906333)) (node (lf 68725718605909) (lf 8412724220483030745172) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023651) (lf 7231970431693979353102) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13423149208) (lf 139105067049149) (lf 7674728321559367811092) (lf 13423149208)) (node (lf 12416589993) (lf 954870333587488792) (lf 8191246184813662093372) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 9371846801737359360040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248821457) (lf 12013797408) (lf 17248821457) (lf 17248821457))) (node (node (lf 14429659287) (lf 141304358969537) (lf 8191246166121964421146) (lf 14429659287)) (node (lf 1080969475564880040) (lf 1035935128222482476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7449747535) (lf 8855464071760653877294) (lf 7449747535) (lf 7449747535)) (node (lf 6778593321) (lf 1112518862144634928) (lf 6778593321) (lf 6778593321))) (node (node (lf 103914654638229) (lf 3211569) (lf 8191345248612301635616) (lf 103914654638229)) (node (lf 11585104751533025091634) (lf 1144024269602144328) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038163) (lf 9372062984415078187066) (lf 14967038163) (lf 14967038163)) (node (lf 9372022478413690945710) (lf 6493947546356924235790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 123708011454623) (lf 3162463) (lf 108864268189756) (lf 123708011454623)) (node (lf 12953575611) (lf 9298023790048298139676) (lf 12953575611) (lf 12953575611)) (node (lf 139103053717661) (lf 9371972933313251541088) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566549) (lf 9445624756539425865742) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 113260302033030) (lf 9445872510601273245884) (lf 9445669795834234535956) (lf 113260302033030)) (node (lf 15906349229) (lf 954870333855924252) (lf 8707854102468317904964) (lf 15906349229)) (node (lf 14027399367) (lf 7379481350381815316524) (lf 14027399367) (lf 14027399367)) (node (lf 6778806341) (lf 1153019921635999776) (lf 6778806341) (lf 6778806341))) (node (node (lf 10805780631) (lf 9482770506747171569856) (lf 6493992592248802672672) (lf 10805780631)) (node (lf 103915996881045) (lf 1135002771931029550) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966972559) (lf 8855274923874838855732) (lf 14966972559) (lf 14966972559)) (node (lf 1126030764565946594) (lf 1062957276212330564) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 86441664369572614550798358) (lf 3522875) (lf 122056797306916) (lf 86441664369572614550798358)) (node (lf 68723570860077) (lf 1026943873429831776) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101239497) (lf 9298185939426093072448) (lf 15101239497) (lf 15101239497)) (node (lf 70926084186161) (lf 7674566188674247294990) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29139809902627) (lf 3244397) (lf 122059079008326) (lf 29139809902627)) (node (lf 70922862469153) (lf 8264925058224903012382) (lf 70922862469153) (lf 70922862469153)) (node (lf 105785658223678075989245982) (lf 9372026979807314968678) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 991351) (lf 6493947549655459119124) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1204359) (lf 16980599019) (lf 7305649324896429572116) (lf 1204359)) (node (lf 125906229502117) (lf 3539321) (lf 7305793455477668479024) (lf 125906229502117)) (node (lf 7121298999747529801888) (lf 8412670147600688250910) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70925010329693) (lf 1062947927880466446) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 29139004497941) (lf 2105473) (lf 9445471640749164757018) (lf 29139004497941)) (node (lf 26941189365801) (lf 1035935127282958366) (lf 8781713137456840015942) (lf 26941189365801)) (node (lf 1925325) (lf 7379508373079091216430) (lf 1925325) (lf 1925325)) (node (lf 1099008066820014244) (lf 12617932860) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 102815008776339) (lf 3293461) (lf 7674638256163890004000) (lf 102815008776339)) (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 6107603027) (lf 9150593965840568942644) (lf 6107603027) (lf 6107603027)) (node (lf 139104396091565) (lf 1071971072536854608) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8191210140627843104918) (lf 3457353) (lf 7674737337554715590692) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 1144050657881211000) (lf 103916399599773) (lf 103916399599773)) (node (lf 14967087323) (lf 9298185943824139583560) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011597390000) (lf 120955809267726) (lf 1153054011597390000) (lf 1153054011597390000)))) (node (node (node (lf 10134610055) (lf 68726792364093) (lf 140747421515796) (lf 10134610055)) (node (lf 11745419399) (lf 3178881) (lf 8191345257408394657840) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8486285992607378423848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 12013748250) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117110136348821) (lf 70926889394241) (lf 7231970438291049119770) (lf 117110136348821)) (node (lf 106114751783085) (lf 1080971124227833896) (lf 9445804943405474496604) (lf 106114751783085)) (node (lf 14832771277) (lf 8265042160611307880494) (lf 14832771277) (lf 14832771277)) (node (lf 6913040425) (lf 17181335680) (lf 6913040425) (lf 6913040425))) (node (node (lf 51131384569877) (lf 3440927) (lf 9445615759235775758368) (lf 51131384569877)) (node (lf 8120639513) (lf 1135014321366990912) (lf 8120639513) (lf 8120639513)) (node (lf 14295916693) (lf 9298059835337991585850) (lf 14295916693) (lf 14295916693)) (node (lf 110621361578709332299202606) (lf 6493920524759159963662) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 35736342732825) (lf 3539285) (lf 9445795905419894161444) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 9298167903037351002136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68725987057693) (lf 9298185950421209350228) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056403) (lf 7305793436785970806798) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1409180) (lf 141304224653533) (lf 8781532965983954173972) (lf 1409180)) (node (lf 59926672416805) (lf 1035935126880305176) (lf 7674737355146901635140) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 9298122875837170237480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005126304) (lf 882803943993278496) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14429708439) (lf 141304224751857) (lf 8117504225823265783834) (lf 14429708439)) (node (lf 1482931) (lf 1144021519279570988) (lf 1482931) (lf 1482931)) (node (lf 5302181903) (lf 8855473078959908634670) (lf 5302181903) (lf 5302181903)) (node (lf 8120770601) (lf 891816092325429308) (lf 8120770601) (lf 8120770601))) (node (node (lf 12684861589) (lf 3424565) (lf 8707863089876363362336) (lf 12684861589)) (node (lf 1126004373065261234) (lf 1035944475614822484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14430036119) (lf 9298059838636526469184) (lf 14430036119) (lf 14430036119)) (node (lf 62129856946257) (lf 7674539167076483022862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 123708011454617) (lf 3318163) (lf 129754989428796) (lf 123708011454617)) (node (lf 12819325103) (lf 8855464061865049227292) (lf 12819325103) (lf 12819325103)) (node (lf 9298167940976811278492) (lf 9372026976508780085344) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 7852433461) (lf 8781587005880947834894) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 3288604687) (lf 115457138711704186634747966) (lf 8707863083279293595668) (lf 3288604687)) (node (lf 11142328850567662002214) (lf 1035935127148740636) (lf 8781650085962545086532) (lf 11142328850567662002214)) (node (lf 1646789) (lf 9150368781461153497132) (lf 1646789) (lf 1646789)) (node (lf 7315693605) (lf 882803944261713956) (lf 7315693605) (lf 7315693605))) (node (node (lf 10805780629) (lf 3162371) (lf 7674584212968361459744) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 878307492533633076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223439) (lf 7379562419573154644020) (lf 6510223439) (lf 6510223439)) (node (lf 59930565189677) (lf 1153029268759904324) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 105014166282395) (lf 3375425) (lf 7305703376888051138596) (lf 105014166282395)) (node (lf 68723839311925) (lf 1135030264486920288) (lf 68723839311925) (lf 68723839311925)) (node (lf 14295834777) (lf 9298194946625347829824) (lf 14295834777) (lf 14295834777)) (node (lf 7583965233) (lf 8781370833098833657870) (lf 7583965233) (lf 7583965233))) (node (node (lf 55528894341157) (lf 3162479) (lf 122059750096976) (lf 55528894341157)) (node (lf 96718788228421268288176160) (lf 8412526032412612132894) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 123710025162911) (lf 9372081032898448162936) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 8707556838504631844884) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1597587) (lf 17114816731) (lf 8707601874500905631764) (lf 1597587)) (node (lf 1026919682631049378) (lf 3391869) (lf 8707746005082144538672) (lf 1026919682631049378)) (node (lf 9445602264933327044768) (lf 9298167906335885885470) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70925010329633) (lf 806234503185203220) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83417800140907063963435012) (lf 70927023841345) (lf 114359544709146) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 1144021518340046878) (lf 8707854109065387671632) (lf 3288719401)) (node (lf 1794243) (lf 9297969756748374245422) (lf 1794243) (lf 1794243)) (node (lf 7449927751) (lf 16577511494) (lf 7449927751) (lf 7449927751))) (node (node (lf 981886983818403986) (lf 3424537) (lf 8781442900588476366880) (lf 981886983818403986)) (node (lf 2023575) (lf 1080971125435793466) (lf 2023575) (lf 2023575)) (node (lf 14430134419) (lf 9298194940028278063156) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 1112518865097424988) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1318945) (lf 3260747) (lf 8117504231320823922724) (lf 1318945)) (node (lf 106115557138589) (lf 8412426949922274918424) (lf 106115557138589) (lf 106115557138589)) (node (lf 14967070931) (lf 9298194951023394340936) (lf 14967070931) (lf 14967070931)) (node (lf 1007699) (lf 140747018862606) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13356032135) (lf 114852675792889672121417788) (lf 8117360107336654782484) (lf 13356032135)) (node (lf 1384489) (lf 878288798956634136) (lf 8781650074967428808752) (lf 1384489)) (node (lf 1026932878649893058) (lf 8486367057400671240232) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 141302345490641) (lf 846775146571595802) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 954862087519248530) (lf 70926084087873) (lf 7305793443383040573466) (lf 954862087519248530)) (node (lf 132504104607919) (lf 878297596391964716) (lf 9445804952201567518828) (lf 132504104607919)) (node (lf 15906480325) (lf 9298059828740921819182) (lf 15906480325) (lf 15906480325)) (node (lf 8121016393) (lf 891811144321777712) (lf 8121016393) (lf 8121016393))) (node (node (lf 103914654638235) (lf 3195173) (lf 8707755003485306273824) (lf 103914654638235)) (node (lf 16711622837) (lf 1008916280780783688) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 9150593969139103825978) (lf 16443416773) (lf 16443416773)) (node (lf 140203907735727) (lf 7674512145478718750734) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 53330676293657) (lf 3490135) (lf 108863462883376) (lf 53330676293657)) (node (lf 4362592287) (lf 9372026936926361485336) (lf 4362592287) (lf 4362592287)) (node (lf 105180088500219139439820828) (lf 9150593984532266614870) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1728691) (lf 8707745986390446866446) (lf 1728691) (lf 1728691)))) (node (node (node (lf 13691617436) (lf 139104664527037) (lf 8191246162823429537812) (lf 13691617436)) (node (lf 11879686309) (lf 1144021517937393688) (lf 8781541999571487998020) (lf 11879686309)) (node (lf 4899528773) (lf 8855464068462118993960) (lf 4899528773) (lf 4899528773)) (node (lf 15772459235) (lf 936847139521822752) (lf 15772459235) (lf 15772459235))) (node (node (lf 1261025489527685140) (lf 141304224686273) (lf 9445669799132769419290) (lf 1261025489527685140)) (node (lf 1482805) (lf 900827139535339566) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 9298239972726016966702) (lf 14027448519) (lf 14027448519)) (node (lf 7449976939) (lf 1062952878165819452) (lf 7449976939) (lf 7449976939))) (node (node (lf 8117414157133615939732) (lf 3408183) (lf 9445795903220870905888) (lf 8117414157133615939732)) (node (lf 1548349) (lf 1144030866671910996) (lf 1548349) (lf 1548349)) (node (lf 16711868629) (lf 8412724209487914467392) (lf 16711868629) (lf 16711868629)) (node (lf 7584210993) (lf 8781343811501069385742) (lf 7584210993) (lf 7584210993))) (node (node (lf 1008911880453079196) (lf 3490145) (lf 114362363281476) (lf 1008911880453079196)) (node (lf 17114325167) (lf 8264898036627138740254) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 8855473108646722584676) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114357) (lf 9445723835731228196878) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1225023082331373582) (lf 141304358985951) (lf 9445795896623801139220) (lf 1225023082331373582)) (node (lf 105015240155279) (lf 1144021518205829148) (lf 9445804930211334963268) (lf 105015240155279)) (node (lf 876621) (lf 9297969755648862617644) (lf 876621) (lf 876621)) (node (lf 130307497681093) (lf 1112497970618089508) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 12416458905) (lf 3547567) (lf 96767761055776) (lf 12416458905)) (node (lf 466967) (lf 1008913530995081268) (lf 466967) (lf 466967)) (node (lf 7584096337) (lf 8486367063997741006900) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930605) (lf 990900781685899334) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 105014166282383) (lf 3506497) (lf 8707655926492527198244) (lf 105014166282383)) (node (lf 68723570810925) (lf 1080989267981631588) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711950489) (lf 9298276011418640646208) (lf 16711950489) (lf 16711950489)) (node (lf 132507192107185) (lf 6936714440123032567822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274414891845003001860) (lf 3309935) (lf 122060555403356) (lf 88255274414891845003001860)) (node (lf 141300197744829) (lf 9297996769550045495326) (lf 141300197744829) (lf 141300197744829)) (node (lf 140202699612319) (lf 12013649934) (lf 140202699612319) (lf 140202699612319)) (node (lf 2039929) (lf 6936696429023057936404) (lf 2039929) (lf 2039929)))))))
set_option maxRecDepth 524288 in
private def p42323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13342648485090611ec31b943d1f9a3f2c7e48fcf1f6250fc44187091f8e27c44fe89c9288a3db4321860d0b463d5409784f70b815116241847b0c4650e2a21c9f128834c6c2e0543f8b2e220c31a860ca86f473c12c91f08c6f225c26684cf09a21324242848308f650dc38489f113fa272427b807d287650f47e68fc91f6218dc7e385c1026e048c0978f3d00b23d5424a933ca87b1324a1a543ba86a3db231bc637098a05542cb860d0ba6175c44487e310cd50e609a85c0a86f13442648fcb286b00bc037542f890a11ec949942f249d50ce262933aa863121423d913f224650be12c8708a85b1ff43fc8610a857125424894298ffa1fe430354278cea19ec8da542586221ef435449e993d210daa11c1810316421a496c9fd12592156441860c9093212442a87c0a84300d42358454a83f1c24a0ed40d1395506e202841306415066249941785ba0b6c011541590061f02a09c8f50e7e23ba4a8c9d712a1504620988f4a81f05ec0bf8320a81b275c4f9460f8982017a305c60f0936182a9b7c49d09461822448c7f907b64dba1c8c7f911210d561cc881b10cd0bd616c839105ee0bd41aa820b011a008aa05c4770881502616b80b1067a0bda9fec2d927f9501e3c0850ca80b0bac07c80b8a8070944023540186160c1c0ce49a39346123a9ffc987134d4ff61ec8354a7f70f5420c53f98afe01229fbca1b13d94dce9b982e6a7eb162c2c288cb27e71f7440453f187aa234c20f53ef8682011a1a8c2d5020e0d429f6c2d506a14fae1858307032528ae4bb8a29945628a29f4c59502d604229f3c317083d4f960ea841ca7c7021c08449879436261a9f0d32d086d4f7e0639340a7bb273c50c89a4930326044c18a26a7b703ec02449579422255a9ecc09b05cd259e5158966a7af087c12853d5845a0a241838250a7a70f7414453d183a601229e7c2310d554f364bc83f0a78b0f449e253cb819214542a553c98ff217d444883170ab14f1e04b937da6fa0b9a9e2c22d05760a229b4c7f726d14f0e23c8508a78314cc3e053bf87a6107a9dec10100914eee1ef873f045a0a4a9dcc7b710d14ede3fb834926d14ed61ef8748a71b1f849c653b381f602f29d8c34107aa0b1c20c53af88324eb618a825090131fdc1a48808a7431fdc40449b9816a174a4add3a1137123fe47f895a85cf0b4c17353ab8ff2205444653a9944226ca9d3c12d21094e969ca80e2a7470b5c1d083390fca0bda9bac7fb26e94e865158a0aa73f0b64410835ca73b1c5c435539b92f6283e5088a0ea7331f84434539781ca4e5647e8a1485f70b5c17d53938e7e0a329c8c81510cd4e3e16b833905ed4e36389886692ab4dc4506419983e23fe20cac195062e066247dc95511f62474071538b91fe26029c4c101008d4e1e32285d0a6d74dac072491f9422247a4aec09501c12406181895d12024e1648d80e4a70715d42bc804ca7031fdc3ed9375061220229bfc7f70fbe0cfc404537da6ee03829bdca211239280e4808a030f414de69a9891aa6ef4dc448e53758cba1aaa9b9c97926e328844aa536f904222429b6c90112ba0c0a97dc30325f6246a9b5c91f142225ea9b4c7d910114d9e2be804aa6cb1ee41905363902a1f029b0c97707e14d7e2bf857b0099248e40a886504ca21a247ec8fd12454d7616c87f910421f029adc2d705e90be616b82f8a6b303ec026535787864d56408834f85aa0d3a9a9ca2b13710a3e40a888e851b0a3418a828ea69f4d3c050535183ce08f29a7c98b122b27f448a534d8b3a046a437c2d906ae1eb419042f385ae0bca435c86f0f4a21aa9a5c2d910360d6a9a4c7e110da4d1e3da868ea68b0b641aa53438fc621b29a0c3bd0d2f0fe418192fb12ed1a463fd82350cca1aa2210c6910f4e1a5a20ec421060e107299fcd791be2227c6f9533d811a046a99dc15500b14ce63f3868ca66f053402c533581660162208c41108060c82999c55308a527a64c686d911f323e44f4533184da4cbe263805aa65b27bc995ca0913114ca618a84188a9b1fd42a6494b898a056402c427984f20c0c4a58a1112c111562148454a64f130402d532586820d1c0f0532384be016a4a6ca0112994c8611886aca63f01bc038804b0092035c1ee834725b94c7625886750e0d4c6e4fe89c8a633108c258867d005210da98bc6e509494c5607980b8a62700a4211843704024c464c6894593ae2512987c52b0b854c362d184a4a61700a4120867b03f94c260258049260f0d1c128530594422812981c4bb0a15263e50c898ea603006402552ff8eb21c1a97ec30312a64bee515895ca5f3092c02552f789721df497ac4e30a154b861f0881525c1240e50c8902a5e703b419052f19432249a977c92914362412976c4bb00b525065048940a5d7139403852e98cee1c1a288c497093a1422287c50f09221442973c2ff06020fd2972c5b30f9e20f24efc9e113bd4b8e28a8548a5c31fe42fd88c711214b7e0548022a5bb1fec1188320a5b70f6c41083588413082401152d9898210fa96bc3bf03660fe23a1c7f90e864b5611c86aea5a71cac1148276a5a34b3c6f686c918c94b3e35886b718d14b3635886b51b454b2e11886a8a5931564067858ca58f0c9416981f706e60b926e0c7f30fea3702962c3bb077a329a961c32506c20fca960c20500452e9e192832f174d) (ReplayFast.packedGroup 6 0x135426b84d309961324242847b04b2120438489eb13e228644fe892712e213147888e0f1c1a3f4c7eb8f6f0b2e50fc1f38161288e3cfc09893e307063d5c1a68149023e175c00f809110a6492a788c47b090a096438489eb1432249c26984cb249e3c448a39299108e50dc091812702624364834859d011a047c9a683d906ad50de26284c9286d4cee4a5933b20d14a6626584d3228e13142649299286f252c834943502c24cee02c93e302924362927c47b090a096438489ed1436253c4f58a19124e135426584c90b2e493c1f3933b110650fc30381610322062c0c787fd288e50bc9f094319c8600bc4c48273286150be09381311fe94f869f1902ca67713244a5906d286a04c40b0818b27c64372927c4d5099613248a5943f02c2062c8449447200b401409593e28903019426a84d709a6132c2648829098a12047e98fd70b2e493a240c82900ca134c265848123ed4a6609181270bae167486c4481898a13542658295099247ec240818b287d019603291cea517006c25250498b7e27ce7e789a68c6b27b450d89a6890350fc0c8863480cb0194240904913e64a2c99d864f25314cee0328481106e47b2945d05f13e5244650d8910a0bf12ec99d448193e619144f984f5286e4a2c03291f1099212dc284845b0a1a252c4198475090a120423d905f09b2514ca17878127c24982a17c485090211ec9f0925ea0bf1214240847b24b6417c9f0c027263a19d49f049139412244a945d28b13e54dee25b933b89924f0a945c4c90c6612dc9e14f01924e28644c249bd942226f24f9d1eb00ca132426884cf099a4cec4f9928b1e0201f49bd4f01a09220a40c0807300de00e401b8f01106e3c1c7829297285e4a62780c1811dfe3c049479291285f506c1438643110623bc0f0834b06414a2e945883725254dee89f883722754ceea1984c5099a133c268806510520a54264807d227e3db48a0913d287620cc0c8818b0c6a450a928c02f009524f64ba893ca49f50fc44185d70ba2181c0a480d703260f4c2af88eea497434c25246358b2e18d444185d10c0e1ff428c855f0a7623bc20b830521a6129421687c1268a209a869c6ed0dd61f02824c833106a4a324f9cfcb106e3f1a4e2c4c9030250d24d9c93b250e1364941493b899e133494a44f7a6f626ca032c4c9090a120c23d84f7127601947d892512496136c92784bb285e448c32093370a12412499d924d138a51742e189cb13ae27cc86949c58a562712a17c065127601dc7d850d3a8921c22032c93b09ee434ca1b9471097651b499b806509b64ceca3a942f2516417c4f5813714320164493813d27c6433aa3ad0d328e251ce25d84c90c824f0aa38c4f723d551be23c850ea8db12ec99b84c9090a120c23d8fcb1e7a1c244f889fd139251ac7e381370b82170c309852b0a1211cc7db546b89764cea42ac64310a951a607f824d009d519e3d387b510d95196441874aa8b71f64436545990360d5aa2bc42d0f81512e03b913ea1a724ec88280771f25271623992429277473c27b84c91276048c4e2944d28b12716091944d227204c409a945a927713dca1b848508f624ec4e2944b02ea47ac868870913e227f44e481750302433c26c84bb0992120c23d943300b243340e485c10a1a185c869544b89921214241847b286601bc00b908721a2432c8668709097627c499b89fd1fe627242e085c30c2614ac2848473217d421e09e945700b1271649d84f7286e50f40b091eb09764cdc242847b23e21c244f58a19124e4f8c815493b899224ec4c4c02f00e124eea1e8989210e0f9c0b084f7286e09cc03483dd289612ec976805928ce062c0c2814928ca0a54242848308f650bc38484d91e0e3c1494692970c320a142e0832104e227141268a1b008e24ec06e81c2a8cf121423d90d10e1251964f68a1b129e0acc11f944f88f2012aa25c3dd00d209cc242847b1dfa4a1477d90cb0e12062c0c289ed2506286c26c894f250e50c61598285047e0c84a11c103008d421e27b913928625074a119087289d2626a1e84f7286e1324242847b020a00bc038827307ba44141f38989032e032c023823f0566253c50d91f113da1c224c4c4f7286e13240178071287a47ac97683dd02c20a540c789889d3f0d0c20b4989899200bc0388487090a120c240847b04e247c474f87090e4e27ac4f7828b1432282412289271312012c084845b08ea00148ee8675086d3a7e264802f00e2121423d91f11d3a3a7c8f98709050a27ac1908a19049a249c02393e301f240aa843d13d09b212ec241847b227a421c8a08149289644ec8a194638c2e1702a30c2ed0179517ea0d81e0a8bb048c02c5459a8b205d4865812f0256516e940894b20b55166091943300de4a0400b812f00b2432ca2bc4950235515632a9406a7c7121c24193e2a8a7418c3c09064a8a303cc024544fa272513625d8058a1a7434c3c090d4a8971324241847b0f021434309864b0b8244eaa24c25325d950de129825925da4a1231bc9fd12e113de242847b09a21334a1b863702c251247e58fc91f621c244f589f1143227f449389c909ee01f47b681791eaa512c091812f00b213147e3544b890e120c23d81090b82021c7e3894b1e79512631b84cd289206048f7544980fa4412a23c597098a056431a94458a7a174a7e7ca1b138918de26884cf286e)) (q (ReplayFast.packedGroup 6 0x15263fa854893ef1fd497148018fde20022a5c7f50a9521e63f8887890f71fc443d48758fe221d243bc7f110ed043e029810e821b014c086410b80a6042a227c425089d1136212844c93cf1acc96749e18d664b32084c05302110b9616982e485d30b4c174406780a2019a225c425089526ce1dd92c293070b64a2c4975936624ee265893a92df260c4b749259306249247bca1111ed25ce4ba8972928f25d44a3493192ea24c248cc9751231242e4ba890a9333286c4cc493f943624fa4dfc9e1137d26d64f089b492672784499490d940224324cbca01132d121e510848693af288450f4969944225a24e7c9d71475268650489e6932728244c949619432258200aca190029267e50c89f6933b28644e747a1940e1e82247c99f091d266e4ce848e9333266c24749639342123a4b0c999091d0c0e4b1830291ef2584181401591ee0052a1ec4b12879502e213940aa79f1fec9e7428f8ff20a3a9d8c8d327614c863fd932088b310a422c445188521142446c7f911192e9e1988ba686bb0b641ae435b85b20d6a44ac7f91129223e3fc888e8a4710ac291443d884e10f2449c7f91125024e16e809285ef0b5c17b46ab8ff61aaa96ac7fb25a91abe3fd86ae8d4f1fec35352c78faa4b1a965c7fb25951aa63fd86a88d5b1fec35644578852115a229c42908a519a621686688877109c21d4443884e110a220c427088107ae16d81ea8ab31ff42ac53b389e24ecaa12c7b3284951e62729434a8ef235c9db4dc18fde370296cc42725b127f607f81e293a727f44e95475806a03cca39c471009151c619080f521130bb405c459b8b364222a36c0ff049e011aa2ac0f3288a093c123940f28aa0762a2ec27b064127fe4eb89fea8b721cc39a41ef83de027aa2ad40f08020aec190803700d9514e08081e29c8712f421385391c8550fe079943ea88f103ca21c03100660c82a1fc0bb002e011aa1ec43728774cb438353e3884e12f429c843ca60b20dc2e0495f86061e84982895ea76700e41428070a5b71f844365277867602e228dc51b0b5149260c28320a11316643e049b39366134c26a92a689f3168476d406580ca13e43b591f8a0f75074385505f898a01624b2c3031306259227cc4f900c93b6e478945b11e524a650d8928824f049c09781352111049e8a2812721ad111e21384b508790196223806509a650f48ea4ed9896a49da4f6ced91db60c82493c42b094910fe213843e88f749144189248888f0e0c03284d709a6111c23d89271fc250fc12c84d309ae1324a35943b1fb1272616c92da938b2cb459c88a3166925c64e489fd1315249e1c19473088d11ee1c1943f0706111c03284d3138a481c26984d520be50cc264848508f6096425d9337289a04f4a2a94470e1227ac4f68a191436249c4a7802f286a26240b081c504e641ec02383e912e14dee40f8390a0f743949f1907aa56320dc384527788e6142282fc4c9090a120c23d92b904b250cc95888370e821c2430989f113fa27242e184bb266e142483c852b08e649da4e2c9c5088f0e0ca1f937b287a0e0c03284d509a60a54264944307ce12ec82f92b9255e4ecc327841d10d64aec41a8447166e156c2b1843d1aae117c93a53b3a55e14343c0841d10d64ecc95d505f87060194269943d26f6096482f86130e8247faa23c833106e4acaa22c02f008d510e264914f22ae0964a1dc7410c2650ea9bdc3830c8a4dec1c1435985b20f641ac543f824651329d9c835276550f61c1863928791d06242848308f620dc3a0543da0be0e0aa1dc4bb278550de3da86ed0d561d3aa18c6250b814f8616c8358a76718946b2533b906620dc7ef435785b20d5a6aec833106e4552223cd7b1aba14142238d56921f249c0508a19121d0e0e03284d709960e0c7ca529982020782927c14d01ee076a1c1c38300ca134c265943d030247da802c5190f813c463189444940b0d0c0234939849a03e4023438380ca132c1c191d08e83510c3844487940a1e821c1c0650e82019426591f90706019449c84871e21391621384c11c8711dc21e4e0f8286023405f4487a00a132c0c58487024e04d486b4487a00a063c0c5819102c20f9c12c84cb0992121423d84871c1e1c244f589ed1432286c493894f005e26241398285056608fc023924f1c8639140818320a49f03ec9f04e0f906e47d24b8c23f0565121e1f3825909aa132c2438485090611ec95090dd106e1c244f589f1143227f449389711392383c08483870b86020c16f85252765401626b84cb287a3e527abc019043524e603284cb220d12064f089388707019426b84d309961324242847b098a12041c192a9254a3f4c8a3883304b21c244f58a19124e50d40b08f570246049c09890d920d21674046853d023e017c2ec80bf0fca0d527abc4c509a6132c99d43838c620e0a5d7cc0b03522eba240c647070701941c184811e23132c26b8f94890312043a0c4d3099647da240c481099647e2240c4cb0992121423d825909021d0438489eb13da286450d8927129e50d40b081910316063c788894b285d3c461f384cb0992252c70793e11c8a50c2707c4d5099643749f1906c8e83132c41991fc8903096426a84cb0992121423d914d229620cc38489eb1432249c2408161031642244a590048903165c262860d00e601bc3a0928a8707019426591f900ca) (q (ReplayFast.packedGroup 6 0x1cf4af7c2390d5157b61168250abd724944f155e9818e0ca4070891b123a4d4c9b885490f360b9aaf3c5a302395796011941704660c8240cc0c5035a039240bc81710321292af1c3cb10ed0a1e143817f00e5578626281550ba5577e40993ecabbb1f3c2dd883cabb707541cf841aa9eb00eca7a55d9901a21daaebc7cf065e0ddc9ec55d5806a114c2b38048aba723141ef873f051d57463e480e12b9f4e5440055cd87820fd2ae5c73b112557261df83f4ab8f0eb4a0455c5818a570e04d80e086b3044c1ac55c1ab82312c62386b318895706ae086cd0d823642ae0cd9d0d6e36529eec4cd0a024f742f355bf91620cc4400939b07e956f640a8390a8c71644a3155bb8b2e13b42525575884a55d2adcc6150a0156de1f08894ab6b18843b08500ab33191cacc55a5827a56922c7c5d30bb6163c41495b392c227ac38455b1893a4dbe9b7860707c2223aaaad555267956be0c081e0ab5b05042ce85d2ab57056402f55a98a6614ec37455a782864cf2ad2c17903b552fe27694beab474c6c2de46e78e4a1c7c40b86e6ab4313bc0c0806eab3f05e40ef559d882a078a4d7c41505a1242e48589ae928f251c4fa5575a7d21b7caba559b9106182aaccc8570ba1565e2c98998a9af021ca6b524b8852492aacac0290cf64c2c9888436a87b108c33a876b2879564e2d1819aaa5b54b425255738fd255caac8c24d048a4b04ac7c08b06415636aa082b5019651124b1d45912c5562ea7f85e8ab13206c9f0554784ae551aac3c0fb2889551e36f957b2a8d561626094a683fb4c440fe5583a99a10daac0d45d2aff063c037557d802e02f233fc5a10b3e19faabdd40d12c555e6014867d087155de01a847127b555d64c9899aa93f155c2294f1182860162707c59702b23c42307c08d1c1e527c3075573842e4d6aab8d43507ba26220c8c4ef032250d2925c4e9249555be0af8058aadb11c450d5565895e559421a4a1b89d600d450d556b806a10a42388a00aad313140a48058aacf12bc29594e72acb25c4a685563906218942e2556186360a2aaafc675287955763318458aab7175c2e987e3102e1f02aacc0872a4d555e41083db111d55561ec811ea9cf009ca73555389de062ca1a555184ce016aaa7c7530e0d55362d385a50cff19fc34287c0891f4c6c247446988d210f2aa5c993125555262609322aa8f19f497f5541805e51745109540aa8b18c42e855438642550607c9444a5ff1b7c97f553f820603c419054239442508aa9ec7890e4154ee2c995270c3252569789494aa7313644b04a1b88a6286c22a545d80de5174038553788ee54c248cc919139954d608182f6aa6700bc98f545d87ba5172a98c02f25f1534630c94d0aa5f023408f552d823e208c1ab552b8b2e1742a94c20f0045549e0b294618b2a04220f7c6470ba100560f7801481fb03f4a30444f889a113c2698548aa4b13c4037524983124922a91c6e90949548628a85490a5e4ea44dd551f87b620841ab551d81f2510aa8dc03f0641546604380a0aa2f08b414555158c2e16f2a89c4c704da017aa88c4c704ce0172a87c913125554361a08250aa1702e43f580baaa1306042779434aa0f13c49d9940f28694b3627892cc8dd31ba4373c6e70f8153ee26194faaa0b02e405d87eb26b5540e3f482faaa031a643a454ff93322742a7ec427097e1292a7dc71f0e46215c3ca54cb89aa532a493c01d0435166e42e884b0b36249c3e054f987ae260aa73c4af29cd53de2789434a9eb13ac03854f388be53aa9f4c4d527d153c623b8048a9df00bc0e2817f02f653b65108046a9d719ec21b54e982025302a73c52b086953961339326a9c7205444a54e187b6208444a54df918621a2a6ec06f006e0c82a6dc92d091d5366335871ea9af16544d189310211535637486e729a714d429f87c0a9a316442df52f381fe4bcaa67c45b2779532e33d845f299553364c78984a99710dc34f8985131e1132a53c541294d53263f188688d1312fc34494c788ee10faa58d4b12979531612f8056a923009ca4854c38a3a024aa60c46b006a0122a5fc8830c0d52f6043812d021152ee19094b981a2035401154b782aa131402e54b5896620c43b7870ca96714ac01384b30df21bdc2e1897128fd52c6780947ea95f005c02454ad930a164c4b0530d89da4c32a55c43d29531f9c34754a788ee10f2a52c0250406029433585250885528e01a8022a943154c22844f9882a190c44184f8a93f02ec3f48217067a4d6aa4ec49100b1526e080804ea9330164a4bc491286952564e185bea927510c02354918e0e4cb4a3f548f93d64c72a46c4c100b1522e09e8056a913128c3a25487882a0782a42c1e70045520e20a8783059d520623b804e947704ec51d46838d061a2c3e048558b462152a3fc52b087151f644188f0a8f703b4510545993fe1ccaa23c03508d6012aa1bd2f10b2604240098960821b164c043810ca7d31a7c22653cb889a1ccc4cac9ff13294cce12582d0a63f092c02352e38802511a967c0f3008d4b361418070a59313a422952c389d600ec03a4a3b811a02ea510c247049e0c8250fc4eb007601ba4f4c42313d1286e017931e94331eb4a1b4a118ffa4b2242ac4ed10a928263fa93ca940f014c9f44a0189ce4cca21ac423086910e621184388867108c2194437884610da1a9c2d506a5) (ReplayFast.packedGroup 6 0x53ccba3d3ff0a01559e0999566a8f75d1c024947b00955d1e019803125e62884027574584de016aba1c15700b159be25b966eae8318cc286573fa8f25a44b9ec3dd05155ceea9f804cae7300bc9de57378d3e27a2b9ac0f3288a0934a83573389be114ab98c4e709495cbe22e931892c713644b1572d8156008ab95ca03143a20f2a2bc42b28ad55660a4944c824b0494aac5519824a5462233c4df08ce142ab94c4b31f9e4fdc2df848d0e0d5c9e3c292f4ae4b10942c884d312c15c8e2fd8390ae4311cc96c443b8cd610ea0fec1fd086d5c7e270850caa731644a9c555f8846557ab8ec46127d1553e36f954eae371e1423a84b525e95abe27096aeae3309d49775717810e4bbaa7cc1cb2ca91d361cc94f88e8f1d3424e8746a60b1854b1089c326095c560468118a90b10a401f9484ae27204441e57118bc2039ab87c09d0b6a485205ac7eb016a54d2b86c37f03ee0b92b85c33719095c2629e82f6adaf0f1cb6b5707818e0392b82ca0f10015c0e0e28046a6d70314197936b2b915c06328850cadff259c4a956e98f965ba2b7ec7d105cd260619887c506ce20441fa898110755bee3e582e4adf30ce4b7bc7e526b55bd645e951b8f96546ab79c24b04355bc640893ecaddf0f7c44956ed913e5bae4068878add34e6ca8d56e791fa2062b72c977145221dab71c80d0782254c9b888ff145225e4513887907ea186441e56e1865e28d49c583f8a69b4d3402355bf8f8a56fab6fc85b0bad5b764098878adb71e6c2a456d986761fa410a82f8adaf204c2f18878adab0f4c20d56d3867e0bdab68c33f0fbe4d6ab67c7eb016e4e3ab66c78910b21c82b65c8630e41266e995899aa7f70d1446793faad9305d409e908700b2005cb63c49100dd5b1644381830c194bbe0b58a0725de589ab61c3a308395b061f4883511815afea5e9054ad7b05d4a7b56b382ba5aca02fc14900bd218643087c0ad77155c3528320ad7312ec99b56b784d2016ab5ac4a10e9d5ace134805ead63194428456af8c821422b56c4bb2ca55aae19e82f28e6f01f48994731807626b439b89ff091a1cc2a50c4e7294159662a996588bb712ac2ed56a9805a4fa2b53c02f293a071403656a593e61702b51c4a100455a8607d804e86f30de41f8569f80321a4422a569d89be11bcb4dc03508a95a6632e86a6ac03137cb00569781ba184c0f056958922016ab49c2c325d95a4601792eaad1f00bc1278247281e01b2b46c15304c6015a047c08f02e6046ab45c33b05e55a260a9805685df0bbc10c5687848a079c10c5685811603a405e56838d0e1a043e0473789d626b44d289ff133a17ac2f381610a8a01d422c82730d321cdab40c4cf0952539c9ff95b492cb0b541e28964acff0e94435567d8ca24a62b3dc4c704de0172b3cc4bb2645594e31c9652acef11e426f95d52cc559d62c98129021159ce09a8619260b16442599304ac2700bc4c495712c25587e2a2961eace312dc3228506acdf137c3229600acdb18cc284566b886a25c42de5669a5e60782b33c64f0a1d599697e95d6acc712ecb005661892a1422b2fc5972b33130cacc55c38652570a073c0c913ed037e07382ff01bd59764068874aa370cac400403d807a546a893c4c10879257e893895eacb7137c2708558acb3165c2738606acaf11e407d858ca24f0fac89352158a2a14ba893c3e92239257e89383ef2429196632c895eacab0d0c20d565389c214224aac95505d155f6abe8046897b12f4221560b89ae582ab1ac087140d322e43188610d1932163e48800990317ec1f0889298ff31fc7c086751f1531fe33d86771f7d31ee262815d00bd312e3f78337018a23da623d63518961ae46234c7998f2322c63f8361190931e663c8c8106da31ea63cc36706ee31e2a90c5e12a411c3611482788e0b1c1423f870caca3090462f564f804e592a496c92d1355593612082e30405592e258867508c610dab24c80311e9573eae780e4ac8f4c4410156458ffa1fdc2c3564381a6008ab20c0d1004558fe47f87a0ac7b177c4fb5627805a135c0334c45ac4e3112b1dc7d107020b9c421963991fe289ab1bc967143958d636986bd1b391b5635d86d10daa3192b19c4d11f4558c6251849b2c5f1fec3fc8744ac5b261c4a7562b8cea19dc73b56299bca350c1b68d1aac4f589cb1486d50d8e3182b14d62718d21b3c6f156278da21b5c3658c5eac4b510c0264c45988a58946c986cd1b45589636486d31b2931166248c4b0d8a3112b11c4e30f02141ab10c6df099e25822f6c1610a8a17b2b0fc1610c1158764c394e68bb716442668998889b00b422645d58baa12542ed561b81aa032c024561990360d62b0bc049009608b4983561589ca00bc4c4957108f2584e024804b045a54fab08c4e50a11583e43985eaac1b0574131805ca69b060c0be8a20828305049a6560b805a112a50dc46b1435582608680a506da170ab03c8370b8552f62c994bcac0b11e497b560392e2170ab00c46f0a1127364b989ccabff194c20681e2abfb24c44e640f581ea103c0f155fb886a25c42df54ed81e61004204840f2a0a510c04594ecabf3005c2ce8149023e4d3402f85d707b20e644c155f78c8a1422a4ed49d1311514e20a865328a555462639550abeb13c44c455f3805e4b3247dc8fb05d11c969bf82188e3b1c7424b8724abe3)))) (q (q (ReplayFast.packedGroup 6 0x38ecbfe8c230ed203ecbfe84a9085e601421086752ffe4efc4d38987263210dc0139012afff03ec07884c500b2016c0a482532fee5ffc24d84f110521e4cc008d92b00b03ecbfe84a9300a4efc4d389872c96009c812580581f603c4262805900b6052412997f7093613c43c986752ffe20a4c0092510426364ac00c57d0aee1742bffc4a90e0a27bca06932b135a10dcbeb802720815ff626584cd2451308e3b4807d1c7612a461197f3277e269c4c3931922c538964c497f7045a0c2c1284c238952308c9df89a727ee24a44c38e249d8b09a4bf64e258cea10dc2198005004e14947128ec5092213c402d8253263a59d636f91c89c4b0b7416b80bd1c494efe28097d71fdf188c91b4ec5a86a0584ab8802f008e093412292492fc6034410380bd207e59d47f74c238cea00bc02384c500b6084c1268eb909e21e4c5dd81bd037606a46e48d6b1846191c9df4eb9805e011c262805b042601640a496b3049a55c4a1a97f7082e03449608a5503762cba71dc4ef13123ae408187691c7608b4bff82509c773ae492885810afa03ec277943502c226240c8955330025fccbfe8e3b1d8a5e7c71257fdaa7e0a1411c87932ff9600e33a8b7eb0033ae492885770b0215ac2be84ef13120644017842f2fce0c44142823904661e4c84697fda386188c6e88c590d82374a846c4c50b2e01642e886072b8e0a3c40a821d10a61a34a2b865f09493ae63b48eb9099646fa75cc4ef131200bc023822d286a0584aa984a9085e600475c842104a20d0433a97f50a02269c49489872632592c84697fd22f55fd60e081bd17593ae6017842f2fe25fd43d587b90f7a505c7628eb90d1a21b433a88371705600601780472fe65ffe74997f0affb0014b3a57fb899613348f757f984220cec1d482f2afef55c40cb9434afeb00bcbf894192d6d24e601789390286506402c57f3898a016402d815d04e15faebf5910cafe313bc0c8957f2fc55fbe01494eaafdb055c02b57eb80fa471a103c2070422008cbf4c49300b55f9e023953f2fcb0b5c16d87ab0f7a1a3410e57e3849a091419057d9af9e24e4bec57e18dbe5e3abefc0cb06415f764c793e8afb71b7ca1d57d9ae1e065abebc4cd0c3a1402beac3d705155f3e017818f2f9d24e6017893924915f4e30288eeafa3007410c57cf92720c82bd3c4292f6255b2ad9c4eb2f4d3b06ad987fb0ffa116c01784571d825ed622f8efc9d831ff43fd845b005e115c22e8e5d00fa3b02958c259256156cebda95b3005e505c21497cd88be3beaad9c45d2b663afc03e8e5aab6700bc214941693eb1b7c3ac95b292e725cc4fa57cb811a124c24a80232b4e079c924405f898a017abe4c8830c761832aa3c4232a8d5f1e4e19672af8b58844d257c3a81a1c2a2f4c1650b2a17a2be0c0530b2a536c092541face620dca0f57bd82665ef2bdfc08d028602eabdec52b29a15eee0a4859d0239562e2c886192b155e3e029978eaf73287cb9e94f4af6b5ed427597b788c6117c8f557b588b6584abd9c14700ad5ec60179416af5f441c8fb902d2ace47d2bd6d785023e0244374557f806e55fabd5d19f2ace4682bd4c49509461c82bd3c7fb0ffa00ec22c57a588e20404bd057a384fe05fc03657a1ac82013abcfd4e71e0252f2792c6150c423c92bcec0f328895e6e26784cb22815e662fd86050b0d036e04580eb01b55e5e8b0861b22b1456e30a862122b55506b2094f504fe09ec50f84eb085200bcb879445282e03e4aa0976f2f2b1fec22c5641849e53d413f827b143e13ac21495f3005e505cbb784590ff61a44b2057939ca2393ca9f576189225d82bc8c4cf0eba1402bc7c59512c15e36a9981032b015e2e2c9859121b15e2607d9445049e5606277802f2b01042e2ca816502155e1e311862724090ede16b82d9076d5e1616e82d9023d5e0e06880cb01714ace30e862725655e06037818528b95dfe277818b00dd5df61268046aef700bca28577989de0604039577780420862bbac3cf13055dce3f4935aaee31e943da8692a9bb503ca6e576f8ffa035c190545b89b2516abb6c4632e915906017964114415dae3f08692aed303eca99570f81d251120fec02903f95b8e44e96e2ac9b0094b2648fb865223eaa58c027296152462599490a86f014ca1b570d8fae5c3a9b5c1ab26d526064588980abf31314afc5621895a5882ae8c3372ba1571619495c4abab11c4aea460f8c1e502aadac4cf2b69532e01494caaa7704a4a9d54b3891a52cab62c7cd2e19311e32196c48dab1b5462355db8672576abb3c3492bd953ce01494f2a8ff009ca3f5745898e5d12233c4b508cd53e61e994f8adf70cacb7d56ed87825bb2226c4d708995b761e396dcacc7137cb31560d898a5832bb2c4bb00b955e62589578abbf0f1caef428789e20a1a707c4c51c1d21560bc8854821b04b4086543b896250ec21b55ab898a56aab59c4c52d655b3e1cf96ceadf30e84b7c55c78fca571abb1c7db10115d8624e8720ad97130cb65575f88be10dabaec45f27d15d6e9ff8436aeb3032c0cd57578c8a143abaac46f0a155d4e1e88290aea3185cb0741dd827605dcb8a83cf03b95d3e3f4868c940310a45004a3b81e628ea9dad3b50e894b2e32e92caa6b311c49ac574d88d610fab08c4b70c8a5842aa2c5972a895d2e2ce814b0bb15d2625484cf0eba) (q (ReplayFast.packedGroup 6 0x832667c259106e1c1247cd3190cfa095c14bc8372b290836b6494332a1200bc3b884cb0952108c47c820d2b72269c4d289872632539c66780ff048a254475a829692a312a421186df2a72000cb2542979d6640d4a079497266d083626584a92142480c0298595041a0a5a47cd1ff2412428c14b80530b2608360009574821f00bc08080472d9250cc3b884a9276653dc0b08ea9021e0c341288ea72b72269c71c86150952108c029979f0bb6388c106814d0a4a015c36dc2110181043e75496c928661dc4254810f214256e44d389872632539c8458e372e6a3fb2087d4f702c200bca19810f28324cdc710979f1d49043e754859529ee05ec0b095f504e600bc1438101008e08fcb9c94330ee212a40cf97e32a0e0d0419d97eb021e56e4bcf89a7130e4c64808410f8cea40bc8b680872632095c4c68985281a25444a288f925e21c14159964d0db6043c1dd95be9d5353dc0b096c9286654248ff8ea921465e7c7558f2d805e040402397392a12541c1a0833b2fd640c26f7c8290a4a17526e8d7fb300a1e4c222802f0202011cc0293210eee50ccc0587f91e523c7c34f86151ba237bc32988731e59602e0178777088a4c84c0594171e4e1a7c5c3580b8eee50cc01784a9240256e44d3898729ce53cc8b880ff048a503ca1a8491266e40cac02c02f28665b24a7b8161301a602c7579804b01b392478e94192f3e4cdc7175805a9ee05ec0b08287005e040402397392d9250cca8397e306760d0484a97eb3009602e3bb84a92fde4cac90089a92b7160168d5979f203d5fae0a697eaaff7542490357f793364c62bbec837025e17022aac555283556e626695b8851f23241474c59ae8e539a203cc59055a358207fc0ff2ef90bae0a7840705d65fae0f1856f01815f8628097d98c6a1c12be7c3d108315f2e3fb858aaf5f12c421b9793a65a1c2abc1c3e9229958b636f84d512c15886474841caa5f0964a02c83713e94d461ea8892a15f050c02b508da46e5e3c8574ec1811a065a75cc9651381333e8b7917321161334bf0493980a6588237ac6df0e11083624689871f9e10cc37a85bc840f050ca9740a981523a8c0548e9500fa39420c7c86d11d902a610680a9238103e6a9f80468153083476097cb01f2441c0548189a3f638948b540a9840e03e43c9802f0312063c66784910932016402d95872a2e4b0410983d1015224e2667d5612ae26014bc9418fa05a333c248818f2869333e013805b04a650f436f91fa83131e4c017949d131201b4248805b0312333cac3418993121244017805b00da52743c98189199f093410982a70cea1dac667418993121244b5b805b09361264017949d0f26494402380f1020653d421786750ed60622712c6df0eb25ffa49cc6750ed62eec0dd8d6a840f13bc4c4943502c20644aa980f9005e3a841459613045a08cc02395871d4210bc816857d0ad615dc103908d2fe5081ebf591f481f3441c75080f9276653dc2788eb9040e24e40a1808d2492015ca02827092735fdc712970e840f57d41398ea109e255c49d994f7096200bc49c97d901a208fc10396852f0614940ab91d104b20f9c33a876b086658b41594eb9831e5fccbd7418faf5e55a433a97f701963ae207cd1072aa613c4ab893b329ee5fec4a5818f02c212c40178ea12f9e0c8407c8047047e45ac84f91f504ae4d442c98129002204247809318aff753dc0c7955302c213c4ab893b3005e10bc75097e72fe647d481697ebaf3e427abf3d7e32fcd422607c9088852f1a7c14b54598752087214bc6750eb21b7c2588437287627a44c6829728b15f2e10691f8ac43164cb104c2382c25e7a106cec12f4e5fac611820d21fd5f16be28500af2700bcab897f70516050c18897cb00b1558618b9560ab2b2634a068704a9af014ca6b53518cfa07f2153c3d30746105a106d7930952308c3b89595020603c4bfd80fb0ee212a433a910f220a3fec36f869f004e50f415389e88313505c036935107a60624667815f041a600401187e101261eec34653518642105c9a89699199d5fee727980aaf2712a461187712b2a5fecbc9877109525fcc884910b21da1854bf8d74726315e4e01780470ee2308c12297930f265fc414593210ee255c4248805b042619d46ef910f0d3e4412bf8c245049a00bc4c4806d0922126402d94172582084c068832107a619d4667cccf054235aabc9c02f008e091412684a909e253dcab881611c9e5f8c92480d1040e5e4cc0680b9017a048c0ab85250cea10cc8859083220244244c58595106e1854a205793840e093426296b300b6105c9a292c1042619d458d8b03165e0d84880559589de06444c495952fe25e4c017842f2c2e10843c980450cea317c12090ecaf274eccbc957f181f613bc4c4943502c20644aa9842f2fe2545c1459251062208cc2be856b0aee4234c0657f1832200bc21793b3301e5f9aacac4ef131209cca1a81612aa600bc023823f1c9e603cbf8894b0cea420c8769109263200a412b95950b2626344c28011281a25444a288f925e2043c38282b304061b6c1dd83612b7d603e277943502c2554c72797f12fe6603688490832f3e3feac05c4f129ee4ecc92497f6927313c4a7b93b312725fdac04d78f2131601e33e97dab00b0c2414557ff805219f412b943aa77f0b5c16d821c9c773c040924c2380fa) (ReplayFast.packedGroup 6 0x47c47568eaf2e921a7ca9f9880b10f00bc21495b32f42505ca9f586daaa200bcaf9986d008e5e8411f8860b1075544017807129ea13bcc415885a2ae454430a852b0b2257eac41d1f930df00a488691f130de481ac40c1bd17713b2e0148ecab0ff5d1cbf7576b885a124c25087212ed61c7ac3ec92913a217aac3dc67b2e6d61e648a8942b0ef188cba458758ae6013ac39c9a7130e5fbac38c9a92f215e8623897a0b0df1874ba45647ad56013ab08d7ef0cf6591a794c4792c213c9e7938f2906415d2e3b9983aae1f04043299486a7731ea49dc55438c92375a326c4150c9a078a78acf131e2a54fa735d70f2a8539a67348e6b0641175e43184c32e9615bc2eb41898d3e0622035c49b00d60482430d0fb0cf64574430913eb0db39ac734953e90c31d74b9b45d790c6175a427c84f10c14ace31192b2b0d7189494e53658f5a4d926d1c8670f4e1bba624c6d51b46366c3608c48a6b300d49ac5593ab26047ac2dc3a90179607ec2d8436aff700b4a65573384963d5c110931f05be607a291c5330a4509262cb97fa848709241218320ad2f539c4c5931b122a14acbcf80870c6a0584b4b80a088df00d42379732b0d3579411b8320b0cf11e4bab586590121632236c4df08d9618e40a87d910d1618649280e0b0bf20d4a31581d89461762a76c0f3303a53b2c2ec8350b89583e26e859502d6583ac2dd7dd13095476025951d009d61261ea874a869b0d34c24584d84fa6132c2cc4790a15615e36f910e98e331c40318beab0ab102c168585385ae0b6c10c58518f1a599ab50c4792d41613e23c9652b09b0a04190584b89c61d2ac24c2df0709611e141910eb08b18e42875741896e5d02283c64f0a1911b6236850692c70b5c4b158438c7652fab03d1fb0dbe581ac20c83307d60e1abe6c4632f9960fe2e7886c831f1e8c3d687f9031d5de62d484a4ae031b7c33a8753287556be3c29700a8e304eca3846f590661bd20c0d77904fe18f40c08e232b4200e427792f329ba103cad7583d8cfa5ebac1dc61b0a014f369b893ccb07337346f388bd1add60de33a8704b06b136c4b0583390621bd2c18d37f043960be16081e2b05b116ca4d582b93162454053582980320122c13c7e92a69609601a8456b0471edc43258218ca251baa56d4ad29cd607e06e80a6b03b4b8c98f581b8dbe1d5438158198dbe1d4c381581790661c12c0ac7f90e8d604e282878eb023126c24a850aa8e30234a3855958cfa565498c580f8eda140237ac7550de96036125949ab0171fdc3fc88f2b013505c97956bb89d223d44788807110a00f422996bb08a959a60be9668b00b1e34c0258078dbe1d5c38358058caa143abffc9832a3e23c2bfdc55309ce1822bfbc281110a1d1abf5c67d0e155f6e24c84930a194f0629d93c0a86320c4a1845d78b3a052c2eb552b896e18cca95575fa7fe5e42b9ac7572fb55af601780ff2a0d4c7636f8753263959d633a975eac0f47dc034909e9d8314ac2c896068117022c760559b879e0e3c4c154b188be416aa4bc2e726ee037a0f4c42d03d2008aa3ac63b2b354a1e22f9286a65b08e4356508d8ab2160a764c7e10d29389628c855892eb03ec29e858c92c70ce419041fd8cf607f2054c7692abd01960548f2d00c925462c994b08313014c2ca896282eb00ec2758455021f53d411c97b880d31364bc7406580ca01a499684b10152043cb649433215a435c0ba90dd0dbe1d64bff90931c7247448468ff5266e03dc0a6924f092225440ec86532f9e01ca032c053015201a450f932d021e50cc0ba806512ea164c0c484b1084645e491a9225263258b44c24975a33e4a84712922e80cb05d40548069143e4cb4258810f084638e48e894970b2620dc8e091d100a6019412c96bc82eb53dc034c0a9021e01a40ba909e80d302a40c08161265a12c40878423286601a48fa979f12ea06249189179246a136476449758b26014c0c084b1084638e48e888372cea053402b82532382014c0c084b108465af4a3a8974ad7b27d48fd5675a07a41a4836825909b227d2034c0a9021e01a2afec14d017101a6a4b81612f3e4eccafa806902025ce40238ea11d46503c19d83412fd640b2a4bd43323e9517e017806ca65b043c8fc508d8eb21b7ca73932d2561043e0548f2d021d422e31a95fd29793fb6a0e87049e5b116cb9c4ecb8eae601a764c0530b2a1b7cbfb4eab8c2a3746a7389710c690a5e98c867d04b60a5a4f2c14d03c52546037801701720ce40ec46358b2614ac09685be850f194ca2f420d8c6a1402087c0a9021e471c106802f2a120404a1996c92e72011c238823f2ffa1da425484232cea25444f2828724512796adc980913490a1e3b48423216248fc49c828692a3108c913923b211a0a1e33a869f13ca1b62106c20d050e12a40179509020250cca7b9739008e05ec23897fd12a2470c30a8dd1134e3aa63b485009ba3261c98c8e951d265f8c8b14951a9ee0584b5e94332a123b2c764923721625e7c796420d9d9e3b340178101286653dcb5e95072e72011c91c816121660d0419d979f2fd6410a087c20d021e3744a8494332e7211c43b884a923de47b4adc89a7134a261c4a891f29ba35ce423891f0821f043c6e84e3984d25a226e8d8052ff508361068dd09c6f014c2c994049c471ff43fc860a841b00bc0808047021e))) (q (ReplayFast.packedGroup 6 0x4c9c131948d005e11dc721925102be093c12382b5249201b24d0c4ad2fad09eeaa8800323ca1a7c22295510842000c01795f30ea619dc13d949d00e201b4248849909de016c560925122062b04023857d13420c541e986ad1ad207046e34ac1a6420b0c6ef49a181e215f40cb811100461a446ef8dc7058a07046b4427b805e57cc13d827f0d5a54fc6ef82bd008d17a62f486d992622762319c4772a7e01222edcac103ea2b32100d2f304f65a9a04fc02502620b8c04f41e985c60802001c1e92ed207a4af986330db2000c2ed917290c3098cbf645db83d218cc36c80032be63acc75a81e90c661b6400195512be6176c1279581241a12c498c932b1352621cc4191fa8db307a401786d88c675e740a6949d056a015a001c1e92a825544217802f2be6218421089a100062dec31987fb1d0e39fcb4892ed0cea1d4c34f82b91bbd2deea128e7d282e19d4611463380062184aa8842f084226840f48e6b22d5176eac381e880072184aa8842f0842268425881e91296550401795f3099e1d5cac3823f049e4c842ed84ef2afe5dfc7398001000639c4a2e8e351cfe3a2c2c995748bb71d5c36f84b1084618cc876916f22d219d4beb869f134e2dec2ed45af8b5e10ca319c757096243e48cc91a90cea1a7c31949a180522eb474789a11d463a9c9764e8f805200bca0c8f14934307a44d08e6bad2251e427292ed04fe56324d0d319130a19f436f84b103d2252caa084232be6561c12793212b0247d48fb953923d61a7c5bd486183d2554421788612d2251e427292ed04f609fc21082b513423a3c7468e6a934307a4aa095f304f61ab413f9551005e3c8c757958c90c355448b8955123f200bcaa881e92a8210bc21095f32b0e4c847918029047e252c43089a11e0e61dc78f4f239e0a505c33d8c238d3e2df24d0c24f03d25504aa8958130dd218625488608db3116c9ed46338db25f5c4d089a883d318cca9994c5264612440f481c5286918ce3198f23184657cc8b94f2388b654c49289641310638c6231845f232d308e0178c231c6253149919533038a5b1a718c633202255443198c232a1250ccb648f251c62009cbd2916b005e4e2475586df09621d5c739849100b6094c0544eab848e093c01797a306260c7cb4794dd056a5a52718d1a3203e46c484a8eab2355308ebc38c229c5f1d4ca0f49fb93f227ec4c38993086e00049f44c238c66554471781e9234643dc80c80271c62424cb80825300b6124426294351846467a718d5532ad25eaa717c6331c5e07a4718901083d300bc99195312a66124424a941921ce4c8c248898904f654cca1a80cb2ae200bca0c825f04965314aa8842f032e04440a381e902065f9c3d182f70d1a0882739c989005e08fc12782b500b6506433a945d13d21a7c73f4e31aaa210bc21080270eae12a40178e73008e5e8411f8f231c62016c24886751312592c15d932b2fea61c2791c6752e6e43d2739c02f020603c4718805b09225064739945c9c63009c7534e2f8c665544791901f1c6238bc95ad3232a6612444c4957104f654fa791c6332aa200bc72594c5264654c4a998491092a1314a0c9435131255c413d8f2321cf5e342be94289e47032c0918027095210bcc4297e71e3e559c7914e4baaa245c2319d5512be618cca8494332d1a5b247928f2d1c96439c98c898b263612c481a91d924064824853812d1d81439e955907d256a4ae48738eab89523aaa792c02f25da5134b489479056a5c0a725c6332d925a34a8484232be6392c2589319130a3c9476596069e4b1b7c12d91d500d2426a725d55123f200bc31997a30952392c13d8f25085256ccb209809008d3c9613d968d286600bcbd19509005255449c4824f057a0aec15a805b09225064a6e87f71e0e3c7c0c78f252e91392e31996c9286600bcbd180292aa25274038806d0246071c24c938902f6505c12782472d1e2ee478f96971c952ee67188e2f064118ce01795f3177218cc22d804b2c82118cc4192868c672ee4aa8802f2be6508c976944d2d2251e427284bb056a098c15c827f008e143406586332ab2554cc4093191316611c8ec920324124c6cb395881a2ba41f495a95672571508e5dc95f323f6620498c932b135212c45dc802f2be66224ab88eb31d6a621cabf94232b016226c409319265626a42588bb92be613bcc43d10f24121da4beb588197725544af9920c977300bc5dc845b00966204c41d2ed056a5a42c40c02f1772116c0259641048e0124be6988104fe54fcbdac4632f696206aa88bb9005e116c025964130da19f40f6842f08420124038849100b6098c16196ab08c647443a9845f1a360b8c82d586d88c6117c9424bb997725e1e9769691056a11e4928463382be18cc0cb4bb9805207b4aa8842f08422ee498c898525e22eb4bc3943502c240b4b80825304b6015c02d91d1098a051c8fa94bd213d5e1e01484911e2b016c753c2532e012eb698c932b1352261433e84b1084600bc26787571d961404129825b00ae016c24884c528322624ab8827b1e2a06f40e086232f0e474c753840b2a7e2eb278ad1012212051c49c90829773554401795f3310609ec13f98870d5a2ee4254986c977307b4217842122924a1478a869f0cf6011c5dc82bb037635a2c36d88304f657cc13f98870d5a07b4aa8842f084200a4c3680290cf6) (q (ReplayFast.packedGroup 6 0x555276fc7d71dbd169625b95f28a4716942914c238952308aba0c4e12e81286e0458a1aa8ff12bca3f4e5fa552397a789c9ed1e2500560128014a60b12ac982473189b21cc2abac4d52ae9556e251955ab067207425255af89c656bac15ccc92dde375ab11c64f2c45606e09e944c8acf159c30849e581ee2792c04c5e123a9522634c8545110652fc2769488afeb013ca579505042202e24fec41313f95fb631f91d4ac5b1094b1657e7a662536abeec5251c895ca6b9489a6af930534a6257bd829a015abd5c6df2af64bfabd4d6df2d21501e2719406af4b143c38a92d8af470fbc8ed57a1893a1c6abc6c2cf006600c4208578989c61432bc3c473224d5a9e25a96a6a7c711cc9f145af8cea1b7c258842327ee261c4cc85af30315e16418883723b55e060139696a447488c93e8775243d488e3b5876724452656b5489950e65587e24a84912c4e587cb0547338ea61a7c36f84d50e655166a2c821aaed31cfc1ef888eaecb005c025575f87a20f740f057379bea4cfc6fbcdf51bed35fe6bf933f1bea5cda6bfc8a11152226c6bf574987ba0a426fbc8b51bed37d645d88a51be95cde45088991af537d64588df4ae630f74bb757039132228c6b2570185760d04be756e388be5e7ab6fc10108f2013c328850f057a08b4b6f973905115b7e1e883dd2cf957b615e95ecad8f131ca3d444788e6150422356b1895e5ef2b53c4732d615a5601f8f06ad1f08b4a0d566d8ab2161aa9dc0872a75197e21f843d0fce197c34756418b4610a4b98560784de31eaafec6df09661d6495855f389c259b2adad3492686110aa3ec64328f956ceba694a908d156363be850caaff289c41d5541846a199435554c391ca4e8276fc32901360ba2066c0cb019a01ba6c5c0d1022202bca614bb1976215cc6c54edd8eda476a2fcc07107ba01ba2f8c5f90be21292746cd8b1822178c6d34e4789765c7a719c4ed2f91034e28f80d3012537e632396de9a1b4aa47744ce7807613ac22a49edaa823a6495489ed00f650ccab687b90f560c4418783050f7e0c4c16c82d70a8637e45dc8ecd1e3a46a42958e8d2d1a3b7c43682e31a1a339c41a83671e56105467c4df9aaa23a4a4f6d2a92a8255b474c87ab0f7e0b5cabf84c7266254c4ac08543210a0164091813d1c4237e44f68dff1ce23b747524df985ae37e47198e3f1c8e3b7601782e30a562beca0b49ed804e12a49548311061e0c141898e0513da3b5ca84852b0b26117476e86152bf55606a1992a8aaff550474c84f529b6385aab6c14d262955662609336aa833ab4a72808b1bfe01ec749531585ae0b7498a545d8b460b6416e945ca8cb13b4a32553785ae0b74afe5533898e4cdaa98c1532cf553be37284c32b75536e001806487630b6416b82630761528e260947b827a01621d8c409076151760bc8120a8ab1f44a11d6e305c93ace75982751bfd506644a88eaa5534aa403e8e4ea7d30b6416b82b1160e0d8458f42db8f7a1eac16d82d704d21a3410f536f8e321a5295ac2551d2d33be1bb836719dd4aa69548dff00f2393a954c0031d2549262a09126a353097c84941e9804a07a2873c26302bd430e13090938496614a842c2db05ba10a4a514f1f82923c7a045c02f01153c969b989b29e471f44b894f1f8b3a5e121dbc15d10c609bc1db4f15896627ac4e187070b7e19ac2928440840304d4100490f921e52f2783c6630d513ad63f487c09d574a8c30c92a88a4715442914ea7906a0fac4604e8fae024c7400097dd13d53a2e40d88689cff098c9934e73b05610d2291c0910a45153e24e86310a9e4dba735c4a90c465d7ca734e35895656d2717d7a92b31371e0b281250b2a61f24b9c13105c6096c4198972975b12ccc194b7b9062606a560c263028e5d924b9d84112e61c122f4d4db2979080641b85c480d71394981400380d654dc00185e900d6092c10092b500d517a6a9b806a8403614c13097e4828b11dcb9c406b828a01ac3d787a32aa20626260868f298d0516035800380063a6a035c003005e57cc035814501163bca0a2c02f03120514100427f93561402100c18904fe00bc100427f9582062213dc5e902490806bd18bac831357cc00191e700d701ac00180db805e3a64045c427282d01ae001802f04025504bc480db12965544735886100d64774a46932704f6048c129845b011609fc0c491ee84ff12b4255928c831347c488287572fae269c7e793f7300e19aca05852529a219dc8cc408ba2724a0c940928523a212cc36f8e2e80d70804bc48003005e4f6c23b91e3000608044a59551005e4f6c23b8e6b2b0e477c611806b048e093c22d8421084a218406d978923ca09fc36f875704a6016c2488493286a2624ab8945d04e60aec15e808b004607ac3d3935b2d0a15bc0c49085211e19dc5bd4c23895a12ac937427fa3ca135421286df0eae308c02985952f1e09fc4d295b9225d308e84290c3283e42da13fc4250eae2684b1689a484f7523402480b3224d036e01797a301e65144bce945514425a3ca7782bb01b6158c0f0414588ee4f6a035c247049e00bc04692492f0201b424c849b00d609fc011933d03d605143da8356840300bc13d97a3184608040234c23805e5e8c7558a20975b11dca3d427b84f6000c560916684f7000c13d8ac12ada47725bdcdc9038235aa13dc27b1583) (ReplayFast.packedGroup 6 0x59e433a8677088e460a03fc07f036206a45db407f983e06f45d0407380fe01ccaa89679088e479433b916697fb302c0318cb4921b24346b281af183d24360e081b118151eee3d2934680ff01fc03984bb00b2048c9768f1112962184aa88447239a4784129909d0b264794259890d13e24c6cb3985c12862478c30987bb23d1243625d870530321d443b391e7121a47a23ddc78d1c8d16a668c83611ac9119e3dd87b50b5101feaa8967900fe111c21042838f1a625a03fc0732d725c848814073ad7259e4aa88467180a10bc210807f25da2ff4613828319a6018c7b284e500e530260318f64980b10bc61d4bfd89763c4497696b917fa0ba416196a097fb12ec78896b90c72000c0ca42e98976143472382e888cf2ff403f84bb1e224bb4b5c96a10582000c23c80fb309e06542338d5697fb01fc25d8f1125da5ae422d965300060654b5080fb0582279a5d7c4b126322ebc4c5848d28812ebe014983c9427337c0318c2e93cf119c5d74667804207ac3dd87b50cce5de2377c16702ca3d32233c1af03762e82141c2b52d4101fe25d8f1125da252c43095512cf25ae4435878d312e01fc377828300c20654a33886b0f1a4d2423389e71426143427184df0d4e2ff416088db25a237825fecc0500c632ba509c8e111b230224f3c69910d6519c9a484670f1a2ff416088db13ce284a5fed34900c20654435878d17fa1ac45fc4c099966018c6044bf9995a018c60144678f1a0adc15a8bf908ce329c6b586b718812fe6271850d11b235e462186c91ad9119eaf784671ae50a0eaa888611296519c377807f10d61e3425d92ed2cf22fe415b82b52692317c67882832bde119e61f86c91ad10a0e3c684e3050609f428684670d5623646ba4cf190d61e349a48c5f194f1af43588c3c98bf519c4358d791ad6310446c850d09c657bc35b8d7297f31bbc03f955110c2252ca33886b0f1a12ecb3c934900062fe42338c5f2f121a9a62fc78d11c2231c16793cf2642198cc254bf9897655444a5886110d61e340018bf909c61d1c463850c88cf137c233850d18fe238446c8d6c97f359e44a5955110c24d24435878d312e4bb425d8f112d7206545fc844718fd2fe650988c311b623646b88cad180635ac6af872d03623dda509cde31ada3784160897d8d7a3182377c07f12962184aa8886b0f1a625c25d92ed1e2259e4b5c934912fa284c43695b50f521e9c2d486ef19e21a9c62f8bf9194e31fc04082c11ad61ae46b44ca789ca4a2c9754bf98ffe1e3415b94e317f1317e9a48ca700c206549a48c5e99e310a4c4d4ca7856a020262fc08105822ff435c86c51ad12ff660380631961284e4be967912965544430934910d61e3497684bb0f6a284c47082c10a1a137c3538080973b12ccb16408181022e7462f86b318c52e7636686c11bbd284e40a894b2aa221843ff8bfc92fb252c4309551097621ac3c6890d89c6141a040c6d30d721b1462e407f80fe1ffc1f2894b10c25544435878d010221b440a8bf8810325f403f83310ffe0f944a588612aa221ac3c68897052a12ec27a87c30f4a329c723850d0a1e23cc27194e32b6e0b3c02288011426243404081c103762e72653c8612aa2252c327886a993b204c43b497d80fe0cc44a588612aa221ac44b829509ea0efc0d783f912fa24340404c3bb13243ec33d913280ff252c430955110d61e3425d8f1125da5ae404a807f10da30ec46c946e987720541f2894b10c255445fec86b0f1a2fe632788f285d313940ca407fa69621ac3d487c30f4a1f843ec87e517f233c46a2807f0382193c69f407f864a0f94435878d112e0a5427a8c9d1db6353c31f83c107f225ec4be8957121a0ba403f81f500c230ec0ca82b517fa018c6534c9d8976231c723850d1a7e138c272889529c656dc18b8ca717fa596c031989f1a752fe63f287d90f4a1ea4435878d09763c941b0989d118e391c2868d1709c613940e0889529c656dc18b8c9d17f2596c0318d0f313f17847b9589d87ca1e343278edab137137c25258998cea19dc8794f258fca1f643e18897052a3c943278d1703824402792c3251e49199611a866503d5625e31f8e46b12b055cb3d552da68a0d5c04685a72a59548e213867f2a45624e33f871129f909fe98d827eb1231b9427694fcb11f1d2c3a282390d555f1e25f8468ac5b1644b1697c6b11b11d497b588b88e6594ac44d4f72bea00bc9d983dd0c65621e2789612b10b118cab3588388f25ab2b57c4bb2d5d563625c958cb10311e42d2587d8a765512c3bc04f009600cca9f5871a91a4c9c0a98270b0df1f9c2a187bb267158de408883b2c6e4fb2c29c33b2ded5cc61169730907f20fc3cc8842ae130cfcb8446978fe60cb41138696a9c70f7ca7143fb878a4d521fbc8c327550bf61fd82fd07ed4b96465976892f325ec4bc891f13ae037c972809506be0bdac23c37f06de338a99fc36306f60dcc6794df59afe4cfc6fa8d7cb08300d423594c1009615849659824b00f11ac01a804ca11712bc84549fd8ca627f26bfc8711afd5c0e45297029e470db4791558d89c656325bdc4b316f53a3e22f8e8eaed7109cbb54635895e18d2b93c4ad300d37462578dd0ab7312acadc42a7838e0a9a8adc62322b526061dd89808c1f050c3074951895e2542a61c34529850ec60a983b0abe712ecb935555811a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d45ef8495023a0484ae3940901621e9c3ef87e92d56502c248801700ea074420e8091029212ec2638055124e011449e897d1bc647949008a1118b6447403c923294232f9c7f0493d8976502c20e849118a225f46f185831422323c49e8c2b00f248bc9189219207a20dc5f28bfe985737ac5f18837185524f67d38fa51f42118c49e4c8f84b2316c7ca807d1bd62f8c30a8837191d316e03b8c5580f6441a4bec8e92baa4f3c4be4c51897631168e891bb00fa37a25efc96307a60ee46b489e10102045c5ef8058985b59dc23c8e4698572f947fe911317ff14ac6d94be79eea3d14c428fd497cb186430a911697c3084402d4bdf81625aaca0487e90fbe074420e8bdf11d215f402d821118892f7e05896ab112e50243f487df0f4e1f0c3d495c7016a23ac711933100b6084476e804108f211c42b5806d0f261aac305872717be2f945f08be7185a1adc6144be59bb6316c3668dce97c306c46f48deb17c6178430a8dc5106e45225efcbff145e283c4de8bdf17c206c42f18be3a28e446c03d8f7297c32f845f28c2497c3200419a8be10d662f8a5efcc2b183230743668bde985730ac400833518a2039c62a4c2b9b7e039c6d84be597ca1adc6154bffabb221dc43d881317fe35042f08d3c9dbb160cbb2804b024200d42d18a109c8f1aac6324e238b3a17426b6c1d72c4125f64be8d6c9bdb37b42da85b71b6d37b66d785bb1b9937ae88c914500f63dc26f4d1bb23a201ec7b44de7a3a204dc0978ff49bc7124424a860c92c70cf404089629ad3020419e83d112c7105c6b489629bc30a24a92828a98c3072c1e98196846f0f4411b896281570cf40558c609b3b13149914d9183ce086a6bac493093e174a6a7c4973039039e2f280e698d32884a8e4c63a3ae3b748e84691b04a114c274869098931fdc3fc88ea88f7312423d91d6989320d4419926e8103353c04087df1ae91b566348c490daa1afc36b8c62810302043f4833d1b21366e41387c09b2b1c4c34640819a9e020405894c493c31fe41ea8962810336541628d4f13c23d5c04092f89af3228c4578dea81030cf417b87a31b2a0b146a7808105ae5bcc0f3896308220f5423c8d789b2b02044f08d4f04be0b2a040c9e1057e366c04087e9281236526cdc3d10ff608e44b14d95a98a353a634cc490daa37b43618c68823304640c94d9181f60bda6b4c7a301ee0bda4f0c24b1a9d25f64f08d691b3a1b146cd486f8cd625f44374d7988e25504aa8805b0f1e124424b874e9aeb5024a624c6598ba5702630c2f70f52024a62ecc5d0d6a1b3c3658c6498bb317435f86c318c1317662e86d71bc135b66b68d751bbe1b446f04d758d7e1aec6f14d6d9b2a364435c8d929ad31b1c3658dec9a9f03ecb554d459bd2379c44e8dca8233564c08c497d8d9a1b1455b486f95722e3c3648b80822f0cf41e781171a8a4d6a040c08125a2378c4be8de0904716ec2db8b52848704d412d8837175d045e1e7833d05ae0d5c3d694431aea0cf41e7835726ca353c20b8d6d1ad24d1408b87a505ee521416b87ad0486208c3da951f2caa21bcb96823d093235e43a586a69af30b143c19699043535d619e83cf06ae4d943d282f705ae353c20b87ad0486208c3da898310de0adc11b82bf04365cb421384931ae31c843464d6d9a8a50226b4c33d079e0d5c9a287a51ad20bda6a7c0f71a9d35a699e849b093e1254a964d4f867a0f3c17b8d458f4a0d5a69fcd3f24421d5c90c4d3f8ee21d649344039807201b24a4c56b08aa1562437c1e710dd08ae117822a84ef0f0c14d8277069e25a44a44d3b895a5f1268cd3f50c0d345e08094809a1f12ac2c98a070c2a525249cc93913d65c9a678c34904a11bce02794af24ee5fd22dec5910c2a12bc29594e7130a262c9959725263626a42de86f32b7132ce080803528e5329e259956298bf117cab34c418e7e0a2a5f7c6ed09492ede418946280bb094ca59812300b92e861089852845708ac01149d9903a2232236c78708d9274e1168290927b24f4ab58fa8927b1da42548035127a269c4c3847129ce4f6c79b493dab725f5c7d394331ecd2426278931685d304b4bc042038202526c12782470406060c0be976f2f962882101c1011c460784971804883f722441f0819503364dec068811e838717341d3886a800f080c00381fa8217193cb00407385d201cc0858837129620cc0e192050a0f11e4b3341c38f1a4812085d551129612ec7888059024601cc17496b925da2e84b3c810b0385137e31c850c838712ec90088350a0e483a085c82904a6132427184e109ca137c0ca90a523e248048b8920d240e3e6c41a85930c320594907878d0216589c48489d30bd621c432788f1056e2fba085c78d1882001400881651d5e3ab41398bb713a22764494893f127a042c1b3836d038607e406e823f2f1a011a5dbc165176d31060b2952725de24a44e88bb78bd61cb43278c1a97432e8488645078f1a141a5d0c83722110ba643096b92202554443091d700e612ec97682531e22252c17490bb088e20c48ed878d216e2edc32790b90a1a3a3c27190bc85d32e84aa8886123ae01cc25d92ed04a63c444a596792d72111c2109677188220c48ed878d312e47540b286190c9e0ba460c4c41a48a49347479255181711e4af94bb789be20c48ed878d2ea92e86aa8886123ae) (q (ReplayFast.packedGroup 6 0x1174aca4aef9a2e4aa23d9c2a701161eac182878b0f1a4e8457791a9284a1ef43d5868f0f652bbeb4982a7811630f418782a70622140a4fac8730c3e30824cacd791a89140e1459690854f3a4c188830f01160a4461e87ab060a0c4c5e28eb30a060a9c7938787274211e461f42a78a06022c61e82a7178a3acc188830f05220c1416c82d7289a4bb44ca869f186e329464d82ad195e0e8c20c878711be475c1b68cda932b30f45e2969d1d39140e0458c3d054e2f14b4e8c6f1d660144188830f05221bc43c8850309ba12eca26899513ea01dc72d49f58de21ee43d5943328f6054c4368eff1c823b5c41b84b30b262bbc4fa49958d3e265461b86d7055a33644728cae8a071bc4188830f052231cc187830509764bb413497e51dc211d421e8d17082e39b41f3850298e71bc43de87ab0d1e3a441208677186931be61e8bc52d3a0a9c188830f01160a447058eb30116386c34f875105b20b5c61b8ca5193631cc1208dfd277e19ac38a8e170e6627e49fb92ff0e0a12cc1b68e10978b022ca1245038f721eac16c82d7192a32841b6836b196a60fc5e242a7854e30f4182831104a231bc28196b698df0a9c188808b061e0a446378c779d663a4a637c305062209440459425187a1eac6a38791192e31dc6378cbd1976084c6a84c77995232b435f8c7704263342656cc7304263332654c6b50d96336264bc35f03da0b6416b88e511ae232c47183b30426325c65486b5193632bc66e8cdb198e0c943ea9422995332b46698cc519aa354c64c4c97992e32a46608cbf196e354e19294549a8f1e1c4048c3f987e351c6378cbd0e2a35463598cb89a8f1ad435f8c770e2a334261fccbb18e6336438a86cb19990a9e18282a7062230fa153cc3d08f230f4182831104a20a9c651c21325d90a9e0458c3d060a0c44a12969d0f220c3c14883132e42351c15388e519463c9c7798f090cea117c6a882a11971328e16c82d7194638247728ed504ea1a7c6578ca506c2326a651c2d905ae354c7828e0b1dae19d413a8cad19460d8464c4d5388be1a7c65d82a11aa5351e7688ebb1d9a3a3c75f42a7ae420c441878291060a0c4c1538f271de63c2433a845f1d6632e2153c2a71c2e310e7048e8f1c150a9e03b8d47054e310c7478e5a9a8f1eac3df83132d725abca1986550ab2150c2c14c4386220c3c18283131c2e01dc7344c3fa662094261ec08b1d4227b43788792985b07b41384bfd88be50ea3d9c47918c9036e1258d1681171ef43d58311061e0c1484286ab01161bc4aa884c70efa1decba2933113da016c9d0841923a209447418ec31e361c541f48241188630f43598c3e81172ff40458f1309c61e0406d8e051db1036e79583050f564e848428f051e260a543de83110d560c3c3d9831305ba1a34777845f01b639a420f807707de385cb48802f2bca2ee65978b3505b71acc59840db9e2651340918311061e0c1418994332d72606c0a98f1d1772392420c84af2f01022e5fe82950f7a1eac188830501b6138c3c084bb2742022c23c85090ca238143468d4705b609446164e0588f24bb43de87ab2e423914347821330e9351e3d587bd0d1a0a541538e4f00ee38746a38e049c9f39bc72a8d478cea351a6ffc4792bed0a9e70480771cad022e3c094f71e521eac3de808b0d1a51349768305052a0a9c3d98313061e0b7401796912bca1ee443297a91bfe395c77b8e4f1dd93ade35f8b809c9f20c41f78b369bff19d45978eb707de393a06dcea100f637fca6d80da97fb1ee43d5830f060a0c4c8458e9300061e1478990b9098a5834a198f1f00b6219c20d92a91cbe064c15c8f1b1c1a47441f5883317f942e67898ea5235242143a884b31d423adc7388e9d0996118441886210cee5f8285bc47725b1423633a94909a1b34341d88ed49a8f1ee43d5830f060a0b6416b835f106610644338d6f1a3a0d846a3508b8f063a4a7f8c15329193c9627196a69c2337f470896b31c09181630283e101ae0e443db85589dd70f24062936c9b971a14a914d5f9abe22c46e54edd8c4218948964e238e92223a5f3c03300952f9688d8be52231083e10787e905ae54a4b518be71bd137b66d993f10f221e5c271874e9bd3209ca2b4dcf89c2142a6e2c315048e107a6dfc42709261c8434a4d4f9a9e5b2a13bc81304ed36ce1e882bf083d0d3e1e1834e9b630f541c84d9187aa233c20f4683904e1a0a6b4cd69274e40026b4c12902663fc2647c8e90f2d316e1e983d128bd314651098769857585c97549638496258a020c041073a0e7c02b4bff80ca487a040cded01012f9e24f802297bf09146c84bd380ca3af4775807d1cb128460b5908a93c3117c6e8497d81a6024c28e858292c73d5c025493d89261284391433d83ae23a420f408197b22f4c2d98bd480830cf40408041062a040420b4927820a577a1a8c3c506a1082e2f183cd2dd504761b89712822f29d401140b594da008a055c4992d69015639695e2808301540558081016a045c262811d03a2571ca0480b1083a1ea43ef96ab0c8e55140f7849f0082008c105805a808300d4020908c823b417c08bc081022e040420e411781f60cf402a82d712c60c64a0d809101565aac17b87a70fbe1fa402c8493022e015c108804b006a391a08bc0410046082c02b40918162057a02ac96307a635a44f08081022e) (ReplayFast.packedGroup 6 0x4232756cead1d86477475f91ec9d871b7c8f94ebf896250dca474ead9d5a3afc74796e320693afe74792029d5b1094756926d243641449388fbb1d67021cb8c4ead80a612cc2c991bd239a50148f34ea58202194474b84790a1e3a44750c8e502a6078a74ed20123e24294819845f2f013a6623c96ae9d2311e432880d702023a4274bc0d70ca211e4080804f10123a462c685191d13596c25d85089d0719447378315061e0c6418b81e1050e0f5473e8e830f521464c324e838ab2596c3064e7d8b0a4fcc2c54e75879e0f64b3e4e718ffa5f2a737c49b2cc139b62c9812f04b63fb42e04c77845a31da6e9cdd31baa22c46b04e6988e21a8cb4d4e5b896e37fa72bc24130f5377633b870488a31ff43fd84509bb7376c6ee88b11acd395618583070335393e04e82e69c9322bc2d98f229c8f0d1c1a4858a9a9f218c6a74e41b0b602ea33fc67f312138fe24993229c431284249826f1c3f21343904e1784de3da2708c84d04de24f2705c01b009509ae426826b12792116422885128ad38262bd8b26909b213442f94569c0b1df43904dfd93164c6c4c6940d026e20dc2e18dc7891a1c0a6c1c591106254526bcc7e505ed252604385930a56539c4c2898b25e2245498d9608901f02c4b554481819e25220b7c3c527da05bc240896c8f4344647fe8e450a56444a32dc7cd101e196c3d040a988c602a26afc52b084616fc4e189c712c24cac36e94d928fd354e2598d5190623fb45db4d4788ee080e31e82029a8b11dc9de4d0d931e2bba4b1c24b12c64c0402782190fd2502221dc525087533763bb8769237655448eb4cdb84ae46ea66cc3a30835335603d8f7499a717e414546a58bf2065a22ac307052100fe01f86a508a9334625590490a0133362c884b3296a20c430b95a313e1331e3b48296998b20dcaca4221806a11c497c40919eae0884048931e997b4c9c873948c99770144c1a4cb785a60efc97e8c72995f4e54a8d4cad8b6e32a61c0809d10793296473965492b71f24073895b1001326e19887c9035657149bb93d8992f06dc04c88b12b7e0c04ae84c95868a4e82243c7c90a2a121a643c3dd2975320e2ef96ed1886153263bc3dd2fbd31ce3e8837705c931be28a809b0a61265e76f93772b8524863ec83af0e32519c346479f8f321e7c29745138b96195a232c91b12424d4c4cb854b08ca144c217854298bb17941e680e72dd6310e4df8a32987f1f7cb694c3d82264ff219fc7df067e0be206cc0d92c8530de058839f0fbe54d261ac2c12d8530ce06281ad2b85038e06380e29347031c28a809b0a964de4071439b8736562241ec7cf05ce256447f89b5144e14bc3cf883c8f7f27649d587208c6b1054a3e43138dbe13744d142dd85ba265474c42dd9d260c4c16e95511e250b7616e83b181160ec2189c2dd01160c4c1d8c47930890c4e16e831325523a82189d45d1d2646a4842956d076250cc75087ab132a1efc2a187bd0de21a54be68e211d4a539c4c5931b1ce214ac04582d70cfa36d468582e309fe18d471f42dd85ba30cc4ca8e990f723a4c1d887ab2aa250cc43689950f7a0c4c34a8f132ada0b5c61a91d11c563a0c78682e30cfa20dc68e4c359d26554478987b907621eaca19886d132a1ef4189869501160b6416b962b1d2e1da4b144c338116608416e4bc5a10a3bea189c9951d26430c12597e485bb0c4c7498003061e066c9548ea101160b6416e986708f2604409092ed289a01cc873499581b63a4a0c4c6412e3d036e06d81888d1f21cc6e3418981160c3c18982d905ba130475094e500e659e4993805904c61a3c0c485cb0ca211ccb29815f0a166044272819b0241062604581888d1f1ef43d5868f08850626239850e81b7036c4f686f10f7a1eac0c440db81b64aa23d9c4bb011661623c5c4bb30b1140e6bf97371b050a9e0e7806e8117140c3d982a701160964129878b1d423a5cb4492a8854f0a9c74947b38116094c9768f128a07140c3c586f113da30da281c7b30de227b44ca85031d412656153808b256a3a4a281c7b32a620c143d98787061e1df4153808b04a60c44145942503da094416c82d7083e0ecc38989950a0631da4cac2d7186a07cc0fb8c328a071ecc3be82a706220c3c28147b39d5a0a9c04582571d250a9e153878ba892022a153d551054e022c75087ab0f7a1a3c78982530f721efc95483b1264e52dcb15878b2ada150c43687b304b63a5a3d9ce751c3e3a2441b852b1b6d1e2e73b825b1a190a9e04582532125022e1538003178a4bb45e282a70f163ab415382c3178a022ca12969d060a1eac3c693a10f161ecc3a887bd187a1a3cb90962b132a20a438289eb131e317462196a91d3926561538bc5187a1e2c3d587bd0d1e5c84b1587b30f1a022ca12969d187e0b0c162830527420c3c3dc888f06222654c098e46932b60e44ca8d5e987f3c2c7478ef6987b46a41534c35860a1eac9d08c3519a21b046664bc5978a3a8261bd3311d052f1615387b3235242144f686f10f7a1eac34790b713da13d4b15972713d627bc4c7932b18862bbc77297cd263239f2577c02d2e391ece153808b0f7a1eac16c82d70f663c5c95489ed0de22bbc8d482c705863a443478677190631f464383612d1a3b82577c08b0f663c5c4f692a9054e1d448d48e91286642141d88f211e123b8441b8aef1de6))) (q (ReplayFast.packedGroup 6 0x36ac9cb951a990f363c6d3850f054613fc7d2416d809e1bcc49a8d0919da2f445da804f0de624d46848097036a3ffc0b68c87237651348e8807b1e7200bc0244c87858660146d38cdd23a105b63798bd1176a013c49a8d09012e06d47ff982923b605b46ac81d9194a321c8dd82c31b4e22ec45a8dab26d236b2643cb4f054233041168c86994b0ca41a48dab0f96525a643ce271c52321a49ac2112d1505b61a082c102da33f40ed841c82db05b46848339126a0c5c0208ca5058208449f286f305e532960b68d09126a0c5c020804e926b05b468483390346344420d416d82da068c6278d11083a106c162834519d2369a0d1c341058210620b6c3b9079e0f441e981a31a72330460a819f03aa075c5e88bb500c6041c1948097018a05b449b893512ae25a4173879906a1068e1e983cf083a0b041628ce3009e32940d185731b0d329620e82c1009e0f446608c4f058a338c652857f1b5a33cc6cc87190385068e69c8c1517a2068c04e81071ffe5c548414d1183ae013a67ec3d32daa10640e782c519c533b65e8835f06d60dd41c08d3919da356267bc35f187933d60e88e9e92df0d041608416823b102c44b835f11ce239446d8d8f1b4e36b43e8811d191a1bfc4b78cf719822f441c68d39102220ec511895705ca07b40f89767189d04763e8835f07460e2c5e88d390b6e047451189572dfa393c04b8cf492df1f441af86ff19ee2f441c68d3926ae20444b7957e99ef16dcb1d8097013a33d65da85791b0d33ce3668daa99db5dd46d64ce587a20e9415b841699c7369c6c7850f09fe4742652c1d519c60b141608da7189e33946528ce98da636aa672c40323b622b42bf8daa99c735b48dd82a31b4d32e63ed94c2994700f422c4ca18fba325264fc7f5060626fc2a6416f820e05ba64cc3292df9320e3f982291dd531c63e593c698c30ce41ce841898571fec11c8320984f1d1411c874a984b35546d283671a69305e13192ec97e3220c3c194bf0ad223ca5d5c4bf08792ea6aa086ab085a008a4f0c62530b91ea60658c608a6749bc33b918c82d31d44210816909c61e043418ba92892119423c92ed2cee12eca26988304e214246ff974302465b0c0a386130a664f543d4842113c22eac258867500ee44448858d5122112eae5d5807718092eae5fc82a1197201dc22f913e93c33e4c79a8f4d13c23e5a5d4c78109c611e45d485331f192ea68e58465175644748bf867b17512eae23290ff0cea472c5d4c06127aa119423c92ed09765134c4182710a125b0c1d787a917f206ec0d78b9f184e15fc4588c248d071a0c5d1d1bd08ca01dc881468388f23e44299c02f185505a629b81691f2205a48f28537051a1e44210853312fa620c341497d88ca440a341c64f08ca11e4a2487a918e209c4a2683a30d062fe2299c465187619dc03b917482d314dc21085331f36620c0b48465180a19ec334c07722fd05a629b828d0f22193c44b808b08ca11e497696770976513413885090f520ea41cb83af07460d7cba181688a6710843c8864f0a6619a429b846508f25ab43d4ce5504a2586c18a819a8cd319d429b828d0f22193c44b94490116119423c8c7104e20d7cb3b84bb289a594c284974307520e5c1d783a302d3051c0ae84990cd20f8c47787f7100e0944a218223009215e45fc8169064a2fdc0318c9882d305a4341c1af038230620b4d08302d22fc460b82a10f4105a6ae483bf02d605a44bd8e631cca23da334c8cb0cd203c4081897d04560942334d82927ea163406c8e248a6714dca2496630a6514deb48822d2e7d14ce7c98e8f1f39144613a91e688cb040432884791ce2013c23293250a1e022c6598e830f51119632884790202013c0858e471cfa6014232825100660122232c10b0d06119423c8101009e1944723850f0b1639f4c02961b1cde2ea447281e308de1e0499088d70b0a1f749fa816101161444c148e712f525f8c73a8177104e2e8c33487c10a6614dc0a981230a1e1d4417b821f09763ab25d1c4790202328c027468388f20404328804f0a1e39f4c02858b11ae4fd472385850116144473794af1ce2109cb9094f10a6a08aca2182511cea1a0a232c4790202013c328810b1c8e143c2c58e7d08de1e04990878711ca235c0458511305239c45d191d708ca1ea43348e750842084c10a944918f12ea62708d189747194423c850f0202013c0858e7d1d42162a232c65108f2143c080804f021611bc73e878126421e1c44b858b11ca235c2c287dd27ea391c04585111cde39c4b6f819f09ea475c3d48e750306209c3e094d30a6614dc34682f717462ea46418361064a34f46a48d3717565c1c22480c708c9320e6b78d570d6a35da5d4cd0319e6347c64f8d1117520cbc16a87f304520a849ef4ba399422e8c1b38cfd19ee1ad467f4ba399d233946718ceb174633d46768449018e320a650c36d06ee34cc6958d2d194234a439785df25711ea6a2180488217194423c80d702161ea4744410b89763a9432884790a1e3a5c3c38781300a3a442af88d711ca3a647378ecd1d7e04040f18123009e52bc08592ed04e2084c1089721017a04f48f29201095e3a72766c4b703dd3afeb5c81010ca2078c09e812302c2194423c850f0ea25ea4976967709763914756c2530a1213247568ebf213a3b0e74790a69d7f3fcc86690bf1d86) (q (ReplayFast.packedGroup 6 0x2f442bf8d8f0ada15e40778d891b0e0104b888d0913764ea4b86409d8afe363c04e8d09186e01045e880cb019e30543058d890bc2069c2bc80eb1b0e4e8c2da85d5229d02762bf8d8f013a068c627832706aa236c08e8dad0fa2225c193856d0af236246c385150b6614bc41e8ca913620db45e893531a725c4461e435586aa068c6278327013a15fc6c783450af2106c2b68d8706be36243eb82e712b226d4b86921517a216cc1d38dac86ab068c62783270afe363c1e883d3079e330460a8d39044a15e42b68d331b0e3624b8887f51d71068e0d1834b821632520d1c10b0cb602742bf88db1b5a0d2c67188db1b5a0d2c3e888970216196c6d3857f1b1e15b42bc8d891b0e14542d9852f136a28944218f230dfe068c69c409d8af2042c04e82e191b6325204ecd87013a2f443eb857f1b5a0d5419382e1189e042c32d85b919c5196e47288088b7336b46c38d8f0b660d141d1838d191a34e440885b91b321c044208a1d12ce4d5c66083d10576107c4728da70a1e1c7427f82ab246516e66468dad1b0e363c2d9810b29865d8c6d3850f081613fc37f82ab246638bc91743559b0e02745e8810b0afe0d546cc94c30b720b8c671811d07465d8c62781f1191916e608594c31b4e15fc6c788b31b0e16cc3eb85b905ca23fc5138f231a720e3467145b98fee0db41a58d3905b20f3cc3b43598362018c7b743559b0e1f5c0858c95112e2394473811d1b4e363c37d85b306aa0d641a584d38d92313a1acc83f2c720b921aac2e319c50d2e1af837f06da0e046468d3917a20b041e78cf48367031cae141a387163232085c7db1b321f7c68487dd1b0e1f646d687a5100620140d98bb506963564085835f06fe0db41c08c8d1a722f441e783590836068c60a819f189e34cc0fa899686971f7c68481b3176a0ca43ee8d870136200c16987db1b321f646d6835506ee575c4a9895911fe4d4c4da84d30aca363c2d988b7107906ce40187df1a121f746c387d91b5a15fc2b68d8f1b12196c60a971113824e2c2dc8d59064a0efc1bb834b03660fd22dcc7dd1b0e1f7c684865b182a1f646d688030afe363c2d9856d1b121f0c6999521013a2f44b8889bb12d24dc44df85e10c161fd416987db1b3234b40e88cc1079216e4b628303191a089461a8c4e8b730b842dc91d48cb7200c40287db1b321f7c68487dd1b0e1f646d687c30f56032c32d86711ab20f4c0e594f9083e0d7c3cf8327189e4b741638da10d62369a3cfd6c51c9e323466c8bd08ce31f746c3865b0ada362428a87f50fb236b4401857f1b1e16cc3ef8d0905a61f6c6cc87c3064a0ddc1a58c73258e393c8ed8c8d17a20e5c69c88110ce25caa32dc0cb0ada362428a87d91b5a15fc6c785b3100a1f6c6cc87df1a121f0c3d587f712a6256447f8967136a289cb86852d17a21e7c32d8cc1185631dc6d086b7189d1e7e40187df1a121f646d683d307b2356469c834b1e45196e40187db1b321f7c68487d91b5a196c6ac8377069619d441f465ba9f20d7c2dcc38d19d1042e6968cc10fbe342416987db1b3236b43e78345176a026c19482e712a6256447f935311fa26d451387a7182a0f4c26985651b1e16cc3cf883d108222cc37887011b4e323416287970216107a269cbb50f9e14945a58b4d1b1216143fa8515018e27dc2a592150c26196c26985910bd616e4a7f47a7a6a61f7c684832905a61e9c6418c331b42363c2b28d890fea2824775844504461aaa1aad37f1a1234cc0b083bf03560d546c387dd0ae2157c4048d8f1b12182c62785e11a6a36b41bb88b726d534d61948d352bd2475404b8bd1075e32340f882a507e225ec4ab89bd2db60b9269ac35f06ea0d845e88d390b9e3a2a1aad37f1a120ca43eb89972b8624749b893d92bae0dcc1b08dad191a34e43ec93b706aa313c38c81f51b3134ce06280c9176a15b46c44d2da6fe34243fb83d1068a32543d587a70fba1f6c6c38d2d189e0aec116841f06420944979819f018607b44cb8bb49a5b366436486b71b4e57c46d0434b869615fc9b48d8f116e36b2694c4ad27b9347e0dc82fc9a331c6496d4d118376037a61ecc3d182933f62e7934299ef133c69d4cf3818e265a676c81b1a71337608983d907352e861d58ba0994b5bec0f68250990f0e5c61e439385420ef41fc416d9b1e225c0cf8bb5065205b46d5951b142a285c47e938b1032039406f8c15012e2f440e38d5925ce0d7c66e416d82da5d7c027822d0fee0d2464381e10726022cb0d8320872707840f18d59176a0ca444b819f1b4e23c41c982b11b120b74063832101ca05cc47e839b12fe26cc69c4c878fee105420688db11ca338c6d6836d070234e45e882d919ee510c6f0439387ca0ac40f082dd2edd05b644b819f176a013c6608c8702da35640f1832f05420ef41fc897b141e247c1c98d092a3636ac07280df018e026c6c4855f1b0d0e4e44b8d59065e0a841de83f912ee259c4bd891f06760e4c1d68ba12dee258c6524393867636b447787df01be025417b835f072633a69ab8d38994b0eb45d09619237632341b18d3882db071c206816d00ad321e6608897033e2ed460a81db03c2521c652945f018a018c6848c872d9e23946c38dab2e160cdc9cb4cdd838e35641b083771a7258646d64ca59982225c0cf8bb5065230540f0945f290e03140318c8711ca) (ReplayFast.packedGroup 6 0x387e70f8b91171e22c45994e639c822dd45bb88ad16e5393e53e8a79115a29ea720ce41172222e45ca4e41916622bc5c74e2f967e2d244598b449c532bfc4558b0e9c4b389445488bb172d389e71388a9116a2e62713cb93113e2e42712cb3911422cd270fce1f166e22b459a4e1f917622d45ca4e0591762dd26e5cdcb115a22d453d81d51669372e53e8b9503aa22ec59b4dadaed62054b414dab8942124c4268e04813b0d0404e4da780360122615c49f1855159e24f84990ace18326bbc42d084e369c55a86c90da62df46bb8b889b4f10b421386b90d7a1ac455c8d771565368635c86bd1571361e3698ab49aef1f6c1304d6d8afa2962699c2310d5d05a6699816923f93566249805b00b25544b61492d8fd60bea0b4cd7725da24b48ed8c172e8a09a46b684270842472c15882ad1ab2109c5bf8169156535b649691db1a6e4bb413497451b0e35da496c92d2222513449692ed1ada5b0c8e58493085a006c24c842907ce11e4024804b0a122c9c2bf93cf166a1afc5984d9995ee0db45884d87884e10845978d598cea35626b6d2ed04a651346bb84a1085a109c24c842900e659e4aa884211b1e0ad49e797f905861d246cc8d871ada46726ccd07f20ca3a3c8404d8f8036513a6c4cb7f15661b4c5c04d8785c619ec5814d779a66109c00d926b289a4bb46bb91cb00e659e4aa8826320b24654210927d23b60b8c33b8b03101e5fe40234d77884e24b489b8d7700ee3f0a6bbcd33084e49ac77c8ef72c2934ce69991cb125a444403c80031f3d34f625084991a771fec18c831d0ff20a243a74d378926016c1d180589a6701f4496911099db00440fc492d884e47a449691cb0942124c216801b093210a469e8ced095250cc99b805b00b25a34991955104a604f48ed9389000634ec9e782b5058634dc3a4802d1ada532c69990809adb46dc74791b89ab319ec8db4d51856a1d226a4c4a10926099470f4d3d88ca47f269dc493084e10a4930943328f6016499b929121aa054c8328ce923b534e62ee855899db006ca674ce3ae160cdc0639396925b11942498427003612642148ce324d649843bb846100f650cca3d8059266e3f0c93990c90246416403795a1010e058493c9461125a56e2671c4650852006c9c4849319da08fc254846300f60a542328493286651ec02c933700b6054c12991db1a6e0194bf38ce300525844171903699db4a24a19947b00b24cdc22f92a321be048c0a98ced20dd338e249943328f6016499b805b04de46bc84b81232046338c8ed4d379e923f7c6748f609a6b09cc3994d33a1d633a495b4d2d82a65132684c6751bf933a60958ce899db476c674c4af19c7009c4a44cc18fc21a32654ca6b16220dc459b4bef89de16845f74c99897e372a646d3552dfe326263bc0c7066e4e944004c4f86164f9a61ecd610542332261bc76d0ec2490232fc4970cbd30ceaf580de9857007c08d839702412f7e0bc95e697a31884c2e4bb586120bdcb434b4d805a5d725a5c4af0b22185cb354a27899a60ea512c4cd2e9528763b991ca9413309c9ba874493bb12bcb01947e92d31fdc2c14843862a1aac9da46638d561ab4331888b09da1d2a420c0bd1c825b42130c69304c21a3241fc2c1009d20f618a88850d511e9e259912725b214943358fed0b851e7e3cf824f048e510c319479f88ee61da338d3eb2da9182e38b88d710d5175626a93ca8b730d1c63b45b7902a1f6446188668b6b177c51493532dd60c04b1e45318b9e532227bc3d3038e105a269c09b19310e761a082c727e10e0644c880d2bb9069672781a527990dfe1d088df06720afcbe7436f8fb61a321aacaf111622bb21a5c7c52b7e20041809396834f4dcc17e41a3818a0efc9b640e38a2a038c27b853082db06f4072411d8f8a22bc4004037821600dc64a409d87a20aec20f4037806e23944738ce302da239c6c788e51b4e236c6d68897006e0274684839f073a2f4464685b70dfe20fc51289df09fe18ba04ec09d176a0ca408e416d91ce363c04e81bd176900de0b6835f006e02745da8345037a06a46c78c1511ce5b520b6c35f006e02741a588db1b5a05b4684836d06fe34e464683cf12de013a0b6c34b11ca369c46d8dad06be00dc1a296d102da105c1e78d3906de323410b821109a636620b6c35f2da20d2c4738d8f11ca369c46d8dad006e100c0b6896f042a323438e850f0dfe13fc8a4416d8696100c16b809d068a1fdcb1240cf8652025c3e8838126f900de0b683550346342401b85ab033e02745da810b0ae207544738d8717a216ec0d380cf1b5905b604e81a31a12042c0b68c9486ab042c2068c94834f0ca42b885651b0e36243eb81b326ee393a0d1c03703465be4b688dad073e2f442db85bb1b1e15c46c341a3813a013c04e8211042a0b5c3fb804917be00c4a0d937e806f042c01b8c9481df0e7c9c740eb936e249406f40cf90d20dac6764037833e02745da810b112e236c32988e5081a36b46c78da719c613fc31789dd123e00dc5e883811a12033c9c74037912e067c3298d8f11ca369c27f862f13ba247c2068ce311b636b4b338415013a2ed43fb81c7182a03ac61f8d0906da30cc69c8d87006e157c6c4860b0bc248c2075c19f019f025406f403785b2105420282af0546313c660822d2836378401b8288813b02740e58c1503a2)))) (q (q (ReplayFast.packedGroup 6 0x2ce2696c3150612006c9c4841e997308fc0b4801b17123b9c5c5410b81c62014373955102d2042c5c48e8917162ad444c88af06822e345b893f127620754b3d410b885a10a408586a6948310b42148b7d279e2aca085c42d08524f3c39d8ab91576226455e40e3900a55440b4842d0852038c35393cf0d5657c439d938106120c549b493a10216290420f842d08524f3c00d938894832cdc5548b2f16721b3c44e8b270af62cb2085d37f004208740b484271482042c5c18af1053a45d40fa8b0c821705a445b889f16f22e142bd86cf0215290655d889f1579038e9bf87f7100a022c373842700422c1407187170e264edc3ec884d04362b3c55a82e103e23c2459840e3a6fe1b9c582816917161f445208b8d113a2dc42bf85710aca295c5ab80e316c929063738b8b0fee2014045955114822cc49fd8cb91c2129069bf8b050fa205a4213801f064a22dc1bb8b710afe15c452b80bd16ae4f6404d8959207223f41f781b30aca2d92402c6e72aa205a4250842d084e12642148ea514821dd43ad8ebb244234b474c8309068a201435594570e8a2cc440a88b5171534b6213955102d229043ba8ebb1d4a1b9c21684291a5a387c712884d1d22361c9e7886f1b5a2cba6c3cb890d8a2df2696d551084e05a452087750eb64884421877324321b9c21684291a5a0c241a086ab1b0e2e22421c4a1085a126421488429a5b554420f8d2d083129060b48ea50dce5544216801b08522e1c9e786ab06220c2418a8e9910de36b4599841f0832213473181d7008d1b9e52086e71dae37140b48a411d4a1b9c76b8da10d32554425084270932388c3ba87730d723aec7779219166a2e049da8749068210641168dab1d3b084c1284e2382d2290475286e71dae368434c95510de2109c5bf8b8f16661afc1a08b451c463a744f684791dd1388e0b484a10926109c24c87211722084c44c977104a22e4c18a822d1c453a9625084992c5e3b4274ec4a1084e1264214884d1d225c045048b931d4a2baa6d0cda11d3a2e3a76bce991dae0d1459986bd15511b9e52081691dea1fdc9bf8e971d323b5c40286e71df23c7c35e88b515661c6455d4f1f9df22dfc55b87190d862e445a288b70af62dca77cc6b10d6e2ada77aca411b5a371635986b1171d36b61f2955102d237146d64ed786923a626d6c42708562e3c70f8b810eea389438c8ebb1d7a36b26e2c3e50de205a4213842b0ffe22ec45e88a51c3e2dfc5b98b930e321fe440a976b2d060c3c4f68ee90c720e42520c1690042022c77c8a411b8a3c7c49e821f276e1f9477a8f231dae1acc4528b851e171fe440a94569daf3be45208f1f127a4edc77a8f231dae55440b48f271e161e52793c77d05523bba791cb351e431acc5974ef59df23c7c520893d1b8a008410f86992aa20e847828ef49e3f09b46e24f1d9dd62be4639c32518e53c16b8093b101553bae5c186b5169137166e2877d1dd53b5e56986b315993716aa88a411df237140b487951dae1acc7828b351e17124c213805b2e8a1c5c5ca889f172e1cfca8f8aed16420a841b392129e0b55447824ed7aaa205a45c08ed7165e3c161a08251062a5d1420c4ed7892622c45c1871700b53ade2508499073a0d046d9874e9ccb399475b8b409ccb1ad476b4dc5aaa2290477c81690942124ca3b83490e460944732877d08ca11e47778dc51e0a0fbc59786b5164d3c16213842922561a7c89a4e658692094418a95ed10121f743d287c328ee4dfc34c81690926006c24c801f08521e5405583912a8a3c2c78b8f1d160639944208a551dfe3c1430280749ccb109c080857f1cca2dba78ec4270d6a2be478e8a4d020215fc7328b3e9e3b007c06e88412bea3c1278bcb3b0d6a2d52785c8090fba124caa2937f02d2127c213801b0932007c022857b0ad201c442086091e163c5c7828b5316ba22dc7328b291e37071c02c4f178926109c5868aff116e399402c81c715ed3c2e249842714ba294c45b8e6500b2071c5254f05884e026c827903900f63cea77fcb0316aa29545b180e38652038a520cef91dfe1c5c52086b70d821b0c5c18b8116824dfc2ba8b0316aa0c9c3e885690b022d8c0718a549483008455986b50d662aac55c857526fe08745528aad1576127c2498427003e15ec2c085d11562210452085b30136414277fcef9011655442138021127a086c77f8f0515661acc55c87f726fe4da44268aa5068a07dc5548f0986e6460a782c4270d6e1b045c0937f26d22c0c1a281f1165e0a948ba4eff959a1adc5504efb81364052071c09b01c53be638a97e89def2d1c5a48899169d3bd697687949de70d5456e4eef884e10a4910869f242d3a2e7458aba9ddb109c21492430d3e491a775c4270852477434f91e69dcf1b5c4578b4316e23b962be80468e4b10b421380210e4a1f6c3494ee180361ad435986b715562ae476ec581008d3b5e3598b469da310a421686a7084e3b9c77a869f0eb62e1a75fc02126fe3ae6bb182189d5b1ae45cb4ea58e5e479a6bbcd771d432e3c5c38e9d8d822ada373c493085a109c21597770d261b9a74cc4a109264da49d087db0e353a5e18287ab27413a462508493085a12642cd881527313a267448b8a9d172aa44588ab89d132e244588b309d072e543608aba9cfb54fc98f4e75964e2d1c4588b489ccb3b749318627225d) (q (ReplayFast.packedGroup 6 0x8441785d10fba5c24404821c905f109c0b488430a2e2cdc07191e5106609a48d4801f0b962ca49bf857f15ee292c05e8ef48abf210c59b826902d22ccc4598b2d01c605a421386452171145e17882692352210c07181690b9a2cb428b8b33114e22e459c85b71669145e4218b2f0042145c59a93b73061145e421816911462ce469682da85e309a4071842d084e0bc4660884301c605a421684270a2e0dbc70f4517908607b40718169166e109c8f2882f10661d442d5849f092610b434693390fd21f6c59485d115ee2cd430988992df62ce44ac8d2d136a18c43228b310a5a47548e886bf0a2e145469442f184d246a442180e3093e124c216842705e20ebc12e82131552157c34693390f2e1f6c2e88505166a1b5c593455f9086038c213922316650bc68d482690296210c071842d084e157c64582f10d19322e59b816900420ecc10c9763166a22647938b388abf10b42138c8a84d346a413488430abe49c459b455f9086038c0b484270abe10845978533106247922afc55f02d2038c41488431c3e2cd44578b2d11322ce46968b310d821afc7458b27049614143cb455f884e038c216836f02d2038c213855f08f64dfc4218021165e516410f823f0586042c3cb86b508f22c9a2afc16901c6109c23d937f10862ccc07184270042488c12e8ebf043d09a62af82688d07006c9af455f82d2038c21391e510624782134d1a924e2157c8d4884302d21a0c14c92b51df6097c21382691d213bee78f8b7703a63bec52e52b5972a10b42148213279e4a465c186b31d110a660b48b95114a2e6421388431c3e2b5474c928906aa0a6412591bca5130f7c39f82bd857a545a74cc0e3085a109c010821b2e9e0862341c49300b605a45ca88a517323c7c5bb88431c3e006c24c928905861a0c1ef873f045a320403782908d0705a44218e1f25120b0c5ca88a517323c7c5bb8427003612641aa8683039201c454e82a11d311a0e161842724ee0a847d0911300f21a0c90c528982d22e544528b991e3e2ddc4218e1f01c63bec52e81d324ee4a241aa8c09153a0f84945c0cb0bf6066a944c2b90e7e1e4293bc01b093201bc038873f19013bee06e920c9c47387c1d4880f241a0ea44078a5d0926109c49a82c3266e06ec71191208abf46a493b97e918de157c1d496d08abf31bc586855f1012038c7758b83084e007c3ee8b5d2512297477d8841013619dc82a5289885a10a42c093cf16921ad45c5455f961a038c7758b830faa109c55d81f5231a157c0b4849f084e12642bf8b770ada185c312918f21e60714304455f884e10ac52e8efb0abe1f742a18b6b012a23ee06388fa9df72974213801f16ba210477d4eeb885a109c9444c6f81c610b4213836f03da00845c1937f161a08743ea8eeb16ee15c45ae857f14ba3b7c4ac89b50aca31bc5b54eeb82d210b421488bf11562e445cc8809279e0b0c3d287dd17164b94578928b0b023baa945cb5d161a109c00f8a5d017a026c1509038a5131f6c34a5277a35249c6071886b075e5fa2604c1af181149ae045884f0b6d498e5c78b9311322e42906c01b008d47ce16090bca373128424c83d1309146be59088ad16452b3637d8acca353124c02c519d95a622b45685171820e068484150eb892634dc02d82c50839430e0628996908734dc4214a058bf62242421c4931086281484bc2c500b534b621684291a5928160718843212e006c8618a052f9d439e20e816909260164a1993e510d6422a861c42d085232e4355884301c61e4484b84a1003612643a783d5140a106284bc42d08524f3c78282c70f21210e24990c310863be6160805a908705a407184271df242e4861801b0ece1d6c93d8843212e42f6b2a8046a12f124cad74ef9a1865fa415b82c1085a10a485e90970d4e3be45c350cd8fc23622861c0e3084e488c20e90bd81c605a4249842700b650ccb3f847b17213be677c8da116fe42ee3ed8c94a12f128421684990852210c3a49097083542e63b3877324cd42de55d8b490d9e2e0a853cb7f0e022e426c4c86f1b11429621684270042108434682f104313a86216842906120d043558ea0a12f0c24355509383a2011a845d08b21262de444c8b76a127228c4578b98a1172e545cb889d16e90a9e00d8499054d41961a1804ca0b3031406750498fc6150a39ec42d08521cf496a45db8bb607c40f98b029fe72cdc0b484291c3e2ccc9c088b316622cb4224856516553fb67958b9911562dda795c8b7113e2de2793c3db273d3c7e45b88bd172937166e28b95117a2dda784cab1117e22ac55b95d315793bd604d90469dcf15bc5ac417180c205c276bcb97113e2e52768c1691b8a22c444f8c81172d3aee0b48b37166a22644578b3919022cb2288cf910a2246f2752cadd05622baa74cc0631f413a46711921307de4482711c3e907d6444a708cab706822cca6e2c8b1116e2dd26d6ca5b1162292a135c8272d0609aa6d5c3df2a2d20165a193cf1555038e40280e30e2e5fa2696c73b0d4d32e618493288dcf10b42148b8d279e2af2085c42d08522cc49e78aa881c72014214842d2aa21b9c071810b19721a9c39d86ab047e05a46d58b95172e227c6968b349b5710a421695510dce2014071810b19721a9c355831506121cec3fd823f011605a436b8ef71a5a36ac2be94929b575c0c6ed8b99116e) (ReplayFast.packedGroup 6 0x41493b8194908705a41f28e1f1b8a0a642fd83e1019649dc0cd41b787c25c8a067c1b7018e033a417c43116dd20ae5bf843116b119ce213842b0fd6150a336cfed16722cdc44e8b2c8b9b192459c88a71665157e2af8b91117e2dda2afc8b5116e2dca296c7e51e150d5673b89c4869f15cc52542db893e007c08f8a0502350a6676b88b1114a2e62134c76f05b9056e8f0812d2139052e09191a881c719b4296815b03da0b6c13491a91086038c0b4842d084e157c34687a50fc2387c8f2829916122e5476b8833105631ccbb4895306aa259c1a78b212a3e0f6c0a5835c8533038c21381690a5a210c2af842d0d1a1f8470f82db02b622c445282991732084c6968e8b0d823a222afc66d0a5a056c16d82692352210c0b4842d004210a410e93cf0ce622c494888bd085a10a49e785cd1cf2157a339c66d02b6008410f821d0a5a0b6c13491a902d2127c21386730b9a173c1d78b751cf60b0caf08e908ce710b4214815b0cda008410e93cf0a5a2e2410f82db1086038c0b48e1f1b8a0b0c3cb85051cc919b629682db04d246a442180e302d219cc70f866d1d1620bc4588ed71a5a3a244d886b7170126c621684272e9d20be0b4852d1086038c8d4826905b619cc3368e8b02b62e5474c82170fab1b345c1466d81c6109c0b4852d235209a416d867323ca056c10a8211053222c45c0870115a514b60ad80e3004214b4c18836f885a109c1b746499c5222fc4548b788a5b4dfc0b4864905b608fc4db976302b607b413485ab23520bc463788b5116e14b2324c66d02b60b6c1348169093e124c213947726fe202417887dd058617443248e908cdb19b48d4815b01c610b4213802106de5162336c15b26fe0bc412e89b104d2038c24f84931a525d8c16d8169235226c40ad937f05e231bc45b88b503da09a42d5852d960e2dcc5bf87d518e6172c2b2895916b22d9c4da85150a590bc60108eb9043d056e13491a905e219b4b68815b067d19b617882db04d246a442180e302d2124c33688b10ce6388c02d467382d217341d686728cdb0bc416d82692352038c0b4815d0cda1734339c7e5272239da336c16901c6210c16d82f104d246a4407920d084e387c8f28b952d1620bc0a887011d220b0c56942f185b609a48d4884301c605a421382f10cda19cc70f91e51d922e54584870110662b4c0ae918303ea3bd47454ec98cda0bc43358673235209a40b482db1b8a172c3f688431c3e10b421588b1114a2c345cc935d16460d840ae8427230607d40fb8abb1dea2b52339c66d05b609a48d481690b9a19cc702ce7b1c0a2dca73dc8bf117a2e3a339c16905b619b48d482690b9a39dc3fc85cf05e210b4213842b0116213c73d88bd16123b240fa81f70ce62b4c77ac2c302aa3a42764ce770926109c8c183eb06c243cc59095ad139139ee5ba8e7b0d9a2ac273dc42d08524f3c73cc6b316e139de73b8b79114a2dd273bc8bd11562e5a339cab1117a2ae2336c2db04d246a407181690cda17343ec8673136216dc4048ab111562af24dbd1a904d2173416d8169276e26da714cb9311562dca4dbcab7117e2ac24d8c7f704d210b42158e97109d19ce33687d9235209a42e682f10cd60b6c0718169084e19cc3dc8e7710ce0ebc2ed46738fb21fdc21684270856213ca2b85b7103638a40fa918306c22c644558b248cdb0bc4335866d0ce642dc73d82688ce709a424f84930aea15ec2e8466d85e20b6c13491a901c605a424f84930ce619b44d88f2b0ba21adc3678d2d0aea2d0a4d8c23f0d0523fe11f8e0a8cdb1f3445b88b5084e2c1c5b9856505a607d42e58b67232239e46398b590a2a20ac4a9866d140519ce17887cd05b605a445b82690b5646a4071842723ca20ac73d8aa515620b4c2e58565155a2abc3fa85150a5a26c44db8a0311fe19cc6394e7b893e124c40487dd0ba237fe2bd8ac38afe369a178c2db04d246a407181690a2e0bc2417c42708422e0c4588b808a2f10b421385cd0a2e3b242afcb6f117a2e0228bc42d08561fdc7758b6f117e22ac5bf926b17090bc616d8269235205a41788b83160622c445b87d117022dbc2e585650afe3bfa178c0e3084e108216dc0e3084e0b6c2108843085a10a459782f10a2e2cdc2af8aa9279e51dc5dc455f90862cbc28b8b3701c6109c17891e501160b6c13491a9085a10ac2af83af105e213c2ed8e7a8abf0b6c4218517166e46a413485cd165a157c57b81f5084e459a2afc84301c605a43f296d110ce2cd440a88a31671145e071842705e24794421816910661c045618517166a22644578b39165a322c13491a902ba0b0c13491a9084e484c93b81551f5e01dc89045179086038c21382f123ca1c04561816910660b6c13491a90926126428b8aa9058637fc3cb451782ba109c8c196d103ea2bda178c2692352210c071816916660bc459b8e1f108605a459988b3165a038c21384990af659c485c42f18b9a2cb445388b916722cd40ae85b685b746a401082f10a2e0b6c2af83ad075e087a16dd1a900420bc428b945910862cbc13480e3093e124c21391e5105e087c1d7825d05b62cd4694c8090f2e1f749c3482f875a0ea459b87011585145e42182f1165e038c2138517166e47943808ac3105e2cd416d821119171b3455442db965e10b40108429043a4f3c16d482f8a2e0bc4134849f0926))) (q (ReplayFast.packedGroup 6 0x2aec36b8ee51691068e450889b172902c64388169034602c414c85710abe0dbc32c8b0d01c610a42b2857b0afe2dac5a48a5d08620ca45c19381053a2e2a1b7c57105ae0dba32cc169113602c414c85710abe038c2148b070aca15ec2bf8b67168a2964415832927020a745c3455f96ba226c5ac42998532226c44e8b7285332e444538b76816321c40b4849f0926126400f8299016216042bd857514ba15a45bb937f16ba17445b58607161a02f42ef80c701360ca44fb907113821894c3040b183560a640588b48853306ac04581a310e205a444e829916de15c41b7857f03562c0c2bd857116aa29541948b410aca2d8c2af8a41053b11244d14299901a05a444e87f101c61f3414e85810af615d4529856926fe2d4c5b0829915fd0a760b4889d0346006c14e8ac316a615e43ee86398cb601322afc01b047e013214ec80d02d222743f880e308620a7459f436f8fee128424f801f0afe1f7ca2b8827079e0e24aed80bb187d0a7607184310f9a15fc9bf8565149a2be459e82998a2a089e169867b0cde58fc76f41a390e201d40718169166e19b444d857116662ca408bc1ab0af62cbc2188b2680eb038c0b483e500ea21c444f866d0532389c2bd857103562d245ae8431170501d61f2811700ea068c14e8e0a844b387c11382251d121cf4779429d972a05a473a842d08524f3c0dfc6bf1d11068e03a8117172a0cc43f781691b8a0f9470f8b991a5a15f42b1856f1d1229745b58b5d018e14540dd80e512364d4c2a589f70bba1a844488b2305aa0eec9b6411780ea10a408b9763270206ac55d8b8b0d7a2e4208bc07501c605a45c181170346157a08bc0751706038c08b8b77034715ec5a484310ae22d7208bc075173234b45c587f326fe2c34169832501622d242ba8b5d022e20242b485810f4a2dac52e92e5018e06fc57895c3077a08a497d411797061adc55d40b19706038c22d843116ba1f7440490b680eb05a445b814b016201d408b8fed0abe5da43d288090539045e03a814b0162038c2b881a3022e15ec39e82a50aca0f7c39f97691902224c3d2880b104217742bf880906de0fb41df8659155a2d5c5278b510c722c5232cc43115662df452a8b63163618e61968227018e112416a8c9e86df2aac59d8b41149a2cf45898b43065a089c3e780c70fea145416a83bb0cb1045e0d18169116a038c4158116834705a445a842d085610a4bb187db270215fc0d58e2716b22adc52c8b870aca4d743e7832d0fe6089c5b38b1f018e0b541dd836726da254c9ec937f160d01d60a580b102d2038c03a81a30ae20dbc31c8e270af606ac152463982d222d407184a1093210a4640857b0c724e040d587488c7318e45a28aab16821cec35b8b428c7320ac39d863908621a0e55986c316f918e678b8b5686df038cbb1857b054a06dc3d28808854b2d3c5c2843116bd068e0b488b701c610b42148fed15ca18141de8b610fea068cbb1937f10124f3c5b78aff0fba2dc4169832516a608a42188b3f0b02294c0639664834705a42af829d1fd901d60a580b102d222dc03a8fed0abe2b9454981a3053b0a745b781ab86de06aa14ecab11a5a1adc5b841a3877a05a445b80e3085a10a4bb1937f10124f3c5b78aff0fba2dc4169832516a61fcc1148431167e16041528a5280eb052c05883e501c610b421481a30af601d4129837b035624f42b8829d26fe4f3c2bf86830e02475c1d98725086261b45af863911211c9656f8a8b16862be452687f304520c940fb80c5196d1a0e5aa8ae7152a2df45818a55077a1fcc11482d3064a0a96aeb80c525f90a760a58683016106aebb18724834702c40b488b5085a10ac7138aeb153215c42b283bd16b22d9c3fa82a516fe5d8c3ed8ab70afe4d741968225053a296458f81ab05aa0d9c0d19360854b05a445a80e30862045e2bd8b4480eb052c05880e30042006c00f857b00ea2994536836f022e10c42b88a6e80eb052c058857b054a01d21b7c71506dd01d600d835d0096006c24c807501c65d8c2b883ed18122b9c2188ae087db2a542188a8c86bb006c24c807515be302454542a5829602c42bd801b27a105c62168429100904fe1cb951e816305a445883e50036126453d8e1f0532210c54d80b116422084bb4807507ca3bcc14c83db1042547c1ae813f181102c642181691b8a0f94458836702e236b40e982a507da0cb41928e8b161202c4b6c97f9170224f4569870122190a960b489c505aa0f9454d8e1f136e0a9456982b9003612641f8c06f05190a960b482991b8a5bbc2fa8b6901920f94214842d0e863a2449b83bf1c3e4a247458227054a23dc4bd81af07e126de6e281d315360f9400d8499136d27166e281d315360a641f28e1f0036126439f89b79de601d4604417185aa0f940b488b11b8a0a6449b884315360efc70f832f018a05c447b82bd84461cec39f8e8904523bca111c22302d2387c21684290d5e3a2411482271de63a2c1ef82bc926f05a470f842d08521fcc3fa8e8916d21cec35785f5062a224a0b8c1691162210c54d80c503560cbc1b383bf05320f9470f893712f60fc414a89b70e7e5bbc14685dd02e126de1f282a11de5210e0b482991b8a0f9470f88b108520f840e48ed1140a17ec30295cb0e7e2c845b48e891b823bcc96282d506ce08a44218a5b065e031c47b896b2de2) (q (ReplayFast.packedGroup 6 0xe7444782c50f0a087455685db1c61045e22d80c9003618e2064c075019205a408b8b2d11662ccc1358a4b02de06f40db4117819201d40b78af71c1201d40838565165615c459480e308622cbcbb18ff3155215fc19389a31495041e2b88b29022e038a064c075166a05a407580b1167205bc57b87d11c3e0cac4578b2d01922244588836d037e041c73a422582d6420a0dfc5050ac6195c59585ab0afa15bc5258b2901364f6490a89b512b1032603a8169166a22bc596816f15ee0cac3e882d301622ce42ee85f50bf62cac54480c904f22c44408836d037e292c1128e75057a27dc14e42bd80ea2cd419589bb26e24f6414ec56f1651089603a8b3505a60cac13c8b1101921fbc0b4829d1382259411286bf02150a7606480e308be153213cc0c900ea2cd43f781691c3e02c459c842d085620849ae95572ed21cec7798e89079208a418189bf0d6627dc59787e7165106fe03a80b1167205a459a88af165a17d459585fb151203242ee816f15ee0cac3f78e1f05a615cc59489f71376270424389651a5a1a74744416fa6fe01d40b48e1f01622ce40b787e91a5a3c8c744416f8ff20b5ca2b8e1f166a34b47448f23084e5dc410a86c11d15041e69681be81d7041c9bf8075020e05bc0b480eb165a22cc599826b033e06da135c1ab165e038c2bc8b290862160459341b795ee05a44598b3303562cbc0718a4b036e2ca42188b270ad22cac33d8cf2836f06ac59787dd0aea202459386cf155103ae03a816f020e159459581b70ae22ca40e98a4b0a2a1f3c0cf816926fe2bdc19481b3013624740759371106a4f620dbc16f00ea041c2b88b290f9e1594595819f14d616ec2bf8a6b16521454525809901d703ac297416f82de041c058849f0856126421481b7062e0c3c1ea83d3079e0cf41fe8b79164a2a7c30687df0ab22c3c5b6836d301106de0db8107068a34dc20c4223884e10ac3ee8542839b2b2c4598ad0836f006cbf491a90582424a08ccb9311662de2083c1690232041c0b78e63058a5fa20b7c1d5235104e600d82c7008d041e08c816902de22bc0588075085a109c70f8b39165a041c75d81b70e761dfc3d28e890d1a3c82083c07502de05a44578b2d020e292c09c8b1105aa0cdc0588b3902320a543f7819f151203141e281cd04460f1406282d5066e1fbc18188fd04d5073670f87270e7e1cec7798e8900c61c3209cc0b100ea09e459c410782d205bc4578075165a02c459c819f039a074c16d8f27020d04660b4816f115e02c403a811916722cb409c82798c7a224209cc16902de22bc03a8119165a02c459c8e1f0fde067c2148b1105aa04e475d8605039a1cfc39d8b2b14963bcc74480c7066e0f0c1148900827301d408c8b1102d205bc4578b2d033e2a2408381d30272292a135c33701c904e606283370fde4e1406283c505aa02c403a8b3902d2387c9b682230e7e1cec7798c831d11041e03a8a89162220440b488af165a29ac6548351020e25ac4b68933027216ec594834f078a0b540588075167205a470f82bd189504660b4816f115e006c24c814b023209ac8458e6314e6071c549806f27262b940318f8d05360a7c5658ab107464ec2135c7ef016205a421381cf03aa075c5308a7f1c9e29a451e83c5053a09ac16a8337018a1c9c39d8a6714ee018c114827905360a7c3598a6514c629d41b8c71506df084c21041198162127c00f836f039e075408d811914fd0dbe0b4908b14e60e34a8f429da6a219043ca426b87aa0a9c0eb801b0e7e0a440d1c22d008d05be0588075166a2e5c1ea816f03463184bf441a380ea2cd40b7833905ae02c45cb83d50ff205a48d481d503a20dbc731416f82d201d459a80b1172e2c241358e63003605bc69b93b1008d05be03a8b350926074402c411987aa4e7a058c07502d221c4058908b0346498c08c8899166a05bc58490eb04d7067c0e781d703aa2a6c52d905914f505be058807502d2046444c8b3510e2068c931908b02de43aa107c339079e0e2420d416f82d2226424f801f033e073c0eb81d51536046c52d8a7b018a05bc59083cf07124d120b7c80d06e20d44083816f12da17944998b69027216ec2ad8b5a823305a40588871211601d42498b370232075402c411982d202c443881a324c6422c03a8b3704d6124c08c839f212e4f9208cc55f02d202c443881a324c601d459b826b067236cc845820f0a0a0a7424f84930036126400f85d90cae158c30883d32daa0e2403881188abf05a405888710346498c03a8b3704d60ce4845820f0afa022c18b831f189e0dbe1639492841f0a745ae8075166e09ac19c8169016221c40d192630116422c071842d084e006c00f8ef708622e0c3f4833d2bb60dbc0eb804108360c7c3498389041d0dbe00d801f01765b64026429d90e205a4058829d21150cf6250849f06320f3c6f4426b816205a4438908b04d62d7414ec56f0533006c2b9804884d70a645868075166e05a405888710346498c845833d053a09aa19ec299171602c4741426b80ea2cdc0b480b110e2068c931808b2116128424f842b06820b1c12881ed067a37b420f841d06320f3c135433d833e073c0eb8a9d2186297214ec4a109320c2418a829d058e08b420f874f0ca21e5214ec3150612008400d823d057e0cf4023429981622e540b48871211610b400d8429279e) (ReplayFast.packedGroup 6 0x15f447787f9012e22043e087ed04c60bca2a7c64f2fb50986249932304c114be5be86c1170109860648037085a109c00d842904c214bc3c187890d4e10845be86c10d862e0476e8b408a5f032401b82610942124c213852f0a9e108429b8d770e41153e5bf86bd16f914be0648037094210b4213849908521aac35382390e960b3c4678d892aa21082130c4a1085a126421486cd0d6e1b3c364826110de2e1c35586a704721d2c46782ce84c310b400d84290f061a9c5a18edd171103262168429157609845c186b70d922e2c5c886a70f060322130c52f172a1284249842d084e1f6c2a782610d1a54f475f454f8a5e2e5429bc7db085a109c349452f957614bc2a7853708521e0cb4c855a8a9f02c45cc8abb0a9e34b42adc6c11715153e55d85378da62e42297c7d5157508762cc821c8947128cad8450ba62a53b20fbc13703ed134e014976c890f0f7c620433d87aa0cf2236c6130b990f264689276878b22742da43898ef230da1a8c0030a6d0d3e2598d82868b1e0c31a426584ca5b32193c37d192d0c0e01a869085e312cc5db42ef897211b2175c37b308d06de45481b685c3022c9f4420b913a082a16fc4e91cd109263188248838723840e142d5896a622a15fc7d905c100fe274803e851f0f541474037905200da15ec12d2d2d0a76c0596ba84f312bca5642278b224c1210ec7b70a9d083e0138e72840300a4b0841fb895e57ea0fbc4b31d8107ce259941e839b12c4aa341bf892e556a0dbc7511bed06aebd29326834312cc100419988c639aa0c7c7f7031d062e259943082df118c943413989664ac208cc0f705d503e625197ac81d70954b2640c9806e006c0648075166e02c45cc83d5235234dc0ea90bc819300dc03a8b3701622e6414a82dd01922e440b484a109262ddc72080eb05760adc39097db09fe42ec56a8abb00422e0c10d86fd03e6468a075c03700ea2cdc0588b99052a0b740648169006e2ddc72084a109321d2407780eb172103be2168429279d03ae01b842927022e0c3648aba81930f543fc802100360afc163873b047a025e00d80f8806f03240b48037012e03ac8758e62812f03bc2be8119019203ac0588021003e05bc0d58a5f027210740c58ad7036e0f3c107838d083e2c3c53f80b90682025c0d08abd043206620dbc0b101d603240b781ab14be04640778139083a0d7c0b0849f003e2c9409083c522e229fc1cf8b0f14be32342b7809b16bd062e20e81612d860e2c6158a7f22e22c920b7c119019203ac00d816f037e03bc08c8505019203ac05880e314be2a7c09c83d3083a107c0c58e550bee2db40638c8f01620324075841f06722c3c20e835f006e2e5c19b81b714fe06d4638418b80ca062c2eb8656837f03bc08c8505019203ac05880e303562a7c1e98139189e10740c980652cf606de05880c901d6107c1a08abd061200dc5cb84a1092610a4b61872326ea1b045c641ab82320324075801b02df0e74023411981de00dc06480eb016205a400d811907aa05bc45681ab036e2c1c10795db163e393c16d857d14b245c454c8c810bf64b340fd41b782de03bc0b488ad1ada05bc0778169016200dc08c8563115a2d9c0d587f901c60a5416e80c901d60f540df841b1a920d7c3e287ef085a109c06381b712a625649a989b50ade2d6428a809b13ee14bc2ee882d1b62089c3d2868d16fd06fe0b78169006e22b475080c8836f134c77341ab82d222b406480b1006e04641ea80eb1d42107a0b7c0c902d202c401b811907aa03ac0b7841f06120d0421684291b421aac5c4416f852a0b740b48037019202c408c83d50ff203ac2508493003605bc3908d4923e505be0b48037016204645c780c907aa124c8d48d3700b6576c584813f16420db43b391d681df00dc06480eb016205a400d80ef02320f540b7841f068241920b7c03701de05bc5c78b470192038c0b484a10926126421488ff15720b04285919d0e421bfcc36416f81de03240758169016200dc08c83d500ea22b45a2816f1a6e106a0b7c6d71c2104665cb88ad172503be01b80c901d602c40b4842d0852382c1ce93cf172e3bdc35f8b8c806f00dc2bd80ee822f176c5598aa503ee2a82077cac3006f03246508169006e045c71780eb01920d1405881191b221fdc1ea841b052a0b746a4802102de3bac12e976305de0bc43ed80ef235105be0718169105622cc4178b52822f16042ba8169006e045c9bf8aff11662c1a08bc2df01d603241a28169016200dc08c8d910fee0f5420d829505ba35241af849f0926007c2e880bd022e2d4c5298b73013605bc411883114e633640e682f11dd6407c0fb8b6e82df1d9c83941178fa222cc5ac8a590b66134c04d8959136a15a490a8b66806f032407580b102d2127c2498499003e045c0b782df03562de401b85810aea297c2b485d116be02f404d86070b66401c30f90708357006c1ce804b00363b720b7c0c9068a03ac249816f212e4fc20b7c0b126fe2c3a08bc0c901d6006c22d811702de0e74025416f8356022c3fb80c901d602c407184a1093e0a9458787dd041e37a208bc45b019203ac0d580b101c6045c2928431054a0e746968682822f116c06480eb035602c407181170af20a945aa839d1a5a2ab435b8b56822f032407580b1022e0b7c22d81ab068a038c01084290f4a1f7415283d527e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c21684270cb228bc507951b0d66291c52a82150fd21a4a32cc80d006e225c1058a3f090e29142fb97310e4e294432ac5df10e9121e39795e2877b203401b8897085610a419b811d1416285451488fd02da5c1c061830110f257642ee87270e5e1564571822d2ea50dbe01b8897047e10ac214836f11ca23a44698b9716f21b9c1de8487008a297c19b811d142a23f44ef816d2e0e030c5b6855d0ab22d7c2ee85b30c55121e35f8b4e877b08fc37381bd077a297a1b7c037085a10a49e7823f06de121c46588d10cb6011432a810b166a1afc593465583822dc45ba86bf167d121e11f8b390dce07040dd8b7914be238c5cb83bd8d7e01145a7436f890e00dc2168429279e022c11f8097077a2ce43738655045a1964022866f06de08b401b80970ca64f4c0f0436f847e1b9c24984270852444c88a869f223e016c3bd911d0cea0dbc5c2466f811608fc373822d0cb2011459c82a915ae19bc62a8f648cdf128424f842d0856194c0f181e111de321c3fb88031b35196600d8b4f0092128424f842d08561ad435f8b85172e1f6c3fb87c12a7e0f5c4134655847e1b9c250801b09322bcc3a782a10caa2d3c0248eef08c6196232acaf3006e225c0228a5f065e19b41c98b9712f615a448f970716d90ef601b8897119623449dd8655008a0ef459a8a4b165a1f1419b8801142a23f4b8388191656176454443bd806e225c3368b7515da296c15083bd065e0fe44bd891f2e0e20645b485d9153519b601b889706621f144008a15142e23f49c58393148a0d2c06f837b06fa0ddc04a8abf14ce5fe456c4655a77600dc46888cb085a10a49e780970036012401b88970caa19b45c48b3115d22dc4198839327360472336c66d0d7e2cd2336c6bf16ea2bb427d82a10cb3040488b4655806e225c5938adf168e0a841de83310f8a0fe4b82897a890f00dc045809700361264038822d0caa196433684870932006c0378071047e10a43738b4f2c2e012412685b92e622db4b9c84491cb919b611f866d16721b9c5a781c116f2238c35f8b968cdb126400d806f00e2022c3fc88d10b72196a32cc0970caa126400d8071045a121c32c465b8cb606ec0de8b2c8cb7292c0e08a528cb3011401b88971672297c0dd832f0cb2238c2b18b9716da19063e286408cb32ce424c801b00e2011452f832f037608fc37387f3045a17e401b808b093e124c216842b085223bc5bc87f7069215d4401856929ba0c842e88b5f0f822db406187cf0b661454405816d1cc244ec48d869b1405195624c801b00e201bc01b8897011608fc1a088e511d2234cb988b790dce2e5c5b687c50d7e2d3c0228a5f066e06f4320c0c72b9d18e611697d48c6b006c24c83d307a217e454f835915e51846669828c8bef08b4ba445f59f4211747d245d980ea10ac21480d70ab218ecbe945cd9f0601ec8cb45bb80f23df219fccd300e101d603a8037166d069e01b80b11731025e2498097034e0b0c02d41a7812e08fc2508493085a109c21493cf0bea0cfc12585cd0b7601140d38b8b1b0e2e2452b88ad0bed069e14a84a1092610b421386b90d622e5452d8b81006e108434988970e421f0c3f387e905822d6c58481a716690cfe04b824b0942124c04b85370e3617d42ec805b085210b49e7823f0b9a16ec2c08575052a0b0400f8841067e18d43088b828c6b1ac433a867b14ae2d5c582809b203d184601b889714aa2d545978b030f9e069e0dd832f034d17d62ec8429085a025c9e784a1092612645c385f5171e14dc38d8b7f0cea19ec125919b0d3e509c6a8805a8a6f1284249842d084e14dc3ed82131ae117d65c88037112e10a42168097279e2e1c2508493084e1afc3598b4516fe092c2fa45d9885210b404b93cf0942124c21380e3112e092c2ec8b91170e18445c786bf0d662d145bf85f5808a10843498a590e421fa419b82c1160e17d45994611885210b404b93cf0bb22e1c5c8824b01c6225c14a801f0a6e2dfc35a87cd168a01142ba8a5916b25fa4160884116660cfc0dd832f160e069e1bb809b034d176604b824b085210b49e7823f092617342dd80450bb21ae435886110a6e15d402d8b5514aa12842138499003e0ad4420874915ce0cfc3958b030136415a308c0e3085210b49e784a10926109c24c8b951702108434982650e421fa416082b516122cd43a483771dd9176604b8429085a4f3c125823f0b9a16ec02280e3112e128424984271716295c2ec8d87171217de2108693066e1c843f482c1160a2cc42fac3770bb706ec1a545d9812e10a421693cf049608fc2e685bb1716038c25084930a6e1c6c52086fb0a9e109c933857b0baf13fc5b845cd8d761b443638b890a6e29022ddcb430d721ac45a38537168116d62da8ad5159a2b422dad0a70dfe1bf45c145998caa5f6a2b2c01b1dba012a2afc01b26ce483215bc2b715c909863958b8c847b0ddc1b38af481931bec9554097819200dc24f84930036098411e87890096011c2be857730022ac455685b32646016402d8263101e0b1404b91870ab72a941bb8aa8847b09840648037093e124c00d8ab70096011c6c780f10b0215f42bb80fb300223d45588aad0816010427f85b3154a474483382e31c7e467a04bc429085a032401b87830d4e006c01082b9047a0b14045842703da1084215804b008e15dc07d81030b02) (ReplayFast.packedGroup 6 0x15bc2be8b5d14ba5c2c06381bb272d0e7e0618b9901620e745b5811d11d223945bb8b95073e0ef60228a5c873f177c0588897037a0cdcb8380c7123624949a98a170a921e6c148439d823a030c04b856b0ad2158c2ae8a5d172a2ddc5ae81bd066e0ef4586833b073a422c0b4970b11de285447e881901be2a7404c8a7d073e13da1cec0c3023a15ac52e8569172a0cdc2ae8b5d0ac62ddc1ce889711a65c2c2ec8a152dce2a721cec0c3023a15a42b1856b14ba15745ae8b77037a0ef4586842900ea18141ce93b1073e076a1decb950f920cdc5bb809b01be24744929371142e0b9c64296f506be422c9d88b36823b030c5a4842d08524f3c5c5808b012e124c24c811d0a122ddc27d83cd08922dac3fe83bc879b10a477e83cc823b030c5a4842d08524f3c5c5801b009215fc35f8b94818700dc061864f02390f5e04d8c7686fb0cac4aa951a86df10ac21480d70ab10d2e21684270f861f143e6868d17010c9e5cb85df16e90a4619b880082e31f443e28b08823b030c24984992785030e01b842d08524f3c04580970942127c215849906de21c408e8171008a0a44193819f0ca623bc0f081e3069215d440185690f82181c41383d902260dec061831b04a207b44068037112e0d2c5288b6116562d4419783c1132e2bf44bc821107f20aa4564434b8bee0d2cb768a2f123e26f44fb8a4f065e5c1a1bdc01b09324d940ce822d00e10d2e01b8897165a2ca42d983c513b618aa193c42902e2011408e836f006e10b49e7809707e2238c2b1856f064e0dec1a58b2a86f7203401b8897085a10a49e783c1037606bc52b8a5b147e0cc43e28801141628a424395d9148a1c9c116973c869700dc44b823f02162cd45258b290f8a31dc04a809b15ee5b647914327806e225c193834b166a292c6718b2886970f041be834b14b656fc1b3837b14910df601b889716b6293c198864086f70f0401b889718ba0d2c52d8a3f2b7e0dec1be8a43190e28f21a5c515078200dc44b832f018e5c1c48d892514524d4c50b95d90a965c2c34f8b88864f00dc44b801b14a22da45958b51065e19b41a58327045a0dec1b38a7115922c5c64383d71bc10fc61488427085205c4022811d06de21c401b842d279e022c04b84a1093e124c215849911de196c1a48575100615a42e887c10c0e209c2a685f716c22cac5a88be50b660a846f5912f07e22b8a2fbc65b101a00dc44b85df165a2dc452983c1065e5c1c48d8a29090e576457287270c711536213801b09322f8c898807107e3019499895ec852304741b78871006e025c186831d0fee09444778653084e4cc43c98bd31a7905c62168429279e08fc04b849302e20c3418e87f704a20a4417ec21300b505c6045842d08524f3c1b7811d047e025c00d84990a9a05c417e87270e5e2b7c6d385b907e10bf600d804906de047404b808b085a10a49e7854d164e0f0401b88972bb228b49b888710942124c00d8499068e17dc17e80710e9e2b7c7d6923500c601e4545911f038a016217ec347146a4e2c5169371006e225c04595ed0b7207b45458c73035e2be417e821106f62b122fbc23f02e20aa41508ac515be57b40f6821304223c722a6c427003601241e6845f08c20ef490c8101166244b40d782a1152e16e457443cd803610a40248499079a118c0809225227201dcb098fc4879b109c2149257242e01f4080912a877b006c024842708be118434f921924d20404c43912d00ee3ee208ec11d0036025c02483bd07a2082a1dec11d0036025c1b78871009210b421493cf094212643a78793077a4cc498343bd812e006c08e804906030c5410542919cca29045a186cb1711082e24980591a6e33d208ec429008a00dc47488e506820dbc21693cf0116025c00d8499041601c403785f9045a57b4b9881ed0b0e0a441808b89023a295a180c097068200dc47288e9008a006c24c820b0bf2022c038806f2e6257b40f6858705220dbc44b830114b62da42ef80c7077a28a49a9965d0d3e15321dec1bd1236276c0b680df0c560ca404a85ab0ce62c22180c097068200dc47288e9008a006c24c820b0bf2022c038806f2e6257b40f6858705220dbc1168897023a29442ef83011416546c3598a47042a2952180c037112e28a4b6e965d14921c9cbea411d806e225c19b811d1416285451488fd02da0c04aec872705150a4601b889716ea294c5b087c5066e20045068a1526e223f4b83819f036a105c539835f2d9e0b9457f420b884e10a4022803711d223941a0836f101a225c21693cf0116025c1058b7116ea294c3e283371002282c514848715ca08b41e882910e4e1decaec83cd0d662a4c5b797312672161a105c429008a00dc472836f101a225c21693cf0856082c5c48a57037a0cdc08e8a0b142a28a447e816d2e0e030c1808b651a7221e2105c045006e23941a0836f101a225c0458097077a1964105848715362bb42fb97310e4e19545b44659808a00dc4728a5b037a0d041b7880d10e2025c517891f01be025433786590f861f4417c8b088cdf124c0f6866f17c22c22337ca2f123e28b49b88edf06522d6cb83855d16d119662148045006e239452d8a2f123e037c04a8a2d13ae0d0444b842d279e128424c95ed0e9e1e4c378883b10720d7c2d982f316b62c242ae83292e0e2da21dec3410cb206f41de4659806e)) (q (ReplayFast.packedGroup 6 0x88c14881a70e5a49043b4854f24690a465758ae915ce1ca42a640c98942124c38d81a709321d2c04b88e72fb60a441a98aeb15ca2ba4573872909fe03221a9d7db0932006c038809706a62e1c5b9872f07110a465c98b7905222bca090c0c3034e02c424c84a10e9606d404b849311da23ac090871b073e14545c98b8d15e62e1415185d78e56153228ac499003601c428a8aeb15d22b9c32987290df63f9c920859980ee457228ac515170e2df4151872d0a9b1bec92045158796121e5c783d98d662dfa1e5c6b10d722e021e1c079223d0e7e5c88b8b03af1ac45c141218162126425080c30e9606d40908b911716052e35c8b948243030c05888eb112e1264250874b036a006c038809702420c3c18a83b9067a0f3c1e987e90786052c5c98ead1719052e0da814b170e2a5c151872d0313018c7d6414b901a0d042438a2d14624dc44a6814b171e2c7c583836d1949052e15192d28243225c24c84a10e9606d41e1849909421d2c0da801b00e204845c38b8f172608a4406872f0796121c7588a2f0296075c0e78a5918962a620a5c341029504861a081b50546062439586b91f5a018c0908a9a83130a8c5c6872d1f5a018c54b8121839e052a061c0c307aa01d40c488cd110e22141ed801f093e0f840908499003601c4058809704460e7c1ec8add15d62bc45768a8315b606bc3b4898087b30f640318f8c87b306d454c8a970d722a6a1cfc2230932006c038854f215a48d47d2923102d60e7454141898ff2030c187842d08560f5403a88810f8202c4b2440c381621284216849908520ef4061411d823a2dcc27d8b44823b13f427f8b3e818702c40618037023a2354467839f29c215340c48aeb09fe2b920c4c0b1036a0624bed80370932006c038809709260d4c5b9838907b2145403c806315323c6c87f4515885214521ecc0370932006c038807d053601ec7b28ad1081a0f622a6c1b501625f6c01b8499003601c404b854d06a62dcc1ce83888a9b02c41e1439f836a02c40618037023a2354467887f073e0f0e5758aed0d722ba21cfc1b501625f6c1a080370932006c038809706a62dcc1c4839f00c62a6469b8097092613dc02c439f8162025cbed8b87073e126400d807108520f0c28ac69f1f450f0e01b8499003601c403e829b1eca2b4420683d927c205e41e143d98932006c0388493163e3e3c1b68059266e5fe458343c39eca007c843439f8932006c038839d9f2a09d48e0438989260e7491a8fd700ee018c1c4914a873b124c21384fb073a3eb47e0807d1eca103402c9433027a4cdc7da8fdd1ebe33a47a3439d892601ec03c8063223e0e2678d8a9886a7126400d8071012e124c151829116e21cac91a8fad00f2018c88f8f1b15250a4615184ff238106d621684291a65047606180370932006c03880b1012e124c2138429044604741c483d9166606d47b291152226018c5448291032a153c88b845d09fe2c9c59695691e2215bc3d08b2885232ccc1ce85fb222e13fc59641b5812e0b7401b87f9016210b4215839f166600dc11f81b51f52153c7d2861d165a233408586b9166906d601b889700c62a240cd81950196041432d8a4b119a06d459a8a6b0f8a0a440898a0b1622259c40883c306a50f661c480b1044604740618037012e153c24c801b00e210a487f83d90a2a3e8c03c92248a2b109c2fa807908be48621ecd0ff0376470424c801b00e2128403c80ef0e923eb41ec8045168a1cac5a143d994b21cac52b43bda79e1d221cfc87f0f8218ecb24439d8c7e5f6a1c4c0b10446047424c801b00e2025c2148add073a44540d781c1077a0e221cecadd0162088c08e80c3012e0e7c1ce81af03820ef654185fb15c90e7e24c801b00e20e241cec42722262bac01b854f222e117427f8adf15ca0114466866d15d90e260dd81af148a5d6454142239d4a0a841518b32823b030c01b8653012e02c424c80c3006e16648e084a10926109c21488f501de1d2408e921700b250cca3d933702a6489c7938223207646ec2958b1506ce2ca208ec0b1006e23d40778189012e128424985370e3604720c4c5d7170d047634f8eef24821da4c0140c38932006c03880b1012e2e4457880c300ea04740c4859915e22e4415184a1093203bc3a48b8b0e5648d20c4c4ff0ca62dda08ecb3700ea225c0588b910546025c2148c09153a04742a7911709fa13fc5a48b770ac623342fd804516d62e540cd8a5d018e1b1418d83f117064dd45c5411d8376070452e928b16ed030e57880b117220a8c24c801b00e2025c1a080c311aa5f6c5bb84ff1f4a018c54e811d029734dc20b411d89263c6a061c34115e202c45c882a30932025c250849302d2107c0618b9501de5d8c3a48b8b0e36224c1c4872b031248d2061c16917221ffc731814b1b9502c6061811d077a030c08e839d16d602c41cf8b95085a10a49e78b8b012e031c1ec8075166e225c1f88af10e7e031c1f88dab15e10fc60dd83370fe608a41508393268225ec3ce8a0f05210f6605883cd9a6e4ec21cfc57b0aea16044658b7716ba297403a937f192a06f49d88b0d0f4a0d7c04d8db10bba57a2058c0c3073a2dac08e808b085a10ac5cc80b1112e0e7c59b83c1079a2e543fb857b0aea16044018b7716ba29743e085df018e202c4fb8c4310f10f3659b8b990162225c3ff833111de) (q (ReplayFast.packedGroup 6 0xcf601b809d0036011c025857d0b0201d44778d2d0d822dc2180c1c1223108f604e801b0096011c2c0852f0d9a3b845c441a781da1f3c04e801b008e012c2c08577006e022c04b87ed034e08f419e820a847b2cd43668b2e834f027400d804b008e16042bb87ed0afa11e40768075112e00dc0458097085a10ac1f2832d11de1fe4696935d0f8208f4405887d0f261bc441d8a23141e20045c48ee1170103b604e801b008e012c2be809d0036011c0808b7701da2cdc0e0809d15760ab403a801b008e012c04b849f0926109c889857703de03ec5ae91190a563ff2076cb77013a2aec03a88970036011c01b809711a623941a18b99172a03b40d38301082e0d7c1a580cb00822c34a8d8a0b141a28a49b896dd2df62c8c0f8838b15a90d2e0d38075006e234c5bb8b9901da027400d804b012e127c24c806f0c1a2a740d8847917c50c065bb8075006e234c5cc80ed013a2aec04b849f003612641e885f907a62bc43068a9d053e0bf60318fa8834f01d404e801b008e025c202820a80eb027400d8047006e025c03a81a7068604049f842db95522aec2138ab906960cc435988011566283421089b126e207b4552839705c9075e2ee85df06de2aba0a5c547140503b62ee85e30bbe2a741b78b6a806f00dc03a809d0036012c0238565073d00de69b8037013a03b401b8339012e105c18b804105f903b600d804701da0102058c0651f5900de058809d1b1202c404e8097085a006c21480370186011c19183010d5500de8d4809d006e075c16e83a300ea052c71080370926109cb5b842083af12842498721214900de058809723760ea40b48037034e075c7318b91161a29f416d836b139246ba1d4c0b1013a0bf419180b1085a10a43558315013a025c00d804b27123a7c1cfc57d11e90e5e2ad8aba868f2bb459a8c0915350c8e6d08ab5170e1b4c5c442fd813a48320ebc16900ea4f94731413f885a109c34993310d19033e250801b0932007c2148c2717521d12061c0c3156e0ab459940c3855e0ac455440b18aca027604b84a1093202c4061822d013a00dc09f80cf07a25fa410981d701de233c3a2828a83af10b421480c983ae4f3c06441d7885a10a45c78121a79e075a067c0b1013a00dc0a5813f0242033c37883d9018608b404b84a1092610b4213842b0932016cb5b82130a9e03bc10893b50e8a0a24a8f887d00ca08f476a94148423006c24c8610827f124c02d80cf0de204fc04b8270827f0bf4061822d012e33c409f830b042204841d980c30162027401b88ed07be23d4116809700361264144806f0bf617d2108c0b1019e1bc42138397084216d209fc0c3045a025c1284121819e030c11680b1012e0cec090821104a10486250842d0b6a08543f48dbe819f02c425084930a9a1c6c39080cf02420cecab94121892602c4250854d013a00dc28a871b0a6e23b4067951f047a0f6406780972376027405884a10926153438d853702e2145409080c3006e23b41ef814b112e08b4216842b00363784a8b84870bb221f43e087e7073e0ac41eb412185ae0b644f6823d23a1033e06180b1013a00dc28a84a10926153438d853711da0f7c214842d0e8623d4390814b0242225c11680970856006c6f095170bb221f409f832302e20ed416c935d090e1f9c1cf83d707962da45848a5b019e29ea191c42d08560b5c75a413f8bf604fc12883a902e207241af8037112e10b4215830b060a0c8c1a381970f8204143f383d70bae2c842ed8a488baf0eecb1b43d794962bdc59a8b2b07ae2ca22a6c515013a00dc061822d0162025c249801b0a9a175c185830706920cec47688f51bc217ec02d85f5872e0ed40a38153032d175e061822d012e0484128439789260e5c02c454d8242025c13897e8847b08f46cc451582420bf6061822d012e5432090c49305fa02c404e80370a9a052c25084930e360f64061822d012e1264090854f01de0d249da85150511153e01b842d085223b43a1835282971fdc3fc88ec824310b421492d5045a109c14680650a2a49ec93381210692052a090c7650241153625080b109261c6c1ec80c3045a025c21383410a9a5d4c0328ef10a2915361a084a10162124c38d83d9018608b404b84992c5e4f1428acf13084e006c24c806f00ca503c90f873724cd121e11684a1003612646f095172c5e16e21ecc09d006e02c42a743cb8d722d945828b5707ae295a1cfcb8f16ce296458383d716b10d4e064814a83af03241ec8b868297121c5c340c98796361a04ec0b1172210a421680c301921d0c5c58097013a0ac459b814b1a6e4fea064c0c30162126425080c9045a10b421481d6813b032405880c3045a12842168499085202740ebc6ab0e890276214842d01861d0c5c583df012e0b74058849909420324b178b91045a075c03a809d06820a46a6e828883af0b74216842b10fa1f04401814a8243019469f921e8193030c216842925aa2e2c0588b91019214dc0a540c9818610b421492d5171602c40eb8b90818702c4250849901861d2c0da81210a6e0e7c25080b10926048429b871b0932030c3a581b5012e0324111829117262e3457985d717090a4605880c3093212843a581b5024214dc064822309261c6c04b842705220d4c5c38b7f0e5e488433a924086a7025c05884990942030c3a581b5024214dc249871b0192) (ReplayFast.packedGroup 6 0x3b408bca8d0c1a06c42f1914681db337458a96dd0bba177c1b78b50817701040b490eb017503a604b8037074e01045af88c902d243ac6ac8117117216dc5ad40bb914e2d6205bc7e30155025e01b81c703a207540cf83a70082025c05b8b7316a6294c54996cf0fc6173c05580c515fe025419480e1124a285c0748869102a02ec5bc40e9912e236ca8d8b74817701045a9816911422dd42ba823c816f025c0e88037016e02ec0b488a711460afc5c740bb803600dc216842911b6011c9e780ec816f010401b80b705ae5b3c3f28f0b16bd02de01b81c703a2067c02080b7112e232446d8b0f017632bc5cb40b7806e0e9c02080b715f603a458740b7806e01041d380b7022f2d645c980e9902a14c205bc169038e07440cf8037074e010427f88b9016e249405d88150a62293c54680c5065205b205dcb5f153e297c3f180ab018a0ca44ae40b7833e010401b89e3016e0afc5cb40b7874e20541ea95bd0a6217745ad86290fb216ac4344097806e237c0b481d5074e010404b87e30fc21f645a98b5516b6228c5af93b10d9a2ab204bc03711be05a404581d500823c2c04b80ab16a62d7c4518b5b28ee1592055c4270856173c2a14097811600dc78588df0932006c0e3806f03a207541d38041004205449ce886b0e26025c10f8047006e237c1a082c7275d025e24f84990c1a008405b96f906fe2d4c5468b5f158e086c57085e3058e0a6c17e4041812e08fc00d80ab006e0104ae38046808300dc05593a30a4a007c05d80e9008102ae24980590156025c11f80370926062446f88db022e2c1c04d8a590686074402d8ce515d60a7c16e8170831306240d381d121d5069e0e580968313025c11f801b008e00dc1d3834303a253e420d83d50ace069a08bc42d084e225c46f88db160e2e3c3eb837d03da045c0fa818916fd069e1ea83d1062a126400d806f03ae02ac216842915d62a648dc8b9316e65f6c0d886af034e5e5c1ac41d7812e08fc2af41cb847e483208bc23f004208642168427022e1f8434a8713160e07c456841898fc24dba0b8c42d08560c8c6c487fb019e1f849b140ab8156025c157875105ba08fc01b8171219a3c2a0b8c0ab012e1d4411f8171019f10b421480cf0d4d05c63a883228157025c11f8564812f128421684990852025c44b8171015606240e582bb0779072e8dc8341006e127c00d801f0832107c1d3838f023e072c11693c51bc256840bd837b1b62033a0e5c499094210b421483bc8313225c0c481cb0ffe00dc14783410926016c69b90e7197209b412841cb89263be20c4c4931df206220dac1a704c22e4a0d3c72d0e5e2e1a0c4c18907a2545a0c4c03703120e941c7835f036a0a3c0d38b8f17122e5c5768b2115a61ca41148276834f4edc01b4189836a00dc147834100361264be7841900e20f4c9db8b8f17122e5c5768a9b0e520a8c0c440ab806e05c4a3b82c7085a10a49e7808b012e225c292801b034e3c2c0eb8f051d6e02ac1fe822d278a3784ad082a706de072c2c341d7806e025c0b881a7058e0d0444b85250042082c0f781d707420e9418e93d684171c4c3c841d7812e05c40d388970a4a075c0f7c08b006e3c2ca3b82c70682225c24f80210856126400f8429083207bc18b83d30416087c020938f01764f94306966c847b006ca28420b841600da0d3c03728ee0b1c44b80210f461f843f283cd034e075c0f7821f04171c5c87341ef858e225c1a093ae83af0b1c0458037109a1e420d3c2c7085a10a49e7808b068212647828eb701560ff4116829082e3025c01b8171157a0a3c2af81a715622adc45c85651571069e40a87f9085a10ac045873b0f822ad43f087d915661acc55c4171806e025c0b8855f156105c645182bf157104160eb85e31501025e04b816881db0d4c04ec075006d025e214842d006e237c46480cf0d4e236c1a980758fc204fa01bc49f0926006c04b809d006e012c0238075112e03b42be857703de160408080f10ad6069c0828aaf15622ae455685b306962ac444b88ef155234b40e08ab522320b6c15487151541041604e801b0096011c2c085770afa01d401b810511de34b40b88b5b0d822d5a0b8c037013a006c023804b0afa160403a810511de34b40808577093e124c0f780ed012e082c19e85b302e21b04598420b820a027400d80470202012c2c0857700ea127c24981ef0afa03b404b8b75166a16cc0b8c2ad0601041604e801b008e012c2b580f1020604042c0857d01da01d444b8037012e124c469804102e2082c0828b69172e317402c8d3709ee2a6a082c49f0932181c19a8801141628344b389d7020a08f457e83c5161d041624f84990c0e2d845bc8c5d15260f4c3d48417020a0d7caef83811632044c539423d995a392411e8b1714e20f3c1c68cf4847b4d4cb8883c5153e2c9453f81130f51082e04e801b008e012c2be856b00ea00dc46980f1008216042bb80ed112e025c5a98b5116b62d7c57d85df2a36282c51496eb0772082a0d3c09d0036011c02585810aee069c5568b550d9a2d6a0d3c09d0036011c025856b01e216042be80ed00ea225c01b81a7155e2ac455c8ab3047a0d2e4698041157a2a941e28a0b2a3508f604e801b008e012c2be858100ea00dc4778d2d1dc22ad20d3c09d0036011c078804b0b0201d42be8037034e01044778d2d0479)))) (q (q (ReplayFast.packedGroup 6 0x5a440a8d19118a230c5908b1f0d8a2c6a04dc037118a124c02d8059075e01041ed97fe80ab070401b811d01361e94405881b043601545d381b5053e282c50b8a2927160fd405d8361161e21e4b6b85dd0bbe2a141b78afc81772c9443c85dd0bc6177c0c48a8680ab015401b811d0136206c10d880b02d2082c0e0849300b601641d780410942126430597db01760a3c14a80c301de08b43a28210851f0c9401b849300b601641d7860b043607042168429057e0fe41b08977163e2c9451482a710ed02ee5838a47051e0ac4b704055806e047404d881b0436202c0b4820b0382124c02d8059075e010415e860b2fb6088c15f8055148e2b64147832f14560e4a02ac21b064a0d8405d8a2b00a90afe01b849300b601641d7860b084e475c8e891bb09fe4c8c8b289210cee2dfa02acb1f164a015456d428f851e2c1a15ec0370136206c10d87a5023a07045d381b5017625ec507829f9002546c3e3813f160502ee1fa839315b20d8456d409b823a05a410580370926016c02c83af008210b42148cfd1a3221b476d87c30fb2026c150829f0f021a9c05d8aed15ce1acc57440bb82d2082c02080370926016c02c83af1db6047467e886d0f861f6404d829f0f0213d41568295174e07043a681b5100228544ef862d01760ade116821081372e9c0e0809b0e9a086c1fc897b141e20040da409b974e0adc04d897a856f0fe41c983c115e5026e5d38a0f123e20045ad8b0914b6026c688429f82d2082c02080370926016c02c83af1db610b421482a1055a0a7c39e93cf15450a7e0b4820b008200dc249805b00b20ebc76d8295023a21b43e187d90f261c9c5d38d190382128424c874f0e9a086c14f81b5961206d4590429f9002282c514829f0d662e3464e8b1c853f2e1464e8b1a84ef2d6c5ab86b316a909aea73852b096234220f8c027057a436a08ec169041604740f8420b806e124c02d8059075e1bc438b82772fb60b744f682e123a1047601b849300b202cc0b481c100b60ebc020842d0852202c40d821b04165f6c479829f064a04741358b1f164a0fe44bb8a2900aa21dc56d82a78e4e1ca496a8b1c853f07045838afb161e0ac40f78a2f146a26f49c583f905fe58f42b68afc823b0d848e885810239082e0e080370926016c02c83af0c16082c14f81b516110a7e40d821b0f721eb40e083310452282c50b8a2927160e4c1fc83f5055a0a9a105c0370926016c02c83af0c16206c10d880b038210b4215801b093210a45908af5164a0cc4a8d8a0b041628a49e788790bba177c2408b1683e3070401b849300b601641d78041003612644368d190fb207c458481b5164233743a6806f068e04f49a541b5864a2e5c1b095cd12ee28a4b6e96d70bba0c9c0da8a9a83e300dc3e187ab0f46124c02c80b303820cc44008a0b142e28a49c5839303e2086c1fc83f5055a0adc14f8b14856f1eac3d182a786c22a945878ad92dae16e4542429f893e124c213849915b62a9c58d8b25008a16e42848b13150e183427d84310bc649920f8c331038200dc24980590166200450b938b0726016c216842919ba1d340f88a83279e4b5c1568aa285234f3c5dc428f961e07be216842900aa21dc56c87270e524b545824097808200dc0e1809703dd09de020803730162112135c041006e088c158874d163d098601b87e10fb21f945818b090d8a2c1a11ecb0906e62b4a114c0b3043f546c40087c915f5086e1e083bb1649082e1e08a0b142e28a49c5887903eb0fe415680ba83e3006c24c842b093e183424083311002282c50b8a29271607d40f8839315e507c619883c10bbe07c443d8b570e5e2b820fac39315c507c62ef895b10f62a5c3978a8283df38145968b3511722cca0ebc3af2739074615082ad1e122a8a0e5c01b04d6011a0e1c46d0c922cb20dac36f16d1069e15482b115a106261b78b1682a317741b780e8822f1ffc020803706aa054478588b9117a045a0b6c08b2fb6397a0a8c041165a00dc1aa8b751e1622ec0458b72822f022c59941058202397a076c7f70ff20d52074cb2b0bbe2ce205dc105157902de18e828a8083124c0208058812f1f647854041806e025c05b80411ab2070a020c0b70176025c01b83a700822d4c2e78d5910d502de05b80bb006e0e9c020889711be232447088db08062dcc5bc8b5316ea5b3c3f180ab01662bfc04a8a530652546c3e58a0b141a28a49b882e701d2260c58c40e990260da402a82b7159502de05d8097006e0e9c020801b083a225c47088db16a62dd4b6787e3015602cc57f809514a6546c50a88fd01be06a454993ef09ed02ce05980b68177124c07680bb266a483401b83a7012e124c02d80ed129602ec3f181170c2603a4bed842d003612642148341186a0b044b7815119ca0c542fc91b915d61abc0da838882a300dc0a888a702d2236c1d380970926016c074842d08520b044b78319061e0c548dc88450d5e09c4109835282a300dc1d380970926016c076894b01761f8c08b861301d25f6c99a920d09fe18d44b741179192248c20e40e9806e237c87540bb8926016c3098097006e0e9c02080e90176237c46d97db16b22d6c27f811707a625bc3698aac822f21c4309849f0932045a076c613012e010401b849f09324e8c05b8afb01d221c405d889711be236cbed8b5916b613fca8d8a0b1452) (q (ReplayFast.packedGroup 6 0xa5424c84a1118e025c34c8745056e088a02ac0b3015601541e0809b0662011401b88dd112e02ec58f80cf2dd20fe2067c1b9035e29e466e8a988177026c35c80968157026c04b8045006e237405540b380aa0f0404d80970d32011401b88d911ba225c40980bb160e02cc0f740bb885a109c1b089b312f60d4c4ab87e10d2607b4b7d40b3946a4e2c4d980ab8d722c1a04dc09700aa011401b88c711b2237444b8b8f172e0ac439483c101362c240558b2110265b944d940ab80aa011401b88d90136231c5cb809711ba2e3c39482b10932128434c8745085a10ac16c881b01660e6405587c10fc20d4a059c81b05b22c2419283c1112e1284249842d084e10ac11e8ad307e625ec4bb895714524b1c43b8b810f321f8417287c103da3b4c77182650d29026e0228037118e23645cb809711ba2e3c39480550562225c216842b05ae1f9404d8b2110360e543e080ab86320d5a04dc3c1102621dc51a938b01360cb41978ab914b62e84ae38ad314f60d8c68f4097808a00dc46388d911ba025c0678b8881370fcc1fc8365037629ecae38a5a812f011401b88c711ba025c0678b86812f01540228037118e237421684270d8a1b4c0678a41156a1f8434686930e320ac410a8859159e092c582837323750156022803711b223740208b33166a1ae4369810a808b010401b8045012e05a402a88d701362cd202ac03700aa025c0b4884710a602ac0208045165a10b4213842b2fb62cccc0584ff0f823ba416e829500ca50cc706807702d9026e0208045012e05a404d8af70f960cac01b8055108e214c59685ab093e10b421584990852022c46287c116721ff43fd9429165603a45988f03016620042248a0b142a2c9c51489df0aee02ec3158d75162206c466e8a88812f01040228055006e10b4215889701da025c045884f01de0d5459a8815271a2cbc64580450082225c01b8097011603bc1aa842d00aa03b4215884f102a4e34214829081df025c44b80ee812f02ac02280412fb62ccc04b82691e2503be0208045006e51dc0e540ab808a015402080370942124c216849910ae21740b4811701da2cd474b859a808b124c02c842d09420154020804501da1264249803701560fac1f482dd0b36225c071943301de4c8c6028516820b19f487740ef87d60fa487f40ab808a01040768055006e1284249842d0856126405580ef07de0b74427859b2376475c44b80e3006e124c99185170cfa4592077c0ab008a225c071804101da015401b84a1092610b4215849901de213c04b859b23ae04148dd811d264643c433e8516823b015401b85cf093e5782082c045008200dc0e882a128ee0d54ae98ae5117a2bb2077c055006e173c24f80ee815701040a080ab011605b4bed810503c502ae01b8055093e124c2e987e30082011400d8f0b012e0d54a3b9382808b015401b8493085a10ac0b48853108e04743e080ab008905060dc81c114e5047602a803710b6022cbed82dd05c256048e8404580aa35d40b4811d013600dc24f84990ffa0c7c18c87f70ff250a40228aff16a62de45b08b75064a546c4ad8a0b1526259c66e81c51632065c1b08926808b05a43fc87fd023a026c02a85ab006e07040a083310452285450b89df271618ac31784fb02a22db459e83c1008a07d20a8c1c10bbe17845a78a9f008a337455e821b055a0fe20a0c49f093250a43fc87f706321ff400f8b9716d206d42ef8cdd07360504733411d823a02ce0599644823b02cc020865b006e01544238853093e10b421587c101df57840b640b380aa00dc24980ab8b9e016204dc03700aa211c429885b085a10ac16b87c1061a35e404d853d2c89026e24f84932b8e26e202ac03700aa124c02c95c700b62e84906405580820154249805b006e01641d7809b1672205468c8b2f01562cd4077886b118a02ca077c04100aa00dc249805b00b20ebc04d8b3901562cd440a8d19165e1c5c059c6c5166502ae40a87d929bd026e020805501362c44596849300b600dc24f849910e203bc38b81c302d202ec42888f3145e28cc50789df0166181c07480aa81df21c4020805501362c4457b8b2d006e124c02d8059075e127c24c886b112e02ec5178a33141e277c059860701d204743d280ab01dd02ce44b804100aa2bdc00d951b166a15a42b680488157010459680370926016c02c83af0c165f6c59984ff253a054405580b3266e196c8a34151884e499444b8041165a2ca4295862d20d203ec32d411d806e21ac44b804110da1f64077d51b166902ee40983c710e25b5c43c81511511026e0208b2d006e124c02d8059075e006c24c881b19ba1d340378a8915ba06c40318f65027a0d6a02ac0370926016c02c83af00aa2bfc19280bb02d2082c04d860b16ea1f2c4008a0d142e4dc49c580ef163233743a68a9315ca06bc1c940ef864a0d844d982e5052a30b204dc0bb02d2082c01b849300b601641d797db16e6026c58c836123ae1da48e8409b817605a410580370926016c02c83af0082206c04d8eda817700dc249805b00b2225c0eb809716e60ac416e4055806e124c02d8059075e015444b88ab117a22fc0eb8b9330c62e3a02ac1c1006e124c02d8059075e05a41058055102a230c4628cfd10da5f6c1308325013602ec1dd836107ea47444bd84ff141e087c5c740bb806e124c02d8059075e) (ReplayFast.packedGroup 6 0x2bc0e5818903de390c00a41b3895a06ca00ac05109a2561488484ad291a048c993826304a655240168425052a44047268ffb21da20dc171876908c219dc38289eb13de27c4a06898f1226250431b89ad089a582c0f48007070a0e1c2808011002a0eec31080c70d2d06ce3b492e8831302bc0e581b3031107d6481898f2c3d06ce1318057028e420c02d95512c1a21848869103092a1094268805108ba44247fd827903365e7c2de86df0c420584885910f1c6644420c4d103039602bc0fa84c500b6094c02c81232ad2420c991894b03de554400d845d21da06247fd81b30052261404392f1140e442cadd86dd015107d60f781cb03ea081ca62825f0286440c4b1845b024644048848ffb106e12b4295802729ce262c48a931b2e66171433584ff1bf9081e88181ef08ba4424880883721da096c3b4959483eb07bc25681cb015e00b402892a92106440c22e81f504964c8ca62825f0122124424b812302be19ac88091090b2620dc72882070a4a03ec98f957d2aea00c401982ed221e4dd4a21984d0e9e0f541644207ac0610ca0fac45d2212440409781c321d907be0e5955122190746445874e8123092c04841c3906e096c0e140af815e3d920e5c0af03723d920e1cbaf09fe56520dcc07b21fd06d6bf194928367440c8878ecb21d9069e3f185430f6e4d0a0d2c2fb2da2203c29d858c833711746e84189a2064434b9790ec82e314ac2df416d81f65efa0b4c1e503f1049e3b88259021720dc3d340af8006042c2789571015e00bc9d992a91ca218ca057c10b09ea02bc0938151803655a42789571005e53dc9d9933129de065c18580cd280502be27a80af2e8a049a057d105021613d405781270283006ca7b84c71212045402c40af899613d40a0801b210613d408591092bea0544017961708b64404097859309e255c4a7b93b300b60164138815f0dca242407d944504a20c2c1a481970bfe17f42f985870a4a02bc5d487450ea21dec668862122210546bf391028283131c093413f904a0d6a090c5910c2a1702085c13f02165e6c8828e4321fe523409193270ee2443c0a09553221204848854141884a094c2609083221224e433594c6827f13d408586f1024f0194881410ba21a43fc0858e4302165e6c88791050eca5d14017948d02464c9c26092a91ca24424090910b2aa613bc0c8815f1312624ca8b8443266a011a090c4610b221854bee8cd0821713d4085910521fe4cc4887910321da1d9408ec4a90237117408bc0291cad042ea6d9132820f1fecc0a40ef8a72502a076c837095a1c243a0820c81d3150430740e78fd60cec17c40e384624dd2070d4ab087d03562d3924a819f1f9c80240cb906e39b2064c12d1291029e90e80651f51028e00d808d040e046caaa819b1caa032c06a950b05ea02e2002c0a7000a028a061c33b042a5dca05fccb92ea502ee00d82350476008a05ac01b26f660cc1c840b38fb614fc22040ab896a11ccb11409d806a13a42388452813702fc2bb80b8812f09648c1407584b6336a02ac15d1bf101163fe896880830c3418c8418806f049c8e84021868225bc10993ac803f0c1418782dd052a107a00dc041012e022c02a8169008a00dc00f801b0af615bc5ad88a516be4b84ae983c91e162a3457087e1181218f49d5873b04ed006e022801b27f2007c020809700aa05a4022803700422d6c4528b5f25c2574c1e480b3151a2b8405d858880430a64022401f808a00dc00f865100ea011404b85050a4a010402a80e3006e008415292e12ba60f241ae843107da3024573402180aa038c02280970a0a01040b4801b114a4fe4010401f8a4a010402a80e302d2011404d80ab0afe027400f82a5114a00865a384311701007e04d8037008a02ac2bf8041012e022c010801b003e4b84ae98f0b0f861f940618b4715162b7c1ae8af906620efc15081d3016a0dd40d240c3808a025c1e480372ba64b84292805501c602ac04e804108620fb457380bb82023022059c055008a00dc2158429102a4f22055cda701370104022857b0ac615f404d832f0662296a04dc041012e01540b48045006e026c05587e101662e0452a8b6305a606ec45281b3170a246c97095d3152a2b9c6968c8316f902ae020809700aa05a401b842d084e02ac4528d95170102ce3f087e5160502ae04b808b006e3c2c09f8b848137010404b808b00aa05a401b842d003610a43e98047279e02ac04d88a50d662e342968b04813700dc5848a5b01360cec04c80951af20eb453d40ab80aa038c33d804101661acc5b480ab14b502ce0208b6514ae02ae0dd8cf28137010404b808b00aa011401b8b0916d2296c3f281bb018e3c2c0708b971236247447e83c126a64ea44bf89f701ce48542ee8a9b0b56195c0e48a7b01362b4c154837881370eac9ce4041812e010402a8045020e00dc216842701361f846ca409b966a3c8c59786cd0215025e020809b166600dc04b809b171e02ac02a81690082006c00f8429114a2e4c785830506220b745d482950186069c74e8352815710b421487ab0fc204840b8409b812e01540b48041006e10b421487751c4a0b7478581710fc2032204bcdff0089015601b804511ba236404b80550fca1a6421684271b420d4c10a869280ab026c04b8045006e231c46e80550d722e4a02ac037008a237402a80410186))) (q (ReplayFast.packedGroup 6 0x5b520dad551036a006c1928fc5244a01dc89c4325803606d400a9551050a01f47d1428580f200520daccb3098e01640919531266e50ccb63955100360a140da8cb3098e016c1298059024654c499b94332d8e554400d8e4506ba345c292866b047e47ac19285cd22ed0c9619291bf06920dec03d8fb086f7009425582e3000e250c48a931b014a2f4404390d4869301ec79e41b5996604042638059024654c499b94332d8e554400d8653036a09dc142d1dd06920a148f54349a332461484890171c6233a2142c285064b3f1c03d9226850b00a414282b380f63e4a142c4a9237642ac81d8463129109de080847707a6345ca788033006209442ac8e4682e351fc4b8817083fb14ac4ee41e5805219ec25484632eb628920a0c777143902ee23594c1288e00fc9834071899a13447e4401ba6620f5c00d83cb276613c419284450dca00bc038806f0bf209cc263814102a2016402d82772e8a08c4188825308b60e5407d9587047e09441a4830b032e17f42ff85f30b0e362c01180bb03ca0dec3a282850ea207f4159894f127e45ac98591de83fb45e491781fd24310e561e583d708ee09da00dc3d7064a111400a807d07964ecc278802f00de17e4263814102a2016413b974504620c4423b80fb2b0e09441a483410616065c00d859f0bfa17fc2f985871b1602ec1bd91cb072a0b5c3138ddb2e06358a1ecc02f0bf20c2c066825129250f5e00183ca846f092c11b8e7c87a711dc29a8baa879f0f347ca43cb87960f3c7ca43d18e2a0d721e7c325079655441e6d10700ee47021e5c325088a005403e80792aa23e321e4c28108020b32192d33106490f1e30b859103f508e608095fe836b190c0da41dda7fe28920dac4ed0dca1deca32888306f608e4baf828882e7023484481db03ba05cc0da41fb8a56009c0fd43c58b2204dc6684119af3a5dec08c8250864b0c942639433266e024a1dfc3771b490ef60b594bc864b55441924385897e0bec3f5868508850c9626396c72a624cdc1e283bd1f2a3e3437889ed0996131c02c81232a6250ccb6384610eee0c947038fb31ea2164cbee8cd10c2a0e148ea4325898e50cc1df8f971ef61ddc37889ed04820c9470089a72b720e147cc43bf898e4cdc79a43bd898e016409194332d8e0f1c74991c123860ef471e838508c2135c22283bf21610ef6a1984c723863a4c02c81231d2a0e142c9846109ae11148e2861507790f1e263805902464cdca9896c700f6427c03d91d1205a11dc043807b224e4b64292866b22d603ae01282e301d661e405243c5a8660f147ca8461078d0ea61d48fa0878f3e5c79a8f4d1f1e33a47c843c5878a01ec8dd8461204a0ed61da9098878b47448fa91df08be0e5a1e0c4ab106a5a941dd43bf8c2a16441dec4bf020211dc68b94f1087a52bc11580310a4a14d4678855919a2162c3b9865323950eee31087730a010ee6115825084ab090412a820185c608021dad1c319d246f21d9c45d19d10ebe29582e319da02921d6c07d00290ea67a78fa71e6e33a48dd43a7a2f201dc87b43a180ee441a134c13707d220d4a3189cd04d10e7e2958f3e82a350cc0a8439ba62203aa1ccc26f2d9508960b382248277023409d9504812705041889531098e024c1184397a3be427c674902c872b1f8ca6498950a850e4e233820a871f19ec0754325922224fc192438daa9a082a1c5d01f2f3e42521c4d50f29790a1614291d083fb12bc0fe428585ae5e0c88b409389e200bcafa943500b20a1408a815f2a1205ec33380230a42024a1c3c25522d50e1633f835c87030c549ba93b486ff1dcc95f437d8a3e15621bdc6e50ef61d121bcc88914310dd633c852908650dce41a91d686df164cbbe436bac3a26421b1c1290b26062a05dc0bb17510d7625f94c686b3194cace435580063f721a9c087025602921a5c0031f110d1e0018f8682ff05fca2f42e585ca3f6a04bc13d298901d603a80968687164c093433d9f02539c799433baaa241f219ac85524790cc65ff8faa865f057402c432da4724cc48bd432ba64e11dc68b821325b10c9e3118014864b009409b825505c633b412a82e329490c8ebf395511e890c4626397452add0c160018f3283033d840c090e48603554483942ff99d20ba420a840923b50bf60cd8ce905d218848dd840d23950be628581e283a361340e842f581e61b6ca1f42ed811e51c2173c4ed05cd08de00c8031046e0862173c5a10dda082a172c06524dd0b8641b8dc705310b6e18f8319032650b216cc9292152049481c4055898a015216bc27923960fac8dd42d3832a3002163d435131255c4ab08196846b0c2411a42bf898a165c277820a857b316c4b742b790ba61f2156cf81000645d2153cf4b29b6423a152c2632f650a7e7c594db2321068641b84c1224e10fc292866b20f6068214cc83728710a46276963128510a3e09a89e084f30f9cbd14277805e585cafa426984aa0b8c41a838684cb014cacb426188c653aa12ec25d30a908f609590828037006c5f7423b803652e211ac01b30d1036600d80d88457006c115423180362422114c01b0be1088e00d97b0843f006ca0b421b8036205a10ac01b2b75084600d9590841b006c986420980360822105c01b0949081e00d92de83df006c96040238036008a0f4d15b22a9072e686898483135a2cb234015a20a) (q (ReplayFast.packedGroup 6 0x10740d788351aca4eac6b3887323f506be9508763245d03e60878175017e225c32b95510036077407c88730c3e06bc44b801b092503e630f801b254248d41f7859100363c64263989504de41b409996b102e2270c33592f10e3a1c7c092885f21ba051c07c959b1791077630f8897243249a43b183ef10e6127a0bac0bf220e043e0ba807d098e05d43bc82950c3602fc44b801b002a077443981e509d6099c0878dd684cf2764446881f041507960ee8873017e05d43bc82950c36225c00d81e50cae581c13383e91889099e14a841d1afa5bbc65882751ec907962638897093e375cc1583e90f7e09d470b41dd817e05d41ed81dc821f043c1ef41dd8036072603d8f7682eb02fc44b801b02ea130c13381c92aa243fc0f284a90986006c02d826d03ba46020f2d60710e646ec20e82d71afa224ca7089d927561efc183871b2ae60fac1fe41c984ce05d430d80bf2552225c00d834b10e655448898ebd03920794192841d05ae35f4a708c81180e5eec0b290a8864b0e640ae826f2b52353a0e4d11300363e840b39607083a0b5c0da8c07190230c41928d7c82eb186c05f88970036195c13381c903ca000c0ba9745036b107416b8d6082eb12a400d8015223e06d4513845b02e9079630d88970006444c91084c710e6375c24f87bf04de0b5a0d7cdd7093e224c1f081af1835072630d889703ca21cc0e44267817e225c00d82670006124a1a5d5512441099e3b081e5aaa20f0c7d641b589d600ec43984cd0c3626940da8731133a09cc34c92c30bda11620e4cdd726a24eac2438376817f50cc05f96c9039247dc0e480bf003654c40f291ff23aa478c14a86212a6640c420190a30336116c0ba91ee83cb07240f29551246d079600d80bf039254c48ea91e303ca133c31090a300a604bc2c984c72a6640c48e2826708a109a61a5917c83cb000c91f41c983925b2405f41c984d212840f28763039221cc44b953123a20fa400d909f2a660554816812b17ba4d445e6427da7560c1c13e95730e3509a60e4826923be12bc8fa426983ca0724a9884a1017e5b243b1887323ea474430b96c114723f3cc2f95331bcd07960e48269238106d6275803b0ec2186c26c8873135a269439889ff133a1a64a2d8459091a06d20e4c0bf112e006c0bf81e509421d8430d8873017e375c0178101177e131ca99973900b2016c2bd856f008e07240ea97f91be636ec6188d7d1a4a0fa464d41e5894a079425087610c3621cc05f88970036135c0bf954289af128430d84d9017e000c90d95312d925ce48dd90a908b6024a252c0bf2662000c8b1417f91265bbc0bf44a1803647ec00d84a103ca479a20ccc5b08311286998917284d3000c05fc4a123ee1284aa88269094a1d8c439839d112e006ca9891d107d2135cb7780bf1af9135e6709351196112962509551238109a62509551003649a491a9331234a50cc00d84c7254212bca9891d104d24cdc83644a189423e6403d9551238a1286a1984c72662128403d9531266e12942548f8f1ef63e5c1348f34894b3eec7c08faf1e7612ac13444a1aaa23e3430d84c72aa24cdc8de91c30942284481244a1ad8e426224fcdd726a235820eec02908c6077413044938282124a24cc6210c3649b2249c75b0eea48d21dfcd55077e341a243c893111a0c1c3d293a089031244bd043bb89560eea03ac29500e90de6276837888f71894753429989660a62010c2c10041032601380c886df12cc1b74375895e0dd2130c4a904c1033e3fe80ce8447088cb5e43df89d60f7a236c7832fed01c62658070856f130c15b40b388ee02ca177c64f05dd11462578d5e888318ec5f840cb8966032a21ec4b31bf910c63ab8cf68853006ca7d43f3912e11ea1bec3150cc50c762558bd0862701441894289863a0c641448106833b08ec0ce430b8c7a59a205ec5852d0a0df405e424da3aa0fcc8e84211849a510c1084205802a44e2066c02f00de17e4185831f019a08ec1029492884f04042c5427d87d20ff211bc27d046d036606c855883d307a4213842930d6451a216c42d1f7a44c40b190c4885b08947b581651ea510ae2748035055211c401f973a807b13a401f8451007907a60f48eab229910a630f86172289109e313915b0c36453a20bcbe50c3a3fba01ec03d293e0c8200dd3310035100e85191ff206233a48f140ad815a5f421fecd2f1a020db46bd43f981a6008a1fac3611af50dde6e983771bb222ec6b24377916a22cc4568d628557376cb818dd9113e358a154c7fd2f290a6e1bb82ab05520a6c658437786ee31d41508c8886ef0ac41518c6c86cf0d9c2d48d4086cf0d9c1bb836d1a550d9e675836719f50f966908df106da352a1b0ccef1a460d846a643dd87c20f743a543699106190c47942eb87ca31e41758d0306d234c20dbcd7f0a0637d40db88ad1b010f961f2933f18f10fce30e8615224907a695981e8873719ec1cd43ed8cf605c21efc03b19ce158c22c43d9826e07ea090c4ab024106d62a285e68127164c09783c08037006c0da80932f4e47aa0a8c02f000613c49d983d907ad024e0da80030036131c0a88093266e0f7c057d7a700c201f405743df80065e9c8df43dbaf4e00521ebc6a500dd06d60da9551072b00d4238839487370e6ca3f4171895e05c21e5d5771e6d0e5601f930886f7199422c43259caa) (ReplayFast.packedGroup 6 0x4dc1134407a22611c416f876908c619d46d28cc11b250ff62c8911724321864abb903d026619d40b843d5817a0f541efc06523790f5609083b7002a02f41e7c0791f190f0e8dd9673263626ac3b489a0876f02f48e04121817a472c17a8120864b116c27e87a685eb0cac0ce4121824e02f409091ca858f053407986f300ad04860bd91c123760484144d4332385048665981db095a133430a88370512094c02b812302424c6c4d58ea8851320dc65981db0ed256e44d393f7306e46f20edc46108c6485a0cec0bb0ca6040468b847729e260a40198cf1064905ee0a98238803b04eca82801d0339053e07b814f03c5039e3fd8456819b009c09580872c963c045034007800e1c1205ec17b017a039c14481db098a50cc954807d00f655a400a8f6b09d6033416342e580f63daa144c17b01ce477a0edd7f3017905ee0ed817b017a019403e94331ec9076e03d817b82f601941e7417ba86602f60738127017a076c93e926f24ce185461184cd00fa01ec8998fbf2d92431c0178ef124ce3c4c65981010ca649749c484610eee14044d3892902f64154a5e816128be53dc0f7d75f2a2d05ee3298101029a493ca4e81e302f65a3a0edc0bd01ce076c172807b253d076e03280bd03de076c111c07d19a9076e09381ef0c2a164403280bd044601ec7f481db08ba32cc7e541db9c3238e48eb8f1307b23d140a681da8447049c0f78065017a039c03d8fe90c2a194c2108c7f0eee37220f7c0bd23f1076e02b80d18202194c4fe81db03c61014a21949303de0344bf140eba0d6436cc3680c8817b039c07591e101d602f407382f5051238e405e807b024e03ac0738f912d925e9c09cc5910c2a1dc479695b9134e4fdc111848b084a04e49214223a3ba3a6c84e84610446014c21891e686eb0dbc84e4289817a03ac073828905eb01f403d80152f4e3daa144c0bd01d6039c09384210ee218548b391e90cee194c6e440eb86ea02f409387710c2a03ac032807d00f60a2400a84712aee00d40248f3101ba14ac2318bb11b090a2603d8cb302e701940b98e3900ca3e747c98f8f0423096474741739c720a240b98f931f1e3cd422e831882e7040471c9337029a55b4248849700ae0bd4379856f02e6493ca0083dd0422524a075c0eb06eb019405e834180f63e5a075c0bd01ce0d041d68771084219d423880ea868302f4093806501ce1dc430a84210cea372403d86531f3d0c962c683410b150c660fb897129cd02f607391df23ea02f40328324817b32cc09380bd0ed6052e33a8e3923a220dc2c884b101be333c4f7932b23d640b422f814d0866015c29282f4817b01947ca812701ce019405e815300b2125c248968904a6164426d80510962019421184210cea5eac3b58675096247ac8b591fb08be00a418c824113d24f54a8040bda3a2096441b80bd1f8a3e143b5845f2b2902f63b580bc81bf04dc0fe40bda3a220dc12c819f0b2212c421184210cea37946488ccf10d627ac4f7898f19764cac37186e128fe04045dd80df1236052c32980bc82973a1474085cd1c62582c1ba814a817b12c4aca957929e60c6422d852520b62e8405e439191ea0f54475434b8532507466743418a320362075c4631b25039e05d834b075a0d2c07380bb076e01ec7f891d7291a048ca51955900723e2c7a28f5d010e03aa0e9c02f008e0ddc0e9840681cf0d2c05d80e728660eb2073c0bb024e0d2c1db84c10ee211dc722853525b2038433080d9075a130423b80e10f7a1ebc96c87bb0072529c722948d2946040468b815329e252bc073822b269200c41288307068250049f0828723b60e441b08d7d180e17946ad43b786560eb21d0c6771f0d0bb6aaa82ec873356e44f9812086970d2c1cc9149007201dc7ea4303806a147428c830300450e661a5948d2ab2528c091815320d6436c8e880870656468c075c4771c8a4b64292866b01d50a76424829c86971dac1a584771c860404a4694a319660cac72292d90092054c68b98290a6a19ac01991d101b233c42c586130ca6469c95180cb21bd02ee26084692e9a4c9ca2380bb30810dde62d8cf4869700e4192c3a11f2900e623b92d91c8a4c9ca46802f24a253c410993072c2e08ac6c58038863319dcb2840bb842602ea13ed37501c62f9a133c52b087a539a093d1c523ee01ec09381dd9f3201948f14127a3ee01ec0ee8127028a3f82093d1f700f60774a19948d29463fc409191d504ce3f647ad859308ee049a133c14503b9085e33b8675231d079601a856101a60824c034007928e001a0eed1f703ba01f45f141dd80ca47dc0ee807d226107768fb8a1b075906d605289190b85033627894f700b655c4ab480cd032d06be95292650cea1dac41b8259199e324c6f289eb13de108410b8213131e4cac0f68d2328fe41a49ac80fb25062ef422f960b06ea23ea0bfc4bf2e9a6104be340f981f212fc44b801b036e224c133817f062a0c1c279933104a2511a0bac5710af6449a07cc0f923ee05d403e955101f247120bac0f9017e442a087d3ff28fd03e605f8897021e05d407c9551035e107444b82d723a2130c00d81dd23f621cc0da91c083bb130c02d41af90c60edc19287f7035d06d644b87631afa224ca7089d904f906be44b830d06321fe420f81b681f305d430f810f017e225c00d865701f247441f59551036a))))) (q (q (q (ReplayFast.packedGroup 6 0x38e405c814f8ede07c441891f48173053402b810107560e9406080b9029e15bca574041829a4cdc24a956d00da1dbca19889723a221ac1f488331af6010465c81f105da47d4151909e83e319d42108de483475034c1b410da0921f8cc11406d80da068c08681f1239652340918ff1294650cca84832b020218f472284771a2e53c429a92d91ce208bc678858b044e1bc44f682511932180c9924227a3b601ec7ef8f6106863fa20f8c06d021a190c7f8832b056207c2086c10d2396068c036807b2a123e7a086c06d0c8650cc0d1950919660404ad2817b021a006c2639331266e089c0f083a91f220ba63bb84a905d23d547e38f3d19d23ec2174c2e91fba045c7c342e985d2045c7a58f3319d23dfa174c3611ebd089e03d81db237a07be25482e9005a470c17e94cb22c504360bd806d0c860404ad28cb32866068ca8481ef021a078411383a886c33d1c0648fb4844f01b4a8481a3196650cc0f7810d03c2308c0bd8643020256947c882271eaa3f1c79e80c91f61089e7cb84cb0eee3cd4050d4e7265626a428094e713164c6c48a898525e2009c7a68087025a02820f0c461044d0436036943303de068c6118643020256946598051021a076c174802d03c20d8490f92212152486c2c9957486c300b40ed84d100a250cc61191c305fa5d744c889870b5e0ca6a73904285fb411417e90b485d3485c91390ab20760324174840d237507864418643052213b426881db1d26308cad28425045626444948987065242a481c921b297a09940b086dd28ea0784613855486530ca491c964f207d0ca6a73902484571134a44960a821b01ec0d140a18b26043429585c3014a0db4050422788c63eda050c593010e52f408685c3014202941fd832912d6247c40c41a3834647020f8d433020211dc68b94af25b208ac0f841ef8c8603cc0a681e3081a07ba0d1c06d034647f426393312a624cdc00d8643044e0ac6263805b266204041ae84771a2e52bc38c822b19e250441284227844e4742157c4532d3e0fe2113d509051a50cc6598391044e1a7c3af839d19ae1ab499080332711068e0d191fc83fb19d40fe42a3a3a221acbc2812f17b60a8c15882af178e2f3cb808bc28347068c13bc32b30e107c66788251269250420d1c17b286601b40f791f523be12bc32181012b4a32cc8e894330bba067c8ef81f128ce33040d1852b04d64a143b5867504ed068e835876b0cea37240d18bba83e332cc8e881f1250a416c3b5867505d714ac13bc43d28fd07c63218c490202569465991d1070a23c447a8277110e27244038c3f05d60d841298e8f08be07c21c2c40508260d84135c45f0192436c3b5826a86c341ac7158259106e524c3b5867508be56546498de50426406213bc64303c251f40b0906d02de5e7c86e41ef8202190ca9b9337029a50ac0e9c05701a209c20d1cc330c5901b6659806c833b00d41468a1f2f7207140d1406d873e00f4263805902a6048c99b93312d8e006c03691cb237650cc0ce81db2386071e0e383b5208240e481d90130c2a134a0e3d221208a48fc1db922c827f18541e2406d807a131c99b933100b2054c0368385073e016cb63801b033a39141ae8477028a09dc3bb91db0ae25a6438c871109e60754a7e83bf027e0d841f286bf1ae501b601e801b073e131c02c8153024650cc99b96c700da071a0cdd1cf2136409c0cd91cc80db131c02d805902a650cc99b93312d8e04041e191d523b6194c1ea87650c2a01ec7c7802f03a601b40f78c3c878750cc1e183d58eca478408ed1ed023a45b21e1c1532866046c1e183d487bf164c2c890ce87ab47741cd916887871d9403d81230786459c8f191e91f220b8c30a865303a624d468a43c388ba0edc201411ba05612ac3b29029023640420e3c1c723aa491c92a9253076e41320e3d203206a0f0c0e3925e8787479c22e83b719d2438a1dbc6150b2211740fd439fa38232cc01e82398036131c02c815302464cdc99896c704720bd48fe4239a3a250cc1c8823924ca4a748d0839b20d10e4692b905b25020e6c8cb4239a86608e414ec39723e908e622d845f2e7243048278fb90a225c5a113d269254241b41cd91a4838f4a540b7906324a618542c883d8824f0e44a0c412188be539ca6696a8817b0e7c7e8406d880a071ca8b806c807b00f405e8127044e472a00ec127017a472c01e9233003a048488e4227803a4474113923300f200e47d54227a466048603c8330803b50cc17a923324720b74198921f003a32cc915401d80c218542c8845d1d9e194c08081212166066c821814d249e015c4fe823903c60344202801c82430404767813d00ae27f411c80d1237604ec1ec9042807b0edc01e8121017a02ec01c83cf002900f609380bd2396048401e822723820a74bd380790c3a3e9c23895690c8e06547a78165183613f4606429da226446403284c51ece252c7fe956900b2420c0ae80cd2375089e1ef91c1002a187403c8fa72ad2191c0ca8f4f02ca1da460d419980f23e8201ec3d52f4e049c05e812107aa0ff430a859105ba472c113829d00f23e847019577007a3cdc0cc80b0853b0b7472991131ece108c028803d223e118c218403d806a11c4024810309d2027416f803d2baa15441ff829c844f46ec11380791f42118c1e14227906e444c7b3842300a2101cabb911f1ffa) (q (ReplayFast.packedGroup 6 0x3eb2050d4330141043633e981681ff09d4036802d0d3e11fc2ea40bf928a0e3a050c10d23c20434050802f0002022c05f933101fe3a6ca838792817f02fc050810d022e006cba29533098e016407c91e72a1200bc0008101008e02e4990968b0ca6046c8e691dd22ce478c17186150d3e344a08bc0a12d9200bc0008101008e02e43c9817b0ca64ecca7b95f504e20944a868057100e0534a09946703d6008c0698d8b0b0d043605080bf00021d4403297e70036131cba2953300b203e4086811d24050436b64950919665ce422d810d23aa18540cd410d996624ec086852b19d204fc851410d9966046c81a40a199660282075c8370081031e99d8fb2814302fc0b980bf068202fc050801b098e5b1c9989745266e031c03d81e0818f01ec17440a181a2000405f80b90ea204040bd86530706031cad2810d056612a422e807b0141031e0008751017205ec1c180d10f2602fc04580eb018e048c09e810d0a56045c1ef846319a201ec30a8fc8822f0edc03d8f98821b01ec79a40eb81d6045c03d810d1f95045e22e807b29ce4cac4d495b91f3103ae1a4845d00f63ce47a288f91e65034699b8497092200043c98d3b01a102fe00080b9112e477c05f950901d6019207cc19d29e903ae6598238817f02fcb639331098e4cdcba291d123be32cc1c8845f053902fe05f91de81a3000405c817b011605340e940bf817e00043c980b901160344063813d23ea38e465991d101f212bc07540f99c72474407c8396818f031c02c40f99c72474441b81011966116cc1694b12f6a51a40248245026e00c4a21828702ee060cbc581fc81a34cdc0a680c78922125c02b8d3b01a1030e024804f0066094205fc00101721d44659817b23a209c41c38057029a45ac8fa839b20d652c466240b98f2e006c3ca40758f461ec42a1964480db117c08b400180da01d4000801b02fd01b603a800100da55ac05f40758172030c0008075003601b4a1991bf23923e3401691c32e3a11844c989a91c6902e60a294330186000403680bf2a1201d400d863d098e5b1cba29337237e46ec0638761051a470c3108cc90a2202e481240c7a44248ec85a83b32089030e8e0807580ea051400080750d12000437880c313da006c036889700ea12fc080847706ba0f4c5d5868529e2345c01988092a1a0944186830729aa274c14d8719036e03e41148c990c02109a061c0c300ea05147ca40c380ea030c344800081870004a98800100ea01840618275003601b444b849323a20fa408094f11a2e00cca86825108aa32c2061c01b23f501d6a19807500f6000403680bf2a12006c26393371f3a3e5c7c98f351f2202e622e968080eb000403680bf2a12006c44b84c72a624cdc8e891df051a3e548fa902d106a14ac8fd82750ec6337c66193b92091000613b8000808312b40768741091a5a94280400180ea50cc000923900da0104611921f066202e471c91d7106a225c435862109a232cc0ed814101260eec6ea8da52166269c2b7898714760ca205cc4d122fe50cc91c8cb324561174bf7932b13520eea000c075237a01b403a80b91c7246ec4199433112e21ac0f680410eda308c0cf8cb302022ef40ed82890c4200046ea863d2ff900063b68da50c423754280857b0ade158c4d389a51be236e46e18987131e0cdc29380c72e0e265c48d8d230cea592c9a98de50002152c22780c30d8231aa05cd4db008201b43b68075286602e47be8fa70c4202646598fa281730104268804100da01d4a1980b923865a241298cb300da19d40ed80bc81731db4a198897237621ac41981f080eb50cc020806d112e1de403a813924de188408c8e3923ae21ac1f980b907d235ec03d81d5039e52647df411980da010403a8139286649bc3108cb324ba132c03d8fbf2d9200bc23090c727120eec04989a723ae24a40a98059293a1244116943502320584b5f413980da01d409c8e3923ae0fa4a19889710d6536c020877919660e0c231807b1fb6188441a83bb012637546bd89a71eba073c4c39087011a539c7a2413980ea010403694db0ef250cc6118cb300f63f2c14f8fdb09961174310987e80eb010403694330ef201d471c815b00f60fcc44b886b196605ccb64802f2a1203fc0ee84191af60fa409c924482e701ec7c8415ba9b650cc020807b1f2e0104036943300ea38e4659807b112e21ac3bc86211062375431e817303b902e644b83f310d6375203ac06d008202e403d87792866308c7c897392d9200bca84938908b6077451389a71f9e01d40a9949d045a04648f082f1029f056c814407580da010405c94330ef2225c03a83f310d6089a0a5c4611f6d02e6a6d807b017104367c18fc71f623cf433e82ea81730434659877903c202e2086c25304b2095cb448f7e817319d4a1988971f2e20c4a5a81f113de565443580b926560cf205ec76d10625f641dd4099895a132c22e97472e5d01068e091f923be0404659806d0ede50cc44b94db0082052c71c81532d1219d4210814f0132043405e8db48133094c3b788970cea10840a78bd7177620a408683a50e0a36d40ec8d6b13d602640b082a11206589c82d414ba9b63e54a19806d112e21ac3b791d1045e32cc02084b1020247d40a581af0c7a56948f5826b205908be03691d10ede50cc44b886b10660964113c27119250106a19806d0082) (ReplayFast.packedGroup 6 0x1e479b4227802a01e47478fa283cf55ac01c801503cb01f48de41d58e0637bc21c4185aad63674a198184839701e47d74185802a000c4a584c500b6094c0ce81850cea118cb9389ef265612b421b8ecb00f2009c182419d800600e40bbc0791f2104360f396f3304e5a1a059c769002a02cca19916d286600e427a80a12d1a03b401484632c962634a0681772b2a20a41a291d3021a48120bbd68d033903b601c91e081ab105422040b3802a00e427a80a1016603cc99b814d0c7a02eea1582f8816700e400a950909ea028416e84ad017602cc07680d5040503b682890751e825fec82e40d588b600e427a80a12d1a02cc33b802501aa4964947924d04b65cd206ac03909ea0284059802508b65a3433b9509095a035412d92032e6a478206ad2451f665fec92a40b3807246348d68347233202cc80d40bba8660052059c0270396592a01cc03902ee13d40598001255203b400d80bb002a01f476798891f5500e605980bb09ea02cc000801500fa05dc05980d500723e8a06ac4f50166000400a8039291a048c993825302ee02cc23b8e431c8a4b647d385250cd6188c26584ad0ed21184b948500819f13a4a1086a3006a11ac07392c909824b64893868b019e0c0c06a924903c905de03c84f50166000405d8014818b155c06240e38f0626ba059ce7f01650316510842a816755240598e4309ea036c00180ed0036130402c812308ee492496c8cbd0cbe0384062820d0f5e0b7c32e91d70f3e005423680e303d201e403884f500361c9c09f8fe102ee3fa2062c4ad08ee4b643359249197a391499382530982016409184f501b6000c076801b0cbe03849a4820d0f5e0b7c32e879f002a11b428981e9021608a441b81a1018a3632085c0791f2d038e03c8fda818b123419240b3996603b472184f501b6006c05984c1264e51ec02c954904a6048c23b8d452936080c96c80e10062038c3d78a2108da47c496c866b09ea03b400d876923da0f7c0858228816703b472184f501b6006caac84c1264e51ec02c954904a6048c08084771a8a526c41f820325b20624070803105860ad433587bb2692038c3d78a2106b61d1c23683e1016603148eb81d5241e20d411783bf1b5222ec6ab40c589ea089c1148837018a08be27e83f48453476c6318d5323a9031641b83bf1b52355c5d98cbf1b3e304c3b680c507e1089e902876d08c230948e941d58e4e07520bbc59102ed02ce0598808835b1e0c12e40ed9c8603b20bdc07d079d03b60768173800600e2076c0ed240603b47cb84f502e60004aa880ed02e613d4000817b2a9245b20bdc21d01da05ec8f68aef132248048e993f70dbe06b20bdcff101da087400a8079002a01f473f8fa681db13d40bd80ed000105ee10e801501da0a1403e8f8c82e7087414240edaaa20874076801509ea000406d94a30982552423b865f040603842798392822f116c10140ed8956087427a819f0c4605ec03e8079264e523408b8fab1f5a3e8c12981230dbe1d5c212846102e603b44d38c4504ca051c7a7417b82f6061603c8f9c82f705ec3ab8079030905ee10e9327291a094c131812300f23e4c7cd86230dbe05ec7c7421d88d64b64c209126840f55841eb4201ab56017c06941fd8c4e603a006c00d262507c636f957b2e4d07be31080928147050c7888057092a028a0f0c597057e13bc31882b7043a50a437441dd8cf642520ead2010036480a0e1d1d922e604bc0e140d7906e0e64201403b807613ac50f83d701ae0dec11d41d38ed220c41dd84850e05073e3108dcc831f1e0c20a8369031e26bc1e482cd100e08b4185984c8303060417f8f48838f04f4acf41afaebe0a4a0c9c1af03250426043816b02121b64b0741bf8fc21eec43341b388fa17aa0d7c1490b3a148c26284e70aa618c4b2095f9285255740df4193898a139c2a9859705b609240cd820b27d60f84651819306363c1a0d6c25b0365067612d91d2833718c4b2c40e78ffa039a0c8c75d06fd06163ae8fe6822300ec2758a1f29ea5ee42fc8185022208d20c1c135025e420a0bfc4f50ea21db401e411789a2045a0bdc46101d905de23083c082e71184bc8415b906e096c6ee4145906e04dc0a0c25b0081001e1718006827f3f3400d8fca8273459409b90148253021c0138593025205c4a3f8951035a4d3a07cc02f057a0ddc02340d1906e12bc33e957901a2263424697c281a312bcb019578818713bc01784c72aa606444c4805906220a2ca8b94450466081a000c0a11fe20284a7480c3014200043c983d1264d030e0508e43000202e400d80a1020211dc32980d1110613b419592d9018609f432f93490826201ca09874e81a3000405c82f5014302848de813900361bc406880a1098e5b1c99895312a66016402d91bb024603e412991c1095250cca84802f02025ce4023845b047e071c1968201207d04e606894db014246f2095c4cb2c65047626880671216140208dc833106a48e208cc12b02d6021cb0786d928c1034605091bd2866034400d8119000202e4050811b098e5b1c9989745266e0ea465981ee81a30344000817b01710346a1980a1237600043c9811901721d4408d811d1f5648e426880d1208614ac674813f066a42ca08ec0a1238600043a880a1023246ec08d867504ce028406890248237028465981da823302848e04117899e))) (q (ReplayFast.packedGroup 6 0x12b400180a9023a02ec30a800704c60a94430805b032a10b424880bd006a11c4aea845317d230645488a8f0a8a1bdcac58c3a817b00e46b48769084212b400a80791f6e31fc79d8f53084a11845f5817d2f81001e00187690072056c41b80bd006a11c4abb804b047e06748798c3b2002096c00340bd8ed200e400a807902960502038c76902a200e427a80a1000632cc03881012d1a032c09e945300ae094c06b80bd058e04ec51d856f01e902f60768039017a19dc8c491830272118407540bd81da00e48ee803908c202f206bc0390932185493940cb82a200e427a80a1000632cc038968d0302032c0a697bd058e514c129845b01da459c33b80bd817a47a2065c03909ea028400180712d1a032c2998677231240548c184610289032e01c80ed019600e423091cd029e035a065d1892486032c85f41818c2a03b20a8c03909ea02840018cb300e25a348c7925b042e49b48ea8461106e096c05e870524f227aca29970f25e2053409e816120a652f4862401d898a50cc16e803909ea55a44a5805902ba06040bf91131d7a45d481c91bb00f219dc4b98fa1003a05443c94181a86607f20bec6f90731047601c913100f23ef205dc03901763eea086c837073103c601c81a723c102a601c84cd09a23ef203ad4c504be258a032c07d023900ae27a802b000202a4086807500ca55ac00a80f100fa00e40ed812b825613d400080150c4612b43b486750a02269c7e793f7130e0b84a7391bb1d8a08a208ec03905c9043627a802b015201d4032956b01e2118c27a8001002a01f409584f500020c9c00a84ad0ed214044d38987263216ea078c4f50002005403e80791f4d026627a80011bd501d601584f50002079a020c039237900ae0548075008255aca62825f000603c401597c910c242bc00a832712c6116c03c87691f1e12b47a681cf1f2500ae078956b298a048c015801500f2118c00180991e6900ae078825f2646092c14a82dd0006177425680392d1a025c10181010c7a4e2422d942b003200ac0198f5725c60864335986f25324ccc16487e9187e0584bcc875104e606bc346818f28ce04340c0862105550436256811d0c42476c133903681e355ac00180f12f92042c00a40f1aad6118c99184950922097ca62824b000612b40be801500f23f1c7a087690996009cb25898d130a4cac4ff898f135206142808fdf0c2603c40d6840b06aa34d416440f18006384c14a82dd02be258c0e1931f01e2040c2b5810d0642063430441c3aad6000c7e38e13052a0b74015803300625d7420884411fb905f6ab5846304be4c8c125829505ba000c25680392d1a040431e9389285600640158f5725c60864335986f25320b2461f816104e6161c2a28f9709a2019c4828907130e264c21b844b004e4172059c0791e71026631184ad29ce07ec995848313523aa2020c075015255ac059817d002a0c9c020807900061da404c8f92808319d401c84f51c621da40209165054a218403c81c3054e04a629581288083000c256803909ea20dc09a82670082094c0e190af00f23e0c15381cf899609fc1b741c380f20c120bed56b0072108433a829505ba5a3410181010c7a116cad281f1198e070c02d8491092a50ac0be978510d6073c8ed417d8c7a040414a82dd00061054b87818f188e05f49a68a21006606bc16441c3ad1a19d41298ecb26324cac4d48985131e2634a068003095a074c7c7909b239e070c8ed8783045507c631e829505ba080c22d968d0cea45943b4826703e25ef480841f1ad1a459433a876904ce20dc08084ad04a660dc4f7932b08661494b229011029a0be2059d56b00060a54054810b0165072e09a8ff881630d1c03c90f880eb02a403a80b0834f12b401c8501134e3f3c1ba4075800600e4ab58177000603b412f824b052a0b7401c97c90406040431e93890ed201d422d802b00664b8c94c82c902c209cc0d780e300723e442568039023a18848f440bb80f244ba058c003015200e405880bb2ad605de0bb8014828320dc01c8079026a0504156415b8072072c89040bb820218f40ad9337029a02ea0add68d0ed2040431e95a5000655ac113829505ba080c22d84ad0072069c28089a727ee056c8e68145895a00e42808145134e423c7e7836e834f00e427f90292d1a00e48e68621020218f4ad2829505ba080c22d956b2d1a000c01c81a70a4a16b40f896d105e60bec3f28587081e151494c81612f3223bc9308fc32192582caa594bc83e300e4ab5842103e200e40018f9083e320dc00182272d1a12b401c805122ce0b8c12d86771a3631f45808d1d05720b0c0f8886b2906479a0d3c837007210840d3968b2da20bec3f287eb1b7a314c3668db6834f00e4210883722ce0b8c33b8d1d034e342a0add04702b64052113c039099613447db41e585c63412058c0ed015350cc0588227098a085436e84f51296016c12981e500ca02a4013822f1e6201f479b422f80f201ec7fe41e58072440c01c81e4844f02c4a1984c512964c8c10a805b0dba094c0fe822700f2000c05480271e69089e10a86dd21da00a405441fd800600e40bb80392205061625681fc816350cc0c284f5044e08bc03280b1039301f40e440b189ea447c03c80b0845f00e489a807d2441089e27a81e700ca131402d8253044e01f4ab58014844f55ac11342299ffa) (q (ReplayFast.packedGroup 6 0x2e2021d331000d002e03c800a80330b5c169400b801606e4aa88006802f12a423198732b71002e003803909ea5544050400789ea001c04c94db00160a54000822280230b2c05482d08017002c00384f50132536c03c8f9a8017035400580111c7202ca008c0d5001601d4008847100290046a62812300ea116c991825f000e475c12584f50132536c25480972f9208849c4801900663d5c10c866b0fd20bdc9c78307059209cc14980e30022005c1918ff720fe13440f74017813212a4003852b0192539c874898b26360c72008c4c51fb64384180928d010e009c9778437255e261431e81f48017035427a809929b6001c005960d04c60a94430968d22a2015c841900b1eea005409180870a5655ac68791568017035400391d7014e32cc04980d701d6002c0088751000e27b499b82c7029a5ef400b849128a60ad40218191020e02c2008c0072065002e04c8029000e118c27a94db09520b8ca73852b026e0324107898d130a262c4a2898f122a029404180110016022404280cb0666039448d935309fe0f6424185910a920334225908702f24a4a075c0d7000e026423181010ee646dc329970f28a603b40b0813d0715029e00391d7013200e400a90fb08e255dc2108c050312402c23181e48127001c8eb84f50132536c2548cb308c6035c04980eb014e03c44d38501099e132c268813e81e30264014898704c1029e65980d7020213d404c94db0952001c4f686130c2a18840769061014e00b47a240ed858e0534bde982f002d029ea19907720fe532c101833b0f06029a075c0990052001c659846309ea536c25482e30a5604dca7380c9041e26344c2898b265625144c78915263626a4052831d2b72020c0088089010a032c19980e512364d4c2a480cd027a421ca29817925750336868960b1eb9032e01481f903fe094ca4581dc812732cc06b80390842001c04c84630202475c27a829f23361344066901f058e0534bde801728a6093c06591b70276188404981dc819b13d401c8007053e134404c84a9026e033406483b70c264254ad291b081af001ca19920081ab001c27a8001223903362548c58817b116c0c440b1a8da5a3499b80f3029a4b3c24b850b03b2541412383dd2b1d029e27c80d4813300e400391e480f71e0c208883d11e501c6262832e80831654058402ba376046c8e54007805613d400394db00e205fc02080a700f612b423180792fae269c4c3964b004e0264231807d1f4e0f2c0954099895a118cbeb89a7130e592c013807900fa252c79b407b8056001c053804109ea01c40bf94db09ea00047b2867508c6026427a8001002a01ec6f595772b72043c7fe4099ad6613d400080cd017a3112020c0a7099a01c40bf84f529b6118c04c861d00f2010403e8f7c8133118c26684f50002035c04c8615008243bc03d8f6281af13d40008f65098a13d400080cd017a0cbc62240cd89ea00044a5822e817b0334058d5692105029e27a94db00e202c403c84f5007201f405340b189ea00045f14071817a13d4a6d80b101ae01c407580ed10c2440403c8f8e81db088400a80791e6903ae99184c5298a048c2318769021a042c88440718ed201c2059c221002902c62318769017a13d4a6d8039084203ac26680b101e202cc0768861028201048b240ed899a118c3b4811d0c2a01047fc80791e6502ceb06894b016603b2078c4cd0cea118c3b484ad09ea009cb25932b13525f5cadc8501002a03b41268f71054a11c41128195181d03b6b069100816303ac26684630ed202f427a94db01da03c409c80a30282010405881830219050630e9577002904e626684630ed2047430a810d0082072a08ec4cd08c61da480d90070c3a0102078c0bd09ea536c4a58f3500f23fea076c4630ed212b401383192c964cac4d497d722121da42568463004e592c99589a92fae55a484180cd1ec903ae05e84f529b6035e7cc80792215034612d852b026e034205ec0bd2d1a50cc27a94db095a1da423180d70496531412f80972f92048c0758101263e00647ab82190fd20bdca00970f23b6289c4d38fcf130e0bc4b258027209503ae2318769021a40bc7cb80cd2141035e33a84630ed202f4266968d0072108406b82c701e60534bde80170582032c0f191650c26010200bc0f3287e4b3c2b7801701ea5412065c0f3049e0b0406540d788c61da405e84cd2d1a50cc06b9165008218548e940d788c61da4266943309ea536c06b902f0c2a010480840d788c61da4a1984ad004e0c64b25932b1352289c7cb9205019a514c09e90a0817b5a348ea94330072118c05e80972f92100a05ec4630ed25a348ea943301ae02f4bde825322de33148ff40d78cea118c3b4826723fd032e0ec82c3027635ac9fe8bd706ca350a05ed01d052e41c2038c67508c612b40138437265608844d497d70029010625697f0800f001c02097a700cb13d414a800100c9010627a801d852a00041d640078056001c00e80410ed201c2054c281046d01c61108003007205dc03894c50246000c054825f049612b401c968d301a025cbe4938908b600647ab82190fd20bdca00970f01ae14044d38fcf01e2491405dc2f123b501c601c91e2803b001c256803928661314991817f243a444c00e97a703310076a1980392226076cbeb89a72ad2252c16c40078082007403880390842) (ReplayFast.packedGroup 6 0x48c24a8017013a081409480e4813b51fc4c2898f08be582c2a298430139029e33a80a703b6005c06888370132164406f40a78cea12c40288061054a098cb468195018a015c5f58123014e51fc4a894b3130a03b4b9280e4814f043c04180a7030203ac22f8e3b2fdd018e32b81e91996018c60f4049807e00d412594c52646097c09184a7092a01240d78191039e009c295986d086a26144c5898f122a4c6cb0597330a8a19ac06981c93086070c07181db19d20a3c07880970371038e1528e3901e204a40dc40d3878e559c0e180e3037101260a8803501aa531409186750496012415281ad1c72027600b80b928fe262c98d852b0252329c0734049852a0b7412f93230922125c01384a70496076c03a845b0cea10dc4c2898f089a1a6400b82670ea20b2c16893b52c5e08da01fc1cb02a200d46ce802709620a5416e84210cea00fc27685970c6250a4262821500b60b9c36e86eb04a64f04aa288292f5e1c2c71889ef265653cc06a403f9b3a19d403094332ad258340ca81db010a0b8c0628bf72d560bcc5cf8339017206ec6014035acee088422281e7084201240be80a10cee32cc0ad819d08e200fc659809d05be00d40f5827701a501262108049072903160fc817e80f704c411e4049813a155c2a284e908e25a6c01f82df2ad600d4154844503ce09fc0d781c903a632cc26d867b018a575402481b90ac215b403d81c30c3e09ec6d780f10a5655a40c8427f8cea09fc238803f05be07ac659844503ce034e04e855709d211c4b4d803f05be55ac01a82a9018a008caea804901a615b4152807b03b607a443581851b9909fe238803f05be07ac04e803504ef55a41fc4221acee0882139c67519990886110826484d725c465341a780ee069a132c00103e102d600d84e3097208a43728a09070202d210ac4c5042906164198837030909864188b4a84bb19d433b80a0849b1d9c6a94239849a08e48af425790621d9c38141d9898a0764270859704161b7497685a52e82094c22d87512abd095603b922084671b9400d84b909c608cc10542518dca006c25c84e304165134119c5c704650866372801b09c608a4b1782192e41093611c8372849350746534247906a070a11cc837106208e2100d11521de080488941f982c607e2122c4b325fd08eea8182fb0fd6502a11cd7ed23b508d633e957904b65e4a07cc3a301f1089e09b82268187554406141fd896207f2067d085019d003622f800c8463623400d41fb83f608c2119d58d003508be97b801a84531df400d4227804e0eba111c4b32a5d086625f838c80db1d7c036421784362192107d3ab111a207c2e8420989660c4a0fec42309ba014436f81fc840750745bd4201805a07fe25794ca83fb266cabc417f844a05fa0fdc4b90035067603b819c83f3059c0764007800e0e9a0fac0072f1507c600383cc83df001ca174037800e00da0f3c007178907960038de683bb001c78741db800e47420ecc0072295074e00391a2839f001c94241cb800e47e20e4c0072549070e00392ac8373001c8a441af800e41aa0d3c0072465067600392188333001c9174191800e4a7a0c7c0071e19061600392a28303001c94e417f800e451a0bec00724cd05ee003925682ef001c932415b800e44b20a8c0072059053e00390688297001c8364145800e419a0a0c00720dd04fe0038e2c8273001c81e412b800e49a208ec007254d046e00392a08223001c918410f800e4512086c0071d45042e00390c0820f001c7fa40f3800e427a078c00721b503b600390d881d7001c86b40e7800e437a072c0072195035e00391c081ab001c8f540cd800e477a065c00723ed032600391fc8173001c88340b3800e3e52058c00723f502be00392828153001c8cb40a7800e4a02052c00724490286003918a8133001c8d04093800e469a044c00721ed0216003916a8107001c8cf407d800e406203cc007234901960038e8680bf001c79f404d800e3f5a021c0071edd00ee0038fd28073001c7e8401d89ce165c1054017800e47d200ad3310ebe117c07f90ec801b19d425889fa80173d040928f58800f002c003807d09ea000c00083da800f002c001800d09ea001c00d91c88017003400584f5000e006caa8800103923eb2006c4f5002a0a5400080af000e4cc400e956b09ea005414a80010eca003401d807d00163dc47b180171ee5007627a801d002b003401d84f5000e006c01c955100020054bf380c32f4e076c27a8001082e12a4bc889a7130e5fbc8b1401589ea001caa88001001a00ec25484cf00163e9c7b3862308c61d7428089a7130e5fbc9988f7c801b13d400a8003000202bc00a8003007600e4bd381db000e130c02d82530006581c8dd97a7129613d4bf384a922c646fc812867b29960b8c00640158076010c03e84f5052a0004003801500be544c0ac804c80bf13d414a80010016118c00396071ed212a47b1825512963cc2021c0072aa2002ca19817b1ecd00ee032805f000600ec03e804280cb50cc02180af00bf0194021c0390086000c8de40438016001c01c95511f4100ee27a80010016001c37889ed003600e400a8e591ed6030c26380430076044402c404d806a11c4073800704da1bc44f684f5003631ec02f82af0936127421486870d022ed435498250aa208043e0820910960134bb085612b32)))) (q (q (ReplayFast.packedGroup 6 0x1d61528074818303c4072408f80ca55440f84065805618f4232803102f203cc23280d900ca076c430815080cb036431e846500ca27940a8408184b65faa032c35f01b218f40e884dd011e073c16e84650b560144207841500ca149408080f72f920534bde9533018259fcab98081039619f40424101882a1004207835f01b207440e782dd08ca00c42d5813f028220d4aa8810125c6524c43581af0f1e4d3415d87551425019620a812f0b2612bc211812d022e10d401481512f920534032850a825b26144c5896126361b7c2e18835028254cc0e140d9811e073c16e84650c7a14ac013812d01b2076a096c12d010e054c20481df03c6058406e890e83a311940e3c031016105e60bc813d038e2f7ca3d95571bc5023e0e882d5011e07420e3c415038d074623280cc839f0a5401541bbad7203320d4c077201903f6b5084790c8a14f44ba850f1cde51dc07e41a3a6b24b2cb4e419d8b225d420c2c61f0d1d0606018914082db004489a413ba6d215e407e4113809e15fc36a40fd896e174207ac47930a100f63c9803c81e355ac07640e1a9422804b4a801c817702ec8ea40dbaeba117c1b540d9822e33a2067c1db2e42076c2329120816b57f4a0e8298815b014c2c98222806b0d2c8ed4031802200d4792801b0062072a047c00101b6351a018c0350002004401a94e90062004406d803500225a340ed9549264e130400d84771a2e351421f80e1049e0b0c15a827d26921ebca21874708da0f840c28a130ece0322024c445224e4b6429a94a9269219743308c4d18ce03642248c56806b00d400882d5017201240088035011e12d423987851b9d024626094a71979023e008808f08ee390c9248cbc811f004401a801b08ee5524260865f041901fea468010806b01fc0088035088e11cc9f184b509c65134118815f2d6e197c1c980e080ff004401a80ab08e6138cb9097872e3601fc76c92ed00c615cc027821304e101fe05a90850431018e0a3944c806b0044ac28034806f13049a48442806b00d400d801105be130406795b2806b00c40f880111c8a14fc29a847725b2130400d80db2a9239fc65e805905f6076c070934904fa1ebc330879f01b20c1c140846d274207a432b858b006a068c0314035822653e41b340319c860042015c46500010046008846500220004066801b006a004401594332d1a03dc0a6835910d6076cbe48421006206440e980f1038619ec097883517b100c60c28675002e2f6409780f280575a3407b814d266e1254be4829505ba04ecaaa808f061a05b407a4011805600c40088ba2806300d4039802b819a004601584ed0022006c11484b909bd00460158011310607c2008c03500e600ac0c081cb006a01cc05c956b006a218470780110f0621ac039803701f601840ce80d51c1e01cc43081db0ea21e0c00b818501f60a5416e80610192117c31283eb052e02140188d650ce201fa018c86101f655ac70784ed04964c8c03a825f263e125424b856f012202b4019803105b603f49ba81d12885004601a8073017200d4430956b00e603ec707829505ba06a4148801101aa19d421084b1002e06ec22f822b1322261ca7980848377076c41b886b019218946e641a983b6018431d886b030a03243b383eb177a35ec0d48671185d0676a6284210cea2e6c0d481bb037a2f045e58bd50c7619c20c0c02b006a168c0a19555011a047c0c0956b03390606276956b030106762d181432aaa023408f80fb054a42bca62950506ae0ae4184837883030164152849706ae547c3da988e82db05b42b78c6882ff12ecba1402b82fe06040ce84bb006a01cc271806108f203eca2692ed2cee4c0cb1196a101465d0c09181d72d86094c3a88371032a073c07591d7005644748af913f07d220d422f8d56839f018401a80a3032a12ecba184e30a1201cc01581cf03ce08e489e867508be365a0f3c1312221073e0308195229e44ec892822508be3574609402b93ce01dc015419d830206740f841ad90c2076a0cec03500c255dc43080a303b603140ca819d0f06195c0f4886b183e068e0c282470321067605c81cb019600d443081db2f6e0a5416e8017021a186412180850023097c0084181929600d601a817fac0a006a0bec4b104d610d202ec8310ece095c02e870481c7193ca034035806a038c0be897d019905f603b91bc81c700d460580cc807f01dc0ad40118496004201ac03f014e302c01a80e32086119403b900a81c712eca2692ed01c6094c091847908ca620cb1192f50ea205f403b90090262403a0bed1cb208204c633a8d5281c740fc23280d380ee401a01ac03f006a302c05380d301d6513409184bb08f21194c419623026244fc8ab80e322bd04c603b922b18be48f2075d23901cf119403b915081a700fc01a8c0b014e034c06f852b25da094ca2681230976138c23c84653106588c284861301ce03ac89e8273228503ae013867508be50f4246817081cf472c88a911b01c7117c1e340df88ca4422069c0a90a564bb4129944d024612ec23c962325ea1d4403b91cb1062329c0d189ca815301dc8e140a789c6396a01fc03f04c90276028859302c617a2024c07701ad00fe01a803f0092072c0a884210cea029c04e81db002e14ac068947f087a02a471889850ea21d9c4c780930c7608aa04ec675054a098cb46805700b6) (q (ReplayFast.packedGroup 6 0x5ac40c591e481235544033c00f00ee019a047c203194d0206c41800880cf0024c4191c5001e01dc0078021001212ec0289677237e00b40339025088e5d0c8de91bb173a471c99881ff22c5019e0049677237e00b4212944d02464bb41298479001e18642c8802100a2019c8e596670ea21e1c06d91c7237a12cc36f95391e29019e004944d0246003c0b386190b22008426e8873033a04244ea9099139e018c8dd875b08f5012625786df106e0202010c03100ce4724004800f0062620c0478091012e04ccb3c807325da11e407a9551182e0624129802101264822010c5ab10d611e4b3b92ed033e475c93d91b5252e4afc17183eb106a5c8402480211a05024e04e824d24210246004967900e600c4c41809120f20cec81092ed289a03d433e825301250246004800f0062620c23c9851012204ccb3c92ed2cee5544129942708be4a5494d824d252d024629580270266559c95e955102fa4ae2047c08f00ce00c400498830122025c91084472089025e0399034812302440049679011e08fc018800f25da59dc23c80f50096554460b804f00661ab404d8751058a025c8d992bd25724754051c67712e5025e004944d101e4bb4129800f026600c430c809724f6475c8da92bf1c8a0fac171857319f5025e04b809d8cd65c8433b9192813711e4089850e812f354c908409180ce00c48e4408f847e019c018800f00120244c4196a1247e023c822409180620024039809106764bb4c41944d01ea19d412990790127048c126908081230024c418031001e4824047c1330b221864ab386cf02e10226251860700eb168440e820a80cf01dc007406588e606aa007c03100121194887800f00ca0024232910c80cb0024a26846508f2620c976803104da09bcaa8806700ca06acb9097870c9e05d49f287150e3215cca57804f07720c1c44981b72221019e033955100124bb413684652cee10bc00a820080cf00242329677220901964be8008801f002423284792cee003c33592d900ca108c212912a80cb002423c800f0cd64b64232988300a2019403386752261019e36f84790cd64b6425986f125da094c2329677097654e44f580672cce30ec3a896b70e1220dc0678e8f2245019e97682530dbe12cca9c89eb175a19d489b4065801211e4007866b25b2119433a816c801f00242328479310659dc01884bb00ea03d432796670a121d44264800f00ca443a007c4b30012513409192ed04a6108c2458425001e12248958707227a060488a978713d627c413a85251206267c98d80670e6a178c2df40758012513409192ed04a601d40328425227a450c3aa8d5280eb513409192ed04a64564126916080cb1b7c259800925da094c028954f13d654e4885405780ae26740ce4057938627ac5bd843b069d00de3c38506802750745d640098012015c03280ca801300dc13280572a6201d4a88813d03b60024009802902a214ac17180f302d60e241a940098012015ca9981ca80eb099401b94e5019900de00481ca8027002404293310395002613281c700a212cc36f8009002600dc217807503b62184044808f013201f4a9c898504ba51fa047c089011e1644065408f806e099403a81db10c2071c0fe852b02a10226032805680eb015c03280370026071c36f84dd00a2024403a88370966053c03e8591010101d641b8037002600240e386df0966099402b84dd00a25ef40a680f704a60d6406585912a7202044f58bad012500de02b80372ab206ea01bc057006e528c0664037801212cc02b81c700ca07d40658313126203cc1de815080270994aa480cd038e137413280570dbe38e4be4809703b620dc0f2800909660144009859312c205444e1930e8027015c1328e3903b6025cbe481c709ba0144083808d00ca03b2004c26500ae002421180cc80133fc4a5195492ab2079411d808502a2076c41b84890026002425986f10b560b8c0da8b0b0a4a00da02bc2650b56015c03a809d011232f40ad4089838e022404e808f0dbe12cc04d80752106164c26e8051084625844c280d8813b01d402b809b0112177413281c709ba16ac65e808f09661b7c051809d0182048408540a388461094ab5817a8137015c0a8408980ae054405c8075018a07d402b8265038e16ac04480ed297a24c4aa88cbd039205dc2118208811301d402b82650b56186465e80f31422033203ac05702a20994aa88075017202240ed81c709ba00c402880cb039602345ce80cd043a035203ac07500ae071cab58151019a048406a407584ca071c23b80748123034404c808d8b2212bc21186df01910226152826480af09940d680e5038e1374028835f00ae04d40c181b90dbe0234044809101d2056a048c837096608d42d88080811b015c09194c504c9015e02b80b88103108cabd808080af03940e582650202015c1298059092a129ca4694c5038e018441b80f113e218dc048808d014601d408f834d0135003600687328203050c07281cb012303cc0b18265038e13742d584b30dbe20dca1b89eb0122033433a981881e30974c0c40e5aaa20992064c48f03ed01d62d1807501ca569c064815081cb043414a82dd031a061c62840c9812a021408680650172023c36f829505ba12cc152818903b60344171825b019a06843cf81c10362189418b831517e6104406440d98cea51fa047c08f0395) (ReplayFast.packedGroup 6 0x28c92340a980fe023c04985dd00c219149f19569032a47a4881802582ce00c4012409fa89a01fc04793e30126004426d81230292027c8e59113030a42a204fc09300fe004413a80772cee027684197172255025e0498031012e095489a4097811e4f8c03f4093a866023e03f808f0012037a047c07f011e03d403f808f0022024cb3c8007006200248d692b7182e49543b380a2812701fc04792ed182e094c004920502ce136c003861f10e61d5404983eb1066230451c8a3727ee26740d986f4812700248e9409184a63a3c913408f801202a203fc05700fe02e40e38011000e0234258842309b61b7cbe0956901e501ee841807b29ad023672180cc80ff50cc02bc009002d012601684b1004e5d7433a845f2b05009630f85dd13ea4d449d58487180224344588c1c80230124018808d02a20044b3c93e3208a01fc81c401182a202340248007012212c40128057002259bc23297fb200500960248151004a17740b3819f00c255a48088195011e02469f19028811f001c378842f0cfa10840e0864518310236024943300ee3fea032c15d28990096024815100620094b3c946b27c6023403281a92089023681c807720010196012967900ca01fe00392ed2cee094c747903a80cb001c012946b2d6601fc03b966f1d1e400a012d3e3004a0194040901308ca01dc7fc4065804a0194040d2ed058a619a032d0290062020403290448103019400384b12cde5fec81d407f800e096403b8ffe80cb01dc0324057898a023402b94331ff1015eb3c946b1ff90096012807f00ae1314040808d82724c8c03e4081a02259e4812407f80ae01dca1982950bba00c4030900d04ea55a41468195044a2fb202bc009028a406cb3c903f01a6002403f40258012009402b900700ff11940a2406580620194232900c80cb4f8c26d800700a250ccab49001210616540e64057800e07b42ee86f100c250cc72190012ad219f40ca82250842300a012c02500930024817402582a24f8c81480070cfa4f8c0b3819f03da177437880610842300cab48194802300c481a4007809200443228006802b4f8c25d88570f0e625cb33850d09361204acc97710aea049a003c0070022009402493e300ca052402b9607002a067c03092ed2aa2620c23c828d032a143c3c3871505ae10745fc807f17da06c4655407f80c2019e33d851080cb5134008405780920094119807e802b012401282512866443c0248011286659dc0129551000e4f8c32284790a1e1d4488290ff002a440a024c0110012037c03b8025001255448e14033801200c48a94025804a0024019923901ce0042019c0332cde0042019c0110c8a009400381ed00c200cca26988308f21194ab4894b024605740d2923d223a42cc0ca8225208658d48eb808712560b8c4898bf5037a027a019c011006611940188599002209d403b944d310655a44a5812322ae420cb8b900a80670044232944a804b00940049200804b004423c80110c8a143cc288e6f27c6001c0f684212cde00c497680218586012c0278033020604ec3568c64802b117c07f401181ca072a007d60703b5001e003800f266200240c884c500b6003c0039331002206e412f81a68023003c0039331001250cc0c8400f800e4cc40089679001e51acb3b944b24550046b3c800f28d6003c4a59569289a048c0189883238e01dc8ab915d20163acc841400f801203aa003c00f3106074caa88007001250cc041400f8012003c0e9808328665544003400f8012003c00891ab002a50cc87d4015801e19a4008c01127c60044004917b00ca194400a4011801200448bd8465002b01dc87c4011802200548c0943300ee43f200ac021286659dc87a90f3002a43ba010c07722c5003e0398009006255448da901f235646c4b06916508ca43ecab480f5212a46dc30f81188013003c012800900ce59e4725400f8012620c01086df0966009400480672cf201cc26e800f09760144040901d02ce015c80a84232a7201244e1967322c9015e239985100ae408a040c0210dbe12cc012800900ce59e4039800f033e16ac0408619011a11cc65e93271582094c0d09164811b003c012800900ce59e401084dd00a201248b28b9d011a59dc8c440818012019cb3c802522dd01260048c1700cd009600480670042003c25d8049004a11cc16a9127087e5234c2885250cd6048c040808f24150206004802505aa01240489206804b0024c41808100920244004806700e6008483b9275004a14ac257867b087226144c78b4d2cee4a4a040c0930092002403380730042003c3a986770102025c818809b826604a429580d1011e475456090e4812f01cc93c905316f625cc4f891d526362b041b190c48127002407a80668093003c0b386190012019c039802109ba067c25d85ab009211cc65e932730a22b04129809309661b7c02b81a123b5024e04985ab0122019c004804908e66144007819f00e632f4560886b2cf208ec14a899502ce00848eb82e3241e3abc43988350f3e349c1f08bfa8127012404980910012019c03990328127019c004847330a2003c0b380730042137425d8057206d01262c8800900ce01cc04990290012019c60b809100e6008426e80512066012481340938012019c07a8093001e04cc30c859107da47a2049c00f0266059c2c88091004213740ce89d11f9e))) (q (ReplayFast.packedGroup 6 0x5d140ed8041007e02e41f3801702a20b8c02395692aa600c4065852b2ace02f467c40178066252c00b84af2f4e01b406a404780660114a6d80f30006000405c84c700b25d140ed8041012a057c02380cb024a02fc4974047805e087cb2f81e0808b391406640418066391400d94db019900fe722803980665f9c0664033800e02ca018c01d023500b6016801c80570074794802b005b1d44bab402b8b4a00b48e5803110e2001c7d4802b2ad23d3c0ca80071c863e84211802b1ece192c26c80331f561b7c25897c101fa3cda019c00705de1e1c7d1845f1d1900c6ab4802d239611940038f4f1ece06540038fa902ca13643938e431f42108c0188c31182a1e1c7d586df096219d422f97c118523e8c0d18f368063001c7218fa11f5205942ca864b00623cdc0138125125624a448989d10bde15142378fa30066160c2c5852501ba5462019c8cb08be3042018c64b0a7a595c46583f72ce2126c766402d800e3ea426c84b70e4e225c439802b0c8a3d9c30f9569032a3d3c0b2818518423cdc29e820e803b006400e80071f4e066476382dd2c2900760038003003a55447ed401d800e000c01c80f51fbe1d54b3c8007000600e407a8fdf08ca3dc41a38073182e3d047d983a112e5006600b800d005e13942fc96910e4e007400c80258116002200ec295016d0066b0a800c802351e4017944d038a0d44023400d800e3e5a004c4e50f15001e0048019052a00940008025000e390c01f8018800f0034c419433000e0074006803100c2081472f8192800f004403881db000e084400c4011801a00b4c418031002100b600c8007001a383c14a8031004a052c013800100ee0762012d883001b006414a800d00620094015807722b100960068025005a01948ea402d804a4f8c00c8295001a00b40158077226100b600c800704b20074012800700320a540068e8f2cde00ac89e401d80ee0066003802d003a0034004803302224f8c90e84b10846191426286df09ba01443a980412082056400c95aa808300b4006801d001200cc08893e3243a001cb3b8049245100b600386f1001200b429c80412cf21084b378645098a00c402c92ed08f203d4c3385c900410106004802d0a7214f4292801d098a00cc006800702ee053c2588675004e10e44c6940d263a094c02d402d803a0024262803100c250cc16e960d00b655a40ca802d0c8a11e407a9867010239bc022820f05720b0c2e8987726960f8a016c01d004b0034065401d80ae035c016801d088a00cc004800700621bc43a9869f0f1e009403480410842377c99686ad264250cc1be8309059e583420d40418012131400386f10a7212f4b0681bf2a8900b600484c52646007401680091c1e00cc0038069008201f402a8e4301410156258802708be607a020c01d0012165c02a804080d30024003866b01de0972020c1db000e096c0198009000e3a3c04640259b3a002200ec069003a00242cb8631098a001c01886f101aa583427082830b4a082c012855d008254aa012c0890415007600485970c621314018806109ce154c0cd801d00ea128c16e8193004a0382034c009006201847498057014a00040c94057b1020022020c21b1b4500ce00680312412620c0e340119c8604aa004c00d001247fcc418056801b00340048033002d0036008894b002201cc223800d000e00c4004923b24364bb4abb8090801b0044ac2800d00ee0a5401580110012252c087400d80225ae4004800d006601dc897403392960042006c0112d72003402080770065010607e8010801b001c25884230976004426d80510dbe1d6400681592b56191400cc53d04a6163a006c27500225ae4003800900ee59dc006913a8023023cab4808f00fe004400c93e308ca5134b3b812300d21654b1a892b12624cac03d80270082021c04980770301024e0138007096259d2043c007096200c4b3a922c80f701fca2681230022006404793e308ca018403480872cee00c403d92170a224bba03dc07b00ee05b203dc07704ea0272034d08300d201dc8544069a5da094cb3b8077000e00c476190aa8083001c21184b10625006603f80f5003100960aa864d0aee578200cc08f00fe177400386f100c2024c012842f003259e4ab48195044a01043228675084230640e080811805010604980070062615c0499083044a01fc04780192c1a59e40088025004e001c258842309b600c403d94d72f1e44a48ed9165024627ac4c286450eaa19f40ea40198022009401380070962108c049808f00fe136c00c86df012e191402091cb0eaa027c112908300f6535c03491bb024627ac4c296b3020a0752020c097000e006436f80250962108c049808f09b601443ac82750146516c4fc80411331028e04b800700321b7c01284b10846024c047807f0022136c03291db013e089403d409faad2023a04bc07f289a0064049808f00fe057420e8645013d0066049808f00fe1774030809702ce028c8e586450c3e4bb4a2695692d86057400c40a380ee025e0188093221d00960128096813f1774003803105ae01dc8e591bb10e620cc30f8d6727563592012c0a30126023c03f85dd00620184b3c864527c655a48ca90f3232606540124097812e027c03f40a38146023cc33807e8147024c047807f0022001c01886f10ea21e44b0680a927c6001c018913524fe) (q (ReplayFast.packedGroup 6 0x94086804500820124439808b05ba007c1f7801280030004232800109c613940048005003a0302002c00109ca004430c80d1006e00042728619020a000427184e50c32002c05940018012003c000803b0c32010a000c0090002004427880030079000600c80010009007600a800b00f9004600486170022139431284650111004600488970b5607a4007c0190001002627784e100650016004800501710026004800f002a3ca4004c01d00220054976870f00110046008801dae8a076a008d605098e0054272820b002a1394a1a944d2aa200bc4c48011018604541034015802a02dc00dc0152c0a006c0264015aaa2005200cc00300650056014803308ca00cc04a8479012e005400c80330e4e09b4137801d0f0e1c5438b841d05ae5c8406e8065106a034c1468cb500ce35ba00ec03309760074788930309c2021c01984e1032a025c13780dd0dde0f9c283841d00ca1d8c603401d84da034c019826d04de062401b809700661c9cb3b826f083a0b5c06e80930122090434f82e318724c8467f40158066252cab4872704da09bc23c98830c8a06240ca8015083a025402380d301ba0b8c04840138ec635f2005c00b006200cc2328094801700cc25d800b00265d0c0484013801600740108033310611940148253289a1b7c009814301e603f407880ef0eb207ca009c0130846007401080333106119401482532cee00ac26c85910046033c052908300a6088a015c4b3011a023c8ea80e109aa38da011c01d004200ccb3b85910c32008c05a807701ce014c5ce4023802600a412980332cee3a3c0584013801600740108033289a59dc0628157028600fa005c01d09660084019988308ca513401482532cee1b7c01584d90b22002c03a80cb013a1094be08619016a00e2005c0330052094c00e86df0016141c3a8908c80170074019988308ca5134091802904a6002c011801301a1002e00e852b006600a4129944d0246002c032402b81023a3c047401d803a19d406d401d8066007472d84c9289a05240ac8479004200acc41802904a659dc01680d9018a03f407b84250962165402997aa805b00cca26801d029211e4016988308ca00a412996770dbe017c036805b01963a3c038406d8102023c0138bfc80bf03ac74780e480b700cc23c802d0052094c36f8125125e503438384b101b5011e16b8cfb03622fca010c03308f21c9cb3b80290de2097cc288421008e007432298671cde0082023c03308f261443a986f10052097c087807304c60a54c418465289a048c12986df09661c1c4f8931b004602ecb3980810226026c07e403f80ea02a4075809d084a1354056403981d6051c0544031806611d496c866b224e1494019944d024600a412986df1c86620c223801d0966002c0188039007e068430986190a1e02343c6807a807f46ecc2891da807300cc0318c1701ce03c4a9d808c806312cc019944d024600a4129824513e24c6ca68808680534bb4019402381120bc40684017800a076c019974529b6011a005c24917590016002800b010a00cc01f97e70a720332005c005010a002c01f85410071002e002800b00665f9c023400b8016020a002c017000a14f401f40058066067c00b8e43019a536c014835f03da00fc49680032ad2417c99781ef0b9603e4129815105c600141f380d6800b14940178cfb037a06c45d2800517e615dc48b8d8b24a22514011823f02d1005e0198017031e00c40ee801b29b662240664017801600cc0cf803f0a820334a6d801b005204d429280172f4e030c0b795650239005e019800301ae00fc2a080170199002e019800b008f05cc066400b8066067c21794db098e00cc02f800b019a016caa9825302a25f9cbd38003095e011c08880af00da0262023d4db2e8a076cbf396b12ace011c042405f819a01e408c805e80f3002c0668079022e00ca03cc04d0a5604cc257802f29b65dfc08e97e700b65d14a68956700f2094c0ed80479396271c22d89451226011a08cc14b022f006ca6d400b8b560334019831129b5001e003800a818f001c0634113800e09a2087c00718fd04360038e148217001c7ed4109800e3efa083c0071f5504160038f748207001c7d34101800e3d1207fc0071e8103f60038f4281ef001c79740f3800e3cc2078c0071e6d03be0038f3881db001c7da40eb800e3d4a074c0071ebd039e0038f4e81cb001c7aa40e1800e3d6a06fc0071f6503760038f8e81b7001c7c840d9800e3cf206ac0071f8d034e0038f7a81a3001c7bc40cf800e3d9a065c0071ed503260038fde818b001c79d405f800e017a060c0071fc502fe0038fac817b001c7f540b7800e3e72059c0071eed0136003804c8163001c7d840a9800e3eba052c0071ed1028e0038f708087001c02140a1800e3f0a04fc0071f8102760038fa0812f001c7c64095800e3d92049c0071f2502460038f34811f001c7e4408d800e3ea2044c0071ee5021e0038f988077001c01d4081800e3ef203fc0071fb101f60038fe080f7001c7f24077800e3e8a03ac0071f6d01c60038f6c80d3001c7f34065800e3e7a030c0071f0d01660038fe880af001c7cd4055800e3eea028c0071c2501260038e1c808b001c70d4041800e37ea01fc03f010a00cc00180d7008201140584047a4a208fc11340458066000c000804529b64cbc263805901f2) (ReplayFast.packedGroup 5 0x1e000405c80170003003c25d8005001251340058013000211e400d8007002a0044071801f2ca60c7c0cb811500050006002800b002611e4000822d0031000e00e80030e72003200cc00b0095000e00280190003000c19f8000803b0074000401f80d6000200dd615000100660fd8000802b17e40004013ad220002008d3b3000100360018790801700bc000400780de0002002c4e50001000e00180018002001c008800d000a00cc22380730016620ca268029017a02fc04f80c10246094c3ba8130802300cc006800708ca00042d58005002a01cc009802900d20164083879110d6475c00c895f04a61d7c41a8010800f001c00f801b0066138c0008065000a00ccb5c84bb001a16ac010810501f6004cc41886b083a475c7888195005500863b38675001a20c42d580050066111c07d84790026013cc419677289a00a43c5886b0246094c1b88d971aa6117c0474007803e006c000800d0b5600140198447000e12ecb5c80cb01f6004cc41886b083a3c440ca89e6803f0014039803280030004019864f08f2143c3c38056802700140bf8032800300cc07a80330c9e001422384bb00160004a03809e800300cc00580052d7212ec378864f001a3c44ba1940701d202fc2c984790cea1dac0008024801b007c00640058066620c002400780460422002c00501b6004c0038021004e03f4047845f29ce2634a06801500fa19d401984bb095e038c02e807a804f02440498027006612ec00a846508f2588c22f852b2ace03441308104804720c405040078026001400f805500fe008406a803308f208bc00f803308ca028c23c845f01fe009c271810b096219d421b898525e2001c25d95f3289a00a43c580632c46040cb61939d018e09e46ab4005800a021a009d67700650016002801f0066008c01084e3002603fcb5385350a7e014486980a300665c8433580ab019211cc27184b5002a1e2c0148ed90416042c3a88573009e084ca54806108ce25cc03180de802700cc23980210046004caf9809680270a5400f803309c65a9cb90866b096a02ac29f8015042e1644239878b289a00a476c87510002048c12996c30ae6013ca5782130cbe1eec1dc820b0a36395403180131aa604148eb802b906a279a009c05900260342000c61300021422012c0b300d202fc1a580ec804302dc00a802080475e1c0194005800a00ca00fc015003e02dc010c00b00ad007e0538032803b1394105400f88ca003a00cc01523ae042c09a8137020a5ae40804013806a472a008cbdb1af65b0c64940098762001600284e30f650016045946f061e1ee444a86510c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42323 : (runProg 6 (evenMask 217) (s42323,get4 s42323 0) p42323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 47] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 49] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h52 h68 h70 h85 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s42323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3075 u44 44),Z7192,(R u1 Z3 1)⟩,⟨Z908,Z3830,(R (R Z7620 u21 21) u85 85),Z908⟩,⟨Z1640,Z5261,Z1640,Z1640⟩,⟨Z2425,(R (R Z6120 u21 21) u85 85),Z2425,Z2425⟩⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3241,Z7292,(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨Z1183,Z4192,Z7770,Z1183⟩,⟨(R u37 Z1878 37),Z5443,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2574,Z6369,Z2574,Z2574⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3341,(R (R Z7412 u21 21) u85 85),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1372 27),Z4447,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2032,Z5604,Z2032,Z2032⟩,⟨Z2771,Z6580,Z2771,Z2771⟩⟩,⟨⟨Z759,Z3619,Z7510,Z759⟩,⟨Z1519,Z4684,Z1519,Z1519⟩,⟨(R u108 Z2269 108),Z5751,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2893,Z7085,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3144 121),Z7213,(R u65 Z33 65)⟩,⟨(R Z935 u66 66),Z3875,Z7650,(R Z935 u66 66)⟩,⟨Z1658,Z5297,Z1658,Z1658⟩,⟨Z2449,(R (R Z6182 u21 21) u85 85),Z2449,Z2449⟩⟩,⟨⟨Z481,Z3269,(R (R Z7326 u21 21) u85 85),Z481⟩,⟨(R u8 Z1209 8),Z4256,Z7806,(R u8 Z1209 8)⟩,⟨(R u101 Z1899 101),Z5521,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2604 52),(R (R Z6418 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R Z670 u69 69),Z3436,Z7434,(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z4504,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2109 121),Z5647,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2803,Z6666,Z2803,Z2803⟩⟩,⟨⟨Z778,Z3668,Z7541,Z778⟩,⟨Z1539,Z4935,Z1539,Z1539⟩,⟨(R u101 Z2316 101),Z5782,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2929 57),Z7108,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3183,Z7233,(R u68 Z176 68)⟩,⟨(R u52 Z1002 52),Z4060,Z7685,(R u52 Z1002 52)⟩,⟨(R Z1762 u66 66),Z5369,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2470,Z6258,Z2470,Z2470⟩⟩,⟨⟨(R Z511 u66 66),Z3288,Z7354,(R Z511 u66 66)⟩,⟨Z1238,Z4320,Z1238,Z1238⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5550,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨(R u52 Z2656 52),Z6460,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z701,Z3491,Z7459,Z701⟩,⟨(R u91 Z1425 91),Z4568,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2158 108),Z5691,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2847,Z7047,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z797 8),Z3724,(R (R Z7570 u21 21) u85 85),(R u8 Z797 8)⟩,⟨(R u27 Z1560 27),Z5067,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2353,Z5829,Z2353,Z2353⟩,⟨(R u121 Z2945 121),Z7135,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z300,Z3203,Z7262,Z300⟩,⟨Z1134,Z4124,Z7740,Z1134⟩,⟨(R u52 Z1824 52),Z5405,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2523 121),Z6325,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z588 u44 44),Z3306,Z7385,(R Z588 u44 44)⟩,⟨Z1319,Z4388,Z1319,Z1319⟩,⟨(R u101 Z1986 101),Z5583,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2706 37),Z6526,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z724,Z3575,Z7488,Z724⟩,⟨Z1501,Z4624,Z1501,Z1501⟩,⟨(R u108 Z2253 108),Z5734,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2867,Z7067,Z2867,Z2867⟩⟩,⟨⟨(R Z828 u72 72),Z3763,(R (R Z7591 u21 21) u85 85),(R Z828 u72 72)⟩,⟨(R u91 Z1598 91),Z5202,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2389,Z5854,Z2389,Z2389⟩,⟨(R u121 Z2977 121),Z7164,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3100 u116 116),Z7197,(R u1 Z7 1)⟩,⟨Z913,Z3854,(R (R Z7625 u21 21) u85 85),Z913⟩,⟨Z1646,Z5265,Z1646,Z1646⟩,⟨Z2430,Z6130,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z415 1),Z3251,Z7299,(R u1 Z415 1)⟩,⟨(R Z1195 u85 85),Z4212,Z7775,(R Z1195 u85 85)⟩,⟨(R u37 Z1882 37),Z5460,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2586,Z6378,Z2586,Z2586⟩⟩,⟨⟨Z640,Z3386,(R (R Z7417 u21 21) u85 85),Z640⟩,⟨(R u91 Z1380 91),Z4460,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2059 u72 72),Z5616,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2777,Z6594,Z2777,Z2777⟩⟩,⟨⟨Z764,Z3635,Z7522,Z764⟩,⟨Z1527,Z4700,Z1527,Z1527⟩,⟨(R u108 Z2273 108),Z5767,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2900,Z7090,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3158,(R (R Z7217 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z3880,Z7655,(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5302,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2457 u44 44),Z6192,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z486,Z3273,Z7333,Z486⟩,⟨(R u8 Z1215 8),Z4272,Z7811,(R u8 Z1215 8)⟩,⟨(R u37 Z1906 37),Z5532,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2642 u116 116),(R (R Z6430 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z675,Z3443,Z7442,Z675⟩,⟨(R u27 Z1397 27),Z4520,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2134,Z5655,Z2134,Z2134⟩,⟨Z2811,Z6704,Z2811,Z2811⟩⟩,⟨⟨(R u8 Z782 8),Z3691,Z7552,(R u8 Z782 8)⟩,⟨Z1543,Z4989,Z1543,Z1543⟩,⟨Z2325,Z5786,Z2325,Z2325⟩,⟨(R u121 Z2933 121),Z7113,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3188,Z7239,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1026,Z4076,Z7696,Z1026⟩,⟨Z1773,Z5378,Z1773,Z1773⟩,⟨(R u108 Z2474 108),Z6282,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u27 Z531 27),Z3294,Z7361,(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z4340,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1958,Z5568,Z1958,Z1958⟩,⟨(R u52 Z2660 52),Z6474,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u70 Z706 70),Z3538,Z7465,(R u70 Z706 70)⟩,⟨(R u91 Z1429 91),Z4584,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2193 u44 44),Z5700,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2855,Z7052,Z2855,Z2855⟩⟩,⟨⟨Z807,Z3746,(R (R Z7576 u21 21) u85 85),Z807⟩,⟨(R u27 Z1570 27),Z5141,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2362,Z5839,Z2362,Z2362⟩,⟨(R u57 Z2949 57),Z7140,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z343,Z3207,Z7267,Z343⟩,⟨(R u70 Z1138 70),Z4144,Z7746,(R u70 Z1138 70)⟩,⟨(R u108 Z1846 108),Z5412,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2537,Z6338,Z2537,Z2537⟩⟩,⟨⟨(R u68 Z593 68),Z3310,Z7396,(R u68 Z593 68)⟩,⟨Z1331,Z4404,Z1331,Z1331⟩,⟨(R u101 Z1996 101),Z5590,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2734 101),Z6538,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z735,Z3591,(R (R Z7492 u21 21) u85 85),Z735⟩,⟨Z1505,Z4640,Z1505,Z1505⟩,⟨(R u108 Z2257 108),Z5738,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u52 Z2871 52),Z7071,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u65 Z866 65),Z3799,(R (R Z7596 u21 21) u85 85),(R u65 Z866 65)⟩,⟨Z1621,Z5215,Z1621,Z1621⟩,⟨Z2404,Z5861,Z2404,Z2404⟩,⟨(R u121 Z2981 121),Z7171,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3112 57),(R (R Z7202 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z920,Z3861,(R (R Z7632 u21 21) u85 85),Z920⟩,⟨Z1650,Z5273,Z1650,Z1650⟩,⟨Z2434,Z6146,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z450 65),Z3260,Z7311,(R u65 Z450 65)⟩,⟨Z1199,Z4227,Z7786,Z1199⟩,⟨(R u101 Z1889 101),Z5495,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2590 u116 116),Z6394,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z645,Z3413,(R (R Z7422 u21 21) u85 85),Z645⟩,⟨(R u91 Z1384 91),Z4472,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2063 u72 72),Z5630,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2786,Z6610,Z2786,Z2786⟩⟩,⟨⟨Z770,Z3644,Z7528,Z770⟩,⟨Z1531,Z4716,Z1531,Z1531⟩,⟨(R u37 Z2278 37),Z5774,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2907 u116 116),(R (R Z7097 u21 21) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3172,(R (R Z7222 u21 21) u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z971 91),Z3884,Z7662,(R u91 Z971 91)⟩,⟨Z1726,Z5309,Z1726,Z1726⟩,⟨(R u108 Z2462 108),Z6224,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z497,Z3277,Z7338,Z497⟩,⟨(R u8 Z1221 8),Z4288,Z7835,(R u8 Z1221 8)⟩,⟨(R u37 Z1911 37),Z5538,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u52 Z2648 52),(R (R Z6441 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z683,Z3449,Z7448,Z683⟩,⟨(R u27 Z1401 27),Z4536,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2141 u44 44),Z5661,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2827,Z7038,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z786 8),Z3707,Z7558,(R u8 Z786 8)⟩,⟨Z1547,Z5017,Z1547,Z1547⟩,⟨Z2336,Z5799,Z2336,Z2336⟩,⟨(R u121 Z2937 121),Z7119,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3195,Z7251,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1037 u116 116),Z4092,Z7702,(R Z1037 u116 116)⟩,⟨Z1812,Z5383,Z1812,Z1812⟩,⟨(R u108 Z2479 108),(R (R Z6300 u21 21) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u91 Z550 91),Z3298,Z7367,(R u91 Z550 91)⟩,⟨(R Z1253 u72 72),Z4356,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z1962 37),Z5574,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z2664 52),Z6486,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z710,Z3550,Z7476,Z710⟩,⟨Z1470,Z4592,Z1470,Z1470⟩,⟨(R u108 Z2198 108),Z5711,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2859,Z7057,Z2859,Z2859⟩⟩,⟨⟨Z815,Z3752,(R (R Z7580 u21 21) u85 85),Z815⟩,⟨(R u91 Z1584 91),Z5156,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2376,Z5843,Z2376,Z2376⟩,⟨(R u57 Z2953 57),Z7146,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3211,Z7278,(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1143 u85 85),Z4160,Z7757,(R Z1143 u85 85)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5425,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2545 52),(R (R Z6350 u21 21) u85 85),(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3314,Z7400,(R u108 (R u68 Z600 68) 108)⟩,⟨Z1351,Z4416,Z1351,Z1351⟩,⟨(R u101 Z2000 101),Z5595,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2753,Z6560,Z2753,Z2753⟩⟩,⟨⟨Z749,Z3602,(R (R Z7498 u21 21) u85 85),Z749⟩,⟨Z1510,Z4656,Z1510,Z1510⟩,⟨(R u108 Z2261 108),Z5742,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2875,Z7076,Z2875,Z2875⟩⟩,⟨⟨Z894,Z3814,(R (R Z7602 u21 21) u85 85),Z894⟩,⟨Z1627,Z5229,Z1627,Z1627⟩,⟨Z2411,Z5869,Z2411,Z2411⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7178,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3137 121),Z7207,(R u65 Z26 65)⟩,⟨(R Z930 u66 66),Z3866,Z7644,(R Z930 u66 66)⟩,⟨Z1654,Z5292,Z1654,Z1654⟩,⟨Z2439,Z6160,Z2439,Z2439⟩⟩,⟨⟨Z472,Z3265,(R (R Z7320 u21 21) u85 85),Z472⟩,⟨Z1203,Z4240,Z7795,Z1203⟩,⟨(R u101 Z1894 101),Z5515,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2594,(R (R Z6410 u21 21) u85 85),Z2594,Z2594⟩⟩,⟨⟨(R Z665 u69 69),Z3420,Z7428,(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z4488,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2093 121),Z5636,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨Z774,Z3661,Z7533,Z774⟩,⟨Z1535,Z4732,Z1535,Z1535⟩,⟨(R u101 Z2307 101),Z5778,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2915 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3179,Z7228,(R u65 Z126 65)⟩,⟨(R u91 Z980 91),Z3888,Z7675,(R u91 Z980 91)⟩,⟨Z1737,Z5341,Z1737,Z1737⟩,⟨(R u108 Z2466 108),(R (R Z6244 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z506 u66 66),Z3281,Z7344,(R Z506 u66 66)⟩,⟨Z1231,Z4304,Z7846,Z1231⟩,⟨(R u101 Z1934 101),Z5545,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2652 52),Z6450,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R Z695 u6 6),Z3465,Z7453,(R Z695 u6 6)⟩,⟨(R u91 Z1421 91),Z4552,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2154 108),Z5671,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2836,Z7042,Z2836,Z2836⟩⟩,⟨⟨(R u8 Z791 8),Z3716,Z7566,(R u8 Z791 8)⟩,⟨Z1553,Z5042,Z1553,Z1553⟩,⟨Z2346,Z5812,Z2346,Z2346⟩,⟨(R u121 Z2941 121),Z7129,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3199,Z7256,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨Z1110,Z4108,Z7735,Z1110⟩,⟨Z1817,Z5399,Z1817,Z1817⟩,⟨(R u57 Z2490 57),Z6312,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3302,Z7372,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4372,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1972 37),Z5578,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2670 52),Z6510,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u70 Z715 70),Z3569,Z7481,(R u70 Z715 70)⟩,⟨Z1496,Z4608,Z1496,Z1496⟩,⟨Z2222,Z5716,Z2222,Z2222⟩,⟨Z2863,Z7062,Z2863,Z2863⟩⟩,⟨⟨(R Z824 u72 72),Z3757,(R (R Z7586 u21 21) u85 85),(R Z824 u72 72)⟩,⟨(R u91 Z1591 91),Z5181,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2380,Z5850,Z2380,Z2380⟩,⟨(R u121 Z2973 121),Z7158,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3234,Z7285,(R u8 Z362 8)⟩,⟨Z1173,Z4176,Z7762,Z1173⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5431,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 Z2555 52),Z6363,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R u68 Z605 68),Z3326,Z7405,(R u68 Z605 68)⟩,⟨Z1357,Z4432,Z1357,Z1357⟩,⟨(R u8 Z2021 8),Z5599,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2762,Z6568,Z2762,Z2762⟩⟩,⟨⟨Z754,Z3615,Z7504,Z754⟩,⟨Z1514,Z4672,Z1514,Z1514⟩,⟨(R u108 Z2265 108),Z5747,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2879,Z7081,Z2879,Z2879⟩⟩,⟨⟨Z904,Z3820,(R (R Z7609 u21 21) u85 85),Z904⟩,⟨Z1631,Z5244,Z1631,Z1631⟩,⟨Z2416,Z6106,Z2416,Z2416⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7188,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u108 Z3090 108),Z7193,(R u1 Z4 1)⟩,⟨Z909,Z3833,(R (R Z7621 u21 21) u85 85),Z909⟩,⟨Z1641,Z5262,Z1641,Z1641⟩,⟨Z2426,Z6124,Z2426,Z2426⟩⟩,⟨⟨Z406,Z3245,(R (R Z7294 u21 21) u85 85),Z406⟩,⟨Z1184,Z4200,Z7771,Z1184⟩,⟨(R u37 Z1879 37),Z5448,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2577,Z6370,Z2577,Z2577⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3382,(R (R Z7413 u21 21) u85 85),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1377 27),Z4448,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2049,Z5606,Z2049,Z2049⟩,⟨Z2774,Z6584,Z2774,Z2774⟩⟩,⟨⟨Z760,Z3620,Z7512,Z760⟩,⟨Z1524,Z4688,Z1524,Z1524⟩,⟨(R u108 Z2270 108),Z5752,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2894,Z7086,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u121 Z3149 121),Z7214,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z936,Z3876,Z7651,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5299,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2450,(R (R Z6184 u21 21) u85 85),Z2450,Z2450⟩⟩,⟨⟨Z482,Z3270,(R (R Z7327 u21 21) u85 85),Z482⟩,⟨(R u8 Z1211 8),Z4260,Z7807,(R u8 Z1211 8)⟩,⟨(R u101 Z1901 101),Z5526,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2632,(R (R Z6420 u21 21) u85 85),Z2632,Z2632⟩⟩,⟨⟨Z671,Z3437,Z7435,Z671⟩,⟨Z1394,Z4508,Z1394,Z1394⟩,⟨Z2112,Z5648,Z2112,Z2112⟩,⟨Z2804,Z6680,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z779 8),Z3670,Z7543,(R u8 Z779 8)⟩,⟨Z1540,Z4979,Z1540,Z1540⟩,⟨(R u101 Z2317 101),Z5783,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2930 121),Z7109,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3184,Z7235,(R u68 Z177 68)⟩,⟨Z1016,Z4064,Z7688,Z1016⟩,⟨(R Z1763 u66 66),Z5370,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2471,Z6262,Z2471,Z2471⟩⟩,⟨⟨Z512,Z3291,Z7356,Z512⟩,⟨Z1240,Z4328,Z1240,Z1240⟩,⟨(R u101 Z1939 101),Z5555,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2657 52),Z6462,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u70 Z702 70),Z3493,Z7460,(R u70 Z702 70)⟩,⟨(R u91 Z1426 91),Z4572,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2168,Z5694,Z2168,Z2168⟩,⟨Z2850,Z7048,Z2850,Z2850⟩⟩,⟨⟨Z800,Z3742,(R (R Z7572 u21 21) u85 85),Z800⟩,⟨(R u27 Z1564 27),Z5086,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2354,Z5833,Z2354,Z2354⟩,⟨Z2946,Z7136,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3204,Z7263,(R u8 Z308 8)⟩,⟨(R u70 Z1135 70),Z4128,Z7742,(R u70 Z1135 70)⟩,⟨(R u52 Z1830 52),Z5408,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2525 121),Z6329,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3307,Z7390,(R (R Z589 u4 4) u44 44)⟩,⟨Z1324,Z4392,Z1324,Z1324⟩,⟨(R u101 Z1987 101),Z5587,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u37 Z2708 37),Z6528,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z726,Z3578,(R (R Z7489 u21 21) u85 85),Z726⟩,⟨Z1502,Z4628,Z1502,Z1502⟩,⟨(R u108 Z2254 108),Z5735,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2868,Z7068,Z2868,Z2868⟩⟩,⟨⟨(R Z829 u72 72),Z3764,(R (R Z7592 u21 21) u85 85),(R Z829 u72 72)⟩,⟨Z1603,Z5203,Z1603,Z1603⟩,⟨Z2392,Z5857,Z2392,Z2392⟩,⟨(R u121 Z2978 121),Z7165,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3105,Z7199,(R u1 Z9 1)⟩,⟨Z914,Z3858,(R (R Z7626 u21 21) u85 85),Z914⟩,⟨Z1647,Z5266,Z1647,Z1647⟩,⟨Z2431,Z6134,Z2431,Z2431⟩⟩,⟨⟨(R u65 Z434 65),Z3257,(R (R Z7307 u21 21) u85 85),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z4216,Z7782,(R Z1196 u85 85)⟩,⟨(R u37 Z1883 37),Z5462,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2587,Z6380,Z2587,Z2587⟩⟩,⟨⟨Z642,Z3390,(R (R Z7418 u21 21) u85 85),Z642⟩,⟨(R u91 Z1381 91),Z4463,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2060 u72 72),Z5619,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2778,Z6598,Z2778,Z2778⟩⟩,⟨⟨Z765,Z3637,Z7523,Z765⟩,⟨Z1528,Z4704,Z1528,Z1528⟩,⟨(R u108 Z2274 108),Z5770,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2901,Z7092,Z2901,Z2901⟩⟩⟩,⟨⟨⟨Z88,Z3160,(R (R Z7218 u21 21) u85 85),Z88⟩,⟨(R u91 Z964 91),Z3881,Z7657,(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5304,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2458 u44 44),Z6202,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z488,Z3274,Z7334,Z488⟩,⟨(R u8 Z1217 8),Z4276,Z7815,(R u8 Z1217 8)⟩,⟨(R u37 Z1907 37),Z5535,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2644 u116 116),(R (R Z6432 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z677,Z3445,Z7444,Z677⟩,⟨(R u27 Z1398 27),Z4524,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2135,Z5656,Z2135,Z2135⟩,⟨Z2813,Z6706,Z2813,Z2813⟩⟩,⟨⟨Z783,Z3692,Z7554,Z783⟩,⟨Z1544,Z5000,Z1544,Z1544⟩,⟨Z2329,Z5787,Z2329,Z2329⟩,⟨(R u121 Z2934 121),Z7115,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3192,Z7242,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1027 68),Z4080,Z7697,(R u68 Z1027 68)⟩,⟨Z1787,Z5379,Z1787,Z1787⟩,⟨Z2475,Z6284,Z2475,Z2475⟩⟩,⟨⟨(R u91 Z544 91),Z3295,Z7362,(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),Z4344,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1959 37),Z5570,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u52 Z2661 52),Z6476,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z707,Z3539,Z7466,Z707⟩,⟨(R u91 Z1430 91),Z4585,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2194 u44 44),Z5702,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2856,Z7054,Z2856,Z2856⟩⟩,⟨⟨Z809,Z3747,(R (R Z7577 u21 21) u85 85),Z809⟩,⟨(R u27 Z1571 27),Z5142,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2368,Z5840,Z2368,Z2368⟩,⟨(R u57 Z2950 57),Z7142,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z346,Z3208,Z7269,Z346⟩,⟨Z1139,Z4148,Z7747,Z1139⟩,⟨(R u68 Z1848 68),Z5413,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2541,Z6340,Z2541,Z2541⟩⟩,⟨⟨(R u108 Z595 108),Z3311,Z7397,(R u108 Z595 108)⟩,⟨Z1345,Z4408,Z1345,Z1345⟩,⟨(R u101 Z1997 101),Z5591,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2738 101),Z6540,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z739,Z3593,(R (R Z7493 u21 21) u85 85),Z739⟩,⟨Z1506,Z4644,Z1506,Z1506⟩,⟨(R u108 Z2258 108),Z5739,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u52 Z2872 52),Z7072,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z878 u85 85),Z3810,(R (R Z7597 u21 21) u85 85),(R Z878 u85 85)⟩,⟨Z1622,Z5216,Z1622,Z1622⟩,⟨Z2406,Z5862,Z2406,Z2406⟩,⟨(R u121 Z2982 121),Z7172,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3118 57),Z7203,(R u1 Z16 1)⟩,⟨Z922,Z3862,Z7633,Z922⟩,⟨Z1651,Z5275,Z1651,Z1651⟩,⟨Z2435,Z6148,Z2435,Z2435⟩⟩,⟨⟨Z455,Z3262,Z7312,Z455⟩,⟨(R Z1200 u85 85),Z4228,Z7788,(R Z1200 u85 85)⟩,⟨(R u101 Z1890 101),Z5504,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2591 u116 116),(R (R Z6402 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z647,Z3415,Z7424,Z647⟩,⟨(R u91 Z1385 91),Z4476,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2064,Z5633,Z2064,Z2064⟩,⟨Z2790,Z6618,Z2790,Z2790⟩⟩,⟨⟨Z771,Z3645,Z7529,Z771⟩,⟨Z1532,Z4720,Z1532,Z1532⟩,⟨(R u37 Z2285 37),Z5775,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2908 u116 116),(R (R Z7098 u21 21) u85 85),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3173,(R (R Z7224 u21 21) u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z973 91),Z3885,Z7664,(R u91 Z973 91)⟩,⟨Z1733,Z5327,Z1733,Z1733⟩,⟨Z2463,Z6238,Z2463,Z2463⟩⟩,⟨⟨Z498,Z3278,Z7340,Z498⟩,⟨Z1223,Z4292,Z7836,Z1223⟩,⟨(R u37 Z1913 37),Z5539,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u52 Z2649 52),(R (R Z6442 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z684,Z3456,Z7450,Z684⟩,⟨(R u27 Z1402 27),Z4540,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2144 108),Z5662,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2829,Z7039,Z2829,Z2829⟩⟩,⟨⟨Z787,Z3708,Z7559,Z787⟩,⟨Z1548,Z5019,Z1548,Z1548⟩,⟨Z2341,Z5800,Z2341,Z2341⟩,⟨(R u121 Z2938 121),Z7122,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3196,Z7252,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z4096,Z7703,Z1095⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨(R u108 Z2480 108),Z6304,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u91 Z554 91),Z3299,Z7368,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4360,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1969 37),Z5575,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u52 Z2665 52),Z6488,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u70 Z711 70),Z3563,Z7477,(R u70 Z711 70)⟩,⟨(R Z1473 u21 21),Z4596,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2201 108),Z5712,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u52 Z2860 52),Z7058,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z816,Z3754,(R (R Z7582 u21 21) u85 85),Z816⟩,⟨(R u91 Z1585 91),Z5159,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2377,Z5847,Z2377,Z2377⟩,⟨(R u57 Z2954 57),Z7147,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3219,Z7280,(R (R Z350 u69 69) u72 72)⟩,⟨Z1148,Z4164,Z7758,Z1148⟩,⟨(R u108 Z1855 108),Z5426,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2548,(R (R Z6352 u21 21) u85 85),Z2548,Z2548⟩⟩,⟨⟨(R u68 Z602 68),Z3315,Z7401,(R u68 Z602 68)⟩,⟨Z1354,Z4420,Z1354,Z1354⟩,⟨Z2009,Z5596,Z2009,Z2009⟩,⟨Z2755,Z6562,Z2755,Z2755⟩⟩,⟨⟨Z751,Z3604,(R (R Z7499 u21 21) u85 85),Z751⟩,⟨Z1511,Z4660,Z1511,Z1511⟩,⟨(R u108 Z2262 108),Z5743,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u52 Z2876 52),Z7077,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z896,Z3816,(R (R Z7603 u21 21) u85 85),Z896⟩,⟨Z1628,Z5236,Z1628,Z1628⟩,⟨Z2412,Z5870,Z2412,Z2412⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7179,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3138 121),Z7209,(R u65 Z27 65)⟩,⟨(R Z932 u66 66),Z3868,Z7646,(R Z932 u66 66)⟩,⟨Z1655,Z5294,Z1655,Z1655⟩,⟨Z2443,Z6162,Z2443,Z2443⟩⟩,⟨⟨Z475,Z3266,(R (R Z7321 u21 21) u85 85),Z475⟩,⟨(R u8 Z1204 8),Z4244,Z7796,(R u8 Z1204 8)⟩,⟨(R u101 Z1895 101),Z5516,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2597 52),(R (R Z6412 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z666 u69 69),Z3432,Z7429,(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z4492,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2096 121),Z5639,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2800,Z6626,Z2800,Z2800⟩⟩,⟨⟨Z775,Z3663,Z7536,Z775⟩,⟨Z1536,Z4915,Z1536,Z1536⟩,⟨(R u101 Z2310 101),Z5779,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2917 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3180,Z7229,(R u65 Z127 65)⟩,⟨(R u91 Z982 91),Z3891,Z7676,(R u91 Z982 91)⟩,⟨Z1759,Z5360,Z1759,Z1759⟩,⟨(R u108 Z2467 108),Z6246,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z507 u66 66),Z3282,Z7347,(R Z507 u66 66)⟩,⟨Z1232,Z4308,Z7847,Z1232⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5546,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨(R u52 Z2653 52),Z6454,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z698,Z3470,Z7455,Z698⟩,⟨(R u91 Z1422 91),Z4556,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2155 108),Z5684,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2837,Z7043,Z2837,Z2837⟩⟩,⟨⟨(R u8 Z794 8),Z3718,(R (R Z7567 u21 21) u85 85),(R u8 Z794 8)⟩,⟨(R u27 Z1554 27),Z5043,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2348,Z5813,Z2348,Z2348⟩,⟨(R u121 Z2942 121),Z7131,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3200,Z7257,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨Z1113,Z4112,Z7736,Z1113⟩,⟨Z1818,Z5402,Z1818,Z1818⟩,⟨(R u57 Z2493 57),Z6314,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z560,Z3303,Z7374,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4376,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1973 37),Z5579,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u52 Z2673 52),Z6512,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z716,Z3570,Z7482,Z716⟩,⟨(R Z1498 u85 85),Z4612,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2250 108),Z5728,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u52 Z2864 52),Z7063,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z825 u72 72),Z3758,(R (R Z7587 u21 21) u85 85),(R Z825 u72 72)⟩,⟨(R u91 Z1592 91),Z5188,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2381,Z5851,Z2381,Z2381⟩,⟨(R u121 Z2974 121),Z7160,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3236,Z7286,(R u8 Z363 8)⟩,⟨Z1180,Z4180,Z7766,Z1180⟩,⟨(R u37 Z1873 37),Z5432,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2557 52),Z6364,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3331,Z7408,(R u108 (R u68 Z606 68) 108)⟩,⟨Z1358,Z4436,Z1358,Z1358⟩,⟨(R u8 Z2029 8),Z5601,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2764,Z6570,Z2764,Z2764⟩⟩,⟨⟨Z755,Z3616,Z7506,Z755⟩,⟨Z1515,Z4673,Z1515,Z1515⟩,⟨(R u108 Z2266 108),Z5748,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2887,(R (R Z7082 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z905,Z3821,(R (R Z7610 u21 21) u85 85),Z905⟩,⟨Z1632,Z5245,Z1632,Z1632⟩,⟨Z2418,Z6110,Z2418,Z2418⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7189 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u108 Z3094 108),Z7194,(R u1 Z5 1)⟩,⟨Z910,Z3835,(R (R Z7622 u21 21) u85 85),Z910⟩,⟨Z1642,Z5263,Z1642,Z1642⟩,⟨Z2427,Z6126,Z2427,Z2427⟩⟩,⟨⟨(R u1 Z408 1),Z3246,Z7297,(R u1 Z408 1)⟩,⟨Z1193,Z4204,Z7773,Z1193⟩,⟨(R u37 Z1880 37),Z5452,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2584,Z6371,Z2584,Z2584⟩⟩,⟨⟨Z618,Z3384,(R (R Z7414 u21 21) u85 85),Z618⟩,⟨(R u91 Z1378 91),Z4452,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2054,Z5611,Z2054,Z2054⟩,⟨Z2775,Z6590,Z2775,Z2775⟩⟩,⟨⟨Z761,Z3632,Z7513,Z761⟩,⟨Z1525,Z4692,Z1525,Z1525⟩,⟨(R u108 Z2271 108),Z5757,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2895,Z7087,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3150 121),(R (R Z7215 u21 21) u85 85),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z3878,Z7652,(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5300,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2451,Z6186,Z2451,Z2451⟩⟩,⟨⟨Z484,Z3271,(R (R Z7329 u21 21) u85 85),Z484⟩,⟨Z1212,Z4264,Z7809,Z1212⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5527,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2639,(R (R Z6426 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨Z672,Z3439,Z7438,Z672⟩,⟨(R u27 Z1395 27),Z4512,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2117,Z5649,Z2117,Z2117⟩,⟨Z2805,Z6688,Z2805,Z2805⟩⟩,⟨⟨Z780,Z3689,Z7544,Z780⟩,⟨Z1541,Z4980,Z1541,Z1541⟩,⟨(R u101 Z2320 101),Z5784,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2931 121),Z7110,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3186,Z7236,(R u68 Z187 68)⟩,⟨(R u68 Z1018 68),Z4068,Z7691,(R u68 Z1018 68)⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨(R u108 Z2472 108),Z6264,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u27 Z518 27),Z3292,Z7357,(R u27 Z518 27)⟩,⟨Z1242,Z4332,Z1242,Z1242⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5566,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u52 Z2658 52),Z6470,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z703,Z3495,Z7462,Z703⟩,⟨(R u91 Z1427 91),Z4576,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2170,Z5695,Z2170,Z2170⟩,⟨Z2853,Z7050,Z2853,Z2853⟩⟩,⟨⟨Z804,Z3743,(R (R Z7573 u21 21) u85 85),Z804⟩,⟨(R u27 Z1565 27),Z5104,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2355,Z5837,Z2355,Z2355⟩,⟨(R u57 Z2947 57),Z7137,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3205,Z7264,(R u8 Z309 8)⟩,⟨Z1136,Z4132,Z7743,Z1136⟩,⟨(R (R Z1840 u4 4) u44 44),Z5409,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u121 Z2529 121),Z6331,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3308,Z7391,(R (R Z590 u4 4) u44 44)⟩,⟨Z1329,Z4396,Z1329,Z1329⟩,⟨(R u101 Z1988 101),Z5588,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u101 Z2729 101),Z6534,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z728,Z3579,(R (R Z7490 u21 21) u85 85),Z728⟩,⟨Z1503,Z4632,Z1503,Z1503⟩,⟨(R u108 Z2255 108),Z5736,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2869,(R (R Z7069 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨Z830,Z3793,(R (R Z7594 u21 21) u85 85),Z830⟩,⟨Z1606,Z5205,Z1606,Z1606⟩,⟨Z2401,Z5858,Z2401,Z2401⟩,⟨(R u121 Z2979 121),Z7166,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3106 57),Z7200,(R u1 Z10 1)⟩,⟨Z916,Z3859,(R (R Z7630 u21 21) u85 85),Z916⟩,⟨Z1648,Z5270,Z1648,Z1648⟩,⟨Z2432,Z6138,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z437 65),Z3258,Z7308,(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),Z4220,Z7784,(R Z1197 u85 85)⟩,⟨(R u37 Z1885 37),Z5472,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2588 u116 116),Z6390,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z643,Z3395,(R (R Z7420 u21 21) u85 85),Z643⟩,⟨(R u91 Z1382 91),Z4464,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2061 u72 72),Z5623,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2779,Z6606,Z2779,Z2779⟩⟩,⟨⟨Z766,Z3639,Z7525,Z766⟩,⟨Z1529,Z4708,Z1529,Z1529⟩,⟨(R u108 Z2275 108),Z5772,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2905,(R (R Z7095 u21 21) u85 85),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3161,(R (R Z7219 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),Z3882,Z7658,(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5306,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2460 u44 44),Z6204,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z491,Z3275,Z7335,Z491⟩,⟨(R u8 Z1218 8),Z4280,Z7816,(R u8 Z1218 8)⟩,⟨(R u37 Z1908 37),Z5536,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2645 u116 116),(R (R Z6438 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z678,Z3446,Z7445,Z678⟩,⟨(R u27 Z1399 27),Z4528,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2138 u44 44),Z5658,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2815,Z6708,Z2815,Z2815⟩⟩,⟨⟨Z784,Z3694,Z7555,Z784⟩,⟨Z1545,Z5006,Z1545,Z1545⟩,⟨Z2330,Z5788,Z2330,Z2330⟩,⟨(R u121 Z2935 121),Z7116,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3193,Z7246,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1029 68),Z4084,Z7699,(R u68 Z1029 68)⟩,⟨Z1788,Z5380,Z1788,Z1788⟩,⟨Z2477,(R (R Z6297 u21 21) u85 85),Z2477,Z2477⟩⟩,⟨⟨(R u91 Z546 91),Z3296,Z7364,(R u91 Z546 91)⟩,⟨(R Z1251 u72 72),Z4348,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z1960 37),Z5572,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2662 52),Z6482,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u70 Z708 70),Z3540,Z7467,(R u70 Z708 70)⟩,⟨Z1447,Z4587,Z1447,Z1447⟩,⟨(R Z2195 u44 44),Z5703,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2857,(R (R Z7055 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨Z810,Z3749,(R (R Z7578 u21 21) u85 85),Z810⟩,⟨(R u27 Z1572 27),Z5144,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2371,Z5841,Z2371,Z2371⟩,⟨(R u57 Z2951 57),Z7143,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3209,Z7270,(R (R Z347 u69 69) u72 72)⟩,⟨(R u70 Z1140 70),Z4152,Z7754,(R u70 Z1140 70)⟩,⟨(R u108 Z1849 108),Z5420,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2542 52),Z6342,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u68 Z596 68),Z3312,(R (R Z7398 u21 21) u85 85),(R u68 Z596 68)⟩,⟨Z1347,Z4412,Z1347,Z1347⟩,⟨(R u101 Z1998 101),Z5593,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2740 101),Z6546,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z745,Z3595,(R (R Z7495 u21 21) u85 85),Z745⟩,⟨Z1507,Z4648,Z1507,Z1507⟩,⟨(R u108 Z2259 108),Z5740,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2873,Z7073,Z2873,Z2873⟩⟩,⟨⟨Z883,Z3811,(R (R Z7599 u21 21) u85 85),Z883⟩,⟨Z1625,Z5224,Z1625,Z1625⟩,⟨Z2407,Z5863,Z2407,Z2407⟩,⟨Z2998,(R (R Z7175 u21 21) u85 85),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3132 121),Z7205,(R u1 Z18 1)⟩,⟨Z924,Z3863,Z7640,Z924⟩,⟨Z1652,Z5276,Z1652,Z1652⟩,⟨Z2437,Z6150,Z2437,Z2437⟩⟩,⟨⟨Z459,Z3263,Z7317,Z459⟩,⟨Z1201,Z4232,Z7789,Z1201⟩,⟨(R u101 Z1891 101),Z5510,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2592,(R (R Z6404 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨Z648,Z3417,Z7425,Z648⟩,⟨(R u91 Z1387 91),Z4480,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2067 57),Z5634,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2792,Z6620,Z2792,Z2792⟩⟩,⟨⟨Z772,Z3649,Z7530,Z772⟩,⟨Z1533,Z4724,Z1533,Z1533⟩,⟨(R u37 Z2291 37),Z5776,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2910 u116 116),(R (R Z7099 u21 21) u85 85),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3174,(R (R Z7225 u21 21) u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z977 91),Z3886,Z7665,(R u91 Z977 91)⟩,⟨Z1734,Z5334,Z1734,Z1734⟩,⟨Z2464,Z6240,Z2464,Z2464⟩⟩,⟨⟨Z501,Z3279,Z7341,Z501⟩,⟨Z1228,Z4296,Z7840,Z1228⟩,⟨(R u101 Z1932 101),Z5540,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2650 52),(R (R Z6444 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z687,Z3462,Z7451,Z687⟩,⟨(R u27 Z1403 27),Z4544,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2145 108),Z5668,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2830,(R (R Z7040 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z788 8),Z3713,Z7564,(R u8 Z788 8)⟩,⟨Z1549,Z5020,Z1549,Z1549⟩,⟨Z2342,Z5803,Z2342,Z2342⟩,⟨(R u121 Z2939 121),Z7126,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3197,Z7254,(R u70 Z293 70)⟩,⟨Z1106,Z4100,Z7721,Z1106⟩,⟨Z1814,Z5390,Z1814,Z1814⟩,⟨Z2481,Z6306,Z2481,Z2481⟩⟩,⟨⟨(R u91 Z555 91),Z3300,Z7369,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4364,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1970 37),Z5576,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2666 52),Z6494,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u70 Z712 70),Z3564,Z7478,(R u70 Z712 70)⟩,⟨(R Z1494 u85 85),Z4600,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2203 108),Z5713,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2861,Z7059,Z2861,Z2861⟩⟩,⟨⟨Z819,Z3755,(R (R Z7583 u21 21) u85 85),Z819⟩,⟨(R u91 Z1586 91),Z5172,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2378,Z5848,Z2378,Z2378⟩,⟨(R u57 Z2955 57),Z7149,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3232,Z7281,(R Z352 u69 69)⟩,⟨Z1158,Z4168,Z7760,Z1158⟩,⟨(R u68 Z1857 68),Z5427,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2553 52),Z6358,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z603,Z3316,Z7402,Z603⟩,⟨Z1355,Z4424,Z1355,Z1355⟩,⟨Z2011,Z5597,Z2011,Z2011⟩,⟨Z2758,Z6564,Z2758,Z2758⟩⟩,⟨⟨Z752,Z3613,Z7502,Z752⟩,⟨Z1512,Z4664,Z1512,Z1512⟩,⟨(R u108 Z2263 108),Z5744,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u52 Z2877 52),Z7079,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z898,Z3817,(R (R Z7606 u21 21) u85 85),Z898⟩,⟨Z1629,Z5240,Z1629,Z1629⟩,⟨Z2414,Z5871,Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7180,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3142 121),Z7210,(R u65 Z31 65)⟩,⟨(R Z933 u66 66),Z3873,Z7647,(R Z933 u66 66)⟩,⟨Z1656,Z5295,Z1656,Z1656⟩,⟨Z2444,Z6166,Z2444,Z2444⟩⟩,⟨⟨Z478,Z3267,(R (R Z7322 u21 21) u85 85),Z478⟩,⟨Z1206,Z4248,Z7803,Z1206⟩,⟨(R u101 Z1896 101),Z5518,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2598 52),(R (R Z6414 u21 21) u85 85),(R u52 Z2598 52),(R u52 Z2598 52)⟩⟩,⟨⟨(R Z668 u69 69),Z3433,Z7431,(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z4496,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2100 121),Z5641,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2801,Z6662,Z2801,Z2801⟩⟩,⟨⟨Z776,Z3665,Z7538,Z776⟩,⟨Z1537,Z4930,Z1537,Z1537⟩,⟨(R u101 Z2311 101),Z5780,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2918 57),(R (R Z7105 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3181,Z7230,(R u65 Z129 65)⟩,⟨Z985,Z4052,Z7679,Z985⟩,⟨(R Z1760 u66 66),Z5367,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u108 Z2468 108),Z6248,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z509 u66 66),Z3283,Z7351,(R Z509 u66 66)⟩,⟨Z1234,Z4312,Z7848,Z1234⟩,⟨(R u101 Z1936 101),Z5548,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u52 Z2654 52),Z6456,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u70 Z699 70),Z3475,Z7456,(R u70 Z699 70)⟩,⟨(R u91 Z1423 91),Z4560,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2156 108),Z5685,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2839,Z7044,Z2839,Z2839⟩⟩,⟨⟨(R u8 Z795 8),Z3719,(R (R Z7568 u21 21) u85 85),(R u8 Z795 8)⟩,⟨(R u27 Z1558 27),Z5052,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2350,Z5814,Z2350,Z2350⟩,⟨(R u121 Z2943 121),Z7132,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3201,Z7259,(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨Z1132,Z4116,Z7738,Z1132⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨(R u121 Z2516 121),Z6316,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z565,Z3304,Z7375,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4380,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1974 37),Z5580,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2700,Z6514,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z717 70),Z3572,Z7486,(R u70 Z717 70)⟩,⟨(R Z1499 u85 85),Z4616,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2251 108),Z5730,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u52 Z2865 52),Z7065,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z826,Z3760,(R (R Z7588 u21 21) u85 85),Z826⟩,⟨(R u91 Z1596 91),Z5189,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2382,Z5852,Z2382,Z2382⟩,⟨(R u121 Z2975 121),Z7161,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3239,Z7290,(R u8 Z373 8)⟩,⟨Z1181,Z4184,Z7767,Z1181⟩,⟨(R u37 Z1875 37),Z5437,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2560,Z6366,Z2560,Z2560⟩⟩,⟨⟨(R u108 Z607 108),Z3337,Z7409,(R u108 Z607 108)⟩,⟨(R u27 Z1363 27),Z4440,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u8 Z2030 8),Z5602,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2766,Z6572,Z2766,Z2766⟩⟩,⟨⟨Z757,Z3617,Z7507,Z757⟩,⟨Z1516,Z4676,Z1516,Z1516⟩,⟨(R u108 Z2267 108),Z5749,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2888,Z7083,Z2888,Z2888⟩⟩,⟨⟨Z906,Z3823,(R (R Z7611 u21 21) u85 85),Z906⟩,⟨Z1635,Z5255,Z1635,Z1635⟩,⟨Z2421,Z6114,Z2421,Z2421⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7190,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u108 Z3097 108),Z7196,(R u1 Z6 1)⟩,⟨Z911,Z3841,(R (R Z7624 u21 21) u85 85),Z911⟩,⟨Z1644,Z5264,Z1644,Z1644⟩,⟨Z2429,Z6128,Z2429,Z2429⟩⟩,⟨⟨(R u1 Z411 1),Z3247,Z7298,(R u1 Z411 1)⟩,⟨Z1194,Z4208,Z7774,Z1194⟩,⟨(R u37 Z1881 37),Z5458,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2585,Z6372,Z2585,Z2585⟩⟩,⟨⟨Z621,Z3385,(R (R Z7415 u21 21) u85 85),Z621⟩,⟨(R u91 Z1379 91),Z4456,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2058,Z5613,Z2058,Z2058⟩,⟨Z2776,Z6592,Z2776,Z2776⟩⟩,⟨⟨Z763,Z3633,Z7516,Z763⟩,⟨Z1526,Z4696,Z1526,Z1526⟩,⟨(R u108 Z2272 108),Z5760,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2899,Z7089,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3155,(R (R Z7216 u21 21) u85 85),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z3879,Z7654,(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5301,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2455,Z6190,Z2455,Z2455⟩⟩,⟨⟨Z485,Z3272,(R (R Z7330 u21 21) u85 85),Z485⟩,⟨(R u8 Z1213 8),Z4268,Z7810,(R u8 Z1213 8)⟩,⟨Z1905,Z5529,Z1905,Z1905⟩,⟨(R Z2641 u116 116),(R (R Z6428 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z674,Z3441,Z7441,Z674⟩,⟨(R u27 Z1396 27),Z4516,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2122,Z5652,Z2122,Z2122⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨Z781,Z3690,Z7545,Z781⟩,⟨Z1542,Z4988,Z1542,Z1542⟩,⟨(R u101 Z2322 101),Z5785,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2932 121),Z7112,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3187,Z7238,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),Z4072,Z7695,(R u68 Z1021 68)⟩,⟨Z1770,Z5377,Z1770,Z1770⟩,⟨(R u108 Z2473 108),Z6270,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u27 Z522 27),Z3293,Z7359,(R u27 Z522 27)⟩,⟨Z1245,Z4336,Z1245,Z1245⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5567,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R u52 Z2659 52),Z6472,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u70 Z705 70),Z3496,Z7463,(R u70 Z705 70)⟩,⟨(R u91 Z1428 91),Z4580,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2181,Z5696,Z2181,Z2181⟩,⟨Z2854,Z7051,Z2854,Z2854⟩⟩,⟨⟨Z806,Z3745,(R (R Z7575 u21 21) u85 85),Z806⟩,⟨(R u27 Z1566 27),Z5113,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2359,Z5838,Z2359,Z2359⟩,⟨(R u57 Z2948 57),Z7139,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z326,Z3206,Z7266,Z326⟩,⟨(R u70 Z1137 70),Z4136,Z7745,(R u70 Z1137 70)⟩,⟨Z1845,Z5410,Z1845,Z1845⟩,⟨(R u121 Z2532 121),Z6332,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3309,Z7395,(R (R Z591 u4 4) u44 44)⟩,⟨Z1330,Z4400,Z1330,Z1330⟩,⟨(R u101 Z1995 101),Z5589,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2732 101),Z6536,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z733,Z3589,(R (R Z7491 u21 21) u85 85),Z733⟩,⟨Z1504,Z4636,Z1504,Z1504⟩,⟨(R u108 Z2256 108),Z5737,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u52 Z2870 52),Z7070,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u65 Z859 65),Z3795,(R (R Z7595 u21 21) u85 85),(R u65 Z859 65)⟩,⟨Z1620,Z5207,Z1620,Z1620⟩,⟨Z2403,Z5860,Z2403,Z2403⟩,⟨(R u121 Z2980 121),Z7170,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3110 57),Z7201,(R u1 Z11 1)⟩,⟨Z918,Z3860,(R (R Z7631 u21 21) u85 85),Z918⟩,⟨Z1649,Z5271,Z1649,Z1649⟩,⟨Z2433,Z6140,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z443 65),Z3259,Z7310,(R u65 Z443 65)⟩,⟨(R Z1198 u85 85),Z4225,Z7785,(R Z1198 u85 85)⟩,⟨(R u37 Z1888 37),Z5492,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R Z2589 u116 116),Z6392,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z644,Z3412,(R (R Z7421 u21 21) u85 85),Z644⟩,⟨(R u91 Z1383 91),Z4468,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2062 u72 72),Z5629,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2783,Z6608,Z2783,Z2783⟩⟩,⟨⟨Z768,Z3642,Z7526,Z768⟩,⟨Z1530,Z4712,Z1530,Z1530⟩,⟨Z2276,Z5773,Z2276,Z2276⟩,⟨(R Z2906 u116 116),(R (R Z7096 u21 21) u85 85),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3169,(R (R Z7221 u21 21) u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z970 91),Z3883,Z7661,(R u91 Z970 91)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨(R Z2461 u44 44),Z6222,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z492,Z3276,Z7337,Z492⟩,⟨(R u8 Z1220 8),Z4284,Z7834,(R u8 Z1220 8)⟩,⟨(R u37 Z1910 37),Z5537,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2646,(R (R Z6440 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z681,Z3447,Z7447,Z681⟩,⟨(R u27 Z1400 27),Z4532,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2140 u44 44),Z5659,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2824,Z7037,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z785 8),Z3696,Z7556,(R u8 Z785 8)⟩,⟨Z1546,Z5010,Z1546,Z1546⟩,⟨Z2335,Z5796,Z2335,Z2335⟩,⟨(R u121 Z2936 121),Z7118,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3194,Z7249,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z4088,Z7700,(R u68 Z1032 68)⟩,⟨Z1789,Z5381,Z1789,Z1789⟩,⟨(R u108 Z2478 108),(R (R Z6298 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u91 Z548 91),Z3297,Z7365,(R u91 Z548 91)⟩,⟨(R Z1252 u72 72),Z4352,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1961 37),Z5573,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u52 Z2663 52),Z6484,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z709,Z3546,Z7474,Z709⟩,⟨(R Z1469 u21 21),Z4588,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2197 108),Z5706,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2858,Z7056,Z2858,Z2858⟩⟩,⟨⟨Z813,Z3750,(R (R Z7579 u21 21) u85 85),Z813⟩,⟨(R u91 Z1580 91),Z5146,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2374,Z5842,Z2374,Z2374⟩,⟨(R u57 Z2952 57),Z7144,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3210,Z7271,(R (R Z348 u69 69) u72 72)⟩,⟨(R u70 Z1141 70),Z4156,Z7756,(R u70 Z1141 70)⟩,⟨(R u68 Z1851 68),Z5421,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2544 52),Z6346,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u108 Z598 108),Z3313,Z7399,(R u108 Z598 108)⟩,⟨Z1350,Z4415,Z1350,Z1350⟩,⟨(R u101 Z1999 101),Z5594,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2748 u85 85),Z6558,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z747,Z3596,(R (R Z7496 u21 21) u85 85),Z747⟩,⟨Z1509,Z4652,Z1509,Z1509⟩,⟨(R u108 Z2260 108),Z5741,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2874,Z7074,Z2874,Z2874⟩⟩,⟨⟨Z885,Z3813,(R (R Z7600 u21 21) u85 85),Z885⟩,⟨Z1626,Z5228,Z1626,Z1626⟩,⟨Z2408,Z5865,Z2408,Z2408⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7176,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3136 121),Z7206,(R u65 Z25 65)⟩,⟨Z927,Z3864,Z7643,Z927⟩,⟨Z1653,Z5279,Z1653,Z1653⟩,⟨Z2438,Z6158,Z2438,Z2438⟩⟩,⟨⟨Z471,Z3264,Z7319,Z471⟩,⟨Z1202,Z4236,Z7794,Z1202⟩,⟨(R u101 Z1892 101),Z5511,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2593 u116 116),(R (R Z6406 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z656,Z3418,Z7426,Z656⟩,⟨(R u91 Z1388 91),Z4484,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2070 57),Z5635,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2794,Z6622,Z2794,Z2794⟩⟩,⟨⟨Z773,Z3656,Z7531,Z773⟩,⟨Z1534,Z4728,Z1534,Z1534⟩,⟨(R u101 Z2304 101),Z5777,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2911 u116 116),(R (R Z7101 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3178,(R (R Z7226 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u91 Z979 91),Z3887,Z7673,(R u91 Z979 91)⟩,⟨Z1735,Z5335,Z1735,Z1735⟩,⟨Z2465,(R (R Z6242 u21 21) u85 85),Z2465,Z2465⟩⟩,⟨⟨Z504,Z3280,Z7343,Z504⟩,⟨Z1229,Z4300,Z7842,Z1229⟩,⟨(R u101 Z1933 101),Z5544,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2651 52),(R (R Z6446 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z690,Z3463,Z7452,Z690⟩,⟨(R u27 Z1404 27),Z4548,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2147 108),Z5670,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2831,Z7041,Z2831,Z2831⟩⟩,⟨⟨Z789,Z3715,Z7565,Z789⟩,⟨Z1551,Z5040,Z1551,Z1551⟩,⟨Z2345,Z5805,Z2345,Z2345⟩,⟨(R u121 Z2940 121),Z7128,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3198,Z7255,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨Z1108,Z4104,Z7733,Z1108⟩,⟨Z1815,Z5395,Z1815,Z1815⟩,⟨Z2485,Z6310,Z2485,Z2485⟩⟩,⟨⟨(R u91 Z557 91),Z3301,Z7371,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4368,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1971 37),Z5577,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u52 Z2667 52),Z6498,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u70 Z714 70),Z3566,Z7480,(R u70 Z714 70)⟩,⟨(R Z1495 u85 85),Z4604,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2205 108),Z5715,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2862,Z7060,Z2862,Z2862⟩⟩,⟨⟨Z822,Z3756,(R (R Z7585 u21 21) u85 85),Z822⟩,⟨(R u91 Z1590 91),Z5179,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2379,Z5849,Z2379,Z2379⟩,⟨(R u57 Z2956 57),Z7150,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3233,Z7284,(R u8 Z361 8)⟩,⟨(R Z1170 u21 21),Z4172,Z7761,(R Z1170 u21 21)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5428,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2554 52),Z6362,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u108 Z604 108),Z3317,Z7403,(R u108 Z604 108)⟩,⟨Z1356,Z4428,Z1356,Z1356⟩,⟨(R u8 Z2020 8),Z5598,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2760,Z6566,Z2760,Z2760⟩⟩,⟨⟨Z753,Z3614,Z7503,Z753⟩,⟨Z1513,Z4668,Z1513,Z1513⟩,⟨(R u108 Z2264 108),Z5745,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u52 Z2878 52),Z7080,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z901,Z3818,(R (R Z7607 u21 21) u85 85),Z901⟩,⟨Z1630,Z5241,Z1630,Z1630⟩,⟨Z2415,Z5872,Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7185,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3143 121),Z7212,(R u65 Z32 65)⟩,⟨(R Z934 u66 66),Z3874,Z7649,(R Z934 u66 66)⟩,⟨Z1657,Z5296,Z1657,Z1657⟩,⟨Z2445,Z6178,Z2445,Z2445⟩⟩,⟨⟨Z480,Z3268,(R (R Z7324 u21 21) u85 85),Z480⟩,⟨(R u8 Z1207 8),Z4252,Z7805,(R u8 Z1207 8)⟩,⟨(R u101 Z1898 101),Z5519,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2600 52),(R (R Z6416 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z669 u69 69),Z3434,Z7432,(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z4500,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2106 121),Z5645,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2802,Z6664,Z2802,Z2802⟩⟩,⟨⟨Z777,Z3666,Z7540,Z777⟩,⟨Z1538,Z4931,Z1538,Z1538⟩,⟨(R u101 Z2313 101),Z5781,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2924 57),(R (R Z7106 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3182,Z7232,(R u65 Z130 65)⟩,⟨Z989,Z4056,Z7680,Z989⟩,⟨(R Z1761 u66 66),Z5368,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2469,Z6250,Z2469,Z2469⟩⟩,⟨⟨(R Z510 u66 66),Z3284,Z7353,(R Z510 u66 66)⟩,⟨Z1236,Z4316,Z7852,Z1236⟩,⟨(R u101 Z1937 101),Z5549,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u52 Z2655 52),Z6458,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z700,Z3489,Z7458,Z700⟩,⟨(R u91 Z1424 91),Z4564,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2157 108),Z5690,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2841,Z7045,Z2841,Z2841⟩⟩,⟨⟨Z796,Z3722,(R (R Z7569 u21 21) u85 85),Z796⟩,⟨(R u27 Z1559 27),Z5053,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2351,Z5820,Z2351,Z2351⟩,⟨(R u121 Z2944 121),Z7134,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3202,Z7260,(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u70 Z1133 70),Z4120,Z7739,(R u70 Z1133 70)⟩,⟨(R u52 Z1821 52),Z5404,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2519 121),Z6318,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3305,Z7376,(R (R Z587 u4 4) u44 44)⟩,⟨Z1307,Z4384,Z1307,Z1307⟩,⟨(R u101 Z1985 101),Z5582,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2703 37),Z6522,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z720,Z3574,Z7487,Z720⟩,⟨Z1500,Z4620,Z1500,Z1500⟩,⟨(R u108 Z2252 108),Z5732,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u52 Z2866 52),Z7066,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z827 u72 72),Z3762,(R (R Z7589 u21 21) u85 85),(R Z827 u72 72)⟩,⟨(R u91 Z1597 91),Z5201,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2388,Z5853,Z2388,Z2388⟩,⟨(R u121 Z2976 121),Z7162,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u8 (R Z377 u6 6) 8),Z3240,Z7291,(R u8 (R Z377 u6 6) 8)⟩,⟨Z1182,Z4188,Z7768,Z1182⟩,⟨(R u37 Z1876 37),Z5441,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2573,Z6368,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z608 68),Z3339,(R (R Z7411 u21 21) u85 85),(R u68 Z608 68)⟩,⟨(R u27 Z1365 27),Z4444,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u8 Z2031 8),Z5603,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2768,Z6578,Z2768,Z2768⟩⟩,⟨⟨Z758,Z3618,Z7509,Z758⟩,⟨Z1518,Z4680,Z1518,Z1518⟩,⟨(R u108 Z2268 108),Z5750,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2889,Z7084,Z2889,Z2889⟩⟩,⟨⟨Z907,Z3824,(R (R Z7618 u21 21) u85 85),Z907⟩,⟨Z1636,Z5256,Z1636,Z1636⟩,⟨Z2424,(R (R Z6118 u21 21) u85 85),Z2424,Z2424⟩,⟨Z3052,Z7191,Z3052,Z3052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42323 ok42323)
