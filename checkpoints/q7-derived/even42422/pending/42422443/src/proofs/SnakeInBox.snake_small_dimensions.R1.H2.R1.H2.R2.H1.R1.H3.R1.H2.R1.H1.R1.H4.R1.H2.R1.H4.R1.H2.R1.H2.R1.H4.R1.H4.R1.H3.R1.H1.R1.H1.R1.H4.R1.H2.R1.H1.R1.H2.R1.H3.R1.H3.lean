import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s39842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 11879653513) (lf 9371954882630858309662) (lf 11879653513) (lf 11879653513)) (node (lf 5436416069) (lf 1062971569863491678) (lf 5436416069) (lf 5436416069)) (node (lf 132507057823917) (lf 1062937480238071840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751766673) (lf 1135039060378615872) (lf 106114751766673) (lf 106114751766673)) (node (lf 134705007206597) (lf 8191237149027105013768) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980582645) (lf 8707854102468317904964) (lf 16980582645) (lf 16980582645))) (node (node (lf 102814874558611) (lf 864783497096069160) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107355) (lf 98417029251104) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 990899679557025860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664395965)) (node (node (lf 35736342749209) (lf 1080973871932833816) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 882803943993278496) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 1062971565098647566) (lf 15101304993) (lf 15101304993)) (lf 3326211))) (node (node (node (lf 565253) (lf 3260747) (lf 565253) (lf 565253)) (node (lf 11879686285) (lf 1080962878158569516) (lf 11879686285) (lf 11879686285)) (node (lf 1794253) (lf 1152998479548645384) (lf 1794253) (lf 1794253)) (node (lf 13503516619794991923246) (lf 8707709976285125509168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 131952938606636) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1144046261780856928) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8781713103371979554824) (lf 16711868629) (lf 16711868629)) (node (lf 2089207) (lf 8707863122861712195676) (lf 2089207) (lf 2089207))) (node (node (lf 6241361947) (lf 131953073455150) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 120955675271260) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 1153043559793819742) (lf 69825498701915) (lf 69825498701915)) (lf 141304358887615)) (node (node (lf 88521223381137) (lf 7084324429206577840156) (lf 88521223381137) (lf 88521223381137)) (node (lf 96718788228421268288241696) (lf 882802288551682096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369789637) (lf 792718202181648410) (lf 15369789637) (lf 15369789637)) (lf 3178773))) (node (node (node (lf 1237127) (lf 3244381) (lf 1237127) (lf 1237127)) (node (lf 15906218125) (lf 1144046258291195948) (lf 15906218125) (lf 15906218125)) (node (lf 5436465167) (lf 693629114774667272) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363505) (lf 9445723854422925869104) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838725143) (lf 711652313672171544) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 806229004821676040) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227720) (lf 882790198755754010) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980598971)) (node (node (lf 846764701413228684) (lf 1144019868133081152) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187741) (lf 135801497583630) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025195679) (lf 990879885126008846) (lf 123710025195679) (lf 123710025195679)) (lf 70926889590881)) (node (node (lf 1306097771362959395) (lf 9298023790048298139676) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 9445602264933595545776) (lf 1153057306105086000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8120999977) (lf 8781532969282489057306) (lf 8120999977) (lf 8120999977)) (lf 3440927))) (node (node (node (lf 7379454313395251101828) (lf 3260781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 1135039059573309492) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7231916385199915925512) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 1153024867290447932) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598984) (lf 131951865495580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 990890333439754248) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 846773496364630064) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672121417788)) (node (node (lf 88521357615255) (lf 1144037460319125600) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697948) (lf 140749501890574) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 1071960072789655566) (lf 53332689952801) (lf 53332689952801)) (lf 141304224751809)) (node (node (lf 3154436131) (lf 9372062967922403770396) (lf 3154436131) (lf 3154436131)) (node (lf 1026937276964864197) (lf 1062957276212330564) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925347) (lf 8707655924293503942688) (lf 1925347) (lf 1925347)) (lf 3391797)))) (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 12550791341) (lf 1080962877890134056) (lf 12550791341) (lf 12550791341)) (node (lf 1477224663142137864) (lf 1153051258992459884) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104127590605) (lf 8707854082677108604960) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7084346957107568115856) (lf 1080989268317077576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1540295950055694358) (lf 990866690986868744) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 16980549861) (lf 8781650085962545086532) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073901723) (lf 1116985076229275688) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 103366106644540) (lf 16845889723) (lf 16845889723)) (node (lf 121510733455517) (lf 1153029266142658628) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345000124)) (node (node (lf 10625756950164884652056) (lf 6641539521041959993372) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 990890335050367008) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 1153051255569743886) (lf 1859683) (lf 1859683)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3211601) (lf 1155205) (lf 1155205)) (node (lf 1941677) (lf 8265006130714777223212) (lf 1941677) (lf 1941677)) (node (lf 1925339) (lf 846751500762988552) (lf 1925339) (lf 1925339)) (node (lf 132507192058031) (lf 8191237171017337569328) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3557007385) (lf 1008916274136809539) (lf 3557007385) (lf 3557007385)) (node (lf 16443220149) (lf 1080990369707769956) (lf 16443220149) (lf 16443220149)) (node (lf 15101255833) (lf 96766418878478) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 8781713150650979549278) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384602653) (lf 131953476108340) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 129754385711212) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 792718200033984526) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106334)) (node (node (lf 123705863938193) (lf 9297933718055750565916) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744829) (lf 96765009854512) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443547845) (lf 8781442897289941483546) (lf 16443547845) (lf 16443547845)) (lf 3326229))) (node (node (node (lf 9740061028098481635332) (lf 3162463) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637904994319) (lf 1117024660661141550) (lf 34637904994319) (lf 34637904994319)) (node (lf 1827023) (lf 8781343808202534502408) (lf 1827023) (lf 1827023)) (node (lf 1153054011731837104) (lf 8781713125362212110384) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429659287) (lf 131951597060120) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1112485874110955528) (lf 2023591) (lf 2023591)) (node (lf 1117015867253129368) (lf 1062934183850901530) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16846119099)) (node (node (lf 990895282651873420) (lf 1117002668415320136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021037) (lf 135802839924750) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 846773490995822606) (lf 140202699579551) (lf 140202699579551)) (lf 14167680482238421467232)) (node (node (lf 12148088965) (lf 9298113862040845713436) (lf 12148088965) (lf 12148088965)) (node (lf 9445602263833815416992) (lf 135802303152188) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1621361843262521384) (lf 1071941381092147226) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3277089))) (node (node (node (lf 122891) (lf 3211631) (lf 122891) (lf 122891)) (node (lf 35737416605737) (lf 1080987068354265146) (lf 35737416605737) (lf 35737416605737)) (node (lf 981902380739747986) (lf 8707655911099364409352) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056403) (lf 9445723861019995635772) (lf 2056403) (lf 2056403))) (node (node (lf 101715631349897) (lf 756691608480841758) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 1062947927477813256) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 999895883695505456) (lf 14698569883) (lf 14698569883)) (lf 141304224768189)) (node (node (lf 122608365609119) (lf 138554572406908) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 806241100657721370) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 999906875724562446) (lf 70925010313249) (lf 70925010313249)) (lf 141303956250817)) (node (node (lf 11745419399) (lf 1080958479172468766) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276964839556) (lf 135804450734160) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 59930565189677) (lf 846764696245076000) (lf 59930565189677) (lf 59930565189677)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124076) (lf 1080981569588084776) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490495625) (lf 792710509358350344) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167084) (lf 8781650066171335786528) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97317584773257) (lf 3539327) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827363070096) (lf 1144046260170244168) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038103) (lf 1152996279988125704) (lf 14967038103) (lf 14967038103)) (node (lf 16443547829) (lf 999920069864292432) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952629915) (lf 864785696119324716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 107761535737924) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 130851279847504) (lf 139103053652125) (lf 139103053652125)) (lf 2089087)) (node (node (lf 88521357631633) (lf 8264852999531353325596) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862583841) (lf 1112511164489383968) (lf 70922862583841) (lf 70922862583841)) (node (lf 15772475619) (lf 7231844337501482516506) (lf 15772475619) (lf 15772475619)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 9150485875051465343020) (lf 12685025453) (lf 12685025453)) (node (lf 13758931085) (lf 999873890375286792) (lf 13758931085) (lf 13758931085)) (node (lf 131407411994799) (lf 990888681219424304) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182836931263069306884) (lf 131956428505099) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515699) (lf 1135039062928752742) (lf 1515699) (lf 1515699)) (node (lf 16711950549) (lf 120955675049998) (lf 16711950549) (lf 16711950549)) (lf 8523849851)) (node (node (lf 121506840682651) (lf 1008908580776837178) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311901) (lf 140749501988992) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 999883785980035086) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 123708011454617) (lf 7379508363183486566428) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728441) (lf 999897535378866224) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 8117414153830718210074) (lf 16040911015) (lf 16040911015)) (lf 3490073))) (node (node (node (lf 9740205152083657170948) (lf 3342687) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702695) (lf 9297996781644673400884) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076936) (lf 7231844327605877866504) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958547) (lf 8191237177614407335996) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 774704907478728732) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 882803942382665736) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 846764700271607840) (lf 6241869851) (lf 6241869851)) (lf 70926889492573)) (node (node (lf 52229017165851) (lf 131955623592020) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 135804450734094) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 999895880608120846) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304359002361)) (node (node (lf 15369347205) (lf 1080987066340999196) (lf 15369347205) (lf 15369347205)) (node (lf 1613893) (lf 1112518862949941308) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 8781641055673546145818) (lf 8255299691) (lf 8255299691)) (lf 3457315))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369129474381414440) (lf 8265042170506912530496) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852499029) (lf 846751502105542664) (lf 7852499029) (lf 7852499029)) (node (lf 1728691) (lf 8781713131959281877052) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278472) (lf 864777999537930270) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1152996279988445192) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057755) (lf 882808890453426236) (lf 68725987057755) (lf 68725987057755)) (lf 141304224719085)) (node (node (lf 999887088878043286) (lf 1144052853481914492) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228341791) (lf 98416626106394) (lf 4228341791) (lf 4228341791)) (node (lf 12987084341976316379168) (lf 120952453726222) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9482770506747171700928)) (node (node (lf 26940786663433) (lf 8265006123018195828766) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503909065) (lf 135805524607056) (lf 15503909065) (lf 15503909065)) (node (lf 1639370194860933164) (lf 9445579730438756728864) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359035)))) (node (node (node (node (lf 9798992004) (lf 3490121) (lf 9798992004) (lf 9798992004)) (node (lf 59927477755949) (lf 1117024660258488360) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 990868892963012616) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 7231970450385677025328) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96767761850504) (lf 16107307019) (lf 96767761850504) (lf 96767761850504)) (node (lf 417811) (lf 1117024663345496150) (lf 417811) (lf 417811)) (node (lf 14430134423) (lf 9445723832432693313544) (lf 14430134423) (lf 14430134423)) (node (lf 1040503) (lf 1062971565098647632) (lf 1040503) (lf 1040503))) (node (node (lf 2214830107) (lf 1135001673762045996) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311931) (lf 9396215888) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 1071977666989375580) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 115457138711704186634616894)) (node (node (lf 123705863954585) (lf 8264898035527627112476) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 1153019921635999776) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162520133) (lf 8707583863400931000346) (lf 59930162520133) (lf 59930162520133)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 9298167914032467279916) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062970472097415308) (lf 5903651732698609958920) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762365821102) (lf 1153018270220681264) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981059645553180676) (lf 139654083887115) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023609) (lf 1144052859924365436) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 140746884644878) (lf 16711852185) (lf 16711852185)) (lf 8523833403)) (node (node (lf 103914654638221) (lf 1008911879311720512) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 98417028366350) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424395685918) (lf 792721498568917006) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841345)) (node (node (lf 8265006124671624773784) (lf 9297996768450533867548) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115288670369) (lf 1062946277069520944) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016393) (lf 882790194729222170) (lf 8121016393) (lf 8121016393)) (lf 3244315))) (node (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458762415) (lf 8265105214304626065460) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 8707583853505326350344) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 990895278289190972) (lf 2056437) (lf 2056437))) (node (node (lf 1677910025) (lf 864776900026302492) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 98415418146824) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 999887087602483232) (lf 8255135771) (lf 8255135771)) (lf 68727329366077)) (node (node (lf 34636696870927) (lf 1144031962760986710) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 129750358917134) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051153) (lf 882808885621522446) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969537)) (node (node (lf 125355869667460) (lf 1080990364875931676) (lf 125355869667460) (lf 125355869667460)) (node (lf 97926681115941660810297348) (lf 135802840023108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941739) (lf 7231916398394055458848) (lf 1941739) (lf 1941739)) (lf 3211569))) (node (node (node (lf 918820095555379332) (lf 3375481) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751783057) (lf 9150593972437638709312) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330785989) (lf 8781496930589865377800) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 1062957271447371844) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897477251082) (lf 131951999713310) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665754) (lf 9396215822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1062952875548573756) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653501)) (node (node (lf 999903581552459926) (lf 6346391613663047041048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 1062947928685772826) (lf 12953575611) (lf 12953575611)) (node (lf 17248821471) (lf 140746078945294) (lf 17248821471) (lf 17248821471)) (lf 9482761497348356702400)) (node (node (lf 11879653543) (lf 9298113863140357341214) (lf 11879653543) (lf 11879653543)) (node (lf 126457663258758) (lf 999920069864292403) (lf 126457663258758) (lf 126457663258758)) (node (lf 139104396091627) (lf 8707745996286051516448) (lf 139104396091627) (lf 139104396091627)) (lf 3277117))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 12416524425) (lf 1144046257351671838) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 1112518865231642718) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091597) (lf 1071944679627030560) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607917) (lf 1144046259633373248) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364932) (lf 8707745983091911983112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 8781641078763290329156) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407060603027) (lf 900812294115098664) (lf 120407060603027) (lf 120407060603027)) (node (lf 16845873339) (lf 135800424595488) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 999906878811783236) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104127525053)) (node (node (lf 53328528793625) (lf 1080987066072563736) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 1112496870838009888) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474209) (lf 1071978764487606286) (lf 141302345474209) (lf 141302345474209)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 9297969755648862617644) (lf 15906250925) (lf 15906250925)) (node (lf 1925325) (lf 693629111150690312) (lf 1925325) (lf 1925325)) (node (lf 13503584176538449985582) (lf 9445579739234849751088) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161207443) (lf 900825483422752832) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136882) (lf 9298276029010826690656) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430150809) (lf 9445804897225986129928) (lf 14430150809) (lf 14430150809)) (node (lf 2023655) (lf 8781650099156684619868) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 864790094165835828) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 122055186694195) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034719) (lf 1071986463082397804) (lf 53332690034719) (lf 53332690034719)) (lf 140204578824415)) (node (node (lf 106113677893785) (lf 7822194192156302082076) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 882803945067020336) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081079493) (lf 8117360110635189665818) (lf 134706081079493) (lf 134706081079493)) (lf 3195157))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (node (lf 130304812884109) (lf 1080969475362652206) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449862223) (lf 8117261021547782684680) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 8707863098672456384560) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 810731505474502680) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1112473779482869768) (lf 1564823) (lf 1564823)) (node (lf 1008923978503880856) (lf 84671791235098) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114816747)) (node (node (lf 990879889489084556) (lf 954873081829687368) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139101174472891) (lf 107756703342606) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862863) (lf 999887084514967566) (lf 140202833862863) (lf 140202833862863)) (lf 70926889590849)) (node (node (lf 12148121769) (lf 8265042150715703230492) (lf 12148121769) (lf 12148121769)) (node (lf 9445602264933595545760) (lf 103359462211635) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778593321) (lf 990876586591518746) (lf 6778593321) (lf 6778593321)) (lf 3490079))) (node (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 1144046258828066868) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 792708306576998408) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8191345264005464424508) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 1116978479159509020) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 990866692798906376) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 882802293383659568) (lf 14967070931) (lf 14967070931)) (lf 114852675792886373586534460)) (node (node (lf 105014166282395) (lf 131956697333860) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 140754065293326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 1153024867290284046) (lf 70925010329633) (lf 70925010329633)) (lf 141304224686305)) (node (node (lf 11745435815) (lf 7084324430306089467934) (lf 11745435815) (lf 11745435815)) (node (lf 954875284611965060) (lf 1112518863486812228) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2056427) (lf 8781442900588476366880) (lf 2056427) (lf 2056427)) (lf 3522869)))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 15772115117) (lf 1080969474959999016) (lf 15772115117) (lf 15772115117)) (node (lf 1646789) (lf 76974940864520) (lf 1646789) (lf 1646789)) (node (lf 139104127590573) (lf 8781641058972081029152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497320616) (lf 1080990367828721736) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038163) (lf 999873890375827464) (lf 14967038163) (lf 14967038163)) (node (lf 16980549845) (lf 9445732872617296904260) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073868947) (lf 1134999474738790440) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001528610971) (lf 135802303643708) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053766813) (lf 120955675050064) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513899808129212)) (node (node (lf 10625756967207516225564) (lf 6862900449926877265948) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 1112510064977739808) (lf 17114325151) (lf 17114325151)) (node (lf 6778806307) (lf 1153052355081388046) (lf 6778806307) (lf 6778806307)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 12684992653) (lf 1080969475228434476) (lf 12684992653) (lf 12684992653)) (node (lf 128657491869900) (lf 882780298318823432) (lf 128657491869900) (lf 128657491869900)) (node (lf 140203907735727) (lf 8707746005082144538672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704491033) (lf 131954817695755) (lf 5704491033) (lf 5704491033)) (node (lf 1098981675520925874) (lf 1117024664285020260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868617) (lf 103363488743438) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 9445795937305731367006) (lf 17249018041) (lf 17249018041))) (node (node (lf 6241624093) (lf 1135006071808557108) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 135805524869228) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451415) (lf 882790193923571726) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099734106302)) (node (node (lf 123708011454621) (lf 9371720694350722990108) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 135801497845808) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260036) (lf 9445525683944693301274) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375385))) (node (node (node (lf 9740205143286557491204) (lf 3211615) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 1144046258425413678) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958095) (lf 9445426594857286320136) (lf 1958095) (lf 1958095)) (node (lf 140753663541424) (lf 9445804919216218685488) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10671546515) (lf 1134990678645768216) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 846751500763291656) (lf 2023575) (lf 2023575)) (node (lf 1117015867118911640) (lf 1071941383105658906) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9372081034554964132026)) (node (node (lf 990895282853224588) (lf 1135017066924834888) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139100906021021) (lf 12013142030) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 882802288551657486) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14167680482238421270592)) (node (node (lf 15369412777) (lf 8265105201110486532124) (lf 15369412777) (lf 15369412777)) (node (lf 565315) (lf 1062952873400696883) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 1153006175592775706) (lf 1925227) (lf 1925227)) (lf 3293473))) (node (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 1369121227842879528) (lf 1080989267377553466) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 8707863105269526151228) (lf 2056371) (lf 2056371))) (node (node (lf 10805780617) (lf 774706006990356510) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 1062924286836965384) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 1062946278478807088) (lf 16846119067) (lf 16846119067)) (lf 139105067180253)) (node (node (lf 122606218076311) (lf 139654084034686) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 1112485875318915098) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 1062957271447273486) (lf 70925010214945) (lf 70925010214945)) (lf 141303956119745)) (node (node (lf 15503581351) (lf 9371720695450234617886) (lf 15503581351) (lf 15503581351)) (node (lf 14430101705) (lf 122057803939920) (lf 14430101705) (lf 14430101705)) (node (lf 68726792478765) (lf 8191201133424225517600) (lf 68726792478765) (lf 68726792478765)) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 15704998060) (lf 1080987067146305576) (lf 15704998060) (lf 15704998060)) (node (lf 745551) (lf 846753704886894600) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 9445732852826087604256) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87970662154376) (lf 3309953) (lf 87970662154376) (lf 87970662154376)) (node (lf 434227) (lf 1080987070099095636) (lf 434227) (lf 434227)) (node (lf 1761431) (lf 8191345235418162102280) (lf 1761431) (lf 1761431)) (node (lf 16443416757) (lf 1062970465587003472) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983818403986) (lf 1008900884195442732) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026805) (lf 135802840514628) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 140746884644944) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023726687)) (node (node (lf 106113677910173) (lf 1080950782456741916) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222010401) (lf 1062947929088426016) (lf 35738222010401) (lf 35738222010401)) (node (lf 128658297356515) (lf 720660608143589402) (lf 128658297356515) (lf 128658297356515)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 11879686285) (lf 1080980470344876076) (lf 11879686285) (lf 11879686285)) (node (lf 15906611405) (lf 1062924286097997832) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 999895880608383024) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046451145162756) (lf 131956428505155) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564857) (lf 1144046262183510118) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 122055186694158) (lf 15101239449) (lf 15101239449)) (lf 8389615675)) (node (node (lf 103914386186381) (lf 131953878761530) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 140754065391744) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664186958) (lf 1062934181702746126) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2105473)) (node (node (lf 123708011454609) (lf 1080962877084827676) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 1112511165563125808) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 8191201130125690634266) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522841))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819243183) (lf 1080969475765305396) (lf 12819243183) (lf 12819243183)) (node (lf 184723389923400) (lf 720650712538939400) (lf 184723389923400) (lf 184723389923400)) (node (lf 1007699) (lf 8707746011679214305340) (lf 1007699) (lf 1007699))) (node (node (lf 14429642887) (lf 783712106733486108) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 882780301741817864) (lf 3825639449) (lf 3825639449)) (node (lf 6376087635) (lf 882793497290637344) (lf 6376087635) (lf 6376087635)) (lf 70926889492541)) (node (node (lf 18144022421519) (lf 1135023663994601556) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557073053) (lf 122057803939854) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 1062946276330831886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002353)) (node (node (lf 15369412741) (lf 9150593952646429409308) (lf 15369412741) (lf 15369412741)) (node (lf 11953940565910847266882) (lf 1153024870713393212) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 8707863086577828479002) (lf 16040960235) (lf 16040960235)) (lf 3375405))) (node (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783081) (lf 1080973874617188416) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852433477) (lf 8117414143935113560072) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056518695862450) (lf 9445804925813288452156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 900806796556959774) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 1153057303420731400) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605909) (lf 103363488907324) (lf 68725718605909) (lf 68725718605909)) (lf 141304224719069)) (node (node (lf 8191210140627843104918) (lf 7379400274593406222360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 135800021450778) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 122052099571726) (lf 15101321437) (lf 15101321437)) (lf 9482770506747171569856)) (node (node (lf 2751782921) (lf 1080969474288910366) (lf 2751782921) (lf 2751782921)) (node (lf 15503794311) (lf 130853897093200) (lf 15503794311) (lf 15503794311)) (node (lf 1639378441399517228) (lf 882793493264105504) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 164933992415277) (lf 1144046258022760488) (lf 164933992415277) (lf 164933992415277)) (node (lf 745483) (lf 999876092217769992) (lf 745483) (lf 745483)) (node (lf 1957999) (lf 846773492338098224) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 16107307075) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1482931) (lf 1144046261109768278) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 8707863076682223829000) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 1071978764487606352) (lf 974951) (lf 974951))) (node (node (lf 33537319477275) (lf 864786795630952494) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 16577036368) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 1153042460282191964) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358985967)) (node (node (lf 106113677910161) (lf 1080956280014962716) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862534689) (lf 1153057305031344160) (lf 70922862534689) (lf 70922862534689)) (node (lf 7315693637) (lf 8781370839695903424538) (lf 7315693637) (lf 7315693637)) (lf 3260687))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 1080989266438029356) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 6493947543058389352456) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 8191345257408394657840) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 139654083887171) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 98415687041032) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 720660612170121242) (lf 16711950537) (lf 16711950537)) (lf 17114833147)) (node (node (lf 121506840682637) (lf 131954281414720) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899919622172) (lf 87968916439054) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658223678075989245982) (lf 846764694902669326) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70927023808609)) (node (node (lf 8265006124671624773776) (lf 7379562406379015110684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695649) (lf 1153018270220443696) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121016361) (lf 8117450182627737239578) (lf 8121016361) (lf 8121016361)) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 1080987067951611956) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 8781370829800298774536) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 999902477678149692) (lf 2007267) (lf 2007267))) (node (node (lf 2214797321) (lf 900805697045331996) (lf 2214797321) (lf 2214797321)) (node (lf 8120705081) (lf 74774777298952) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 1062937482385784864) (lf 14967087323) (lf 14967087323)) (lf 68726792364093)) (node (node (lf 52228882915343) (lf 131956428898400) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 135805524606990) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 103359462211598) (lf 70925010329693) (lf 70925010329693)) (lf 141304358904001)) (node (node (lf 125356406538372) (lf 1117024659453181980) (lf 125356406538372) (lf 125356406538372)) (node (lf 11953940565910645915652) (lf 990899682174271556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 792721500716531744) (lf 16040943843) (lf 16040943843)) (lf 3309873))) (node (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607919) (lf 9298167925027583557696) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804037) (lf 9445579717244617195528) (lf 14832804037) (lf 14832804037)) (node (lf 8389566565) (lf 1071964470836330564) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957988797898440714) (lf 1134993977180651550) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819341499) (lf 16577036302) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 1071960074803331132) (lf 68725718556701) (lf 68725718556701)) (lf 141304224522429)) (node (node (lf 1318945) (lf 1080956279746527256) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 806241101060374560) (lf 12953575599) (lf 12953575599)) (node (lf 15101321377) (lf 999920069864292366) (lf 15101321377) (lf 15101321377)) (lf 3162371)) (node (node (lf 11342766217) (lf 1080987066475216926) (lf 11342766217) (lf 11342766217)) (node (lf 126458200129670) (lf 1112511168515915868) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104127639781) (lf 8781532972581023940640) (lf 139104127639781) (lf 139104127639781)) (lf 3309885))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 9372080983420424912926) (lf 101716705222793) (lf 101716705222793)) (node (lf 4899512329) (lf 1153057309192093790) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091565) (lf 1153009474127659040) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751733905) (lf 1080980472223924296) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 8781532959386884407304) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 9445723865418042146884) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073885339) (lf 1008898685172187176) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 98418102992944) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 1062957273595084868) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345131228)) (node (node (lf 53330676293663) (lf 1135039057694261272) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 98417028759584) (lf 17114325179) (lf 17114325179)) (node (lf 17248821409) (lf 1153043558988234766) (lf 17248821409) (lf 17248821409)) (lf 3547567))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 1548461) (lf 7084387488397454164012) (lf 1548461) (lf 1548461)) (node (lf 1794255) (lf 720650709317566472) (lf 1794255) (lf 1794255)) (node (lf 13503584176538181550126) (lf 882802289357127728) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 131954280783936) (lf 14161240211) (lf 14161240211)) (node (lf 12685090997) (lf 9372063005305799114848) (lf 12685090997) (lf 12685090997)) (node (lf 15101255881) (lf 84671790792718) (lf 15101255881) (lf 15101255881)) (node (lf 2023639) (lf 9445732885811436437596) (lf 2023639) (lf 2023639))) (node (node (lf 4093911069) (lf 900818891184865332) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860061) (lf 122057804316766) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 1153051256375214188) (lf 69825498701911) (lf 69825498701911)) (lf 140204578824383)) (node (node (lf 123705863938201) (lf 8412490002516081475612) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 882802291974373424) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 8191147086930162090010) (lf 16443613413) (lf 16443613413)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1080973873409228846) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 8191047997842755108872) (lf 6375989263) (lf 6375989263)) (node (lf 140753663541484) (lf 8781650074967428808752) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671562903) (lf 837753103238774808) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1112477078017802248) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227672) (lf 990876589812842522) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816731)) (node (node (lf 990895282853224602) (lf 1008916277358231624) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103916399665309) (lf 107764152565774) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862815) (lf 1062937480237678606) (lf 140202833862815) (lf 140202833862815)) (lf 70926889394241)) (node (node (lf 11611218053) (lf 1080973872201269276) (lf 11611218053) (lf 11611218053)) (node (lf 9445602264933595480224) (lf 103366106153020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8120770601) (lf 999883785980477466) (lf 8120770601) (lf 8120770601)) (lf 3178785))) (node (node (node (lf 7379454317793767399558) (lf 3342701) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622125) (lf 1080969476167958586) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 8117360100739585015816) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8707854098070271393852) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1134992877669023772) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 999873890375589896) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 96766419140656) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 122606352326811) (lf 131956831551590) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298010295745849426076) (lf 806232304564568090) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 107757508788238) (lf 70925010313297) (lf 70925010313297)) (lf 141304224686273)) (node (node (lf 11342766215) (lf 7379472335485979164702) (lf 11342766215) (lf 11342766215)) (node (lf 1026932878649892996) (lf 1153057307447263300) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 9445525687243228184608) (lf 1941613) (lf 1941613)) (lf 3359031)))) (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 12483674284) (lf 1080973873006575656) (lf 12483674284) (lf 12483674284)) (node (lf 13490495625) (lf 693631317556019208) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 9445723845626832846880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855234388183685070992) (lf 1117024662405972040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761491) (lf 1062924286098538504) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 8781713136357328388164) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402579759250) (lf 810742500590780460) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 107761535320115) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 122055186694224) (lf 139103322218653) (lf 139103322218653)) (lf 9335178535360133824700)) (node (node (lf 10625756967207516209176) (lf 7084261378811794538524) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9371810785588751483038) (lf 999887084515123232) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 6493974574551758274586) (lf 15504023779) (lf 15504023779)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3260753) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 9298023798844391161900) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 74772159512584) (lf 14832738501) (lf 14832738501)) (node (lf 132507191861423) (lf 8781532981377116962864) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5704687641) (lf 131954817695811) (lf 5704687641) (lf 5704687641)) (node (lf 516119) (lf 1135039062794535012) (lf 516119) (lf 516119)) (node (lf 16711868569) (lf 107761535320078) (lf 16711868569) (lf 16711868569)) (node (lf 1153058410315284664) (lf 9445804952201567518828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223397517) (lf 864793392700719162) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 130853897338990) (lf 35738221912093) (lf 35738221912093)) (node (lf 52232909938719) (lf 84667764260878) (lf 52232909938719) (lf 52232909938719)) (lf 9445881521099733975230)) (node (node (lf 106113677861009) (lf 6862999529118679597084) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744801) (lf 990890336124108848) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 7231970438291049119770) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 9740205152082650513412) (lf 3277151) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123585039) (lf 7084387492795500675124) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040845519) (lf 6493974564656153624584) (lf 16040845519) (lf 16040845519)) (node (lf 140753663525040) (lf 882808886426894396) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14429642899) (lf 711654512695427100) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 846751504722788360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 1153006176398475290) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 1302559) (lf 1144024266179592264) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 16576544782) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 96762392346638) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14167680482238152835136)) (node (node (lf 15369314437) (lf 1080981568782778396) (lf 15369314437) (lf 15369314437)) (node (lf 680003) (lf 1062952878165819452) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 8191345245313766752282) (lf 7449976939) (lf 7449976939)) (lf 3326241))) (node (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381430828) (lf 1117024661466447930) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5704933445) (lf 9445525674049088651272) (lf 5704933445) (lf 5704933445)) (node (lf 1859795) (lf 8781650081564498575420) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 810734804009386014) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 1112518859460280328) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 1071953477733564464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221)) (node (node (lf 122608365592731) (lf 1135043455203901560) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 846775146571595802) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695200) (lf 1071964470836232206) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141303419248833)) (node (node (lf 15503515783) (lf 8264979101420431556638) (lf 15503515783) (lf 15503515783)) (node (lf 15503843529) (lf 135804584968272) (lf 15503843529) (lf 15503843529)) (node (lf 68726792429613) (lf 8707709967489032486944) (lf 68726792429613) (lf 68726792429613)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 15704998062) (lf 1080989266169593896) (lf 15704998062) (lf 15704998062)) (node (lf 876623) (lf 882782501905924104) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 8781713116566119088160) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96766755176584) (lf 95667175841838) (lf 96766755176584) (lf 96766755176584)) (node (lf 483379) (lf 1144046260975550548) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 8707854069482969071624) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 1071977664975962192) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952621714) (lf 131952939237420) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 9395896371) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 999920072951316572) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 69826438225983)) (node (node (lf 123705863954589) (lf 9297870667660967264284) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221944865) (lf 1112518861070893088) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 8117288053041151606810) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 1080987067414741036) (lf 15906250925) (lf 15906250925)) (node (lf 14832738445) (lf 1071931485486956552) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017742) (lf 1062946276331094064) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645553180690) (lf 1135030259721961539) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1515687) (lf 1135043461646352504) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 129751768203278) (lf 16711852233) (lf 16711852233)) (lf 8523833451)) (node (node (lf 121506572230797) (lf 1135009370343440442) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 135800021008398) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 1071941381091704846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841401)) (node (node (lf 7084274890716363292816) (lf 9297969746852769595420) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197728433) (lf 1062946276330856496) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121016421) (lf 8707709964190497603610) (lf 8121016421) (lf 8121016421)) (lf 3162395))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040468655) (lf 9298023803242437673012) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580942) (lf 8117288043145546956808) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 8781532987974186729532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 810733704497758236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 1112496869227397128) (lf 8120639541) (lf 8120639541)) (node (lf 8255168603) (lf 87970326118432) (lf 8255168603) (lf 8255168603)) (lf 70926889361469)) (node (node (lf 52229017165839) (lf 1008923973939626070) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 129749620252686) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 1071953475719790606) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002337)) (node (node (lf 98967590600836) (lf 9371954881531346681884) (lf 98967590600836) (lf 98967590600836)) (node (lf 11953868501719538221060) (lf 1153057306910392380) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 8781650062872800903194) (lf 15906726115) (lf 15906726115)) (lf 3506479))) (node (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524493969) (lf 9298113881832055013440) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832804051) (lf 8191201120230085984264) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 990899676335702084) (lf 8389599349) (lf 8389599349))) (node (node (lf 85231410240267290920763402) (lf 963857191340261406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9395658766) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 990895281510514748) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719037)) (node (node (lf 999903581619609754) (lf 1080949682676662296) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228243487) (lf 990890334647713818) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 129749620490254) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506746634698944)) (node (node (lf 3288670217) (lf 9371810767442782191646) (lf 3288670217) (lf 3288670217)) (node (lf 126458200178888) (lf 135805658841168) (lf 126458200178888) (lf 126458200178888)) (node (lf 13429788191944845590572) (lf 8117450185926272122912) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440955)))) (node (node (node (node (lf 73733) (lf 3195211) (lf 73733) (lf 73733)) (node (lf 1450157) (lf 6862999537914772619308) (lf 1450157) (lf 1450157)) (node (lf 12175328519692063621130) (lf 1062926487001071624) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438324271) (lf 8117414165925346115632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 131951864864796) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 1117024664016584800) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 8781650052977196253192) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 1153043558988234832) (lf 974935) (lf 974935))) (node (node (lf 51129505521691) (lf 900815592649981998) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 120955675050035) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 1062971567246245982) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358985951)) (node (node (lf 123705863954577) (lf 6641602571436743295004) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862469153) (lf 846775148047990832) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681093) (lf 6936768489915630878746) (lf 130307497681093) (lf 130307497681093)) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 1117024660526923820) (lf 12684992653) (lf 12684992653)) (node (lf 6376005711) (lf 6936669400828223897608) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363565) (lf 8707854091473201627184) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 1144052852273938499) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 135799082385416) (lf 1466535) (lf 1466535)) (node (lf 15101141145) (lf 792718206208180250) (lf 15101141145) (lf 15101141145)) (lf 16980599019)) (node (node (lf 121508719763613) (lf 1116998270368809024) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 135800423710734) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025195735) (lf 882793492458504206) (lf 123710025195735) (lf 123710025195735)) (lf 70927023808577)) (node (node (lf 8265006124671624741008) (lf 8265006121918684200988) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197630113) (lf 1153019922709741616) (lf 141300197630113) (lf 141300197630113)) (node (lf 6912811049) (lf 8191237158922709663770) (lf 6912811049) (lf 6912811049)) (lf 3293467))) (node (node (node (lf 6198790635083801870468) (lf 3195245) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583343) (lf 1080989266974900276) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 9445453616455050592264) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 1062952873400860732) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 1008892088102420508) (lf 3825475609) (lf 3825475609)) (node (lf 3825541145) (lf 135798813491208) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 1071944681640542240) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419772)) (node (node (lf 52228882882575) (lf 1117015862554853472) (lf 52228882882575) (lf 52228882882575)) (node (lf 7084401006900703232156) (lf 130853897093134) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051105) (lf 999902477677985806) (lf 53332690051105) (lf 53332690051105)) (lf 141304358772929)) (node (node (lf 125356406571140) (lf 1135039057962696732) (lf 125356406571140) (lf 125356406571140)) (node (lf 125908377215173) (lf 1112510067393658948) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 8117360113933724549152) (lf 16846282987) (lf 16846282987)) (lf 3326257))) (node (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849681) (lf 9371954901322555981888) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443482325) (lf 882780299124572168) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 1153029265336959044) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897410068490) (lf 1144001176435408926) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 98416626597914) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861204) (lf 1153024868096147516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527069)) (node (node (lf 18144022470681) (lf 1080958478769815576) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 1112485875721568288) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 1062970465587003406) (lf 141302345490593) (lf 141302345490593)) (lf 3195139)) (node (node (lf 97318121824393) (lf 9150593953745941037086) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200178822) (lf 1062970470351863900) (lf 126458200178822) (lf 126458200178822)) (node (lf 139104396091621) (lf 990879885126402080) (lf 139104396091621) (lf 139104396091621)) (lf 3326269))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 828759099802173576) (lf 1080958479843557416) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 1071986465699643500) (lf 5436416009) (lf 5436416009)) (node (lf 132507057627309) (lf 8191345248612301635616) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132503030800529) (lf 1080987069293789256) (lf 132503030800529) (lf 132503030800529)) (node (lf 1540295949585891350) (lf 9445615746041636225032) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114357) (lf 8707863109667572662340) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776339) (lf 131952670801960) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325083) (lf 135801498337328) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766869) (lf 1071964472849842244) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131196)) (node (node (lf 10625612834976808796184) (lf 1144046256949018648) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 135800424103968) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564941984) (lf 1071986461069115406) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 1417357) (lf 9297996777246626889772) (lf 1417357) (lf 1417357)) (node (lf 1925327) (lf 792708304429236232) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 8117450194722365145136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 945853788618670227) (lf 1008916274136809483) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16443187381) (lf 9372081019704308629600) (lf 16443187381) (lf 16443187381)) (node (lf 16711950551) (lf 87970325725198) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 8781713149551467921500) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241394717) (lf 1008905282241953844) (lf 6241394717) (lf 6241394717)) (node (lf 35738221977645) (lf 135804585345118) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690001951) (lf 720660604922314766) (lf 53332690001951) (lf 53332690001951)) (lf 140203773386943)) (node (node (lf 106113677893777) (lf 1080958479038251036) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 96762392371248) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 8707655920994969059354) (lf 15906676933) (lf 15906676933)) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3342685) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 1080987067548958766) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 8707556831907562078216) (lf 7449731087) (lf 7449731087)) (node (lf 132507124990128) (lf 9445732861622180626480) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10268893319) (lf 900803498022076440) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 806241099449761800) (lf 1368215) (lf 1368215)) (node (lf 1117010369560772760) (lf 999883789067599898) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816699)) (node (node (lf 8117414157133615939724) (lf 131954818285640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021045) (lf 107760126033934) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 1071944679626637326) (lf 140202699612375) (lf 140202699612375)) (lf 70926620958785)) (node (node (lf 15369347241) (lf 1080980469271134236) (lf 15369347241) (lf 15369347241)) (node (lf 9445602264933327044768) (lf 103362079621180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621351947657871400) (lf 1062934181703188506) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3211553))) (node (node (node (lf 7379454317793767399556) (lf 3162479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 9298023806540972556346) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8191147077034557440008) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 8781641074365243818044) (lf 2056419) (lf 2056419))) (node (node (lf 10268893321) (lf 1144000076923781148) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 1062924286098300936) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 990888684440748080) (lf 14967070875) (lf 14967070875)) (lf 141304224768221)) (node (node (lf 122606352326807) (lf 136355549151352) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 1112477079225761818) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 990899676335603726) (lf 53332555735073) (lf 53332555735073)) (lf 141304224555201)) (node (node (lf 15503532199) (lf 8264916051025648255006) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404100) (lf 120958292295760) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 68726792478821) (lf 7231970441589584003104) (lf 68726792478821) (lf 68726792478821)) (lf 3408183)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 15704899756) (lf 1080980470076440616) (lf 15704899756) (lf 15704899756)) (node (lf 1646729) (lf 720652915320291336) (lf 1646729) (lf 1646729)) (node (lf 9298240007368016167116) (lf 8707863089876363362336) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97317584773261) (lf 3441023) (lf 97317584773261) (lf 97317584773261)) (node (lf 8855301943827497320592) (lf 1135039060915486792) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1827031) (lf 1071931485487497224) (lf 1827031) (lf 1827031)) (node (lf 16443547861) (lf 9445795923012080205892) (lf 16443547861) (lf 16443547861))) (node (node (lf 981871590655615122) (lf 837764098355052588) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 107764153155652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 129751768203344) (lf 139103053717661) (lf 139103053717661)) (lf 9445872510601273245884)) (node (node (lf 88521357631641) (lf 7379409283991684235292) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 999897534305124384) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 6936696432321592819738) (lf 15772459235) (lf 15772459235)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 1080973873275011116) (lf 15906218125) (lf 15906218125)) (node (lf 15906480325) (lf 990866690986328072) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485287) (lf 9445615768031868780592) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704687645) (lf 1135024762163740739) (lf 5704687645) (lf 5704687645)) (node (lf 93696104730989123072213014) (lf 1117024664419237990) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239497) (lf 9395896334) (lf 15101239497) (lf 15101239497)) (lf 2056315)) (node (node (lf 103914654638235) (lf 900822189719748666) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 135805659086958) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451359) (lf 990876586591076366) (lf 69825364451359) (lf 69825364451359)) (lf 9445881518900173848766)) (node (node (lf 123705863905425) (lf 7084360458003596869660) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171361) (lf 1112510066051481648) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911075) (lf 846761397710192666) (lf 16040911075) (lf 16040911075)) (lf 3473689))) (node (node (node (lf 9740205152083657170950) (lf 3318163) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11142328850567662002214) (lf 1080966177230372916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513262256791076936) (lf 6936696422425988169736) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 8117450201319434911804) (lf 1007733) (lf 1007733))) (node (node (lf 10671546503) (lf 756690508969213980) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 882780298319126536) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 792721504743063584) (lf 6376104027) (lf 6376104027)) (lf 68727732019293)) (node (node (lf 18144022454287) (lf 1008922874427998292) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138589) (lf 120958292295694) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 990888681219162126) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14167680481138641207360)) (node (node (lf 15369412781) (lf 8412724189696705167388) (lf 15369412781) (lf 15369412781)) (node (lf 811075) (lf 1062952874139287612) (lf 811075) (lf 811075)) (node (lf 8255283307) (lf 8707854079378573721626) (lf 8255283307) (lf 8255283307)) (lf 3391779))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430824) (lf 1135039059975962682) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6241820741) (lf 7231970428395444469768) (lf 6241820741) (lf 6241820741)) (node (lf 1859763) (lf 9445732868219250393148) (lf 1859763) (lf 1859763))) (node (node (lf 12416393353) (lf 837756401773658142) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 1152996279987888136) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 1153018271026380848) (lf 1810525) (lf 1810525)) (lf 139105067049149)) (node (node (lf 855771900802187414) (lf 1144050654458658936) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523358271) (lf 882803943590625306) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450596896) (lf 1153029265336860686) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482770506747171700960)) (node (node (lf 1384489) (lf 7379562407478526738462) (lf 1384489) (lf 1384489)) (node (lf 13893181575) (lf 129754385449040) (lf 13893181575) (lf 13893181575)) (node (lf 1639378441399517284) (lf 8781496943784004911136) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1080990365681238056) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 76974941405192) (lf 647179) (lf 647179)) (node (lf 9298226494919463764140) (lf 9445795903220870905888) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96767761850508) (lf 116557896908867) (lf 96767761850508) (lf 96767761850508)) (node (lf 417827) (lf 1080987070233313366) (lf 417827) (lf 417827)) (node (lf 122609976631447) (lf 8781641045777941495816) (lf 122609976631447) (lf 122609976631447)) (node (lf 991351) (lf 1153042459476590672) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 1116987275252531244) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 12013633616) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 1062970467734618204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634747966)) (node (node (lf 106113677910169) (lf 9371657643955939688476) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567473) (lf 1112519960582537248) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778806341) (lf 8191075029336124031002) (lf 6778806341) (lf 6778806341)) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 9150593961442522431532) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 1152996279987585032) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 1071953475720052784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645553131524) (lf 138554572243011) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1515671) (lf 1144050660901109880) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 130851279847438) (lf 14295834777) (lf 14295834777)) (lf 8523833435)) (node (node (lf 121508719730843) (lf 900825488254632000) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 87964353036302) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 1153006175592333326) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841377)) (node (node (lf 8264866511433774596240) (lf 7084387479601361141788) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197728417) (lf 1062947930162167856) (lf 141300197728417) (lf 141300197728417)) (node (lf 6913040457) (lf 9445579727140221845530) (lf 6913040457) (lf 6913040457)) (lf 3195163))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221927) (lf 1080973873811882036) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580936) (lf 8191075019440519381000) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023669) (lf 9445615774628938547260) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 837755302262030364) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 74772159815688) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 990879888347725856) (lf 6376087579) (lf 6376087579)) (lf 68727329366109)) (node (node (lf 17044242358287) (lf 131955757809750) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 129754385448974) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 1153018270220419086) (lf 1843297) (lf 1843297)) (lf 141304359002305)) (node (node (lf 125356406571176) (lf 1080989265364287516) (lf 125356406571176) (lf 125356406571176)) (node (lf 11953940559313576148996) (lf 107764152664132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 6936768493214165762080) (lf 16846266603) (lf 16846266603)) (lf 3178801))) (node (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030849705) (lf 1080987068756918336) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916741) (lf 8707709954294892953608) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 999906875724660804) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590831888008332066826) (lf 1008893187614048286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751533025091634) (lf 12013633550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 999902480765272124) (lf 53332555767837) (lf 53332555767837)) (lf 141304224653533)) (node (node (lf 999903581619609750) (lf 9371648634557661675544) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 999897533902471194) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 130849266335758) (lf 123710025212065) (lf 123710025212065)) (lf 9482770504547611443392)) (node (node (lf 3825541129) (lf 1080973872335487006) (lf 3825541129) (lf 3825541129)) (node (lf 117661570236550) (lf 140754065293392) (lf 117661570236550) (lf 117661570236550)) (node (lf 1639378441399468076) (lf 8191237162221244547104) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3522875)))) (node (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 12685025453) (lf 7084360466799689891884) (lf 12685025453) (lf 12685025453)) (node (lf 1695949) (lf 1071933686255829000) (lf 1695949) (lf 1695949)) (node (lf 13503584176538450182222) (lf 8191201142220318539824) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 221203) (lf 131951999082526) (lf 221203) (lf 221203)) (node (lf 1466515) (lf 1135039062526099552) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 9445732839631948070920) (lf 14430150857) (lf 14430150857)) (node (lf 2040055) (lf 1071986461069115472) (lf 2040055) (lf 2040055))) (node (node (lf 4093878299) (lf 1008901983707070510) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 120958292688988) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1071978766501003358) (lf 1826911) (lf 1826911)) (lf 141304358887647)) (node (node (lf 123708011454623) (lf 6862963500321660567580) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241712) (lf 1112492473865175088) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676963) (lf 7231916395095520575514) (lf 15906676963) (lf 15906676963)) (lf 3326223))) (node (node (node (lf 1122439) (lf 3195229) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 1135039059036438572) (lf 15906349229) (lf 15906349229)) (node (lf 7449747535) (lf 7231817306008113594376) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 8781641067768174051376) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 702645114417414168) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 98415417606152) (lf 1466519) (lf 1466519)) (node (lf 16711753881) (lf 846761401736724506) (lf 16711753881) (lf 16711753881)) (lf 16980599003)) (node (node (lf 121508719730829) (lf 1135012668878323776) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 98418102239246) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862875) (lf 87966299193358) (lf 140202833862875) (lf 140202833862875)) (lf 70927023611969)) (node (node (lf 8265006124671490523280) (lf 1080969474154692636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7121298999747529801888) (lf 1153018270221000752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121000009) (lf 8707745992987516633114) (lf 8121000009) (lf 8121000009)) (lf 3326235))) (node (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176731410598) (lf 1117024661063794740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 6936768480020026228744) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 1071960072789819452) (lf 2007219) (lf 2007219))) (node (node (lf 3825410057) (lf 1026906486611935260) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 990866690986631176) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 1153009474933358624) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658288700)) (node (node (lf 86441664369572614550798358) (lf 1135030261064368224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697964) (lf 135805658841102) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 1062952873400696846) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751857)) (node (node (lf 3154452519) (lf 1144046257217454108) (lf 3154452519) (lf 3154452519)) (node (lf 125908377247941) (lf 1112511166905303108) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958123) (lf 8191147090228696973344) (lf 1958123) (lf 1958123)) (lf 3375413))) (node (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030833321) (lf 1117024661869101120) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 8117450172732132589576) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 8191345268403510935620) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 837761899331797032) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 135800021942298) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839366271999406669852) (lf 107761535418436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527037)) (node (node (lf 53328528793629) (lf 7379508360984463310872) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114341567) (lf 846775146974248992) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 1071977664975962126) (lf 17248821469) (lf 17248821469)) (lf 3318163)) (node (node (lf 12416589993) (lf 9298167906335885885470) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 1112518865097424988) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 999887084515360800) (lf 132507057823949) (lf 132507057823949)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p39842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c8e0c6883f9e4620fa821ccd1197e047467a504183ea013a81fc39d0da224fa81ec02d07c93aee14e8eba9087210c4358810a0770b9c0df50398d8a1cb281bc6db0be540d63f28638a04f0df48138176a00b0ba480280f0861f0a741c1830ea06740cc08d8129198940ce66b812319753ec620a84130db63ec2818c13502dd40be4a089390e7624f2816c62b0aa140ae2b48500a0530a741875027856e0efa812c7c9030d1ed63da80b311061e82811c39504d940862f18672a03f09147ce501d844e3bc280dc2451fa940661138212a02f177c10850158256342a3eec7ff0fb9404e0dd81b705d20f02808c01303a9403e22e86729f633ec42f9500d8d561dca7ddc06f11f121ce43986549f333e644e047c390aa1f0a42ec85d110a3eea805d0010ce5402627f90079f7220a23d1c85d110a20a2028c8850f45013e0288001009d401616183be9e7b3b942cd8f3c90ef216c77247a590ee1e92801c7b51106202a41bc87f106d40062f0842a9fff178c7fec5e10ce53fee3da88830f893fe617882cc9e9b136c7a64ff78afe14627fac8310f9b1ffc3e64ff388563fc62ee85db0ce53ece2038fb29fdf0e540c54fed804e10441f24feb85ea08527f4c1651f353f9e2ca82a103b93f9621a813b1fc700a403c4fe185ea084a7efc4e702213e0e2be8f829fbb1c9c2a84fdb8cb6199c3864fd98d021c327ebc0291f793f562ef8fd09fa7136c7d74fd1844e083a7e7c2e9077d3f362ad85009f970b9c1e04fc99ee606f27e3c01502253f1621482149f8700a47d64fc1844e08323fcc86b0ff13cfe23d8514882f105c2098f3e9f7f0e740c54fbd844e01fa3e4c86b0f913eee3ec826c9f73221441f4fb78bbe18e27dac0db030d3ece0fa804c9f63218477185009f5f177c2154fad844e07527d5c4db0e3e15d42a84fa98bbe083a7d3c68b0e0d3e9609485009f4715ac7d0c40708ad3e7e17a8f9d8bbe08527cdc4e7021d3e66516806f127d3e5e09d80789f2b1f6c4174f938d4a1a842aa4f918842107c7c7c6a50d42152a7c6c41f081e3bf27bcc2bd0cde16ca42cc85907ad3d9e7bc842d08623d9c2208cb09ef33d9c2208f789f1704f40df4f799ace10d46564f679ef211042b28f67086232e27c4c3b903793e1e18081108f7721ac3dd4f85891e152a7bccf79091e3de421f84410aae108420f854b0e3e3e142188cb69f0b10fc2208d6c9f071c7c2a846f5804e018a374c6e90dea19ca7c0c03f081a0fe27bfc6ab09913df611281d89ef709541074f79887a11047b2843119653dde2f98f7590c621127b9c3ad07760b327b8c29f00313dbe12e86389edb07d44814f6b8d561de27b4c7790c561dca7b3c4410aca35ba3edc84f0fb53d9621e84411ad13d8e418884708a2104c27f4f61802a3d7e21b807e9dc310cc7704f5d8ace115a431c84f10c53d6e218807e8aa700b41f3454f8aa610942a74f59884e10a42a647e58d420e143f2472d8d421cb21a4c3490d821c1a7abc02708220f9a7aac2ef040d3d4e14d82e305553d4602587958f2a220c3c44f4f856e0acc0bc4f4d8aee1462412c82508393d2e40688288f1b21dc3c64f49910a217217cc37f0eb60f1a14ac29505f1223615b82b302dd222e446888a9e8f200c1cf46ad8d3e0bbc3564f4589ae056c07b4f4385860f1a7a0c1ab07893cfe04f80f6901b22144064f3d9dee0f5a79dc8491106209a403c807101222223f8c88d0fe1116e16180f08183030422d84869e731a7c3564f198d3e3c6279bc48f0a993cd607581b89e6711d43394f318d3e0bbc78c487d871218da419c87d10651f8e0958cc48f0b1e143f14f2f8d421aec3944f2d82423642795c29b06a20b7c34682aa90fb223443c4805900a21fc43e4f298d121c223c1c0e10f062202793c29b05be0aaa0bac38b02dd05c60b882c302e93c960908cba9e4722143e34f218d1a1c2278dcf1b01c11eb643f87ac9e3f1a7c34382e50d593c7615a82b30e56199c2d9480390061f8644387e08fcb1b1c39647878f0e1f941574f1b8f5a21fc4024f198d021ab278bc6bb0ce53c5635083890e5a1cbc335825705991ec607580628f071e0c3d84f13853a1a8436386729e231acc17bc29505ed3c3e44688329e1b1aec3954f0b8bb2083a784c0b31d9b20443d3c86b0f4d1c3e270810e8e171c3c32c870a87471a2c386436b86d60e8c1e4c2af1d9a20021e2c3c905660f12783ca7f156a1ce455b4f0582763c0e01580789e031a3c2d54eff85da081a77ec48f07ed3bee773859b10b3204c2e3877f8efe216277cc241086e00a403d4ef790be203e43b880e9deb0b9c1038ef385820f02244c69d09113ade0158eb69de300ac218807a9ddf0b9c17681bc9ddb08cc03d4eeb83d616342d94ee983ea09aa773c3cb0b36007c1eb4ee58b3617c2771c86b10853b862ec842a9dbf08bc3094edd89c619ca76dc2fd02c6043276cc24b01093b5e273842a810b01a40424ed585d20f1a769c655106a3b4644388729d9f0a8c3efc2af0fbe3b3644687e49d9708040304ec981b6062275fc38b0d763afa763c8830f293b1607182cc9d87220c3da4ec18f6e22143cb4ebf8d4215143aa872c9d7b1a8c0f382cc9d770e14363830e9d73073400c4eb788620f9275ac5b715193ace0f385b29d6301041fe4eaf859e0c4c1cf4a4984ca29220e2c1c50031) (ReplayFast.packedGroup 6 0x1e5c3db8ee9813e03da0f8c1f11ab5221e075806490ef00a436b45ed99e604b46d7806b0bd919ee41e84fe8413023c86041f19cbe19ec67988771c36221c10481f11da3089c85f46cfa0c20172104c24b19e6022c63890b70f3a1f6c77441f183e2221c72f88771c36397433d85cd19e605ec7818e4d07961b3c6d782091da231c27c6c5f11dee428a768c0230daf089c03b4209849601a485b879711a623443f68209099a0442367cf031c9a0f2c72f8e1b049601a42e68bc3178e13443f687e90f2e1f6442d85f30da2429a0f8c8871cbe21dc70d867b19e639745e18bc7025a36bc0f88c710116397472f867b10ee386c4438cf3025a36bc12583cd1c9a0f2c36743cd99e60f3477846cf813e134403485cd0fda20943f488690f7e216c3118fdd10aa17cc35c83730da20f3e17b87f70e310f361138cf283e3027c268824b00d2173485b87970f3a3d243db87ed0fb621b42f98fdd01ee0f3c1e6826d04d6188c36786d706e6055c16b81f11da1221e72f88771c36092c33d8e5d0b9a33cc85e808b18e242dc3cb879d0f6e21b43118711110e045c7c64887901a00a410b8f5b110d3e3609681a91b5e027c7ee885505ea396c80c84270852154243bc67b19e6023c43b8221217d21de72e85cd0cf633cc04790bd1f1a31c401188772187088403b487799e6023c72e80690b9a04b46d784d1218239341e587e910ed3e3672e85cd0cf633cc04790bd1f1a3c0c850d05b1c993c0e2188f029f1b39742e6867b19e6023c85e8069025a36bc268801d013e430472683cb08de20943f487a910b620f405985f31f1a035c36890a1037943061108ef0a17b01a467982171de2393485f90bd18e2008c03b85ed804217b285eccf3042e42fc7788e4d00d2007c85e50bf822e01f403b8421002a043c0908daea17b33cc10b8ef11c9a17b4435c02900ed17b61e58e5d19e604b46d784d108de1fa4405883d214617b428146b19de239341e58825099a13446d7812d021e005403b467b99e639740bd8e5920b210d409d8c7110d6092c85b87970f3a3d2485d85cd0be617c433d86b0a177085c85cc02900fd42de0188ed8a16b094c16650b3899e2092858c24521251fde3fb8890a15f16bc2c950ad8be6106428050ab8b4216a433950a989ce21c2853c087010a09ac1368039006e0db416b83c9074142960808882a14711bc1ed50a1877a39827c6c5571f1a140284fc4cd099e21c472d509d804e00fc2068060a0db3b0c268906d01ed426e3e8888ea13311ac27f50979d86134407d906d801e1fa27eec4d11f57027c07d4f8d8da216147304f838b0a19127a2c7110c3d3cde1d5906c9e3b3b9c6384efd8062020a77dc44b07ed1b7e01880848d6321b43ed826d04d6188c1b782d70e721ac41d088070dbd1f9e0008084838307043f34eb582b62154757c00b0105224e2e6824b0c45221e7738e4c910b07f410282cc90eb112443a4883807e420a43fcebb0aa121d626d8f3690b30f2c42c4873880a3bea438c44d1f05219e2268fdc81831a74060485580d63d12427c6a11e391a9e2248efc87ab0f2c1ea43d987960f621edc3cb07b50f4e1e583d287af0f2c1eb46978d2e1a9a243c69d090d1c6634c87188e2f1a6438b40fd80d603f207ac06b01e903ee03580fa81f301ac07c42a38b6a3ad207bc06b01ed021e034808685270a4c151408180d20202044c0690111020e034808290930da47574809807e3e323ffc44d1f551fde40487f68f6720243d9465590fe19523e8c87f0fa11e063ff87808ffb1ffc3fe47bf8ffe1efa3d4c7ff0f511e7e3ff879e8fdb22143f64011910a004241cc8551071206642a8818838321c40e0481790e2205a411c88710e51df6443877c8fe7221c3f94821909e224a3fdc84f0ff51fa644187e88ef7220c3bd481f9106219a40ec8831091195643a8654883b208420e481b903e10723f6c81d08391fae411841c8fd3206c20e42af8fda0aba3f3c7eb055d1f463f482ae8f9f1f9c15741c18fa207023bec7cf038100463be80108f031e04008477b8ef6004282dc3cb080a166c00f905a9ef3009c1f24f0d8d423c32775c6a31dd53b9e2028ee68e531a8439447318d421cc2395c6a10e551cbe350872e814f0a7c05342ab85360aaa759c6a31d6516ce35185b28ccb19947bc509584523c2a435ce1b20d233ca426c86b1099424e10e820ea123103c02f508f901a1e2a846c21d03b1422e016842d090242262d483e8a10f160479f5085889610aa824c4df2091420e0128018a10308140fe816302c20b3279fc42d1e7d41fe048907d807e103c075802500bd41ee2248f3690db213c4365079843a075a83bc42d20eb11ec1f450738e26188a838c027085a11ec837c41107c54196047843520c941b61dc9060a0d71b04109506180764182834c08f20cf10d409d9065844201f2831c0250402076282ac09120a941660459058a0c300f41664f97811e10d47cb505f8b9a188a82ec5950bed3c16216808f1e09416e1eb8ef70be1416621a813b20af008c03c505581d6080403247938ffe1e4a829c42d1e09019e098870e80cb01940098066a0a31a24383504f885a11ec01683e29ef7177c7bd504d8826412e36d85009da30abc32a8ed10fcd412626e86728fdf0abc40487ee9fb31dd47ec87768f6f22143db50478052076a822c5e10429)) (q (ReplayFast.packedGroup 6 0x396a8d4c5cd0be1469e07780e70599469632186148cf73b0c33d51a3860e08528d0c4430fd1467e1ce8e60a33b1ea4423519b8ae6145287cc55d21f1125e24b8468a333203c773519780e637a423580db22f146560a8919389ae03da8c8c4930599463e268814f01ee46367fd8188a31713440a78feb01ed46267f88ed6a30f05340415185a2ee460e0c491818f921e6a8bfc0dd030e0b3c058517d804a017c0318201012d45ee02182cca2ef11148bb4417829e105c0415179813e02ca8bbc155010545d62e98ed6a2e74284043517181b622fa8b7c031009545b62ef8ed6a237036c0254073a23633cc85c8072a2d7083c10981e322d30e0412f51678ab613f28b1c43722c54596011808b00f142e621b82412171458e117807ea2c310dc047823b00f9457e22584491cbe396c125915aa2bb0944107515b888a056c04351598b0206da8abc5830a3145562eb91538baa19ca8a2c433228945460ea81d90b4a0aaa8a7c6430dee18528a6c5d70baa43ea8a5d0490ce6175c21551498fda212a8a3c42f0855451630986170dee192a8a1c48d08d145061118612a07b10bc81e513f897206fa895c445225544f62e99084a07b169c81e513b8452076289cc4df09c240a289bc245226b1764111820ea26703b40df5131a14209aa897c4e90ce544b637e90490855441e2e98235220d44ae0ad8082a0ef00b42d39076a23701cc88d8cf3225310dc011808b224f08bc03d511987ca0f8c88c842aa24b11bc05950e3804e438a891c6f10ce5448637b860ea23f10bc20685a71ef1447623783d4a23731c4679813b1cb204b46d78073086e045c6ad80310bb208bc107901921960e04814843b0d9210aa88cc4e50b3a43ea88bc2e10d260aaa88ac08f04763bc2889c5850ef1444601685a707d1443e35d8730a21b111c85086dea2170e143638730a21316342d951078c7e184a85bc447216d44163dd841ca2071654309510183ea1014026908f07a943fe26b88250f7e03da87ec2e1055543ee23b847f0ce543e626784fe9d8b03a476250f78936035287ac49301a942ee013840d007e438c1f283e300c2167475984a307f5428612290949e3b0e0481449a5820a084a438c68b0e111b5e26d84491dc101ce72e8cf300e610544d2808b18e243d436b90d121411b5e87a807319e626946ad84451cb6111c72f808b18e200c436b8e59082a397410b90bb0842108c218820f1c9a09142cd8f1d1026202c4318ec70bde0204368814d10e13c7672e8cf3134a43d485d84311c9a022c78e50f599e6269409680731ab6111472d84471cbe10ec03780710bbe4064107842b04ba139481450eda1da268a879c0292185269667988771ab633cc36b8e5900e6104c72e90f3029a26943dc880f21e2407472650f380e6111c72f85df088a396c679812d087643ca7c6c0211f1943ce0148227203201ec75d84210af61542878c0210b36428a871c40d007e017a863c71f0a9501ce0398d5aa05b10743dd89a3813e048407b45998d920c3a039ce5d00e60534679902d011631c477e879700d2431c4d190e31c9a0f2c3f685cb044e083c1228598a1df0b34875c0cb019e0062871c07319e640b40c890d188623f5a816ccf3205a21da864cec7010540b603990c713463974034814d19e6045c0c789a50f7e40b472683cb21a22092816c7bb0f3605340158efd18e240b4017909f881a017a816c14d1fd71eec768c79b0105269608b812d1dd236ba4d1c4d1099e36bc0b28e5a8f03160428c46d7a18a33ca0e0c4351fad01ce6ad8cf3218e07040398ed08bdb03ac2c281b68bcf1a3c24143cd8da217da039d0e319e6108c1e68e5d00e6083c1228599011631c22ccc031010a1e5c0f8c80d1dcd070686383cd19e617b487181c103e2397420c86b108de108c21083d109de166403990eb134636bc0878111014a0c3424183a30d1e26a42f389a48b33089c46841c18bda33cc0e081f198e2008c04586d68383431c1e6846f004217b403490e3084610841e58e5d03e22f0c5e380312192386c7f58daf021e027481687ed104a1fa43cb87a90f02202c04280b32146092412380d901be16640e0502d8846108420f84ef19e63974267909f1cb6398438586d113ba2394039820f0af640b2864c1f121ca33ca2f6d0e308460f348638cf31cba045c09680751b5e13442f690c921a311bc01087b91d86203c41e90a30bce140a358c46f004217ac2f485031086428a2f6ce5d03e2431c1e690e3022e33cc03a812d1b5e027c268807100d210841e585ed0d621fa43df885b10aa434472d887190e23982876d003214543ae01890caa1d3005c02f50e39ab633cc8718c710046022c873c22700f543961108f7aa1c733cc7eb803103e2177c8638cf3022e04b46d790e1844e432a1e6cd5b19e6393421883cd21bf045c7eb43cd99e6393421883cd1fad3b5e2268ed6a1bb021486dc79d0fb609aa7f5c4d100d21fb441287971fd643661228084879b33cc1e68c7121af022c80e50d588d641ba869cec10111434636885f2a19f128c1fb43cd99e604b46d7809f218e13440f88031079a01bc2ef80faa19b123c1fa50cb841e091404287970f6e43267f08fdc81f74064107824505ea021476080fa9fd71efc7f58fdca18f33cc72c90c5886a42fe09d8fd69f7b04ec21a802b1f7942f684783d6a14f) (q (ReplayFast.packedGroup 6 0x772921c43502761452920c5df212548fe1bc9028a47b00fc1fb84a900bd48ee36090290702425291cc36d074148de1ad8f52861f03fc1875235887a113c79d8532900b1d0c16d8697100a0e82919cee720b6203c20a92319056114a917c44108a645fc042522d8ba61852915c6bb0e5948a600983f89f9b133c7e64daf80d2056c26b8daf0105489e047807ca44b136c226842aa44711347d75221888200c490fd0ff243b20ac3c691faa43710fc22952198ab2113a90bc5810262144c75d84250c75485610e842909c2137c107821304a640a2909c38b0e6148462b2844e9cbf15fc72f520f8b961b3430a520d8fd2216c2f9520b80523bb2904c4271eb2152c1c5872aa40f10a430952058262480e2708514a40310a428a51ff8aea431a8fec1170a0147ee00e911aa3f311d423e9154a3ef3fcc22851f5827645828f9c0ed01ca0b32863c44d218d43268648788a3d3107477184fca2a7186430986bd22a547360b281ba89030ef40df44798bae175424084790ce546f61de8290a3674324413517f8f3e20c28afc7e9104d45264138ec71df9449e0a78082a1ff159c2284ff38f2620c279ec71f0a9d397e37b85129cbb13443f64e5b813e43fa72cc26b010e393676387d69bd311140aa80869ab70f2c79e4cf3802e018a638c4e702ed091e04690f280e7091c0398de919e6356c21a8c709c37174c31c4daf8f3e20926adccf321be091a638c1271cb12f268a48534978f16543668616978b1b048144bc3886e449a4f2c79300992246211820e901313948e645e989ca138c8e943c990c61faa124c49307ed091e2f483ff0792393467980731bd2356c123841f086a396423782491cb61d3e222815521f2157426791cf107a00bc40e853b8a6a12141fb42479ab617a41ff8c71079239340398de9007e202470d82491cb611140aa82471cb211bc87c855d099e20f4763881d010e14d412584851df6397a123ccf318e2008c4048e1b048e36bc09a807f042e13842f483c91c9a00845e28bc90a7611ac23a847d0e9e021c1258e5f0f97112c7f9474f8f2e1e7440687db07b6170c2cd826b2142397229dc0731bd2145428d85570afe27943668e610f960e743ed882104e217143a74249a33631c2123c0731bd231c401f80690bd20ffc1e48e4d00420f2c5e18bc7013e053c8cd8e5b088a1b1c26b87b91d861eec3db841d0f4a1f143cd884b22fe457c8ad917707ee092c1238249006e12143f785350a7622442b186b50e2d467e125808693cb01cc8cf8de8901333cc4f78c708bd317a463883c91c9a33cc0398de9086a39648f788091cb517a66ad8c71079239340398de90bd2279472c91ef1cb6466e01f840f0d4d27be01191b293cb33cc638802300e637a409a84e100f2023470d89e51cb611140aa89ef010e092c72f8ed988963eba4f7cc7119e6008c03c808d1c360f24726802100e647a46f449e598e233cc011813500f2023470d807f09c20f247268021089210ac8cd83d510163b1c2ef8e5f088e092c043814d2379263e2238ed88bd3356c0348c71007e0f247268021079633cc0398de91b5e053c20786a71cb605c422286c709ae263c3dc87bb101e1e6c20e83d711e60234037915b1c36279412582650bd2397c4f789f71cba18f41e251f1886a04d403c51ef88de44748f6c84321f147a63cb879b101a1f241ea846b23d1466e235919aa3d7176c2b991aaa3d314548cfc5570afe467c0c551e78da215a428251e389b6123c8f1842b23cb16441fe51e3891e16cc1fe51e1902220543d38793232b465405951ab8a32145434586bd0ce54656005804aa1ab136c247857307fa18bc2a546c7813e46521c2c6c7070a1caa638c0731bd231c406d83c91c9a356c01890d5002a004c8d58e5923aa465c72d91df87fe1a9a8d5cd5b19e610d48ef843b088e11148d551df9ab633cc01880731bd2036c1e48e4d0042477c6d781350e1e053477e87990f1a101402551df80e637a404f814f237e3bf41ff87970f6e1a9c42a8e5aa1ab31c46ad80731bd20f247268cf321aa10d48ef50d598e2356c0398de90792393486a91df9cb2471e20291978062008488d908f2239435663883c91c9a10146388d5b00e637a467991bf21aa36ba88ec0212239435609a8079238601fa1e4c3c919e610c40159197081a0f8c75b868f007e356c8e38e5900e637a45e28bc908960fdc1fc845d0b1a3fc433986a7093a10ac72d84eb02aa15740a2817113210f268cb8d5b238e396472f8cf3086200ac206803f21aa01cc6f486a71cb60f2481e8e5ca3bb023411d807a8793133c22380690b9a473c87c800d23a10e7e1e4839ea32f356c8e38e5918e2102c0398de901b600c48ea8e5b232e36bc2738cf31d6e10c401583e3089210ac2c7844919e610c42158bc51792476e2f190faa3b311741fa51d78b660fd28cbc0731bd20074679802b0862027c268814f237e03dc1ff87b907c61e948cb51d582aa15748c251d38b3a168c33951d19dc610728e7d0f922ee1e7c42351cd8bc610aa8e5c621239321b43ce51c799e64716218802b2371470e1108098a38300c420b51bf803a00c488d878b0f121edc7638416a37b082c08851bb829e3bf28dcc47b08160f8a8dbc22100fd46d601584312367023477651b180920a840f781d4a35f15cc28951ad8866184a8d5ce5f1fa6) (ReplayFast.packedGroup 6 0x2c9458b80e515ee10f4041450b933e28741948a2481cb2bf4592815b15ed038e14e829b2581033e09e8362818f031c5168a230626289a063c0c7144a0c7c50f40c786320cac50e4053818e1bcc3af8429084a014c3ab87650eb64a2c31a4053819e031c37d80e3247e3da428584dd09c206ec029809481c7138426d8599254e0392029c0e300a6029c841523f89c210a421282550c823e7475d86389ed3031c285929c81cb03140bc40c781ca10a406383b71ed22856112820e818f039427084df247e3e7450a80cf084a4b2425184b707e9030e06380c300314b2696280e5019e137c2708517247e068c7b48f9c8ebf1d7c95fc40b209d1d7e32f829d0852084c33785090ebd4ab67a58450a42f100c00f804a8ebf0a747ce8255057a033c3af80eb1dfd3d4622080848ebf10a414e8f9d048a0a6c06780d720324ab40ed801b1ea21d7c56c840517ad3d4655d8b1715ee11040188f5101091d7e200840715a1039634f86a9019e0bc42708429084a039425c92bf20924b1496390451d7618e43af92c5208a10a421085170b5e485a963c25b04ba0b32962c13d25871bec28b52c1827a0edc37d8360a57f1aa43378429053a084c06780eb097e12b482785091f3a0af412a8eff053610940ed801307ed142611485aa83a3097410740cf83a2138426f80cf027a142c284865f0cae1aa4262923f1f3a096c7b484931ee54af675a92bb904e114a95cc82708a94ade6b58e871b7e3ad67618ec7088a3ad295ac7bb105948fe75d923f0ee54ace49488c9015a2542957c59b08020f5a955c63d2459141e187923f0379074621480cf0a124aac28381d1253708a410945078d4a1a7c26241d1a5563e7412a80cf02760744283809483a310a495582131f3a4abc0e8929b037a096c959842123714ace21285ab0cde16347b9804107fa4ac60668018a55f4aac7ce80cf085242bc122813b022e138426d904915fa2c944c58af6a55b00940ed4507804a13742708425007e220c7b880a7019a141a955c4250852138426f80cf027a0a7475d9029058a097482485af0c754aa635186a10c754a6e27084db254e43ae8758178a50f4124379847d0a2d3ac6018808087bb11f482440cf89b613841ee84291d62145c37d86f30b324a1c9538179019e032c7ce82550032084c2628761037e01b6036929aa54f0e1c7ce4eb187ba138426d8eb1254b05e4951c38707063e72758c3dd1d6206fc06780cb00324a7401292a1812a0dae10e8f7a84cf099c0ef836aa53f1104043529d88423f5a94dc02501293ac623e83dd076e4a1c21284db09c20eb40bc82cb057e141e82485af1d610f76283851708fa0f7294cc44108a54a3e7a58452966b00841ea4ac388a600848e045c38b864a3a444c429084218f430743dd8a0e10841ee863d045248b23c2c785111127662dd89d8932b103c1fc475b885210943acc6a30d4218d21eec1b9076e0ef41d683bb085210944ca83dd0eb618ec12281b909c2137c91f838f036e10843ac8ac3166a3f5c04a52978062013294ac42904252cd6210916509b610a494a9297209241842c98b3504254a5e583826d0fae3b1c57d915b164d4a56214821704252b0e270842908422b0c824859304263f5c04a9061166b00940e3840f00c52b0e561916515fd2b0e5618b3516e64a4e2038989806248ba3acc1b708423f5c14f888301290f760dc89950eb2141c27084df076e48fc1de83bb036e136c2148421084a1dbc31b86a104b64a4c80c83dd0b2641244c4829b252a00b40ed83e500b2081a94acb0f0536166c52e8b0887bb06e43ac842507760eb43b786a10a2e0f7475882cca203007c88043dd899219bc1ee8f00931326245bc52938852109431b825b0eb21dbc3508517076e0ef41dd849308f6127c7b982ab07f219bc009803f0b56081c0ed5233880648ca3acc429084a1d643b48634932b141c28b81b909c2137c1db923f1f3a285425081b9076e0ef427084df247e141c7ce85af0a2e285425a825b0a2e11ec2d586a320920a6c21283f7002600fc7aa81da9317027c948498985362d5c5e68c0102b6047c4ca8989063e262a535c09f023e4a4252ecaad14d60c7c52e5291a2b64a267608854942b18cc314876e8a0f06e421484250a0e1d843ab87650c6a4a2426245c3942a28642e18aaa942b17142df8a14a51f283454485c115194a3600a801301a94a2e2d79048a5130fc426552878d4a138426d80d102f2166415d8387208a4122942c5cd087e1fa2941c14d0a994a0675780f6a4ff00fc075927d8046022c02f527b9052203488e52778af249da93cc4cf087a1fb293bc48f218d147625083f68a2f145c210851ca37f04648df5275860e0c3439552739dc614128eec02323b949c63898536a4df04fc11b807ca4db005403c526b89ce05942a65269813e1344933cfdd016e0c7c28152658db6140a4d1c4d11345498e11792618bb2084a92fc4ff24b2268a92ec8430a05496e3fe8846a4b31efc423525787aa495642184fea4a7108c928c301042547067a583d48f43036c08c809f01661e847638ec32381493e009801709c204d42158113041601fa926c3010225477621b91dc90af103c03184ad07ed186678f81d48c23184421186188f6707ac2d9456f81c215bc3d98856a49702f40c180e0a4931af435f842aa48f0ddc38b52458026)))) (q (q (ReplayFast.packedGroup 6 0x4d5601b80390fa14d361be83c2a6830b9415552ed8c861be430a52b78e0618528f5c1eb04bd446e34186ac9fa74d0429a476d8f3e21421a9c353078917b66828d6b1cf24bb42f6911b26aa320c5f08be320b210d46fc8fd309c204d43b6814d02aa1c3c74380a523d63b5a3b6ce7925da17b49aa8c8320b237e46b5936d22361db471592b71ca60e5480d86cea56f39e497685ed086a4d5464180231fa604d49a64fd3a6aa320c73c92ed0bda008c7e993671ca53f4e9aa8c831cf24bb42f690591bf235ac6df814f086a446c3b68e2b0236177c9128e87256e15843e28fee9c9b11347e946cf810e393413645ed9a0a3a043b685ed0d9e193299cc57b03791b3e6df93391bf24d54641808b26da39e43b68e2b17c22f8c9b48829105e1edc3ed858501d61b3c0de935d829a268a367c08b00460e3c1dd83ad04e207bc36745ed9d024ce46fc93551906022c3b6812d26ba17b4326535da6aa320c88d93391bf235ac0118e79029a0594743931f104e3b1c0438083048a00bc00c81071f394ce673c911b0eda38ac9a985671052209c41887b71d8e1f349b88dbf1a0a4ce49958e531ad6021c12285df26b94ce69aa8c831ad6055499c53719346053c6b5536f804a0a9410181d4a6db4d5464182172236177c107862d0c52265601f8994a65b008c045932ca6d709ac16b826ca6d34d54641931f26714d9e1158f68a6cb04fc9ad5363826a01fa9aad3551a094936270924ca6c31c043394f8789c204dc7c3535f892616c4166535d84564c3a86dd0b70496436a95dcec725754a9e22292a6a6ab35ac3b68e2b26aa42dc74680311cf2110480d8084a6ab35ac76388271cf211049aa535b80524d329accff124494d5e763882726ab101c22953538ace11529a7c029047a01ea9a6c23d00fd3b260938ec8a66f0e5c99b534b890a14d2971c82b0f1a036c027511b8c8e1db63b68e7922364b8a866c44921994d1e9a38084a67b123c7e552e3880e320a93ad2750229446e88d8d04910f0244443511b8eda0ffc9a54eb1860e08323b6ce7925da114c758876d190620ac3c68df9248235aa3b6c40f0ed93ac67588d051cf2023c88d812d027636fc740920b08463d9c41487b71fba4b7e17a9018a00f401c280511b9a0a023c8795067811e04e48794eb19a0a1db473c933d022e4b8c0a69067046e4d3400d802319063ac46fc8d6b088200c477e879522353ac608b8237269a008c641814d011e0ecc91382891ece09144138ec71d6235aa833ce5325be04ac0479066a69b01dc03f808f1ece4d3c6fc52e3822e4d3472992df0256047c7408dbf25c63e5a9a6c117046e4d4c6fc83b326994d4e08b8119024e36fc740870f086a005403f534d811e06d425e81baa2bf457c227476d9cf24d346fc876d1a0a35ac2208453269f35ac415878d269d054e01b815301051db69a68df90eda39e44a285671d0234149a8c43524154d363b68e791a0a023c6b58441269a3a0494590591f2e04ec1418c83003606fc0dd803101ae0534864d0c900954d3673c876d1a0a4cf404789451ad611042b284531d1e209c1de8ec726a200c404282452699419e8338e80a6a3221c641534f811a4904641476d9a0a1db4641934ba67a008c046803f00c11db62ab8e79267a35ac220803108ae209c4158ec70f1a0214122876d1a0a49049a5934d84660a22920c03123f51db673c8d6b006211042ab8457104e3b1c04282450eda4904322534b9bf2023c68242f185e23c629a4c01303b14d1e3ce886d0c454d16012908ca68700fc1fc533da67a39e29a0c8510f3e020a99ed33d0402320a99ed33d1ad54cfe06b855703794cf60f7801d2677101c7f9c4410062114c7f9804ca673466c74353378daa0cea7c5c3b31f154cd609c823700ed4cce21a813520ad4cc60508161021d03ee11380faa65f08ac996c13900ed4cae0948feea65307ec0ea5327840202441485325847e176492853238b4a167c33953218b5a1c44312531f8ab24c7621e84549ecf114c7b38456a63710fc21e8e88a40f10849035319804e0f9a98bc43f262b44747a59210a62710fc22a53119df206a485c530f8602084238cc88f0e314c36200928f255d4c2e21b824300f94c261ca8270a60f134408e80f6a60b008c218906ea09704a42ae84cf20954c0e00f840307a914ee267881d1d8e15748bb8155005e14ea2fcc433085217e428d530187aa210c27e52ff9026218c2f752fd89ce125497dc0a508d14be620586a6a5ef1be430852f5842e01ea72fc4331cbd4bce16a8696a54702849518176a2f701048bd52f188620f8a901c13524054bbe1638206a5db11046b5523180621104025878d24613f2e26d84490a950a161428fcaa5d700ac1f451f7806211048fb804aa5d300fc35352e7905a1142972c37d02e60adc1e152e3802a1c3a970c03108823bf43ca9216a5bf394c0928df8a5bb04940c652db84ea083296cc8e311be170446752d78806114296ac01303b5116e174845b07854b4e22092caa5a313842c09242a59f053c07a4fb5829a3ed2966c8292597100422952c988821142960c09f10a94a9e0ad8efca53b00a4873528b886a04ec03e523f8a8a420e1c5872e9ed310d409f807e944f42ac512c02d07d12686196833306422932285c50b062e267418989a0862f142c18b831d143d287611a922c8ebf) (q (ReplayFast.packedGroup 6 0x4fee21f843d1d454fe62ac8565193d4fde11c87030c214fd662e856518a945062ec9140a7e715142a484c49c2715642b28e12a7e31a8c1fe53ef84724ada8a5c43322954fb6219860f0852144a9dec41f27794fae21f844ea7d34ed49c853e798821b1c64553e5887a135c3f453e383de013a9f0c40519154f7e0ff93c4a7bb13442678dc4a7b70a6c14e8364a7b30a7c14e81129d4b15842b58ea4a7af16140dc53d58d223d4a897c4eb225d4f4e1098f1d041d4f460ee923b0c2d4c762b0931ca79f100422b53cd87aa3d2e7a58456a79710842148616a79320a498f53c7891a19ca9e2c2a503ad4f0e23a851aa6fb1a9406882cca5d30d7c07f8366a54710cc381813d1e9941ce2219072a31f0f5c7a5921885af1054974426785ae099a6d7c4451b5d105e08c8416a31704748c549a588522692876c02121d9425e08e918ea0db01ac84b483380d641b233cc67910651ace0c086b287431d0c1d0524fa54605c24d0c435249d0c5e4d0831690af00fc42b523d881e48f286ac44921a91ac620c86b08f4300743d040538b06014a87bc04121ed1df614b877ca14700848514cfd845a33f263dc43718f50b5616a937ca65300949945335811e4cd2928c22524a14b162c192c4a4df10d4937523b868e48ea854c16521514f060908fdca6cb10d49b2529b8bb24a6a978c02b25e14bae21892eaa77f17842c952378d1a48da9dec4270c2925c633982a903b925064b789410e8625c29ddd3b508a54ade21992b6a7730ffc90d53b789c242129dacf4b07ad4ece15c9150a76313840988518a75f138423585810a294eb61bd825ea7571c0c72b53a988824c329d3c40107ae4e967a5921aa737176430a53758802486a9a5c4cf0a694ba626785590c3a4c7c95acf3b0a6d497e2ad9270a3df0954987487d90fa18d28d7c58d1d6543fe122930e9eb7159422a4f3f88463f4276dc56709fd3b2e0158f5a8ff7036c05845f58ff61fe442288610a0610642fa4e69a4f643fa730c4db235d395e27081370a35388e09391ee9be304bc76d4db7910a01926b1c21f05f6094c1064cfd8bb20bec1084c7b848601ea5eac0251d952f4e8d3806293134cc4166494d807e4242479ccfd1cc239a472b8f3f1b6e262463d802317aa2f4c6b188f3029a053c9ba8df10af603ac0de806500be0b9c79b90611c460dec1bf8379123a2534497824b0fed39ce9c892b50d8d23ce4c48c7b004639a472b88f31e7e00fc8cd805f01d605c2734c98918f6022c6f88073274a39a2737d2bb010539a64c48c7b00e6358c2208f3f1b6e022c6f8814f011a388c72b8457104e3b1c40e8083010e00bc1258e732336112c73783f709ae4d2a72bcf3f1b6e262463d802300e64ba40458df11ac6053c2008e5725e24e2c2358e69023a13442b3925ea5d301cc79f898918f6008c2008e572372438c78180eb02893cfe974812d1be2358c039939b088204d4734898918f6466c79f8e6ea74b262463d8561233639ba9c7c44908554ba603992e9038239a2974c98918f6358c9c78df10ace110401193a51cde1154414880d25d20ffc113911d1eb6395a974c98925d231ea9d2c56708823cfe0aa93531cc2133c22080691052209c763881d0106021c29a8537005e003424292790c3a0fdc2258e729cc326242078c7a9313358c79f8e5700e6100c67e8e611be211044c4813b1cd24e8e947911c8adb1f44429856ca43310f490c51ad8bb246b2730ce6119f94e860189176a72f133c28049e5880a07d44f28ee69cc34e5c730539d806210148fd53979e7e395c20193971cd210d49d085570ac239bc26d93a31b6e04d428a846b260620543c9939ca7473cfc72b8403237e358a9d0cf3f1cae100c00f80db23ee358a363c1190d8d4e7e057897ea72f3cfc80b8e56a71b090430b50178ace100c00f846f01b6049c3d4cf630f261ea48ca4f3f80e6101c67e9397202e36dc79f8df1025a4e3279fd397202e36dc0398cfd1ac600c49ce87890f1a3b1c415917708a243fc7378557273639a42738f3ea73b49046b1539780e611046b15017a72e33f49ce8829104e1edc763939f1cd24e846f8808f1ac6388c0908fdd0062262404290b705ea01bc12290171ce54e869ce88271d8e46ec6b15179823245e29cfd1c519f94e762298072a73704d40968e690ace37c29ccc407128d4e5e80e8cfca72b3ee47a484ff083217c28edc42b2002476a9c9c4e10262421a9c8c56108ad4b9e27f843d1dc64b9a9c6d38d1ac5480e222853aa22310bc888506f804e41ba8dcc42d23714526220914921fd166621a9202821304242cc538f82f64e341ff927ea71b37c44c4cfd710ee089c211820f011601cc122898918f54e2e015847b25e13f4e0aa84450aba133c7e95389891e130a9c3c44121fd4e162228082a5e704d47b0870e93cb279440a4feb9fd6268a8d0c4cf234146160aa9184906702fc979883309111fde1b986b905ee1fdc38b5383808600629c0c08f1df14dfe248854ca0870f7c2d58433090540ce6c7815b1bd53c6e8199042900f1a4c7a946dd81a205e2359c0bd05b23c6c91c43a185b619d418c86b30742201c36e537d8cf20a4a9bdc13d26d14de633c92f2a6ef0e2439753759ac6056c7375347888e4d1a9b9d17f22b5201633a8804a6e315dc0dc536d8b2a11ac1ed53698df6146250ec63f1439) (ReplayFast.packedGroup 6 0x55d62b58454aae720cc41e5571804e1044ab8514f884e107c8a75571a34e017aab7c7a3235113ce27983d295ff2bfc57e82ccaadb0094a98556b8f6e212c29b5569883214daab3c5670ab23362ab2c43f087a347aab1c36725d2050aab0c3bd0b0606faa70cb93172a0b3272bc7030866395c257870329c14d8637793609d4b159c752555f8ad23a42546c21f041d16ee5468a8b0b762832aaec25303f1556e23a8468aab34f540ea5557888e43220fcc1ff03f20b32758c2531d613abe0a78eaf260d4cfe88e88111dc61e9c23793fd013e52dc0a6933f016554de10080252a6d17e61eb83d50b2a11ac2fc5555814a044aaa9c01903d20b327fec4e1027a0c0406781130dde1c040528ffd0425554601f840f00c61ab4265506ba0d64f4aaa7c28b03660a329fcd3f91926157c64c554d91e615ac2af8deaaa97088c30a4fcd8daa3f32aa4d21918614e262bd9388aa8f0544696554584724bdaaa1c4290a35550621f8d82aa7f1b54282553d888a4322a9dc14f260d54e61298cfc9e973d2c1eb553780ba3cdc14855358ad63262a99c7030866185a938c44709ae056c938552f86fe18e212bc2572a5d54c614d81d4aa5f0964166524d826e4932a96c301041954ae12a8f9caa5315e48634fb78e3e09547db5527876a0a2aa92c4e70af241ea062c0c501e1548e388902f0e7a1cfc4ae5521880a3242a8fc29d04294f7e11893deaa3b20bc90d551b8abe113aa8cc16520f5545e22287e8aa2b1b44a36551384620a2a7bdc21f1ef5544640887a70171543e7718502aa1b47cc0df550b807e0feaa84c2452845541e1a38212a68b08049a24f8b8b0203ac0488f8a893745ec24d83fc851307e41288288aa0b17342f750c980624322a81c4cf09f950aea15921aaa031604a6954ff85360a741ae529988824a648bf8086a9fb106427e54fb8da625a2a7cc4cf18e953de10e8212a9eb091414454e38766538aa79c69f0d421ddaa78c44b0ef21dd4355872126bf45ec1fb935f07f153b6a7681bea9df45ec35354ed818a06eaa75c5cd20b553a6195890ca9cf44bc08a54e588d647068e08452a9c708c4148502b829a41ea799c47d1e651a6e368902a8d331a6434d861ea9c3138409b8518a9bf11bc64b5021842a411481053978aba4e5aa6ec42324a1536e15081d6a9b316143ba541982625062932c46f099e4992772c5cd1dc9535e1ce818c9e7b15e479e45d18ba213543f449d78b82275aa6ac491251952fe21f94bea9a704f428b54d18bc6083a754c43d1d51533e2b58456a99b015c26550ed89a243b2a65c029265d53262bb84db10cd531e4098863235153164058ee6a9874944180812f08520442a60d4b724b2268aa5fc5cd0c413dd67ba85f6a97b3b8c4169218a9771564a5cd11d108652de268846f024213fa7e4c5851f9152d63d1844ea9673f1c62f54b190164472a57c43f193952b635286a10a9d526610c9498a9571b342358516a9531fb443454a78aca115a8fec6db23f9529636d81230a01528e10b85f2900f201c155868d0a2d52863d185f6a93f0dec1e0549d8d3e1322a4dc559087a5212a4cc6db0bed525e7e38da0a92b0e5c702548f82a2523aa49cffb28753c8e2ae904b02523c8a0f8c1f10f15524632389e8a91f046c0c3548da8d60f5a8f0c01f01b64474237812723c13b3688e8ecd2249522e1bf872ea9133f1c6d45487887e39a2a42d27b089d520e407882b25ad4d663799358a4e74474237812724e62042a40c15109ae14daa3fc5b107f951f621e930ca8d31654a34547b8b5a51c2a3cc219261121661fe85ad10b151de06d9469009d122e24590c6a8eb1bcc28953a5a74a4472a2cc06b28b151ce2ac8c569ab700846ad5471891e0ff2a37c2190db651b62e685f2a8d71654a33546983de519e014822703b151962e58fd0a8c7086436d90ad825242b2a30c7230d95435686a9224a8bf007c986545d803e10fc98653e580d64f92a2dc225054a07727cfc09d1f3d516626892849cb701ac72d54578b36258aa2ac0a10031514e14d81daa8a3071c544544f8ace38eaa26c59b0bed3e562298f9504d5439e21a90e6a897156427f54498536197c33785ab03b5511e10181fb0599511606282cca0470864811541181965042a1dc1512875510e010930ca883165401083d6a87f04947f7543d80424e9aa1dc11b1fdd50e6413931ca24b047400f80db013e449281bc219206d3ba608c8ee89f3f3e7c07e543189a250c241fc18d107e1412906c5cd24191ff63fe8864a86f08ac1075253a4a617daa1ac435286704d47eb5431823a13faa17c43526c54b0e09b857f258550b603584d126a650ae9428826a8530a940ea5427826a138428d54258b9a4412a11c30128430894106453582a2135c29a510580d6135c88286c6a4a7507c1384f77a0961b6c7bb4fc784560c040999253252a3f1c03f541f9e921f62a0dc127283550763898a82a83711bc87c541989c204425e4c4cf0aba2f22a0bc57f07b950561808362a82716ac34881d4a8230e0c0838172946728d424e8a32a81f04a42ae904b107e3fba9dbc435276d50361ee85150e0241221eec51907ba145aa05c56928130e640c5540783a60062a02c01503b1500e14d81dca803108421486148bf310cc30885f90c2d4956237925522394ffe26884cf18894ff688e90031345))) (q (ReplayFast.packedGroup 6 0x2c04220802d0062007404287971f7201443db8b290862102c1f1846b16f2045c095807f04562f325bcc04b053a0a7c7ae8c0916f204349ec8165099a512c6004c098096027c26889a3278202cc05b850309fe053406b831f0aae15945e681b9076e30227aec12d02722de49348bcc960309141258b009ddb3d745c7802d165210c47764f5d971e012c0478b28980f10c4096905697030a7414f8b80925f24bc4928313126d2d3e5ab8b4f15ed2dfe15e82b105362dfa5ccc16502292e06097810c96a70a7414d8703027a0d92477c261057a0ac414d8217005a2dfa025cb5300960a74477824515ee092c7ce8b2c96030a747ce8c0691df012c1308b61042e2d4c15d82bf16022bdc2208b810d9e021c1ca8ec71612209c9a98455163e23bc5cc4b8195ee053c5c048ef91de05ba5edcff503152e3e14e929a8827159c0108e6908de104c92b4b89853a49825bfc20703a92dd603d842320312dbe130809896db01541034b61857a0aec14e8b5d841a084c2ef825e96a7012c1308b4585760af414e8b450bbe097c7e04b4f853a498a5a2c29d20312ce604c901c95c30cac18c8a4e958300ac1208b38876b106428142818cde197c14d8233005243042d581dc8097012c1da8b8f158e0a045ab8af7157e0aec15f840715822d1400f8ee70b36203c9f493a710562d4c5ae94cf1eba2d845a787ff124e05ba560caf713830a7414d802b08620884106807b04ea0752498c5672625231612288c3843a0832140c8c3050208cc498428191862b84220829f05022314017802900312316763829d053e020c042814d048a3f1408a42819712230c462828115c23b1c220829d158200c40428245028a08dc106428196fe2dd45608281202e2dba140cb7516f219ac32f829d05363c0c765823705021c345b686db025226e44da831313812b864628789104e2f6c570552b880e4e1a570d52b15c255b60189171880e47ea5edd5a511852dde7788f03046e0512462c8c317120aec15f8927086a05bc462878916ee27bc5604b77924e00c406d91fb242e0ffc9c58b6e918b249c2208ec7118a05545bb8b7b89b615cc83d4afd886a27ba462cefd2b4a2b02461cb8908820aec15f829d053e2ca457e8b8116fe045c5ed84e1026e0454584817711863b1c77e8b7a91871f14461907128862c3a461c2b1057e0a7414d8093157603c406d88c5030e0c4c4614bdb88822c7c8b884411dfa2aec5d8c0252b452e262208bb117b62c7c5c4844118e12f6e15d82bf01e605bc0a78441013e2f6c98387bb105a4d4a5edc44117b63b1c8dd95a515c12f6e08c814f01e61e245ed8ae1011a23340a2823712612f6e01880db237e1e8490b83ff08d64bc45ed552b88824d4a96dc441029e3bf48b8cec718e3209c9a94bb1976210d4905829d046600a496d953097630aec15f80f302de110414f8ba3165a2ec48dd888315752ec67638b99175b209c9894ba3853a54aa5ccc5570ac221d45924b8f967e012a5c4cec71d863aba5c0c14d053a0a7c57b8afd02aa04542738b2496ff0aec15f829d053e043463893d896f7466c55d4b69846a24c259cc29b0b4e07721dacb0100962da459c8441076a510c5c043b580563dc40178b39053a102c8dc92f11d6e2e24235859504423b2c10983b5022e172c2f7844110b621847638ee301061414281814d0aae1564266907b171d0ed614e829b0d9a1b6c3688b7f17320ed41af4b6997262cfe14e822324c12b1e10e8931840255b2496c4332279248e4478837090d06162038aba80972c1402595a5158d012e4918bb1030a155c5bd829f01b6012c1ff840317462c14015938b00322eb4017812723aa2cfa025c92d17462c1406d801d053e00ac00c802f00961e247639177167d24b621e8e2325ae2eb441487b70d8e2c145b48927826a567a491d19b167e2dec56381850aae007406d840723ed23be09b959e91db00fcabc4185960a45c45ce82bb05620efcad48b7b053a0a6c0c28bad0ace24c4493831312710616ad482bb056245c41df8b9d16f60494ad582bf053a04d44768931125a06140b788ee91db56a415d82b122e20efc5ce8b7b024a56ac09a82bf053656b44938923030a05bc47655ad86360c4c1138910ab570a7414d88d711aa0c4c46c5171ab522dec15882bf2b5604fc21a959f20ae2da456380f1023245c2ad5cb7b175a159cad4865f0ce256ac5d1848308de253aad5cb7b053e3c0c0158019026600bc5b4809f167e11048c555a9812e569404c55a784863d7aad2c0232b4700fc7b855a1813e462aacfc4e127b14f6e09f870304864f6a8a9c43322a61bf430854f9a9f231caacec40119010026004800d2509566e3e28188aaf704a4abd55998b2a17ba3dac7b51345146e28c849d0a3516462c885b2ab2f06249a5881d0f89565674b855d1d39564e0938d00aab71234aad5591a8b2209aac7c6d507321d2aac6c6c10e11562e212851aab1349e44149218aa3b46a4431951cab0f11ac978555b814a556a403c2e3100d22463218890a7db190c2bf86f708664fb48fc860eab0b10bc8a048918dee18421f0c89107c155ae0a886c709ae55aaac1c21f2a591a6e268811d0d3556064b5923f11f155fe3689504a61f087c987557d825655ee36d8504a1374554a9943938726426a29ac5350d8d55e60138f708a6b14d4abbc7bf10a1) (q (ReplayFast.packedGroup 6 0x2f2c63b8d5f1c3e2f2c63b858b079e055c5e68e6497a3357c5e58c770b160f3c0ab8e65179f4a9c0ad87970f6e268a5e6c40724312f2e0ab8e650b160f3c2ac80111ca633e4206803f079e10c48b28769011649f46da818f034a357c0ad88f68b17162c22480111ca62f445e68cf90862102c97c90cd1d6e0f8c021858d08fe11dc87d84e508561f2c2c8477d884213941f195b707c9162e0088e5300264be20abc011257e394a008ccf91cd236d40358e6d18ee100c00f83cb179e2f2c728918d1052209c415880d1d8e1e341eb8d5f22de4a5c0188e6b1ea20b740ef815902ae027c3e780110b161df2728d19f1bda39b463b8e510806398a99fc4db248546367368c7708064632969c14f1cd5467e7348db51cda31dc20191bf1abd46369648d5e9cd339b463b918d1bda3944201801f1cd146367368c771ca244ce047812d21e5433ea7285989cdb39b47dfd19b079d39b667c8d5f219e388473688271d8e20a440684411f7e37b40aa919f010e406c73850cf9cda209c7638829101a1edc2008d5f19f202347df8ded22ee00041ea846f1cca4ccc3638db49f7f100482c911d1cc93b660a680669cdb4b4c6af4e6b888200c48d992d69cd339ac63b808d1abe4ccc2208e691cc939ae06d90171cca13846af8441219247dc0a681550aae41ec1e74e63804200a47cb808f1cca43cc2b2811711e604b41de933f1b69394671080731abe4b4c70fc031104e3b1c7a890b7048a39c42ef8fd119f137ae22280691d8e1fa400691769b671b1c2b0811901b646326aec3bb226533de1de94d8879f0f3c67b4c759fda4c6426cc41f219d0f3e6ae822700e639b421f8c7500460f3c73591dd086e3d7c70f807b011637ac26c8e63026a36cc0a7919f1d8e209c83893751ca113667368c7500e610fc88f95f31ca10f3e0398e6d087e31d40118fbf1bd63b64731843500f601fc0468117026a387c6d9809f029e467c3cb879d1d8e1edc436882701ea3ba4449957509b20dcc1e74ed99f7e37ac0398e6d087e31d40119353105220bc41387b710da3b1c7578db31db2023470f898f049600bca5f85ad1106103c1fc841f084e01fcaa6c10120313b660398e6d087e3b627dfce6d00e610fc63a808b1db139b663a80731cda37ac0458ef91aba39ac22082271db33bc4a218e509cdb089c03995f71ca235742208ed91cc610d4af68e1f1cda31d4011807f022e04d46d98021029e01cc0bd92cb261a20c473587cd270a23ccaa68fbeabef3b64731907118e93b666ae807318ea57dc72884310ace11049a988291f72103486f8c75086239b401183e308d613fc2668ed8abef01cc6ae95f5888257ce2008e68ab5f20a4ad78826abdb0dac73655eb881640f290ec5af29a53db632186f72802455a63acc7500e6101c0398cf718ea35740188f6d1cda406c9174f6d9aba01cc67b8f6d18ea00c490e8deb011e387c12595eb245d52360f7880d2919487663a803100e610fcaf5921d08a53db663a8f6d2bda39442188cf6abdb3574af68e6b00e657c6220945eabdf09147e855ed886e33da7b6cf6d1c3e482c67b55eb880e01ca7b6cc751eda394400f8073080607d47f98d5c9edb33dc778840b1d6e01cc63a81c7080e3db21e4c5cd079246a243ec63510fa40e2af4c1170a09579e1ce88f2abcb109c30755e38b4243eaaf0c47707c5577e17a929aabbb111c8cf5025a04a1e6a820c4052081576e3148eeaabb3010405083f701a21c3a8f7c21f23dd427e013909e89e7166c2e683cb1e9220343f684f32a09575e220930d000248baaeac021267d43a600a90e8aba7089410955d19b3e38a40ad8d4aab9f17346d755cb9e0e2ae4ae555cd870e097a55cc73d1571572e39a8a8095731d0c55c4a7b8e6a1cec53d55c984e60b9ca4f55c79e9e3bba142c3790509571609391d4ab87055486455c180861642318c63103d61642adfc22b1d95455e37b91569fef1bdc7fb55bd8ab2133c27f8ee3105a4c7a8b2c12d22c956ee2ca92eaa4cb04ac93255b987320632adbc58d21f556d6125826c8d73175c213803f20de1ae422e83f6a233004c88c538f89ce4e3aad9c2431ed156c62738165025a043c00a9162ab5f1edc7638eae9d83021c76080f4ab5b059403355aba5f2004c8dc4fb7889a3edaad4c2f527814aae2b3935310523ee47a49462936f1be495549af82664d6a3b4c08b1e05142e3b48f38862f142c18b89b7135a0c544d749b7864e0c6c4db4cbf99ea048465f559f8e6a24faa6bd52312c1534e2ea85928a3b12d428e544b930212cc54350d99d8e436235cd1d31fd9150e216922485ef1ae417b453f8a8614fc21553b58b4e00b40ec5061804a0764170944720c251529c2c4330dee4aaa934c56929ad498e047926ea0cb119406680a6a08f00a48db501d826a41927e2c57f26d13f0601893849ebb11ac2a94eed848a302614e88c298030af4158820716f12ff609c90b897c34ed496b4b9989ce0a7414f8b98976f1c0ca694b79853600a412081d496a708fc5a9452d8a5614b447e4b578806486c8bf90b6969f04c4acf4b298ba610cc9124b01971e2c0457495a516512c065948b01176e012c047828096032d3c5f0801f08060a6c5ab844100622c0404287970f3220343c683d7252e16540f79046969f2e3c0168b4f2b462ba25a7cb8f257e2ff45a78eed176e) (ReplayFast.packedGroup 6 0x11046a44feb888210047f58dd702aa4e444138ec722e53fae82c8ce081bb11041e5956b0e2603727d0c0691d8e1fa404184cd25053cde0aa953c9c971764114929b0c2618542d2859f20d61b0433984e90855391e0aa95dc9c831fac8af87e910c6202c2f784f507a52dd61138b748d871b0c3944e3988924be420591191c5f010c2c890cc9bcb045c8b14dab83c6097a6abc2271d6e53448554c6d805a424c10e94d1084617845e8d0ab144e19cc349c69303b92f0609095d4977f100c5ded28f260522162b984db091e1a9c83d8fcb040b01040ba41fd81d6221c10281fd177a05a40b3937d293a22125dec88701d60244a5681bd1e6e0eac02f94d511092eee2119200975b17641084a2d8d924f4a4f2d50f10c126c60188973803e2792447c4412b5e4e1a3f9c5d3089a451a3e7c5671f411ea608b8eca8efb10bc837456d80024c320f0d285175905661be83c081bf33bc0f0815901be435c71741e183c2390406f8e2f0ada413a35ac4e720f507860f081590d6a391c3a7c57b09ce546235acc6d1c7215b40f080df1c5e133c2ac8cef25e211ac5e688291f721fcc27f41e19b5638e40f08d5687d3268cabb934a83c315b4636803108823fac0ac80df1c5e2ef45e0814d02b6391c2bd86a720f64334009877c82b333bc0f081591bca037c71786b518da4c1420891e31d6d078671c815901be38bc781802b1bca07848f8813f1b56037c7178431005641c423d8c6d07d236cc7238543165239842ee905083c338e40ac80df1c5e3c0c08b8de51c821d3c1ff840725e231b423581e11aad1d3e6f2856702b2037c7178f03022e1d3c636801d01b615b4ac387a88e9f159c9828411128a12cc8714707aade4c4a35ac0df1c5e00ac71c86b50ace46e472046b581b638e406f8e2f0c96101c205944b25e115b606f840b1c5d05666f280df1c5e355c04c809720e24c142088e4108d6049c0ac81e1a336112c3a78e4682b338e48388e41260a11ac725919b1c8e2f4441e90f881bf38e467786b518da355c3e78e410806037c6d58159166a11ac2cc85570b0215cc7358de502aa391a0acccef0f9e390406f8dab026a138435a8c6d1aae00c42018441086a202c40a880f1d8e1e4c415808323f6485c964814d1bca035c2ab941900ce06e492185190d820d0c00a847d22c61c1a06fc6b518da355c0188403088201a43e7802107962efc5dd809f237e25cc981888f1016203c06c80df1d8e1dec41592a701063d44964815903c215b24b9c6b518da100c6ab91bf1bca027c2208cef0f9e3904010846b2196391c0ad92a721921e5c05587b710a9223e2018b35211e485a35ac9731b56455c6f28e3907962efc5dd8d57145a03760a78441013e04642b086c71d6a4414ab592910f761f1435a83770c3a1e6c0c4924722ee03749aa888e92e738e42008e390f9e39046778d57088204d42708435004225cc2ab94e50a2925ce71c87cf1c82455c6778d570882008c21a9363026a37949648829104e20c44068ec70f9a2cd423585990ae6391c8d58155005e021c122840f12e6035c254818907ee0494213943711e525ce03181c312e602ac9cf497392e602b44d8515981d645628abc7cf1c8241646774a2da336391a3e7ce390f9e391c5168de5221f10047114bd19d8e10f42678bd11aad28b63e78e47221e28b493f8ceea21f1f3c723846f18da38e421e855929064c0a3f9c12b0fe51f3e71c87cf0806466c63647cfa3361f3c6364f01880a4782516ccef145a133c1ff846f0042495c2ac8e38945b04840958dab0fe73f1c47947cf8a3e405c88e88150f26204477187a710163b0c763846f00422efc5dd8d57252e00c48b784411ea2020c06c82dd06ea077c3e787d10fe61f040af84d10242027c7d58503016e0c7c1b84a239f564964a5b4a1f88fa3982194c329143e0ce41998a54943f0ca45168337143d0ca619683310652288a371c68f090619b478046e18dc2193c371502183960d9a788c29b05c20b32528c37d033e05da4dcc389221d0dc61b88f10936b1d4479749ad935a0c6c19a8333137126b64da89ad067229424dac323064226d2526c33506462932783c30d20410c5618a832f064e294255cd1571e0e2ae454151e3807e103401390e300c2128c8d7950aa3574e448bf9176a32b3be48ca90b8a33f3bc48cac13b013146368bb917f26394596013840d007e018a6d9c1511b6535762c28d5ca2af1c44ae54a7b8e7a29ea709c43322ad0a2610e82888743159c709436986d20e82449c4471125432e2bb933e980f167c90e450b85d6142a1b9c08b180d0a0677c828085ef0dcc17b4e7189d2556a736c6432a8939a60b494c89ccb177c8f74b8580962e125f7cb0117dd398e09090ca9ca711248f14e51803a4652710c4292355004600880729c3f1b0c2154a47948e4ddc5504ded81b657126dac0312201357e04f8121252133e6364901898ef4334021858b8b1a442487d84e50f95055e364821280230044729858b18ee009c8dc8e6502ae33e229dc82926a5055e2c58c7723360f3c267843d0022394c20681571bda4bc4235812721f220f4763853b089639c46af8bd182aa37ac5e5c2d7010d14ee6f6853b1abd162e6af8407006211040ab8ded0022394c2c5921f1cc9162ead5801d079e036cae1415799f200447298bd11b6a04b4781808f1c42))))) (q (q (q (ReplayFast.packedGroup 6 0xc43db8185163e038c07295ab0ebd03960228b2c81c70ac415d82bf057a2bfc025809f01ca56ac59291930abe047c59880e3161103962ab814d10ea03920c2c7b705620aec15f82bd15ee043457f81850aae15642b28b251662102c866848f134605342a7871f0cc9061657b80310882061422888271d8e3bb40424185808a0612596cec7104e0a760c292c8821b00c4220804b169e2e6458f8b250ab22de47dc810d029a020c763882726262cb2086c04b169e2c7c5cc8b25099e1564580829d053e2e0408691fd16112de60258b99164a2d3c58f80451052061490c4b2d97462cb2582cbb1057a0ac414d82071f862c1213fc27f171d2b1e0478ef084ff2cfc13f82170cde197c14e829b158e16ac80f81d6958f09fc10b829d005a514a13fcac704fe2de458b5453aa62407e13b820c96f32de45c78221171e0a747788d5b84fa08325bcc27f17ae356c5c78b79203e2fba5bccef9050e2de280fd01f0bca19126add58b171e190c56c94eb17dd09fe5c7804b0502356c563958b16022e3c0c2827f0b2a547213fc02d28a609fca01418580960a040c24ac7958e2e3a6add58b160217346ad558ba03e2cb480f8b8f17e6012c140c08f050155be2ae934aaa8b05e40da53558496111c86e471988063fca35bc43f0b9a216c40f869910ca1f74763824b1126263c043826d26d60dbc004852f26aa1adc38c4b8fa03e2e3c323501f9746407caa282b1057a081c14d8fc2aab71d0c4795545ab4a407aaa1c431269d407e5d8829d162e2aec57b901f2525514e01694529ab72c3c2008d5aaa7b104475b551982723c0aa88c7a308a9543e20192308a8f151c81c495f92ba257c39a89609baf377c6eb8ddc9c3b00847a548d391a6387446854e589d642aa487c90f256d53561bd827b078d53261bf872ca96f0084851846f2a21520eac98cd29e4b3c94662811919ad51fe3628edca86f33049cfc1211a0133be67786d119d54e1e1be81769e5b049c79653638842107c1be837f0aa93c960938f2480ef008c03b533f86f636aa90bc201242d4a162209442a50700640f4820ca4ff008c7b44f5f80463d7a93ec33f2535487e0ad94c0a43b419405384610981485e012934900c148060908d1a9fcb109c10a4e6f91ca239c39a88e29c3b098c46747418e821cdc4f04dd78aba15646ed4d9d88824aaa4e7c8dd119a14a447349999bea158473a495393a6273c2e0899885470a8c4a94d49883e562a670cce1002204a40918d9899c30044704811b1b9d31de6708c771bea046c6dd4ce19c9e36b408e8de6997f1af480c4c778252048c6c844fb80522dd227bc11709f613da557c12b00e52a2e0958caa942f107c21085508a4f285c29388fd0a4a23d24acc8f3079e157c03945278a4e14a44ac49358086112ca3f47e38fc632fa487c4232a850c9646888d706462392190c325126a0c8448c432586720c944874a1792c2255429888f6929f1a7c350876e8b77253c2dd85b90b8a285a4ecc9db13b2266a4a7c5bb155e16f450c42a38546253c5454aab85c603c2554c15511f11f8e08f87e292a72a2455485b91555253e2df8aae89f713ec27c894e89ef23944a984f712bd317e682821919e12ef60f28018973b078cae6467b87fe561a2c5c073177a31dc6eb8b9d1c323384781812d1b3a027c2c583cf20a6387408b840b25e211ac33d8d48973b317c70e8b9d00e5317e6708c771bae2ef47f24b9f83de05342ca940500cd162e0398d490882480462f803118ee375c2bd858b1c32100c5ce8e1d10ea05347374b9d9a9211049008bbf18bd162ead58e1d089231dc6eb857b091e49ac6ce812125f2010c20590cd00e6480462f8bbd173e2e7420388db029210c49788eb708ee11fc2c55201804a31dc6eb8bbd23c300fc07590908cf7134442a85590cf542661fb950b089646ba828c0eb007e103c93e4c7798ee38748288e1908f6102c9788ce0a0a3414462f840f213141466a480730806036c00f9051219247dc8df814d02aa155c6ce86b5079d426663b8e1d177a01cc01f919b079e158467080232666017c6ce8d4901ae04647dfc14f1d6a566a63bc0731a9257d470c8fbf270e20ac3c69099081631da84cc02f007e47ec62f4fbf87fe31dc01f840718bd31de09395f51c32159c63b8c5f0062036c8c292f9079d31deafa8e19177a438c06b8fbf024e57d470c8567099e05540c48ce10f8e4bc47dc9098977b31dc67080731a9211040458dd7177a38748f095f31c3114ee220853a9797110403487c70f8a49e47638bcaa3df00048d551e198ee47844148fb9177a3874670808b260a375c235812721f23efa8f0cbbd1c3a01cc8f0931f079d47868cd8c76a2bf049c8e74c77812a01cc63b8e1922be317a63bc07318be101c5de8e1d23c24bc4235843118ee0f3c2ac84cf243220a47dc90df09fd31de8f08eb725e21a3c2188b9f173a1a9c23b8c7683db0fd41fb858d03da19cc88484eb0bba42128f0cc5f081638648af8072a2df172c30b515f977a38746a4915788822efe2378bbe977b33845de91c51c3141d626d813b210d3fae015843520e92ef65de919b19c22ef40458dd71a920f3c03990511fd6004488cc56d23192ef6039905119c2317c20191191bae35242c08bbd219616641e78d9d25764a9a5decc5f00e6100c828846b177944660bd8098a0a3) (ReplayFast.packedGroup 6 0x10642d68533090a542a6cdc4db26f5366623783cb09fe20f442087e9101e172c88190a29b2b3ee43f6920f0a01364e2678bc49b2300048d94d8f879639026c6c0db003a48c2693c41103fb15ec0fe4cbb8ab2133c9734c398402485caac8064972714dc12287110c712e06111914f1dc12dd62208403251d271e83586149367176421b842a92eb271c4d980ad12e92d7617f835c948b4a24953497183c64c2c10347f1805a42ac4b841e983ea4cea0f2c21719b6079470082610fe237e46a2844103d200a401092cb10521edc406911d166a0f5c704846b0b2a10d4a17946703ba3f5c03d81570d0e045c04c809f10aa016402b8e0f0ae6132a3f8ccdb042e3bc4765843103ca07a45c98b9504c21fc470a86471a8a02641258883081a3fb48378a450b4216a477584610ce6542c2f1954d20c91fc67788e010052177c7ea8d4501324064122844108624aec7a8802f00321034842844b02162e023e9c5df01f50bde953815b09ae429a0f4c3ff17262e540f48df91d963adc97885a1271643ec0a285e304370c3480c41e9880238020f2c31119b6085c10d87d30fe24d9470489e100523f1c0ab81e505ee0acca2d82a51f5a0bb417781e905ea16545c98b9516da37e42d090ab091a43ec20584c683d307941308b5c83cb00a47e3826105820794109820d2506109c2ef91eb03d2188e83283fc83cb4d9470480291f8e055c0f28c3903b9079617a80291f8e16543118df91d960d147d681e303ca079c5de8fd120ca109c1fe4623a6ca38247e38b6d02ad0bde1308b7505ee0beca7082f50b2a4d947048fc702ae2e4c5ca86231bf22db69e090032145188e4f080291de23b2c855834501463eb45b6801885ef4d9470480291f8e055c1888b93172a0984109820d084e172c21184290bbe09145cc807f1c2a045c04f8d4504be111c94883891c1e15548328019005e263c3cb879d0f6e21b49e082f70c452dd69b28e0900523f1c0ab826128ce077461c821316ea177c10384270b22016402a83f89873048404f82a105ea0d149e08ecb0f7237e43d2846f004202da5c0d06507ed27862f183032ba52756231932293a727544f0873f13a5275639e874713a92d9e04d88e096cb1a3415547e7a1fa07720abc157212e36346ca8c390fce366410c8cbb1b1e4f446c98b8116ca364469395d7048a092c6cd4b6596ce2d949c1c43111063fb4837846121552e060ab90971b1a1f9c6cc8cbb1b2608646c793d116ce2d941ff8401288a36423f3ccbb253642541c0824502ae085c9a08d910bb210dc85c8d271702364c220861708024b2c2ca8829104e203476387e707ad365684b8d8d008a055c65d8d951b1e08646cc910181323be26caccbb2706364484b8d8d26ca365423791010062349aa22ceb72bc64bc29e8c5e3060640629c1d09702ae32ec10b8ef1008a02629a0c5d9085e4a6c2d3802d27a1436e0fa90daa17b007c85e929682af055c6c9530b8566097a956ca2f038e2832898c0430b620fe2804d009089d365e1228a31845e3c2a0abccbb261630e45188d91223e36645188d9108624c2c61c815707fe3adc978859508d6466c8388d971b2a4c7c2ac882921be4e520abca311b2210c49858c39212e2d9c5b28227081a41bc7f68883145e1a3c2d084610c8e19cc3e58ff102ad28c62008d270882114c4148f491462366477292ad2bad28c69858c391a4e10042208453105e1f6c414880d146244746ca4a3184824d94898802103de0f5c2ca85c1081e075c3438a30a263425c8988d8ca617425c6c681f5080e00747f98d26a55b09146cdcfd51b35476601892970f2a263a877c24b10b6219443186b7103e1f74417889304da1cfc9894b77811a2dda84bd09719752f5601f840f17a9425e8778c391b2647740468d992182482c6c884351b2a008420092af101e20ac90c9096a1df43bc956840b1b2143be65d92ad1b22349c6c98b6716ca3adc9789293048a0dac7e890ef1aae109c8ec52ad9a4e007c6c992ad27523662956d2ad19754ac620192baa55b176411d84371df23f5c94d909504a609f45c08614a21b101c90d88271d8e44328fec5d30c7e4fba877c02d1dd6442463684612705425e8cd8d96a03f1bb43394eeda55a3b9a5e2c0692a2d0bae1758f3897470dfc81c4b99870e43ba40bc38728891ebe33e832b05251eae272854a88b31eac3d78f0f102e121c204845907a2120a343c68726812e3e07f817081a7034c9584b8186962f125bcc4610202029a5b4c6c31e5e1852598c40724352cb621f8f5a88f342e421a85a7222211e4287938c961311acadd4ab3827e4c2a2dec61b0e661c4c7978a91156616e42de8ab70d5a286a476c441087e32da32fc2810ebe2c2432f8b0e85030a044768b04964b027c84b4b09967e2c1257fc179036d20962e6844710492bde79288e085031794140865f8ebe2c14337865f005208cc2d5940285032c5c58289c105022bdc55d803108063bb4917428180960a0458249c18ebe2c145b48201004a5122476cb3f17dd21d621083e48f43069c540475f81c62c1233dc71f0ccb15e47c2429d896a12bc3bc40e381c6270458b41858e2655aa086c115028503968df867b0f41038e025820911da2aec57b8441006204340718797105202143af8083029a03942ab8245091e3d64a8f40e5808a0a72071caf7021a)) (q (ReplayFast.packedGroup 6 0xffc00d8a19039a074c2fe86890c1618242fd81af171214f42c384bd0976167c1f883ed24921c24338842b099a155c3668f0d0cff11bc98046718d46553ca7183b30f660674179928d04ad16f62d38029143202fc2fd86090bfa1a2430581af171214f41f6842b0d46492499184e90b7a1c2425784bd0b0e0ffc0e981cd12f6538c0d489748b7b4e7ca22453d817e2864014801b002600542d38595095e12941fe8425089611a429e85bd0fc61bb4a3f93228b7b045c00a8a190bf61a2408986c124a21c2229ec0bf094a005400983fd084a12ec50c81af0b0e073434485fd13b2065429e812f2b1a045229ec60b005228645058148835f004c3058b892b5e1124a3840bf802617ec30480bf035e1124215853d07ed11663c1812508b106be2de81af004a00a42d38c17080a33fa2dec1af017e155c50c80290036169c3668cff1a16343423784cf260106be2de80bf0aae0094014801b0b4e1b340d78c1b182a133c2378401260106be2de80bf0aae28640e980290b4e1b3420386711a06133c90c88291f7213f428080af0156520c49281af12fd19c620385bd017e155c014801b0b2a0f5c407882b27d62f343388d1e8b7b02fc2ab8a19004a00a400d85a70b2a34546808c19087a10045f0429388de133c2ac9300817f02fc2f28b010b7a0a4a338c4070bca2c0400d859507ae203c41592190ce200a459386be8ce31d442fd85fd2b5e19c2149c0bf052600a400d80130b4e17f42ca867f080e1e1468383d7101e20ac90c86a71a3d1e1620393a7150e15643538d028cff02fc01280290036169c2ca8c1f274e3052149c0bf14321d440e98025039a006c009859f0b4e182c34485fd0b2a2824353829318fe4e9c64b4293880e0a4c3d98a87080e4fec50681f5277639fc713959313320a2c1de8e84852716ec1fd8a870f0a12841498a850cfe295a504c5e5017e2c042dec7510bf617f450486a30d7d02fe3a885fb0bfa16f405f8a09889618d205fc5bd017e28643518be70d7f17ec3048a09210a1afc99145bd817e28642cf8e952a9a286400986a71d222fa45f386890bfa0fec2de848d1d2e1b949914671889a18d205fc029002602fc3538d0c817f02fc2d395cb005217f42ca84cf08d61b34543855b1a261be4039812b19fe193e92e90a2817f182434485a71432572c24186710cd211743a881d3004a073401480130b3e17f41fd95af14121ecc88482b51e8e02fca8887851e32193c168c09512b502fe2ae8a110b8a286c2928ab714c612e41688987008e02fa50dca990f0a3c64327809512ad284650d852514213d1e9f08e768527295c5178a0d152229cc16882690e7e0c9c1b78f470525572e01280290bfa572c2378a85080a305aae5c0290b4e33faae1c013002a1234234842507ed56ee23484251c9556be35185fb0c121124215924909c64c8aacdc4e52645564e2af8a86ab172e24824554d8f664252a8fc4692645286630485fb0b4e286421290850b3e00542ca860b00522e24375801b28fe4c8c7999142a8ff2c6c58993a7165d2866344860b0c1217ec5c480130b3e10ac4ea93f12091283e25584688ea3182c5c481cd0b3e17ec304860b0d1217f45078751210a109450c87e524c125ee01280290b4e342460a897b19c53c3601280291a3630644bd8ce694331a8437c8e4a8ea31aec3508029002a1d4479792130e62442c37c86f729ce545c0a487e313b1283e3508a0e8ea31d4478c82b31e19283e224947f08552826009844b07ee118c89e497b8bfa07d40e68a0d0c16074c504897b141e02bc4cd8a0b869649824bdc4b5096e12bc50c897b142602a43a3899b06ae282a4eac6a50d7e27522f4c5e9085e0f92327d5130c9e1c32a8bc2c10e4216caa88ca130b8a2a727bad2f11d6e11ac2ca8f750a05495e00e846f080a495a9b7ce05025a344a973c2ed25cd3f3e0d68fce8d6f1adca364805844a4dba3c1c4590256335a34bc6c10e1919d617281d4855b19d44028697055a1e0a22cccd1024e33d2070c03b28a902fe05f845901c153ae1bd8273078d1e163b082ea8dc31b843c282928f5f0b3c3d754e18b0a3c7a0d1c1a31f9d527688d86108a171a0c285483988f6145a244d17b07f90abe34e82af10721222a2dccd302323302a29c63503d618e2a24c42f0b4e184aa22c40b1981402e404900aa81b1dc42588774a7db10bc1f153d1888256bc22a51cba16e092c22391caa6f71bdc2198643046a4fb430a94010b4a455423a8e5ea6e7071c107499d863e26729b4c6a529390f362b2951107994d869b9931ea67725c484a52e783c6205a84dc23f21354aee4f09322a51f2a7454f874314ed4a0e23d9500a4cf160c9b45217881e16bc9a1520f835e018a8b3cec70b9a1fa4006898ea29f0f74a06847526c13ea61128fa8a207176487ec22d256d429e35286a307e92a965528aa70e8629f284bc2b7056605da7d6c2ed05de1322487c5fb0c1210aa3f9c703121d17a62f487f28fcf089c3f394669f4f2044771881310c604ac36d85031e1f10642f74e41899e1b448b34923813e1344237911d1016204476187a71dc6499a445c133046e3b2a43cd2491f4d1c5e16082b3040d194e21a807e8ca320a441387ed1d8e148c041464f846a190c14546258c4a21e434b864f0ca2248c38b462591163c3c38b8653090d14ce38990730c4a) (q (ReplayFast.packedGroup 6 0x10c48b656278bbe4942b12c4e72a51588e7878b092af5581eb038c3e9f4b007c9f44f0f8db63c3c7d25621886e10c47404f9385960b140b78f92ac3f1654b0ec5d92a6708b4a9951218ba6448282bc08d20ad586e2b5895a9bcb37940c55619886a3932b0bc22b24fd4fae21a93eaabcf579c06f83990b15585616582c502de52b2b09c57f0dee10d411d8643280218544a791f90a25287e37e8a1eac231c0c12195b3027e006c2fc50ad8db6159c9a988291f723d248564077811a01dab07c82910623ee402887cd0a0a0014195818c80ef08dc09980769dbb11344048edcac1b3f1c1e7560b911604cc04c8f02ac13308c7e38c289f4b1b6c7d256079f8e31ba3adc44d0eb63e3ab02c0db1e6d33ce00a8cf2ac071654b00c4370bb23b7aaf3c3952bcd3b7622687591dba10aaaffc2f506024f0466055fd8252047461e55fb81322f0a72ec06b1cb9549e2268808aa2b18fca8a42318462549aa8ac2390dda48b2181c30304252cb64368f450a951e8ea8a87a31659508617d825d284138361d08e0c822b029408a55f988de4702ac8c23700ee080427d83451f8540262679008a51337dc04f928922553ede3208fb6a82f11049d15287ab22486a373d417250e1b9c7998514abef092c91752b99d6a157c95c55f5813e03eaaf9ceb725e211dcaf6c9e121555166a2c95d5904e4dd2ae6c46f2b970084addc40123812f1e23783cb1f7220343f685032146172c5e355af822e3662acbc46f09fd45fe8bf9218ab27086436d8f74ab1b3ad441354a18b3652849655575945e01bc4e250efa8de0864877554f965a1b542b29006aa9b28b4109553f88d632eaa97c02b26cd546e0958cbaaa231b6c2088f74aa1f133c2ac85009fd716547f5550788ce4c8aa78c8410f4a00124e3c5d9138d53ae11b8f68a9c7559c66b54b5823e0bda8ffc4db23fd52a61cb8270a4b34ff40ab51238db617cc7d894b48dcb1b94891477b8c6626e214cd4a920e50a5e14b82990ef513ae27587caa01f1a3c80751cb9d96045c7198d510ace1044978846b2396162c0998da509a2053c27f92591dd1472e20892f108d638cc6a884410ace55ec771882d08a925b6115858a81731ce439e896c816b17348e540058172001405a4337a2fe391a199c3370666246218ec93311c20c74494548793b24eb22e1c5bb1dd6170aa3fd0391c3e1cb276aced521191a0e341847f2631516e01f844b288b103c1fb5437876e1de2a05c2290c2d4fee3609018a7d704fc7e245f18b9a43bc2f853e19f8e055a9e8c01f2a1d4e7e64b8c95112631926c8c4531b22470231bc1e30c6d4dfe7e38170a68304b48355329988e325462c888f18654c06092811f02ad4bbe1868140a5db18040ea52df8266569a76ac27521250a0e3b2828289e313c43f641b183623b52946c2b725dd499e1c0929aa4bb33c436d8d0099a3335c36d8cd0a41310a4904449b857e126a90bc13d24cd2e3e0c88b8e9b3708e49764ac18aea366a23ccac108f1293621b938c91df0cbc526475f91de1d7a898c44b242d41861149340a087112c8984ffd853641827efd4f329e13db62ae95969e8f13749e14e53a1aa394a35cc4230d713d0e5a78ffc89370adc24d4e2188463882786c4331ed9104e09384128ff700743fd4ef3887e55d2742c401290d174622185d09c3304a4a054be18d1e410a3eac15b02ad0f060b3937e85bf0de416f833f07811f0e3e187d4979b33c408f8cc095334d6c3434a8ba8260762542cf1f03b90dee1bd952e85070a0c1e245458a8a1f92531d4370b02516a50dc68b090528661ac95069423284470c839d1bcd28461cb83991bb1282e94d86c11e412826ae4909493b30ad477949d596022f5a4bfc62b212925ee17394ea92eb3a5c7118e9c924720ac3c692408f0b4b7c9e047838ace4f423b3c1f523b11d8608f802112451a2634485aa8ea30adc7a146bf99860484685467f89c224b2338c1651fbd182e186929a8a7b1594a9f4527a3023fba27ec1291f990f662cf85a50b4e14249cd43ada236186214fc01f0806463a052c29f014a4c8a0d7c2b505564ca205fc3ad035e009401480bf0b0a024a05fc3ad035e009401480bf012a0ef404940bf817e17f43058b89035e1b9437c8751002a182427e43ad8bfa182c50c80bf171206bc37286f90ea200a400a83ad07b21614149c45905250f663bb853d29e612d4255951e875b06bc37c80bf14321d44014801b0b4e17ec30485950ece14f42159085075a052c0c983d887d711bc6da43d988920fac2938d031a1a4e9c68f43ad817e17ec30481af0a7a10ac2d38025210a0fb421d87610b2a17f43058a1907fe2e2437286f9039a00a400d801513b21f8c22c810f237a0eb40a6820f04be0914164932307d611a423583d91a1634049d38d1887b32a2c04387971d8e2034413867107b233fc5988c148ce34474683453d8bfa182c5c481af0df2004c304842513aa0ff43518e4a89fb53cc3bb9323096a12acadd4293829623820d7c53d0052169c1498d090b4e00a467f81af0d9a17f430586090b4e00a40e98a19017e0ffc6818d01087a133c2af921914b622c445988291f72365405784fc852706bc05f83ff143200a400d86cd0b2a0f5c407882b052619c46868d0b099e156c33f4671a94e34542dec43d2a350a4e6908d130526346a29ec5bd017e) (ReplayFast.packedGroup 6 0x524b7a8a650de248dc89781d70c1a4212444c75711121bc47a9970491131794b72863d0eae0a4c22585d30eb22224307842f11fe16143bc94ed1ff212b449a4757adca29943ab8025007e5bec02e475794ca112c2e9863d2dca0dacb8097030eae5c2c0a485852e111d5e3ab83bb28a6081ab85d7012dca16140df5703ae022994b8185852e0e0524b7297099e2e06f2b81d70114ca5b94b8181bf2e0f3cacb82c22903ad5c0e2c297018c7a5b941494a658c7a5482529ca6514a60c7c54048ffa7b223fa7fcc7750ef21c847fc56ff820a4a6ab7ec01503b95bd62f28b01162d295652a8072adcb5b94b7a92a1004a5bee1018b652b195a6e30286032d36075ab7cd06500315bde16f929aadeb548422592a12dca06de02c81b726855b9695096bb804a44eaacfc0252b195486114861093ab419477d4901ade2548473e48ff9602275456c8b7100e65b945f3436991fe0da44804941946e06de31490948173250405c959f127905660db8159037d28e646b88e311ca0da446c4a3787fa12941fc4a29947228dc3a18a28a8c3112c24a84e307fa189c2aa4aa589ca5182551cc1319e25b8c65545478896189c2a383fc94f7112c31396ba8e8323943a088dc94f32a9453d8aa30e7229e29f8c6a527e15ae610381e32129244e2c3809b2d7224e41348912ade7548c4a0491f9272247c132891294db0e5c53b4a5f94be2ad418f8a6caddb47b43ac830729cd076e15a863703b55a4e4b3896906d224ea2a4d37d0dba1524a294f1781fe4a6a570c44b0c663c5c22e83fc94df2b84530831314dd563611481dc8c6f4a3431b8206a3db0e2c1c386388c6f3af431b4f178d163c5a8c8ccff07a6342c68691ed19a936b668596931a190a46049829094cf44bc0874a55880e100463749adab1a32ec2378dac933f45ec1ff904323223bea4cec9ad135226744cf49dbadda34824ebcaa1153a1cf453b499b9336275c4ed48ef889618d41f88554862b04ac68d40c7862a031c4778a550636299ab78c4070802321a8c7cd211a12346c610801f231d5bbe0ff917b1d715baeb75855f2ddb156468d56eb9a2a15946904e1b8c7e096470d4f639ec610f465d8451105220c440687cd07a6062c6fa4f6399b23d8c0c54315871e0c540634f638f8e1f344068f6307a639fab74c56118a9386e70d837f05153a969be917b1df538367528e0cadcf101488e56e5880a1d823cac031088a4a5c3ca8084adc7007c0f456e188d6102c97856df803a07a292bc12b24ad5b762b393f4adb7036c01895c4adb3036c70356a1ad424862b6bc03123555b5611796caada7100463056d1828a01f2b67c1690e4e153ab66c22f27955b2e7788ecb025a0262b64cf4b277615642b284411b0951ce2b39472a97b52f4a8756c7805e0ff2b62d12f22795b0e0fa8906ad83412449656bf88065af693d92d6a56b10f495a8450ad7715241fe46e5891a124c37256b98136161c48245e9a5f2102c00985e897271104763881d17264a7ab5bc1231d693f360958fcca5031f1c3e287b71d8e4a02b5ac40108255ace0a78ee8ad6320c43e6882702aa158475a818b1b5a0e546cf56af8afe3f7ab56d09726995aae8f793e8ad53008c96f56a7a146210cacb464f88de193ab52c93505991b9622590a7208618f42c28f730dca3f7a95cc44125715a8e013841108ee4fb2b50c8291f72540ab4fc15b13455a767a781bca4231b548039210860708b418153c5847e4f12b4dd2491e4158ce21b9632a813158ca045337845241ac308525b9f9a496c99b49e3a92a0f144f1806f11e15a6612192b6ad2f10cc11796428fab05543ea482382d2219a239c46d08e6208ab4ac13900e55a4e2ad8d129bdb31f46f98ded1ced5a4609c916098f758dc04c8c7aad1f18b4aa6842aad1b0a8419e54cd80b25332b45c2c7014d5a263f2929aa92b01ccaf394951bb54bde68792f71a255a1e4f090fa907315fc41c56858bae3ccab41c36b19095a0617f86caacff24141348938acfb160490253ab88664eaab3dc4dd264559e611f92f6acef40f42579110aceb43ec39187aa926724cc0d48a68a24310cc31e9120aa071564a81567388d62b0aa52c4d1294949ae2bd926aac57175cb154b3588d62cd2b38c57f01bd59be2178fecaccb32c48388cac8f873464b328d06849f093c3e1815e8903161424052f78c7a4bda41cc6fb1071427e04880eb213d59b609e914eacd7052c46e5669a7de39529e4d2792791599e26e8512accb41c460f43b59e923ee436d903702560ed2b31c5850295598600a91b6acbf0494008565d9e0e19cab2dc1352171596684a929b02020c1c00c803d04bd595e1228f3e84373ffc10d90aaacab593459c5653899e1564803931eaca304ac36d964f899e3dd2b26c12d21a1592e096808f1e05546e237951aac9316040df56478bb63ccab22c5db229d2dbe5b78ef8ac87176495b89c6ac83184c30b86f90c9558fe226963d9f5e177caa6563b80524f4c32c86670b561f9a01dc80513c210c47eb82270052177c7ea92c72032096c5cc803b0186034c06a8345014642ac0ee5639827256fab1bc1392b4d398e2ec822f1cc55636ac69218ac6b1d845e083bd076623cab19c22f138d3fa60968fe8ac6309147ea8e82ac5f0dac64b562d86d630d2a7ec6db29fa40dab15c4e508553cfe79f8fd6ac53)))) (q (q (ReplayFast.packedGroup 6 0x6de0d1805d036e00fc2d282ab056e073c2e99407064a112c01f93f10c160292192c0a70cd24f4a171c15b1b6106de0d1802500ba0b8c976844b036d0b8e0d1802505c6015c11481d4862f00940ea42e385c6112c0d1803f27e2009402e85a50b4e301c2e9840f1df6018c249848d038e179c5c486e5288e4c8c88d95510e4a06a431c8381062e23cc55c860924910c86225803f27e200940318efb01a6511a171c36b012d07262d28c070ba63b720dac44b007e4fc4ad196c4834701742d2836b180e174c0d1827f0c7a18042ff85fd03925b140a487e3036a142c77a8f27012a44f4516899d0b1623cc46988e511c618ac17141c988960ae416493f10556081c80841b580ba068c2fe85ff0c0218f42d2836b06421a1c15593d5056e0acc04a81c9037e06d489e854102f10c863f1805d034617f42ff86010c7a0dac2e985e5254244f451680c70b1623cc46c88d1073a09a451c911b119d096e190832483933c6c34a88e511b2556c47141a380ba16942d3859506d6301c22585d30eb20724114854706f6068cb7a814b02923c9c3028193035644bc18a94e7121e425418681d504b64c8c009873d1ee60bac33e84950a9919f633e814b0356112c1bd81a3299221c41ff848d099121c63a1895f2dd636b23a1d18f1a251cf624c80d48dc318140ea467d834e026a2a3c05d0a8e4f540e4814902964a8433e8165267119f602e85472542169415582b5056e4f54343844b0ba61d64b7a81c90292052c2d38595253603fc7e487e511fe181e68996f1231d151e2a3805d2542112c60385d30eb25bd42d281c9029244bc487814b0452169c06380ff02022444b769095061a096c9918607092a49aa303d1f3091a06f42348585096212bc3f288ff0c0e1836b788d128c0f249419a894a8a8f301c02e85a50896174c3ac836b2dea07240a492a1225e243c11481992cc61dd438d8607014a151a303c29d1fbd151e22585d30eb21dd438d914326451516b75928f231d0726114805d0b4a072479385d308960dacb7a8605062a4a843ac8c070a890cce2a3833312560ce4486454791aa234419a88e48a8b3c9c47084590fc6299c0cb84f7925202a44644315802a07520e4d6f50896174c3ac805d0a8e01740e493d50b4a0aac343836b254208a494d84f70d2a11640df81b51aba0c542a288fe89ef066447087790b0a11620e4c36b25425bd4114844b0ba61d6402e85a70bca151c0e48a5503321ccc4708459127624a44b489470cfa0b3c14e86e10b0a13da302c71705ce18da2a3c6091c950726194891111b20c9c46a41998b16181c88d893b122a09a448341098e6a2a8202ec109007e009430696e506d607240cc854700ba052400c81012535017601f805d055619642e996bb27a600fc02e8b6527961a1c22593f11ffa25fc17082df06fa04422a3c03f004a070c207806085c71cd447342e181721d0a0e4c109007e5b940cc805d16ca548202ec02504060b8c02e4199ab3e04260e482e10c0644f408496ff02910426170836b03321c5cb7281c90c0644f430686050896492479092450a8e222477a887102121f8c46c88e30e7a239a084d6e50c1a0dac0cc8ef503920b84302844b0c06492479088710e2e44f492285471112174c76b8109123206d48098eff095224d248cc4590b0e274c46c410982124a6a438c8f3062a236446a832711a10b861b581990e2e07242e9844b2dea18dcb7289190c1a0524170929b061a21c417692b292830c9c49449198332174c225836b2dea1c5c31b82e105da072430688891dea5b9411493372b1a481c00a88e1021e11640df8ebf0eae23fe47f893a9217405403948ff92ce1cf44b541c9aa420dac306819911123bd4b72890b029605240bd929b12fe040405c88ff05c207245de820691ff037c47f958c92232444a748918921754841b5860d0332222477a96e50e86237e4bf80b88e8723cc18a874311b223940e1832b11a922267aa89350956410a3a1c8f3062a1a5646c88e5065e2342303c8f305d325a44b38743127506661b5860d08962224303969b03320ba4a4f909483331834303869508960dacb72888911be05ec0cc814912fe02e406f913b11ff4dbc6108cb9003607a234ac687095a12fc96a8efa8333181c225836b2dca183444488df04524f2c0eb94050d0e4b643f1810f033205944bf96f3062a1a52303c60706d61834b7b97048c0f112c1b596e50c1a222446f860711fe06f411493491112112c4a0436986d2242a47fcf170291235e488874312311a562c588f312b259fc514460788961834444969b06d6112cb72860d1112237c0df81b50d2a1a1c30393cb280a4b643f181130a8a23fa303c36b08965b94306888911be181c46b87e302ca058c89e903911ff02e43abc31511e51a56225836b2dca183444488df037e06d4b7a8c0703ae4b5430393f111ae1f8c0b1913d0eae44bc25784bb0d29235e1b596e511b2239446b80730b1657ac55148df878a11640a588d9119e237caf388ff2d36239419588d50d0e170447148d78ba60c6419788d711a20424303908491ff162c0fa8c4e9113548430682291416075a3abc44b146e16c477d8ea5094e0bca306c60d0eae5b9431e80eb052518363ab863d06d6112c2e9860d1dfe0bb438b82bd0c6d1836306970714c9183631e87570896174c3ac8c071112) (q (ReplayFast.packedGroup 6 0x5bd433980bb091a096494687171e2249141fb84af2dfa11a212cc421280a4d242348257895e0fda05dc05d00b608fc06a86ff0c121be40868603085e10dc05d809b11fe2404300410d9e3e1ab40eb40bb80b6035437f844b0ba6180c3ac86ed180e10dc02e96f50ce61824210823f0176078c0eb940526920d6c24683f708d212dc04a81be8177016c06a86ff0896174c30187590dda301c21b805d2dea19cca2986f90c1210bc11f85e5278a3cc477f810d12b612347d684c507fe11ac47f80ba821b017421b809481774bdc9fc8291105220349818d0880bb174c06a8603089618e4a29875900b61be430486ed0dfe10bc21b8421180e186c13093df04b2197c78c917b133e0b3433980bb0932028c1fb8469095e12dc87a810d012623fc02e893912ba25844aa82db06de1892086c161021a53b413a899b06ca275c0cac6bf06ca15942af8d14821b08fc2f2819111fe4bdc4ed895a81ab016c086927d01aa25fc0ca41b191ae245a0cac0d50c7a043478f805b054a17fc31f827f086e108411f844b0ba6078ca02934927e206c42c38095146e02e42d88629032a4b641b28df1131106561a281a5032a43d41c682cc8363016c11f80d50c7e18f40868f1f0ba6112c13f82a503c617fc21784370bca0254b79860725ee276c48285c112b9043606a85ff0c7e016c11f81d7021a0b9cb5c410d81aa17fc02d823f03ae18f41b3835f05ea1f9408682570b0d04362e9844b01aa09fc31f85ff00b608fc0eb863d06be1f940f18367086e04340d841e38e2e4a341038ebd03c618ea12bc05b025e035431e863f111217fc2178437047e17942ab81a901724bdcb78845704ae20a2086c05b01aa18fc2ff8437047e0d9c0eb812f02190a46229843d1a41095e3db8d1b2782333208ac1150493156c2b28e32821b0254ae340d580b6035493e810c822b38ec2af8e30821b016c11f861101aa074c0e582a50536165422585d30eb210bc21b842104ae043414887e51e3e09241b181430712267c8f6872502290e262c385450e8636b494742918e361c84991917b0032028c23296a48493174c02d823f084210dc21786110b2a035415281cb03a6095c086829b180e17943f28f1f06c604bc1248557035205ecb49893284931654225875905220e2404a83f101be4a3c12485451b590fc648386351229092612485c4852345ec39680190cd241945f080a701861312086c29b08961d64a29863917320a441f887750ee212ec25381a307ee0e0400b810d06c50fc678f8ab901be344c706891285230a443ba94e10ee10a4678f829284af016c11f861101aa074c0e582a50536165422585d30eb210bc21b8e1b0522544c4cf825701a612243198cf71e3e2ae43a14365a402333206ac05b047e18442ca844b0ba610bc21b836b2dea035430287170c6e0d9c1af82ef05261f9488981b085271dc434a40d5886e0dacb7a805b047e18442d285950896174c3ac842f0842301c18a80d501360fc41c7837b0c160a4c1d8871b22f6267c9918365091a24d42448469059a18cc23584b721ea053427b91911ec6245430689070c6b098c490460d9bae1584a2744f7813613da1b2c44b26bd0a4e1e387e506ca425c149460b8ba6112c1f8837b086e0dac06a809b00b608fc18a96f50c221d64217842128a6182c1d882cd0c6a068c24984af0c1918d6b7a83b1059a45ec04d823f062a18443b7851d0926183623493230d960c141a08af68c17026c2c382e10c1a180602e895a87e310dc06a805b047e174c1b381b1a4a2050a06ac05b047e0c5421b836b2dea18442ca85d3085e18041d383af076e5a24225875922f6514c31a82cd01aa067c0d890f481ab182c166917b0cfa0fc48f980d503361d0c170c2e112b51b964b3896b0e6a25a233ec44b0345182e22583ff0345180602d823f062a18442d28421180e0d7c300860b053a16143ba8779141e3c4a305c42f0c020ffc02d823f06be18442d285950896174c3ac843708421f94a2986390c6a0fc43a18ab91e725bd411f835f070247cc18a861105e612d4305460180b608fc225860129b242540ea863324511806821805b047e0d7c21b86110b4a165422585d30eb210bc21087e50c7219f43008f390d2b2ae4303467d8bce11748088efa8c0308fc1b383152dea184430081a505e6129c305c9e12a3d180611f835f07025bd430891f30986123495d45c598c61014712454795422a7c39c8a7685c325ac39b89688527050c1a094e68493101c2af959c834745ec12482cc82071714483405b80b63be40d1808b217210dc89e81450206220a0dbc46308be13120d1c5d300b6090421b913d2172068c0968a2d203106b621e92b1254d068e02d8ef90132068c2d2805b217210dc603844b0ba6098431f865f0eb25b140a241a380b610dc01482410896174c5268613249218f4790958c80bb383470289751cf9016e225836b00ba068c01281ad0a8e0a4c83e8c070b4a00942ff81b5029217f4300863d08960f140db93d5062e016c9a1862705c106de01f81b68527068c0d6907d0525151e01f894d095a5112149c1ad052506de0129090835b068c02e85a706d606dc2a3863d0a160f140d681b30649151e0db81a3004a0dac22585d306f63f3c20795a306411506225803f27e20094ad180192a0e44f2192c03f081e132c77d845d0bcd) (ReplayFast.packedGroup 6 0xba406f83f129de078c319816b11dd0d8e8f687270aa90bc6225805d05e21c7c210866485e310dc1b5819700b6182411f82a506ce112c2e985ff0eb25bd42d380d500ba4aec04d814325fa12c425782e91202251a0cbc0d50af6017206ac36b00ba016c11f8c070896174c06a81970c26185c13f86ff0dda0bc41adc3510ce60b249f8820700263df21a8c4e321090bc613f844b05720a943399245092a138c1a89460832f016c11f80d5136e0dac02e84652dea0bc41a08197078e0b141be816d10cd065e02d805d06d6035423296f505e207241a0823f136e169417585a706b61a9433194ad032e120c26242f185e2017406a91752dea58542e981b685e3016c5fe85a500b608fc06a89b706d60174b7a83411e72072404a835b0d420bc4599435b82da208c1ad43418ba60ae40dbd08502db138cacd40d586d6017402d842101aa59e40db816d056e0f1c1be8866856f0b9c9e2416d836e035402d84372dea01747c88421047e0d0430182b706b6219c0b6838302860d8a15bc44b056e0acc152924528e2189c50b92e902dd0d0621b836b036e026c02d823f01aa5bd402e8f910842301c22585d30c221bfc3768673092a24d42a691ed06820b340b581e286830174210844b1f22016c1b584372dea035411f86110dfe301c3768673092a152c49a967905b64f141528eff248a13145709094836f016c1b580d5086e5bd402e8f91084206dc04a882306820d6e225917b091e15341a8ca7b0a950d0611f844b278a0a94777924514f63e1216dcf1f1112075a0dbc05b01aa59e41b584372dea01747c884210a3e08fc603844b0c221bfc376810d0ce6125449a854d2d9e152c0b38095059a4f1415283af1dfe49141fe863305b6037c0db893d1492245a16dc95b12ce1d1c49d40d580b60dac21b85d30bfe0354131c09b24a2078e792814311c1063e009942881ab016c21b96f500ba3e44210844b01aa1c9c3919323092a24d42a68167059a0ebc02d805d06d610dcb7a80d50e4e3e443919323092a24d422584210a9a059c16682a5012a18242ff851f047e0d9c0c790950c660ff41fa801708d212d41748967036f2324494867912ad03567c884210896152c24a92ba80bb016c06a805d032b0d0c94d405d81aa016c11f805d136e06542c383af074e4c44b7a9677034a06cc0d585570712112c2e98617245a1654285860728fe39bc53180211e961afa0d8c44b2086429c0d141a588960ffc853899e832b069402d8465034a035402d823f00ba26dc22585d32dea065430b86ed06a253240f181d6832b016c0d296f501aa08fc22585d3032a02fc2fe83510dc1065602d823f00ba26dc06a85a505d606941c48095032a05c40d8913d174606dc792826283c70b9c0f142638e82273c7068e9c836f3c9446e4195834a025402d823f00ba26dc06a85a505d6169c2ca838908960e9c0d8947f0c0e1d040ca895e8363035402d83412535069606a805b047e01744db8c070896174c130863f2a2a441c50e83b30cbe1d64a6485a506ae5b1431c90b904f22bda06ac05b047e01744db85d306d60e2406a85872622069430b86ed012a44f42768463126a4a6c1a5834703ae1c5c9468eff2a89069606a805b047e01744db96770b0e4c442ca86070b4a016c1b580d5047e01744db858726225bd4b3b8389180e112c2e981b10dda02fc2fe8759227a19cc266887d08ce118c22f8557012a06944a384bb07e623fc75c94070e221f94319835d07e2045c1ad41a5812a161c1ff81a5036e0d740e58f1f11fe18cc1f885c5080e5b4a0dbc3470fca075479888fe8363035402d823f00ba26dcb3b8587262205ec2ab836b0712112c2f2922d012a44f426682db09da118c0db81cb1e3e06c405c87110c56189c3f283f506c60ffc08b836906b609a4131891a86d30da4484435b86b63894ae892b51c510d6e92a8ce6836f117c1af87e50172446c25d95c303a9035602e836b0712016c11f89b70896174c06a80df08ae184c30b86ff0dda043489e84ed08c624d40db8eff03ae4d241ad83fd217218a41b2809511a5126670695951c09115e1b5805b08ae11960148c7a88af016c11f805d071203544db83ad8b4e24041c6c5950e850e2602d85d324a103561b5805b047e01744db844b0ba6035430986170dfe1bb4086913d09da118c49a81b71dfe075c9a4835b07fa42e4313809505e340bca9194d70e8e25ba06ac36b00b608fc02e89b70896174c06a85fd227a0bc443e436f8ac6156c6fe42f18bfa02fc11f8c7b075a025447f922b0c661c5c1f8811512b5035602e805b047e26dc91680d50b4a0dac1c48bfd0712025417888df1e7212fcb4e42f1929625143a2893681ab0dac02d823f00ba26dc22583ff214e0dbc37680bf16fe4c8c89e846308be0ffc06a82f109850dbe02e805b047e26dc916913d06d60dbc1c4c0991df2050c79288e511ba1d1446c436f84fe112c1ff90a717fa0ffc2d2823f012a0b6c991846308be130c06a80ed1e710b6e36286c901723c7c1af41a586b606940ea8f31098d0a6e2b583a10abe381a148cdb91abe359206ac3ff098102ee6618d0b1abe32ba02ec05b047e112c2e980d50dda182430186f900ba0d44a6481d728a618e41738273040d017602d80d50df25a2422585d301aa180c3ac805b0c121bb437f8437084208fc603945300ba))) (q (ReplayFast.packedGroup 6 0x1044341427384e64cfa141c3550505028e27180a2869f167ca694341888614ca19fc4450ca10c960168bd081bb158406e42ad85b20ab218bc06922cd0c162f48e3885df0bbc33a42ff804a30e2179c4051dd90afe20095d6857b198478342b1887e50b2152c057228909a601487e684b301a44124207981231b20dbc40d0d71028e0518496819f160406741b585720b2410341a5803e1c620bcc4371dbd05ce04b895a81ab02644a340cf81d6132205cc2df03a9017604a894680b33c7c17580c680af016401295a300ad016e20796ae80af112c02c803f27e2015c2198c070ba644b484284df09ba4c8ca05405980ae2ca402b85d300b20174067805b05620aec13f90fd077d016e02b84330172015c02c805d019e112c2e983c5047e4adc02d82b929aa4aa202dc5d3019e0f1402d9532819f10cc22585d30c7e08d48fe91070eb20dec9c285a5019e0f0a02ec05900ae19fc2f2836b00ba0afc15882bb057a3004580865f15b22fac5b88b8502e6081c04d81f502a223a202ec0570866017405cc63d22421bdc1ec405d80ae02e406a867f00ba016a05cc36b00b2015c60385d32a661c0c9b285a501365b0422582b9058a1a7c35093f1034a02e40178b9b180a2fdc8d58b6280b3016406ac22900ae19fc2e9953300ba10cc603844b0c26185c13f912c80bb0b1402e40cf980e0ac4b6040598452169402b8c0700b20b1415d96c080b301642d280570cfe301c02e958b125a015a02ec66120524a6a02dc5a5180e5b0202cc0570cfe10cc60391fd0e064d945a98059074e0ebc04a813d0b0206c4a80914f096e0b2c57f405980ae2d4c09e93650e0647f411f85a50cfe10cc603844b019e016416282ff20924f0c99140598b0204f43818433176e146482482cb214e12dc0bc80950379015e02e919b04d2016c06a96790b0e0bc402b805912f6425202cd679047e174c0eb94051e3e3cac19f834f149a4f2c0898f2512a5015e02e840f00b60354b3c826905e2161c02e81b500ae0804225803f054a009411f940327e2301c9a18efb036e1bfc37693c680af080401f823f00b2015c77d825908c60bcc182860322790c1601f85d30c2610dc8be4259804a08fca01844b007e4fc4603825905e7174c5268096836f18440db8629123e037a152c05d004a016c11f80d52cf22a12134cc0700b60174225803f27e203541348025047e500c09782a5055244bc7fe82fd02c60442152c025047e0772134c05d03930094225803f00324194a2241b78c22189c53c41b580ba009402d80d51ef9065e01f840f0f61035602e80d5032e112c01f93f10ba62ec40db4197832e301c02e85a5004a03540da805b047e26dc2c381c905d609a41008751007e0094207921d003109a62e9844b039209a41bd85fd06fa0dfc1bc805b074a08fc06a89b7032e0bc42d282eb071e161c603805d004a06d42ca803f223e0c4430d840f00c2018c04b80d7217244f408b84cd05490bc624c829b06de557c6ff42a585e228044f682a50fed0bc616d82f105f20bcc6b9814f1b890be63ea95471a7d0bc617882f3031a1f2441693ce85e75a9c70342f1887a1f5422a882910623ee43e6818d2b2e350216dc2b71ad237dc0a78dbc856f1f5469e81511a550a9650089ff0e6a27f2134c05b047e0174012953104c7112c01f93f1081e410c5e941c980b6035402e8269039208fc131426980b60354603805d0b4a00940da823f004a54c4225803f27e2103c8218efb00c6123483291a726461bb417f940706bd07263768540832f016c06a844b00ba065c0e4844b074e0a9413f826903f600fc9f8840f03450a9611f85d3032b065430a4269847e49f418b41c980b608fc225805d007e4fc401281c9081e48f40758efb0352018c249848d29fe072ca238b5d2645098e0e5835f227a1b242a041e3889600fc9f890431d8a018a0e4c05b01aa08fc4db805d0b4a112c0cb8f39223e03ac1924197804a080c42b80e984060a941d780e905e5042654e8109153d035602e805b01aa009401f8f710c12108422593f10ba6103c82181a31df6123499187252d0105b653b8a3504d2284a06ac05b100a017602d823f180e174c02e836b02da0354309861704fe1bfc376819708960d6a0cbc5d3047e185c37686ff0c2609fc60382b906a219ca06ac05b02da59e41b5805d01aa0adc0cb83c7091e4d8a06ac05b06d610dcb7a823f02da59e416d80d500ba301c22585d30392078c1318603032e026c2478935040e075c9a482a927e219cc5528305068a3c9496c42638ba61d6430882598dfe407a0f1c23f0896125449a820704b1072621b842100b605b406a805d047e112c15292450392180c0cb848f146e189cab18554839305b402d823f054a49141b582b9086e5bd406a805d180e112c30886ff0dda19cc24a83f7095e4bf42bd8f2502862d9a0b6c0d506d6017402d823f0896078c4db84652dea098c0e483410af60be41e382c506fa123c0b6855484c7016c02e836b03c61194b7a8095047e26dc2d280d5180e174c1a08f391dba17f489e853f02da02e459941e381aa0dac02e844b0ba6108421b85ff03c60dec131857b078e1d7433242638ba6016c1b583af04c5078e22585ff086e182421085a501aa0174178848f0af619ec02d836b2dea112c2e9875900ba0d8c2448935059a026c103823f1e72) (q (ReplayFast.packedGroup 6 0x4d47b0810f022635b41c180311e6e05dc8c283ff2bb204942139668851b041c39980570b0e0a321a1c3c52bce29da14acaa105be1cbc885948b0e523cbc1cc8391071629a4357928f052a27ea146c55f0e660e6c1a1828c852b05440c0829513061fd425684b9106e2a5c0608a92851b10f42af828d1c7e33b46aa8de3231a0554018845518d620c41ec87cd1c32162a146c55f116622c439984630abe0fc48ee823b087a0eb414643f1887a157c22a88271d8e20a47dc88b31162346465b83f10f064f240aa929f0472332c2e590fe88c7337470591dd18b6007c20193c92d92172c2ca81788737157c025873307361c4c550872f0e524ddc1c5865913f60af416d43f19a3213f467d43d9ad5253046d443ad887a100c96b8457104e1654763861127421b349398d7e851b307c64b8c35086e01a4093828c873710f42af8d6d1a0e3a0c6fd8e2d02aa47746428efd0f361f24764438d887a157c22a8827103a3b1c3898733231a05540a9803914064a7c29b8539212e4d3412684d30d3a121c541883b07361fba1b4c96b0126103c2008a9086970554ac04347a7ee4db43f943438e260cb6550948b1e5e06660cc928e8637442c94d42eba7ba135c6e142e986720cb43a5425b8256594a083c73305d2041c5f58058820f0ba412d831b05d6041c3898d970e66015c5fe8073072e0d0c9bb948715050d0e525948b14850cce397937719f90c6e1748733162e0162083c733020d0bae174873300ae2fcc02c42e98e661794580805885cb067403342e188064c5a16fcaa1291629da149c1b314e50a362678d9884f34a9c3b6927084b71ccc13081078cbe016205fc35105d5016602c843721722ff4096844280b3016402b8107017e009494d8229212a0e046d5825f03aa44ec15a8691068e0aaa0ebca690636296a0d5c9d703561d1c39f8ab68357275c541873b14fd02fe083805700b23cbc04a929b0452425436083811b56097c16382c9056a06ac78c88ff03ae46b41ec80bf014a554a0ebd29b0d8208a412d8f2916ca075a12dd29b264a0d2c12d41ab86862762088c12f2aa904360978110817702ec6864107846a04348d68059021a41dc1468703086608d402b85fb017e4a6c84a825104a648542218279085604c4998810707722ccc16641078262485499882530b2a4c9c08381ef035607e2146c059021a1c0c11a80571e5e42548d680bf04f20a341dc827322a10a362198443242a17642158235235a425494d805711fe09d4083c1d50b8604c41f7858127aa501c08381b884f33cc430c410d821a169cac2410d846a0164086827911e64a6c84a86c11e423ca40eb95c904ea24544a0893a84f3043411a805907664c9c480929b0bb242549928a1906960e3483c827504b70d94470410d846a015c02c8f2f25364254360810d076609cc7908f2903ad043694d86c1212a043479087091e521a0483c827511fd043684a85d9046a286408688ff04ea075405f81d6821b176450c86ff1e62043405f81d480b3016421981d38bb208a430a41cd84ea170a0c7d095018f499c6d5405980b210dc120939a80b308a4063802500ae063c02c93bd0c22478404889d922122652063c229031e01649de80c727e2004c50493b283572d8c5fb8be506d22bca063c6110b3e4ef402c818f00ae031c77a83ab0399031e02b818f00b2522c06389d9012a4eb41f880df0b1606ac12d82df0665031e02c83b9075645ec308859f0b4e16549de8057031e031ca4581d3051a1ecc51b83f907fe118c3a141d384f24252063cf1f05d6196c2d28611018e08d417089d91dea16cc96a829280b3016434f86a103a50166114805885c30b84063848b0d5a103c32d8eb326850b8601282c1838e065a0ccc72f0e520acc32c8f38818f107caf2405980ae4ef4308859f00b2122c759899480b3031c02b933b0c22063c0638095033216942cf93bd00ae0b841748059070a0b02170c3ad0c210b0679c8467056a4c2a063c6110b4a167c2d39401277a063c02b9327058207fc35681cb039a0b0c1708ab91e2a442c1c5828f018e01cc1e7895914aa4a3c0d4811119561f8c4d68cf485c323cc063838122690b0602b86110b3e0a2c3d99377264e16942d38595277a1a5479c82e503aa004c149c3fd09560fe20d5c1a703560b8205cc0b9253508fe4028f38831f2ff40c782c9058a2ff402b823f04be425211fc6a10d3e0ecc0e9cab91665063e11f9401277a3b8402b823f277a18440c781d3074e11a484a41d3831e08fc30885a50b3e169c9de805705260b0415985b31e72499c0e989950e2d074e2ca849722160d7c0e98197012a0ba43034293847e18442d2859f0b4e16549de80570e5e11a424b8eb30d5a2654149449788ce122e012819688cf02541f8846688d3167c3d9825f13c20ad4991848d0911119e06f8ab9022a3ce44ad82b5094e12ec8eb418f876654e411f86110b3e4ef402b81cd2a261ecc4f09323091a0ff40c78488839b07fc75981f9039a034c24444658af2122a231c95b12ce1cec4b5445f89de5b7222bc4031f49110e11489c687e715a4ac743d98866590a1e1d16d2c7d0af633482bc85371ccc14d43bf808243d21d2c4490cc90e26352900e86ff10a4aa6437988663fda1b7c08d2b210da620190bc86cf112424d43038bc60c0a1b1c433143d0d6e21a962086a3) (ReplayFast.packedGroup 6 0xf2c170901727fd0cce751901719390ba698d8e891cfe36f4796806b09a222cc170cd9510523bca14ac107018a015c7088dff1c0e37dc1708c568517031468681cf80ae03140e78d1f1a063a1468a41cf820e1ccc2c382f1018a37fc6fb895b0126103c087c401150d03160838733018a043c0e7828b052a0ae41e282e9063708bc18cc13508663d7c04c807c85d31cccaf38073045e10cc399805716d250742b18e371b920b16a4986c685731c0c9ed84690d3e1ccc15c82c50d420f1c55c4295818a041c08781cf05160a5417491030e66579c1e287130866015c54186c30e523cbc30786590cce1422174c2950e2610cc399805716d2440c1e295e715050b7e2198703275604dc95b86111e8e1a3c8aa428b839e043c2b180c5020e1ccc02b910300e60e6418c91dd05d21c4c219823b070601cc02b812505f205c416f828a85d3323c09282e88633015c062810f039e041c88180731a221c4c1cc8733044610cc02b8b6908c6055465742df88662da44cb850d27350a2e17c81710516522c4f8428b85f205c450041cf821e158c08387330b0e073c1a1810f018a073c0398399020e1ccc2c3856300ae0b7c21b823b16d20a2c74a871314fa35c40aa96ad14010a2e399805700e60e642b1828b0252477402b8c8f05d30a346bb42df821e03140e780730732041c39985870ac6015c145829580ae3442146c15527424604a0441cf818a043c08387330b0e073c02b828d052a1c4c2b1833315410a562b180571d2a344426781272c065a9a146c5630e66389473d839d05171c4c16f41cf820e1ccc2c3810f0ac6031402b823905161c4c73d8d1123ba073a145c73305be2a841c78f2f26ee4a3ca4e828a84af3f1c17c41cf80ae3a54647941b107a3b1c9d08d76821f0314083873300ae380c389810f039e440c1e2949506362a0a0e7c107018a043c881822308662e1c5c291ad03a61694221859f0dd605f67388672821f1ccc2c382f100ae380c38982df15421cbc8858f2f26ee29a454f831919fa01ca062c1070e66015c02580c504c2043c21b817d073a073c38982950b0e095cb4c84690d860ae416283c71505095e1e282e8839f03140be839d021e09842af81070e66015c0e7858704ae0f1449d809900464c7441887cd1bca05440aa8d351ac204d409289be839f015c1a1895b14ee02643a896a9270e27ec0a881551a6905f60be8713020e043c06282610abe012c3998057039e0a342c38257068e0e5c69d824b16ae313c2079313069720bc413886d103a0d021a3c261078a10dc174ca83045e2da2146c4370e660b7c5508a47072e2da412582431a75073e13081070e66015c69e8b830496291c2c38469078a28445419377148505f6083810f018a015c6fd8057172e10dc130843d0abe012c399817d08d20f146f7839714ee24ec04c80230bb208bc8b1850d0c2905f602b8d4700d2098439985871c16256c2678099004605f41e28a6d1bdd05f621b82432b5e569a087c0c5020e015c087817d04c20e742af873300ae05cc04b893b0ea20f14a458a510e061b944b588f9094e14c44ab417d84c21ccc04b8cdd194e1c4c125896b26ee2482087c0c504c2157c08387330b0e05ca062c107051a0314087817d05d210cc399805707b2095c389858b078a579c541910b0d863cbc5b4860f039e0da2174c0571bc634e412b858b045e1c4c219873316d20ba4520417d8e66015c6768ccf0e260a546678ca9012e0d2a087c0c5051a10cc083804b0e66015c08791dd04762da41a3871307360e441c6839908c62a0c0a8815508b6261c0be89df026a036c611438d8abe1c4c550838d1852100c06d8a91097a261a1c6c55f02aa0e347358aca8737157c3898aa1117208ec52091dd0796012c1c8839b05d22cdc59d8c250042100c2de8a911052209c25d84bd095e129440685d1156e261c54a8a9b07ae19dc2cb80d908da3b4c24342e98abe10f422a8713105e209c410881d05d249c44ef813502ad0e6e21e8d3b189e007c2018e6b27a247043ea80ab026a277a1c8d69929d611a4213801327e10d1e8ee8433087a157c1c884551052209c418880d1d8e1f341a3846707320e6c1d68c34873705541cd44679ac24e8463c4347847653ac09f801b068d0e466a3839118b5043e062828d020e043a1b4c39914a50a562af87330529043e111873300ae043c2198b690e260da2087c43d0abe337465b8455231a05544148831000220343e6810f19f60e6e0929408821f0f2c11c93ef068e172c09b839a818b0a342af81070e66015c0878713018a119c6714469ad3204fc12191f90fe5119e6ec80571a96055412b83c52bce0d0c4f9923f08c5095e559813f04863d7c04c40c580ae041c2af828d021e1c4c219804b0e66119c8ee823b16d22a842348257018a0e64231814d25e60b6a062cd5918de055406d8a03130e425c062425784765a64a7593f7027e1fcc21385d70baa004c1c4825688d34774219855f1a7a314413c838302ad119e389855f0e6632b46698155220633c41cc82df08c6522c91f89f288c7280cb568a8287b3378c21e855f1aaa05547358c6b045e0f621f8c11b13190f6601195b30b1605547af942f022e36a4a0484d725010eb606d92dc8737441466543919cd61f541c1c135208d043e6838dfb1c5a477411d8c85003a036c6d98dc109c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c539446988d2166c2008e1c88d335a4196ce7f1b3a35a473f960d0f0636f2081c03b06f60cb40818c570816101c06a410380760dec196843101324d3c1e7839512760f1481388f90206060c80288c8820710c49a783cf072a24ec778895b08161dac75b894712ce071c081432d8862012c20893051d6e11dc2ca832d171a2e446a190ab090e122c708432d88223adc2ca930508ee10c4838804b08d2159c5fd8bf91af642ac243832d091717c410c89e1079d121e855803f0d1e3bec241c4eb08d911a601f930508ee104475b8431005611a410c83cf135e11b4a858efb00325a2c884446d807e128c8328eb922c911a601f84111d6e1654982846b20e21c1c1968efb094628cc0e3916488cf12cc4ad43b1896623221bdcd1d00760dec1d884639a0632ccaf88c1a87630dec01d8d030753100404b840f128d016e20786fb00b60ec41d481b086f700ec1bd809b07eb306c1ecc40b27310dee01d802720e20dec04b8cd919663454ab292ab0ace1e0c1e78173198e48f42139250878f504410643a39c22159c751437b8076009c838803f0822012c821844b1df6429c246809721c655c491e84ad094605cc8378f5705e2108c855871b06f61dda1cec219079d0e6e8b58fc28723179c349848286af085c10c927f079d0cce12594be865b360c75184410f064aacb068dd485d3089c51a42dfa33a140a01dce331d3200ec1748e770b3635cc68689b1191641646ff936505be0f3c74d8219072a46a4125885c85bf39dc6b98e991c6637fc4d88c8b00464d941e782190bbe10d41138fd720320b7c03d42e9807638cc74c82e91d363434a9783cf04320cb482c8d7321b6322a196ce33079e08640158dff072a35cc223824b0d9e053c113942f1b890ba601d8e331a1a54bc74c83cf085a35cc17490bf1bfd0ba610c802b085a177c1138fd720323bc416fd42f171e0cb46e242b98896014c7d7403b9c663a64748803b0b9a0ae473b859b05be0f3c10c8f8c85bf3a6473b8e331ae6343422383cb0b9a0b7c6ff8fc71b8a053c72e87972bb90ae617482b91a1a00ac21883470d7a4fea15cc2b91a190ba67488e331d32343415c83cf0db608641138a3e85733a642188e911c6658e44d78dff1b8a4f746b98171029e227caee82958f3e096201dce991d2238cc74d803b1cee166c14a82e9079d0a5674c8e770b360a5201dc2b91d3600ec5f68beb066634321a3c70d07464222199c4311fb6177c80c82270d2e1b0432e832485733a6c15c803b1d2238cc74c83cf04321b6c51f82271a1900ee199803b1a190cceb1c8d0c80772ce45f68beb00750cb60a789e885733a44719832d057201ca196ce991cee0c6e2cd82e9a932217c40790a285bf08f499689b119150ae67488e771d32166c74d82958bbe574c92882f516da37120cac42f217505060548a5a82135a8c8e9966e817f1ccc0ca81410e2202fc0844199957206cc37241958e660cb20a0c7330332151a062c733020e03140a081cf032a39dc6ff8e33073a0ae46ff82f10b0e3a441a18a770486049c4e8813306ae4f7430885952d4d06560e78141020e065418d81cf2d2e065614a856b039e050406281070e66015c2c383431f8e06520ebc1271c75065616f856b086e1ccc1a18243116210fc0eb839d14ee17640ca41d79b4a38a471d812103ad0b7e2b587331d123a8c1a183332d52360c3c18dd4852b073c0a080c5020e015c708843f052a0ae615c831b2c650a560a08107018a377c39982f10b0e22c414a83cf078a29b214ac107018a381c39982f11bee073c21b8243052a5aa47af8157022e075e2688d98839f03146868141020e1ccc1a381cf078a579c04b893a839f440c0e74141818a041c130865f03ae10cc0a082e917da37fc23483cf07320e0c6ff83cf024a477464580db00ae3a6c6e2839105be061a1c8c7c51d8e0e346b942e98282075c21980c500ae0e441cd83830ad6477488183cf07320494174856b1de620c43e6818d0316036c1d6cc45029e30c2174d1dd05d10e6e1c8856b0282075c8ee82610cbe03145ef8c8108d2036c1e78399024a06343e4882d1f450e460a081d704764774130865f018a041c02b8e111bee2e4462b843f003e100c6a18ff305162b0c0f7859508d65014903914322a5050606281411a190e3622391ba85bf37fc0a78d728283075c0628141068e0b7c1e7812507190a2e00f828a871b03141a3805703ae050408382df079e15ac1cc8d1f1de620c43e6818d01ae036c60d840f007e45f216fc2610cbe1c0c11c93ef27ee4eac16f93bd0bae17541c486a31cae0fd21a3c0c5020e336216fc2610cbe08e416f4141818a041c66c8347079e050408d8cc686d315ac0a78bdb1de5050666383cf07321ccc0a089bf25ca264c0a78cb2868f440c0eb428b88064eea0ebc0c5020e1ccc02b82f10b0e0a2c8ee829503ae39dc7488c8b068e049c23780db13a204cc1e783990daa20fa1a3d1dd19164f746e282e1823a565c8ce912483af08ec8ee84370e660b841a38369079e0e6453b845b1306075c54f86d52db2324a0ebca351e56075c3608f2922810da68ee813313a2049c6498d7b2db24f421a3d31b1cfe320409380db08aa274441881330f9a56e41e742e99baa32749698d8285c308ec8ee843705d20ccc4588347024e0b821a3cdcd19264b4c6bd42e1887e) (ReplayFast.packedGroup 6 0x35401d805d01360dcc1ec8c2086e7026c44c889b07b2303c2b0931d12b620a4413857f1832133c1b99279183e172c605844b02aa2e4a204c56129c50e8e2ac96e880bb03541d1840b1842101c02e43a380760e8c06a43f5825656f21d8c6db04b50e8e04a802d2372102c4a3858512b615642038c188643101c61742f78ef21dec3bb40d581aa00ec19082f707460ec470043df807e118400c43b19aea05542188bf120e212ac7498e9f0aba391c125879b1abe1f246e3932b07610e8e70083a319190ec64d78010874700ac8dc8e9301b6049c2538d7485ef0c8486b803b01aa0c8464682271d96045c0968d7505ee371a1b0c583027a0edc086913f25890c8606a8d0e861712cc91e841f20dd079e8d78f5683b710c41138faf2d960dfa06ac3b103b63ef41d881db2c7201cc1d180d50076079c64486db099e04ac2058f7483cf0ec40ed80d503ce00ea17ec431044e3f5c0d48ef083cf58e403983a308164bc423b81e72ca22f9a0f3c1f51d6e16a41d196390862089cb658a0706fe06d43e58fff22d5076e95f80d5182e00ec1d880d503ce01cc10c802d03ea2c5c6898d0b0db602546578915120e25a4222803121b61c5c0e181c721ba3444122844b0bbe18147ce81db0c7218dc3608eff0eaa3bbc18781be84e7442c1b041e7982e07d420581e7042e1d7c58d8095120e119c23f8477095e3ffc23185930b5e45aa0f3c1f5012a24544a38907038e258c2db85bf12ca259c0f38f5483471ba47ef410d8b061beca1b40d58762435c1d880eb20e21044013830b08fe0c849b4803f032e0354337913103f6080c2d08fed083e10841fb851d03460064832810d1fb609cc15581dc84e701cc0e18307208a29bc52f8a5d04e616fc539410d82c60bf408640d58616035458b83f481ab009c1d88197007e1044075830b06424da41ef8fed083e108c7b88f8121f63acc01f83f70926080ca23872501a90f7e208936908ee009c02283d107be072c0e38a21145e568c2048487103246bc440950b26f2128451e44af96c25a1a190c5851a250c2e1d88411004e0f8c20f803f07ee12340cb8f571f0246bc85395a3084603ac0e38eb9064242ac832830b0425129e01891d48763129c59c83b0895b10c47f68ef1038e4272255c43120de11dc2068fed2b4a121a253c3b1086241bc23b840d1fda1a3c01f802b094e3b2c255916501ce128ca858efb003244240538133035d12ae1d884311fda103401f9099076210c47f6840d20de11dcad286a503f6121c19144a7886241bc23b840d1fda1a3c01f95a50056129c8b280e70946542c77d80190d461634775965d014d129e21881c71fd9126e0aa940e893350bc17c817113d110ee0b889fa876300ec21d809b182e335401691b908ce342c2ae895b01b60ec2233c02d182e07d4483840b2372154c1f181c70846245410c8073041e494405dc245017510ee66a803b20e2342c2ae843b012e119c871443b881a00fc013906f07ce107c1fb848d0876118e58d8b17043257b4039443b812e009c20683e7213a071c48a42cb8596029a1fac21916365a1c03943a3842e0864b4a8eca86e7173444d91a085e30bc44ad41d7842e086493f807281ab4b1c31c403b8076035472181d71aa24a14714433588de3e9c88e41d7807603540eb8335005646e41b98c67080e58e47218e3b079e1b6c015843108163adc54785a9068e1a5c65f4373805646e46338ddf080e183420592f101b6512a19acc67080e102c02e41d79c8633a40eb876906e6022c8299519022e36947788e3b079e134410b951083af009c72191b90862377c6a8906f08d63fb42ca84411c7618348e59353042e20a40eb939485d3089c45040d580760cd406a83a31d0e0ba464d43a381aa0cd401d83a3005212642cd83f503ea48cc4b9828b10e60864017843b0b5a0f3c00c83fd1f8e41921facc31057e09141258fd519390e8e06a833508c600ea06ac3350076035464d96df1b01035619a803b01aa0fd41d1448ba55a3ada1fad639079e086421882271fae5b2c08b813b07ea101c2058a2e87eb324c9ff840b2b250e8e01d8335012a0fd21bdc5951eb90cd606a90511a3a0cd401d80d5004a103c0cb8d031966166c20082bf1512091412593730bbe347a19ac0d521ae00ec06a8d1d004e32cc0cb81fb040641c401395a31646348468a81031a3e05fc8b58217044a1adc36d83ce864745ac0bfc4270b223e02081c4110896177c89881b11f02545c7b740d586f600ec0818eab02fe326c20380d51d0e0ba600f81e91b01035620580d482ff383c01182e91d0e10046c084131d424d941e78395081e15fc5398a87204e05fc4fb8217029e50bc6e942e9886241bc174847b1d410ba66c08441086241bc2358fed007e008c2b3878326a6374c414882f106226bc7dc87db0f9a0f3c1ca81290a0a063406b916503de071c0e58eb926123b2c0708323066a2de4527410386f600ec081848b05d2026401490e7093210042cd83a31c3912666b48c81252609141258fd51d11125e97187ce891737dc1abcd43057e09141258fd51c210ba61bd8023020600ec17483a306ae4d941e7839509161004207817f928e29ccaba902702fe27da245c227285e11a60b882db13d10e8e2b38e7f1af60afc122824b1faa0e8a174c46906ae4d941e782e9072a15fc74583c50802)) (q (ReplayFast.packedGroup 6 0x4c7c4138ec70052133c5e285cb041e406412293611ea200bc01880192c0e30fc08084bf843204ac4d344bd9e7e091494944bb81160bde44d82f689730c5c6fd92ab0f0639547e38dc0878f172c5c943bb803e0a2c20194691fe50bde44c93c9044e21dc48a81170bd6594a177c0b505d700ec151c43d2885095e7e38fd102ae09149b0417f887a446206ac70b12d102d612b804701aa31f473a8d65006237b401d80470176095c06a8e7d1aca31f473a8445099e07d405a82a302fe39ea151c0690b9a42dc8ec8797000e1fb20bfcfd5048a00743ca40b580d239d45eb8bd907fe16140bf8e7b0b9a436c85b80b5062e08643cb85b710b601cc3f685ef027222cc27c889c82ff161411380291faa410c258825d23e60eec17784cb05ee1b8c15140d584ae011c06a8257017600ec1758099078e30b40148d3f0aba133c1138877022e05fc420846f01b65a9c3d28fe700090f1e12b82eb013200ec05d89b10052089c03d84231fa209142228c530936055403980871f8e1e5c3db93e685d7095c05d804705d630b4113802912e6166c0fa8873005e0f1c2d6801900e604e47e3935b083e188a25ad265108644721fac3cb052b0a5485b42918062007c222829085d700ec05d8257008e26c4113859b078e01cc09c8fc71e7e3104174c2451abd0a460428795291a1e5a12bc0bb008e00ec12b8e7505d2359473a8df30aba133c2228155093601cc11e8fc71b7205c408e9281031627a4132829085d3359404584cf088a01a4a65807304320ba4a6580730db6086490682eb1cf50ab62ca82ac878f0c4410c86db14760fd451f42eb8bbe532c1138877268228fa156c12b0c9d095e05d803b04ae35c422290511bfa0554156807311063f1c04e82eb1b8612bc74a8fd5048a0c6e08c9290855b37f46b88219072a1b3c1138883048a0f1c4f44257817600ec828831b00e6095c18d8073099e0f2c156855d02aa12d4257c3cb095d12d601195a3100a103c2588fc729823722258cfd504ba06c2156c4cf055a09647e3879f05f25772257c2951c8d12b63cb8086894f108c8b543f59fb61a2212bcd3f0aba3f1c12b94c11a590ab67018fd51f8e09146af815684e31e5c7dc941a8177129c1fa80bb04e232c41d48025081e065c2cd8401057e2a24122824b26e6177c68c427187ea129c05d803b075200941388217055a103c0cb81fb22d6109c2c89342855b103c225931f105e1dfc2ac8025007e4d0c2d6859b0802171c4a38a8703de483a138c17b263e20bc3bf87db10523d240128045087a103c075819703de09c42cd8401294252644c082ad0b91129e05d803b008e096e680931f104e133c2ac843d195a0c5c683844b0bbe2e4c0ad8cc124a233c492e825a87eb02ec01d83f5012a129c60c89b11961129e2ac931f10522034253843d05e610049578c0b23de303a253c559087a256c2c282f318410fd605d8047007602546848d01195a30542ac803112b646342c28cd286cb0d9418b40bb808e00ec67f859b0796342c2678caf088a11bc851880b1f4e0c5c5e280731a22172c92880bb1f510aaea23819682ff506c69f40d59cea32244d88d7080bb11ac0e140478556011c01591b902fd011e155802b237200ec06a805d07ea0aac20582cb25e211ac75b80991e063bc44a3895b022e071c25995bd120e23240238c9487eb0aac02e8bef01aa0fd401d448788164bc475b868f08ee3fc421887cb19f242aa1fac40b25e211dc2358eb70d1e58e400883f517fe32546be81f5080e00748ec87951d4e09147f88fd085574afc15542cb8ab2158470442ab8556035401d81030556035402e8bef0076345c98f88271d8e156465a8d25081a009c07581970b0a260c1658011025656f423580ad2632072c52d42cb9a4a161407589831656011418883b7034629dc69186b32bb9068e01f8efb226212340d142ab81aa0174155803b087a025469282cb08aa209c763846088cf101c231c40b0b0a2a1a230ccdb183a4e8465a42cb8b0a256a155c0d500ba00ec2ac8d1680bb017401591b900ba0aac0bfc02b086241bc1ef8fed0d1e12b404585a111063f5c11382cb028a06bc08090190bbe05fa165c431044e26bc16584ae8007000c00393c886e71f540b888f886cb224c29795dc861308642f842ab80ba2ce402e8431217e017406a82ab00750b8ea4c8b0929f90aaeb1c843108164bc423582ab044e3f5c17e8ef12d9628d408b8191150e0864ade89fb05c60c82155c40b25e211dc75b85a9086258e42ab82271fae2d1477896cb03420dfc9b487cb2156355c7ff897120323f0c18482ab06170ad412f41c3824e56f2081c0970386438a02ec05d081a00fc081802701aa00ec8be91b90387025c0138409061605ca081c03b01aa040c02e4141883e0fda081c40d004e065c0fd82030386050410b821916c20c8c2ef81030362084c17d88f28283009c21e8455105e1f6c0cb820303de41c402283d104d6050458f8d1b2cca092c08187c28283009c8f0843d08aa20bc3ed819703de09ac122836508d60504ade4365a0de3d5c21193728387009c0cb820303f641c421e8559163e346c0e1821702060c8a0e1c3d12cca01a48388b1f004e065c0f781031a3217349aa824b001a09ac72c87d90a461fb20a0c0eb20e205042c2819d0eae530c1b24141946a260c0e1814080bb) (q (ReplayFast.packedGroup 6 0x47c04f92af20062152023cce5000700ec0238003009a01bc7478e791a0a02d40298df91f8e36fc9b380231b66320a05ac03b008e000c026806f1d1e341473c8011016a37e42b08285058a36fa142ce791a0a37e42b081350afe597c4e840b5827613bc1ad8fd680df0ea40378047009a000c14280b4878f15fc3734285813250d414240538b061bec1db8775086a485c115805322164a521d4c003218a02d217bc8b303c102d6037804d008e02d460a81d7adbe32b205ac047009a33fa037c00300de4d9482c8435016a00ec026804703ae05c416d82f7263a437c41887cd0ac25ac47f78d5885ef379c10c822713d1075e001943500df02d401d804d0006011c03783a905ee025c1428cad19a602ec0eb8d06875301bc01d80b5087a0134001804707520f1c22a88271d8e32b4660915b048a092c7d48d06878f04f401285571a122c3c96286fb076e043402d803f01d6065ca0681b90a3a442c5ce8fe4875301bc0268003008e342458983b704e308947a141e3a88e078a131d44704c501be0378047009a02d401d843d05ee115441887cd195a33c46698155287d01be023804d016a000c01d806f04e210f422a88271d8e20a43db8883195a33048ad84d702b609141258f9f1a0d0e3e213916a84e301bc2ab8025007e220c075840f23c2065c10181fb179a419406784c307ee542c3428475083e10941388efb0a1e16cc79c80a7034e1dd433382c30e6109c62ab838f04e226d428c438f807e103c4ea406f9a12103c03742f78ac2334a14ed5dd0a5e0c5a142c17105b623e20ebc4991f0d02d6023804d000600ec05a802519fe075c17b40b5808e0134001905919fd01be1488882809b000c01d80b5050a01340378c3308060a746a29391104e3b1c23094351b6634ca14ec28500de000c137d0c5196901be0268003007601bc14e804d00de02d4142803b183a100c01891ab04dd01be05a8285009a000c86296e31839013614280b50076000c026806f1a8a158421e92cb10621f3465a843526ca0044055d43b286634ca037d0591969013601d8003016a0a145f7804d087a01bc70b856102aa02ec9658ead104e112c763929f048a177c81a8f9c80df0ea42bf843500de3f5a026d0591a4a10f42c1802501d6103c8f0819726d201341c78401130227dc6c88191015627121c7d05902b63322037c1350faa05c41e389fb00de15840f2838e8933493c92643f18ac202ea1b9cc2502a2308a14ec099286a0dca139c10d0df610d414e8fdf281a2a6413943c984960afa1e3d05926660dca1c7c02320b250bc19bc1710faa27a217cc03123190bbe012840f032e166c2009451145d0bae000912a85773cd436e82bb1c4247b2142c2eb0169019e07585810262019ca0c8f35050a33ca148c0eb0b022d3c9b4804d19e509c64e889cd0a4a277a0e2c0a9144102d6001803b038a35d41388e011a1e0a446e39365016a01cc08d898a852350d46874271838a000c8628d0e838b000c01d8271038a02641488c2d1a7e32bc06d943502e20be469688c102320bbc09f88cc852309c40e2809900060a4418ec43525390a460e2829085df01cc802839511e107161388003007607147028d7902aa0c740eb936500e60f14a4a943505dd0c7601d800304e2071468942ef82e2372c4f183f0838b071418e817105f234b419b8d3f26ca01cc08d81d700460bbc4c94337812e23e218ed435195e07160e281d7004a0bde0e082ef826a05c417c8fbb093107160128097007e103c030917d05de071409b8073043224540e39456838b103c012803f00c213842bf81c5258613647e241c580e6201c10c8915063a0714a088aa919a90bbe0b882f911f10ade01f857f2262112c9f886e684e309c400182b7218a32ba15bd0c5052326c460b427180064164689800304e2416465742718076000c012844500d2160c82c83cb01d6103c0cb9369162e166c0268cc309ae09c409e86fb076e016c4f0877524263cd2138c883081e00fc82c80730432419477d83c91a2101360fd85830262138499894471ee6058c79a4003808e00ec001804d1ad639e413896df190509c673c8d6b1d02156421e84cf04e237e40aa80bb1d1a112c22a8827078e37aa138d0511a090136001803b009a35f474982712dc63252138c44104e20b2c704815501763a9c96588271d8e021c1228fd51a2d09c68288d1684df5b8c62c40bb866e4c4a026c03b009a10f4ae6404d800600ec6ba8445009a38040aa8d0f016a09c4043404d8076000c6ba804d20a2323405a8d75080a0a4205ad01b04963a7a026cd0f0007011c01d80bb016a0bbc001804d1bea4c744138ec7087a359c72381551d06406c043404d9ace089c0268c7f0062101c94995f72c610136045932d122a0864727400385de02d402380bb0076000c026809905ed013698f88290f6e10f4441809d009a34f49558d591f8e095e16d93071a5501364418227263e209c2678559087a12e42ef844b20322e4c0aa82b704ae040425f8de6800700ec05a82ef017612ec01d8047044e4c7c415878d104e3b1c2ac8003000e003444d88a1116606cc45282651ea23ecc6154003a63e20ac3c68827099e13046158d6f080e07d4027826f1ada17340048003009909be06b931f105e1f6c0148fd504ba0914135826f04320e3c6ac81391f8e43ac9eb44c1844e) (ReplayFast.packedGroup 6 0x330c8f485cb24a10196037919b0e6601cc1cb82190da62c5c58d8cff1a1a0d540328cc3013e056c08f91930f7a218ca2640658b02103c075806f0e6604c4033815920760192033c4e102624cc4207806f0e66019c0b1819b145601b415543558e16242c6d68a8113ba3d0454f434d8e16242c2618968838b0d341aa8f2b12fa07144d3434d930a28fc4ee80a9069a298226cc2f52ba5131e4ee81a9153d130e3d089dc898334d43b08d60875f499c8f5437189a2027c4d193c10a0602cc05b837105a61fd43d6924a874f0ebc1d382cc897f5be41fb44ab8b36193a198c3310be5121e0b2812f037501be8cd806e88cb11947f8443b888255021c9c24b1abd01be037803a86ef063c89d406f80ae0176012818f032d011e6a6815b1b4100ee02380030076037c037805d238a09ce01d800301be011c037805d1c6a09cc6f08d53034631a47158561087a2ed45dc83771b4e037429a84bf1c910dde2bf8e2b0b3211acae5405d9c6a09cc6f08e3d00ba38d48878e2a84e70ddc8e283771c6a197c6a98e2b20b231a42c182730b160e4ca5a8da68727007c201843d219d0dde71a8e3d20a231a41bb8559099e161420592f108d6354cb1c858b025613fc1c9883d025a5adc6d343938816156420389c286ef31a471a8559087a5afc71541a39c6a15846a981a31c5501be001804719d5016e0a886c71ff63b22023c04700b64714001837700de353c0298ddd0c1a011c02d803b0726319404c803101b63c0c08b91848727000c0298ddd0c1a011c02d803b08163adc2ca8155175e12ac71f931d231a17343838829104e20c400693e5042e3d243e68da31d96541409981170b160cbc0c5406f80b6011c01d800300a60ddc037805b008e00ec02ec40b00ba4bc2037c393013201ba1c9c60d08164bc42358eb70b2a2df42558de306c31c1c1b095bc86ef016c0298047000600ec5d48ba71bb638c46a6809b00e6353422284cf0aba102c978846b024e13fc8af883d001a480c1bb844b1c6d0b467e3858a80b700ec00180df008e014c168805b0726130471385611a9605542bf84870875130601d800301be011c02982d10546016a25fc48528b5121e21a857f026a13847e2858b024a274202dce311a9a376c02d8c6327421e643c685c52481016e21a857f1c4a197c011802100b6166c26b8da1026a1664a1782b708d6085c71b94c707b5016e7128d4d088a0f2c6ed865f0b36121c6d091050b9a38dc02d8ddb1c4a353422283cb220a172c04f858b024a57bc9484487804210d42bf865f026a166415b846b1c6e0f6c2e68deb10150bce7e38d9e85a300ec001804700a60b4406f82f30b160e4c24384c11a96463400684be89830f2c0bf8d5505623f1c69444bf899e156403481e10f065222243c487097e352c6308155080e452225fc43d02fe517c6134487889610f432f803f081e516c89893f1091a1ba42438d4b0977480c6384487887a133c200859b151e22ac11e8d8f0bd628ba1c9c2a31bb10bce36d82f31a7204a4b2942f38db6156421e84cf05e6412c7dc853a85e701a46ec83cb03c2378c1c982f318990e4e6ec840f226210042cd8a8f0d122a22168cddb1a9a111471283cb174e2ea4267809b00e60e4c24283771c6e516c1688c6286ef353412c879f0f7e0dda1c9c155088a55bc42588510f6e1e7c1bbceaf292d026e222855d099e412c04d883d0b9a37aa04dc155099e412c094883d108e3b1c40e8deb0f9a45dc0a980870a6e173c0c58039248e0ddc1c94053808e000c06f803b00a6026a233d21910523d247dc8559099e1404b50811708d63b2c975821720b90d8610b87a880a700ac029865f21ae0d848dc840b18ca2ebc97884771a9e0ea694982451aad0d86029865f0ab2119c86b8c2700d22b242ac84cf0b0a0bdc2438c6a8137026c01d800301be011c02983610752389c6308d4b027612f21d4c3a900a509ce1db81390b0a09ca1d4c3a9097310f4a2f43a9a18a31921b0c03b0006037c023809b00a60ea41b08c61097248644138ec71a963f047e395d08973101c630436180a60d84a4d4499a54a06e21d4c58b0752318420386db0ab2133c90c88291f7204ac28043a98b1612d41b0c4032da5026e828804680a7414404d96390b0a10c45d5865f00a611ec09d86e70b424baa029c40b0b1638c436d84cf18c63534018844525e211ac09580530a05026e04d83b70272161432f83611c6209ce13992c486c3414404d8c631c4a3534168c5c5006252c4763912b292d026e86290511c4a35342c58c630062026c71841039d8e595c042409b888a4994029c83d1d8e5adc0428da1048a04b479f40478006037c01d804700a6333c081809b18220b441ec8ce285a3100c162d6d71951040e6678561087a11544148fb9058a338c8388102858b333c2b081730afe506c67341a382aa39aa037c40b27323132029c06f0076011c029800301be068c67385850ab20b420d1c09506c1043620390c880df00ec02380530006197c06f806f20e210346738ca9099e15640348b07076e16140d188b303c233b2037c65f195201a401f8b07076e161420781a319da173416292c500de0432162cce30796339c2009588850b07ec191406f8a3a107c212921680a7000c01d805300de4afc67140b58d460fea037cce50b160ec4673405380760a8c023404d8042)))) (q (q (ReplayFast.packedGroup 6 0xa4c75885e102025bbc2d586911f850a6621f825b84b64d4a149c221005208347588101003201040fc9466850b00c41424291969234f46ac80290466159c9a981290db620a4b298fb91e9235a478785951d6242340b5c1f902d6028406190f6850b10fc9178f5107fe1e74763886d104e52fc9a9931f0b5a43346fb4033824e00ca0afc15f2d0509c62678dea847f17649c7415f806a08fc1b5815e84cb101c910415f9bf635b40af825b880e248a11fc36b011e35b41199133241621ac22080311b82108c08b90e0840749e441441fb84462eb20fbc827126107ce76381e3904e2cc20b1c40702c5057ea958d6c806b00d42778c1519e204ac656803106d6341c0af817b0ace036c8c2814b0126340c46e88bf0af2116c684839911b1057e0188441003a33c40958b0d162213bc2038b311fe648c4414882703ee07cc06c87b71d8e02140418245049a1f4410e9135041a1f0468282f524ba4f04b29815e809f123cb12403586d63054683843f195a00c45988829104e1edc76395ff118a0212019c0db0ace2cc42038829105620c4028878d0f9a39448fd804f1d920634238800b006a00cc0fb836d1d9e1fea0e8c437045a1764b0086170df201ba0c1c09f0042134408e96a7214643b40c18f08839301bc2c382f0838f51bc12588650fba408a066c1290aba0332070c2191a1d029694d8025061a038405294472275071685c80252cb20512066c1550a4e391a032c5592011017602e8065019a447c32341b9889220220d9c883060e41920cdd51b19d1045621f8d54819b0334032405d80ba0194012819b0229067621e843a819b103c2258883007e09fc77d9343019a18a47ce819d060e07220cec03f08964fc401281e2822b09fc08a806e833701bc44181c9081e0a4208ac647086617641149095054a45ac933825f0b4a167c16482b52092485c8a840e9861a084a02ec05d225203a402e410b88824c7c2678317104d0176085805d022a042e03280570872112c207945b268618a44418faf1f3a042c83241998abe066a08ac64700c9041e77b949881d3008c045932f00ca01bc075858509f621dc09685070173196433385ab04d101be32680570c950196032806f020e019402b802500de1ccc84a929b045215ec063838503aa02e478f81aa80cb0454074806521ae33aa08ac06520e201bc08a806501d22fbc86b840d2336050468b8cb5021e347422a88291f72066486b919b1a3a009c0cb8203081a3f340dc80108333067c69141418aca157c750411581d2019486b8d0e81d3019486b806520e2019401391e100de0194074919b022a05043688ce68283009c0cb87330332050479881c48283009c0cb803f098e2a7c08b81b30282071c8104199804e065c01f870b0b16131c54f81b30282071c0e5832881d301940378733033203a436986d119e90666032806f033a06620e2c41101d61ccc0fd80552af207149b484c90996124c23f83a70e0a1aec0d541c580aa06a40d981410b52071c0e587050d820d720a0c411004e0f9c7bc849d0281067639980e981d20d4411f40e9882203a4013822516c2065c0dc8284833301bc032873301d606641a886ad22c90666037806508221ccc3858a8f033a009c55a81c5042e08645b08cf50aca16e40cb8a9f1562080c0fd8323033218bc0e881b0838b1ccc3858411151e16fc5568027058228fa0cec06f00ca1ccc0e28271033a01bc12d8968833b01940378733038a09940ce827193c209c432b870484e308945b089e10e0a197432d87f084cb01bc12dc6d11a1506760e2806f0e66466c6d68a9f098e0674a6186be838b01bc39980730da60e5c1a64163a2463ec420c9007089d043e220843d19650196828806519d601940b18ce2819f166c7a54065819e2fbc032806f004a043c8cd840f032e3a1c0f78203087a157c6b58455105e1f6c0e281b9033e3a320e2c01118be52a2087c0cf00ca01bc65a84412336103c68e855f08024b2c08788290b02203488e8d16837350840d840d5a58e3ea2067c16301aa019403780eb16262c3c399919b081e340c2af825b027a16044e889831106019c054906514b63c7c067419f84960d2a0cdc34b08a9058e075806500de466c2078025032e4a1465984010b3616f44c08a891052072c4068a57015a0f4a06ac0d518be01940378cf12336340c21e855f08aa20bc01287db032e07bca5440d580ca01bc39980d5043232ac012919b081e47844ac8401057e043c132829281ab0bbc032c1630046022c997816300ca38d403790591c621b4406a416380ca33920acc59b00db4bfc851406580ca008c045932f00ca41640368e9300de1ccc03986d520b21c2c0ac40d581161ccc06a406d80ca022c0368023265d0566045896880db0194045806f20b21ccc039870b29f5019e112813d09c2530c180811124a23d0c2f0819f1c4101966578d0f233601a40378065162e2c6c67f8d0d079611140338581027a01b466184d702b21b34a80847502c6344412585cd0531058e09e8581081e466c01f844b1df644c482182bb09260e9a0acd19b081e00fc0758159042e0094441819720ca0fdca2d838e82b3343466184d7162e48340e28d110372112c77d85df1e9e47b42a4406d9636103c0758f87249a09c40cd90e880cf34342228cff079601a43998dad1a16487c368846f099e) (q (ReplayFast.packedGroup 6 0x24c20584ef08b2052c0c6437b8406197c22d83e119561b6c2e6861b080e102c1fb8cb3243220a47dc8f492a060dec2f743e187c22c2c949802d08750f8603485cd0c3613bc36d840b07ee0874231931f2ca60f841f3875688c700b4593843b2525116e101843f0c36197c22d8cb51956101c1fb8cb30ab2133c095921108c632e222dd5eb08b509de11185d9005a169c84a82772891118e321846288b700c421f8b2b1662209c0168ec7010a10ee1229093040e10e621184198816578213bc2772119080e1018419194e2be41888af50065106621f803108324d4c415878d22e11066277929316620914414942311861edc0ab8f2505ea3f721d3c12f2829080e1d385cd0c36197c20583f7083232cc203821f0ab248641f08cb90b0a229c10144198b9a179421f861b08324a4c5988245104e508c4618cc705ea0484836441980d24f2420382031f0622b21fbc40b08924be4247857b219a429c0098043221216cc1f28667084241ec2a581690e5653bc8f98f7e87cf1614203820287c320bc43688291e923ee42e68e412afe41cc2358595048a0f821d3c40b207a10fc65a84070062486c4138ec7010602140a6824529860e9c66492a71a390e3e217840b071d0e9e247857b1eb22a321d0c08f2a310e462038d8c86ab101c4918b30869b1b44b294329887a15649a540d9806a03641a6832906d600b401884410816101c22988271d8e020c0a683551a3e15ec97c90cd072241ea1aac4070882114c4138ec72526091459792a7199608741078207085211dc1aa43918086442443a438f8892429c1824351889a0d4420590a686ab123497d42038ab24864454820286530ca401a43518816410c225857b091e4334b6785af23e659d49c4434d81b20ca41b5826519b90ca606c823186d632da0c6c40711b50366104865f01b206342188121013e0ca41278a45046238545cb83051c2108c602b8b9505e2383a0c6c0d90cbe063496d8121013e29141188e110697102c97c8eb7063f433402191088463027c090801d25b6110426880f3080e4a4c7f98453048a07bc4148fb900a21edc4d193c10896102c97890a708d60bc427f80b70a060e8418f8641046240ca0c6c18d1a8e0ca62b3801d01b6102c978846b064750c48ce9178831b048432f818d167a102c20392f108d60bc465d8d4285e3102c9788eb708624334a9395b6839b3adcadb92f0831b036c2b3809f0242007426887cf105220c47dc80510f6e1f3434d850101624f040c687af1006212206cc65f01b207340ab8265057734d402b8d32839b222c21881cd04ca0bc415d812b1c2a2e5c182840b1c224bc4203953e8577222c218805700222e54095840b1d6e4bc4235868f08ee101c65d91891c1d07360e6824f9a8a015c6a341cd824e00ac2188407039a361c5af83050816360ca9f93ec839b10c402b8b5b08163adc978846b0d1e11dc65d91891b01036606c8157024e073206cc88b05760bc436d812b064600c4220801d080e4a4c22992311fe6594c0ef882701b23b1c0418375049d0c8e8728d4685e343946f742bb8cbe0a6415d42ef824e53c4abd42bb81b6222c218840b25e20aec01895c5079e0b062738449214e476a15dd0e51ac10a662b387cf050b20a47dc8f492c45073606d84070f9e20a441580510f1a102cac38e5082bf10c407dc40b0892123c75b92f1214e16a423b81ec806b00d432f815f01f60734142938119050a1601a815f01f6197c0e6829901e610fc2e682bb18de048c36d82848577073414c8221011e2b541d993350272004c9138d63083e108c109820f05ea091412893c10f7a21b4a5f91f30b5a28dc0df4299a26630fa0e6cc5118561e0c1108567159e2b4c61f96070252073464084cf0a76553c7dc8c870136140464186cd086e17648d241cd8442159c56a84e7089226cc641931310523ee47a48f0f00521654758816b28cd03ee0af803501f60734899843f011e08cc9c0920b10d635ac6df8423022e00c487042858442023c90584fb08460bd49e9906d0cb2216cacc8268839b419c04781cd022e43ca0e6d133039a00c403485cd011e10fc27780290466482c211909327a6091433486591ea20e4413487971d8e16547a488270bde4c4c27884f5112d07366958d5909a21b6caa796531ade35a4047920b09f610840e641e3847610dcb6840fb8cbe00d40af829901f5073675d83a481f734f40e6815703c637e4796809f09a200c421f85d901f5078e69e81570b9a0a14122843f11863cfc17a811720da078a14cc65f006a057c0e6829909de31dc15d82c10f0644346df42c19ad634ac6ac843709a2553c6b7864308850a660e682bb087e0a6401881f3224e02148508dbe85330c445a382988577159c98988291e920b047dc843f09de051415d90ad1e1e085c2ca946710d609d479f42c186220aee2b3931310561e34ab6843f0b9a159c989882f10da1a6414ccb4300650a4627389b2839b3f1c148861b053237e477c90b9086e00a45c19095253609f413a81011c963f0c00c83ef0d0e073214ccfc7052210fc30d935310561e3414c956d1ad63be494d90950bb200a4080810504a209f413a8179003226cc8848fc307de1a1c2dd4299887e4d4c415878d2ada0a62155c42707ed0a6685c8d6a85233f1c21f8291097a0a1412285e504420a645c18fd1041a) (ReplayFast.packedGroup 6 0x102c978846b063e52ca0e6c03300a631841a68c6b06ba319c613865f053231ac1ae8c67087e5b2c10b81cd18d2082c626960b215a162a0e6c44903990d761ae8c69099e1564613806903c24c4c00688271d8e44acb2a8c3a86bb00ac63d858b184e4c7c41396b72daa30ea1a6c03300a6304214ccc3b0f060b04626422b8cbe0b020fbc03503ed014e0298033053208aa17bd18d1c510a666a58ce304cb406c949422b80a600cc6a5822b04ca3762115c053006638b46a58031088208ac0a681f3010508ae01980531c5a08ac14c874f1b3e13442bd848f1a9600c42208f59024257d214cc0331c52352c14c8bcf1b3d0a662ac8031088204b49898103104d0a1609690b88457014c0198ce2824704a40918156839b00ac8b1822f134a26ca0e4c64700761ccc0e440658c623bacb20405380660734029805700ca354c11580991a723bc414c896c8457015c0328d53039a08ac694865f080e58e42c581230db652f4142422b825a015c6a984ef1f8e162c17b86db1aa242a40b1c06f0e1604ac4ee4065839a019404c81631de210c4015822b00f1058e0328099039a582c2c58431005601e408b8ef1042e015c1a6916d0db613bc3068162869b09946f04065839a0d7432f82c100ca58e42c5812b0699019602b865f1b4e101c032917f254d0d3636d80310882594c6d284d1013e1f4a17bc58b0db6101c23340658582390a029c03300a60192115c22b09de0512032cb390399014e0198115039a197c17b806500a634a4160806b1aa235546a985cd0c8e00ec20387330da21c4cac4820391763cbc45b40539aa63554b65821704161e8c323805280cb073401596372daa34a403282031aa1019601596370b16048c20396e100c90bde01981cd069a0dcc32f82c10742191c0348da5044e00ec7218e4509a23bc4765856503520bda1d0c6470a3e089c98f803b1d9620a409c8fb91f9a162a1b9c03306bb59540e6420b825a10c49c7820b0ce10d361a69060840708bc101434dadaa07360e68ca904ca333a0e6c34d039a32a42ef805719d615649498245142a083c2c582170db604ac0b1434d812a03ec32383d8850b0b046a841cd8cbe0b0467441158882045207dc02d212a169c114897103b103663218cf6813704a41a6809a806b3b1c06c4033806600d407d81cd21ca0a121a8d0ab0b5213aa142cc3508820d441428c790742582c62d878318910a161048c5b0ace0a149a9435184ee32820e6c0fb03990b061a883f6839b0dac60f40fb858203ec1d082372c163b2c08b81cc865300bc97c41cd839a197c22484310816433475b92f1214e163440490fa839b4ffca39843f08aa20a47dc96e109fd03ee160843f0cbe57ac19480fb041207341f0837307cd07362b3835d158a102c86684e503990dce22a88291f723d241b943e79852313c3c18c3c87c30f846194373ac460dca1f0cc590f06311a07dc2c12bd603ec194437b8256049c627435d8892155c22f8f8f074a102c866871d039903ee218865f01f50ca6194835d185230c46118c330db6048cb29435d86520824a39843f09de115441488271f720d74afe8ce1189e0dcea52815686bb51cc9ff84ef09fe140423592f107fe4ca436d8009189e46341e74329ac9651cc21f84ef08aa20a47dc840b25e211ac18f8c4f29f2049c76d431f825656f428286db193503660aa80d904e10c163ea837285af04bc1d9821f06020e9c1ae868d0e0a178c10942c19816197c160861b05ae30742e6830518360c7c606878307ee303a18fc65f0582302c32f82d7183a17341828c1b0c36087c180840b25f24334021859104250c1603493c9263e00344138ec722563d4460682452b050b5e21782d7071e306a16bc559263e209c40e85d91b363084938932518190b0618282d718260b0413b8c1c85af0b5c182c4ef08b2024c0a58c0f0ace23744708c13157a13bc1828c1d0db623943b1870a860b10bc32183050b0d0b5e609812b2bd6307436d96530e9e306a160c6db0b9a10fc30d8c0b181a048c1fb8c1b02b655cca87421b8bb2552a06cc2d7253d00ce01a803301b1081e79d8328831b332466d8db31a3900ce21f865f031a081c1608311074208dcb058ecb022e00cc10d856726a620a44188fb91e921f342058eb725e21654235957f2b7a3b6ca188d37099a34c42bc902b1d91086e30d840b1d6e4bc423595bd04b6350a019c21b081640f45aa8b590065086e6a2838f0816561c10d42c1831a0824160802b086213bc0a291b68583197c0c68207041210fc0158431236e045c20592f1058211acade8d43079e159c1bd9352843756f46a142078cbe063410d820684b7102c18f92f8843708dc7658117074200ac218843f0816106475b92f108d656f412d840b13c242ac35190cd1721081e32f818d0436082420592f108d63adc2ca8031005610c421f84ef236e045c0a295bd040e159c9a98829104e3ee47a48ec71e1e479c04183cf07c223ca103c431005610640af8b9125260914103421b8436102c978846b1d6e10c40158419046e3b2c08b8209006257ac1f391cf13c216843f886a3219a300a1f3cb952bd9086e20592f108fe11ac75b843100561064104803109de46dc08b814504ee0f9c8e7815f1806086a1f3cb9504350dee06d960e84071764224837f228d0636101837b03190f860a69524831b))) (q (ReplayFast.packedGroup 6 0xd4465a8057086632dc2c0937b197216f4389855f1052209c406881d07aa0f5c2358597240a329403584d70ba248d429b8473106a03020d2c1cd021e00cc00f84030062069498692b1046234748d58cda834b073401981a50062043c1264231a1423d420d2c033019e073400f810f034a0dac118431f821e4c32118d30d1a450696087801f28ba34740d692b1274e08746648efd173e06920e6c231019e0734067803308824ac418f8efc870f39a45bd848f27e624d48f9423187c60e1c11843e3a8ba00ca1ecd11d10223b8c23780570c3604ac3b0853d057642a46c443a1a936383a1c3d5f10065033e1b580ce835351f46bd40cf870e06a401984030742033c17b949b1b05033e20182f7019e361c1ec84131a8d0f668b09691025a1302067c01f08060f646a38567019d0f66047911d101e20aca538d8b2c6a0ef42be8d35075304b48e643a18066455c1c3438b8892123c7d04387806606a41b9801f070e0e2c1dd8d7f07234e9c2ca80291df2176476a438b86e60eec6be4387a8be0dce220843f1afd0d7e00f8403019d0d46087945e83530dac0d44265891e15520d4c1a9006634644768bbe835300cc0d4826505ef10fc5df42659962099468b42cf829a035c9704265806210fc126d0a1256202120d4c03311da517a029d08b089610b42ef8faf09be0932019c0530352318401681a900a600cc63291b918c106a60d4805305ee0b3c1328d4a85ef0b3c02980330352389c21a865f05ee42fc12d42f79a9600c421a82f7217e37621a6c5d9212a3bac15242cf8352014c671423f84520a920d4c053047e06a4163c4311fae089c8cf41a9847e014c0198d4f04ca014c0198e3f1a9e110411f843116624a4c41382451d8e3f5c1138fd1041a3bf4b658ef1084e10a40a68da3013206a4953963910fe38ea126c4dd209242ac857423fa57e014c0198ce680a709348728053047e30ac126803318fe32141638c81059e320c11d8029285e30fc64282cf190641a46288119013e365c94842cfa0d231442b084350b9a4c4c8c68827001a4f941c18c3e858f08fc029803318fe093483482938cbe096e1638292849b014c60a823f80a600cc11f802b23720dac5718adf0862325c21f8233208e30bc563811718aa102c75b92f1207a165412d846b192a324c1d1815508aa46344148827106200040058039006e3d240288ec70f9a02dca82808703160b3c3d7824d0fbd0c8604f815b01ee55dc938423f80a600cc95f8c1883e700348954193886a4894a9385730bb63ccc2cc405386d6014a0afc02b0862112c20584191d6e429c1a8410da3e65922029c0530066197c0af819306b607cc11f8d6d1d1a11048fa801d1bf60d3406d810c847f0e0c834829305b608fc695835f1a7908fe21f80311dfa1e643c69047022e55b4944815683e7064c1ad815f1ace3a0c7408031270237d40f980db047e39fc4cc9185024a3f1c72741f388824e041908df48327057c0c9843503e60e0c8348d3d1a560a4c1afcdb31ad107ce21a906903e60e0c6fd8dc1052636cc74441f3886a0e0c0f942c7826a138473884350892123c2b9938f13423e3c8f28e2083e741a4220829305b607cc77e4293886a112424784db1f262dec19f842b111a0e2c244816f058e16420c9c5e517ba359c7418193005208cc1af9293048a3f441068f3f0bc2040418382932dde0be21afcd671bea1104190cdbb03e646ea0c9c193226636ea0c9c031011e17345ee809f0466482c879841f0842045c5228e7f091e15ec2a5907b0e220e2c0b38193268e07e4a7a415f88163adc218802b07c610648dc835f16a208246a080db06e634bc905815f1af60c842b0944b04fa355a1b9d1b91b66096c6bd435f84120e44218802b083246e42058b8b07510d7609a96610e1d014e1b5805286ab1bdc16bc6430435014e02980330cbe0b5a1a6c14d02aa2dec744433f8ae64cf218fc14d16f50be6a09908c82ef0ecc0bb42d79a0232b468382d706aa334a16bccad11da00c46838b130b024a4c5988245104e08748498ec729a2108c2f080831e6605345dd920516f6045c6608eb51a050a6621f8ea884f3442c1af405380a6197c016844908164be486690a70086010412d859104cf4234aae9092839b1b5c65a415d82ca5062029c03302ba014a065cf87249a094c065415da57e05720bbc21f1e8505760bb840b0bca06746588d191a2a00c48c68cd702ba346c2af827905ae33120aec0311a3234548c68cd707661734399815c82ef102c0ce8cf51962346468a85cd02ee346c2af86d30e261154414882f1e9221b441085ef031b187c2da874882ef00c48c68cd70b9a1ccc1de815d8b0a101c018918d00d22c745908453245e209c7638fc102ba00747f9826711460cfc53840b58d4a02d206cc6f901b1014e029817704ee332468b8cb51a3a4a9c7638827031a04f468e84070b7a20e46924177843e073414c82f91f0e4934a9683870197032c0bb42f99afa3a8417c8e0885334e4c10f952d048a06746be93570dbd0736180821f24c1014e02982771992004465a94b51a39014e02981cc8417102468a41cd84ee336c65a82f91a39014e13b93931a2d00ce019805318c207341a6820b1592197c178420b98ce1564613844108aa20a43db820b2d3e30ea105c057184e1104633855908aa20a47dc8c670ab2) (q (ReplayFast.packedGroup 6 0xcc060817503be3254621809f023e008421f808f255e202c4078ec31056482c27d844f05ea3aec2ab80f5029a285a0efc40103bd0a3e23784d10a0620f476193c105ea13ea0efd3a5039e110498a876118923edc62541cf8ec2308a0d1c0c1270205d20cdd1bd090253cc14792e7037505d60518033018a10043a78c191826546c60d4173986a3ad464e411599263ad461740c5814600cc2008c0d18321d8460940c1818203140518115187604d421a817301323f8a0b9c0a300660f44b6980a30182045461d8c27088203140198453105216044068b350b31045606080c526ca028c01983d12da6028c08a8c4d02e639cc6334173822a031406080f3086a197c102825a822b028c01983d12da6028c61384410b16047c08a92bd18cd045605180c1184e110406280332ce6432a062c0a318ca00cc1e8811518d203140b98c66818b028c01983d12da6028c613803302ea30ec3a780c482eb028c060803307964a1c635901b057d04560518c65022a319c051803307a205ceb69949b00650456060811507fe1a9c00995fb0182028c08a83ff0d4e309c017805718d610fc632874f1cc630ea08ac0a318ca028c02b8c6b087e4e8c01940c588263132060cc1101470304019801f07a2031408a843b02ea00cc06080c5022a10ec05180df0336007c0b9930d027610d400f84031aa6390c2af92c91cd620a40ad880d1b4e4ebc1ea41738066030406281150876007c9868cea822b066c26d811502e610d4911829282e7066c2b980c10146037c08a806f02e615ac66741158336136c32f8577022a11347c781a3086a432ca9396470855068e0608033003e100c0d1846b2382110465441a3818202540cd84db0aee04542268f8f1cd2028c32f848f067e01bc49a838712a247cc78f88c9015a24a208ac19b018200cc062801f080604548e0846b2196077a051c0c10066031400f83d1055e028c21d8175a61a05d2068c6470075028e0cd82af034610d432f84db0aea028c0e7844d0ffe47fc38f92251f1e034422e84a10bb64d643b98e2106fa40c20e7c19b055e0a4c0d140a38336136c0d184350aea144c37982af0cbe11240518f8f2015068e0608033055e100c16281ce82eb37840d18e428147112426d849525fa028c7e581750a990abe39980c1006603140cd801f0806197c2c182cf02760abc21d803b2382114c145846b104e16542cc92431776145c76386f305ba4124857864685bb2d045d992a716d50abe21a801f0806197c8658ac108d6069415742cf8336160c39980c10066031400f8403012a0b1421d803b238211ac962858b05ba1d94167840885bb145c167c13119d233ac654804d19790b1601980c50182066c0ef848f23fd077e676945d19d507367b0906b035b0b9490240c5835a077c02b80c100660f4406f864b018906b601980c100ae077c0e6819b035a0a2c2ca8403003e470423586f72d9a397a0d6c0c103be066c0198403035a073e67482c5199d06b602b83d1039e10cc2c186f7276233a465481ad1979073e0e780de855f04548e041df8dae066e0ef80c10066066c1578e3d2be2353a157c01f08060b3c220930d082637820cdc0c1055e077c6ee819b0066036c02b8e3f003e100c9d393750b2a20ac014824108b50abe0ef80c100660abc306840300ae0734b5e42af8336112414882ae859f104c69c42af8336077c0608099086e1124b158057091e0a5e11785d917863c2c9e9821300260bec8f583fc8477104c6f141df83be03040cd83e31a9d077e0ef80c10066007c201843b2bf1077e0608033059e08ec2bd851f003e100c1e5865f091e24d4b67844300d21104018845701be01bc2b2875b25ae47dc7358829104e20ac05e880d1d8e0a5c3c683d51ea24a5c23581df06ea0b7405682af23e6131478f8a5888af110479e814d25623bf2221c57b091e5b3c49a801f0cbe354c5a0835f261a3b9c2cd8565082a204c06f88630e3e3cf42f781670d9a0b347b9900c859f030402b80330477100c08a801f2bf1066e060819b19ce333c80b8032833703040198403033608ec6738ce9059e33bc23796a0859f030406f82cf006510ee220843d1aa10b3e1e88057039f192c0e7423b8182066c019840319ce037c2b2874f297232f20e6c43f087a39120cdc0c1006602540cd83b70b0a32a420181cd025e08ea0cdc2cf0b16100c0cd8ce6859f15f420182cf0b16339c3a784030ec232f2204c1cd19510b3e1db84870477339c5e08cbc839b06ec16781be819f190c37b88910afe1854a00894f0a26163cb4240c1819e03040e6823b086a00a49b2920b285e0fde84a827d0885073606082210066033c06081cd07ee102406d8029080610ec22b93910b2a20ac22dc1d90f1a4f8a21dc36b033a517c6c0440984420d446a284b91a850fde06083e3806611041dd4351886a04ec913424d89b610d42248faf04b508c630d825a839b033c060865f09b610d491181cc840b15cc26d907b21aa081419f41cda0d2096a0d2c43502763d34865868b0aee136c22692251f1e119443c40c1839a033c019801f0806197c08781a5196603046538457272215842ca8829105e209c406886d104220741ea846b06a232d402b8433196e08d44488cb90e26520465293ab19560e643a6874b0b6a1b348b7861e818332cc57d8af915ea043c00f84030796) (ReplayFast.packedGroup 6 0xa2c2ca810d04c205762ec823e82370e547da410d80ae04340ae8177080605cc0518bfd0235057608680a304c210fc5ab828b0b2a0bdc0e88cb0821b015c086815d02ef35fc1b983bb1a310576201815d02e72efc22085e50826093a0aec40300ae2efc2208d61098211bc095874f1976360a0a3c0a30237007c02b81e9196d04360518261087e2d5c145859505ee32c421b85d9045e185cb00806f0de209a207ccee113c259ea067c059009a028c01980cf021a03e46078c1b181610048d580012c3e4fa207cc173181d033e02c804d014600cc32f810d09b6123c5bd814d01f2046ca948401019e303c6058c21000211048d994ce823703e419f87110ae6123c1e58c1d183e302c47685cd26ea1124417882710da3e840a3861e81f315cc26d805701f210cc38188850a2600841ff846b11da4702086c059014600cc2008c190826303a07ac44101e9016602680c120ce016207ac43d1861016602680c1014600cc02c80f500ae043207ad32501ea306455e817681eb0f2c6058c1f183a01a43a785cd2792306a02cc03301460304026805906d6043409e8703254608e47868401033a303407a8829104e203476385f918160bac60d40f5a6ea114464e855f1945016602680c11ef60162067cc0b2752307202cc0a30066016460c84010796303460f928718390166060804d014600cc2008c1f00424e9c2ca8e6d18324c5c610404d81820164067804d086a0e0a026c15d0146304c01980a30182013402c80cf0236303c07a8173981630740bf8c1a81eb13845c08c0b183e306c610815501e9046e02c80a300661b5c0864115a392417a086cc0b0882043207cc433271e1754224833f1ce20d8c350914a819f016402680c1014600cc08a80cf00ae078407c8c4f18520f3c0bf801081f3015c07c8157188a05cc61140f9886a0f440f1811b041a11040a7844b04aa177c1108faf0422133417a80f90f7620b498e959d08a5083630d962c83c7015c612928518b1078606780592c320452067c65f0066028c060804d00b204540f080cf189e2b2c5668c3d185231e406e83ce819f033c0ab8c49188a308c3ea81e3189603d609280f483c7584c0b9c17f188d03d67798ff52811033e21a822103c6046c07a80cf041a32740b99438841b046c0ce83cb03f2027c1068561220a4a4430e956a841b510c64d41f99866509461840f58236067407a8c35193a05cc651814f0f8a502207ac1f901ea327c5778af101b903d608d80f483f330c461b85610309078e0ce83cb184a316c62b87d5023e396c2e68c592572033c62e41e18cbe013402c825b022b04540aec36b0181045602680590182028c01983cb02ba04546068c0f183e306c60e806b09ae15840f041158066028c060804d00b205746068c0f183e302c60e88ed029e045490d8829104e2034763808300024aba0aec6d71826088c0ce8171012630346078c1b1816046c26b81510ac2057494088f711d6062c286832f11f504561ff888480b303040518033022a01640f18057192a4a1461741e3992e10fc0f18c9700420e420f1d4431929051e2d696c680b303041b580330146013402c81152d6a051a0d1c3ff1c5e477a0bad5bd1939051e612844100d2316c0a38c590802114c2798828828f10dc2ec837b271e11bcade8c56822b028c60c804d014600ccb5a8c0e80b3028c02680c1006601640a384010229048e6118c33056230d208ac12326520454a3993ff02ea1b6c2808ee3105a4b24aa44175989e30f44478c28828f051c11081a2822b31546218c93022a209c9c841478246051c0aec09302e2233418283ad18ad0316a399219295e114202cc0a3009a030401980c508024ca40ba836b0246057422f80590da2529c1f388291f724134a5285011892106c27941759f6e05d2091c12318e6315408d8c428247048cafe8c4e82eb0f2c2bc8175192e30bc1b9921b0b9a112424788270ada3e820bac175079610fc90d92871052308c03484f2818b03040628221009a068e21b81e3226a09f44e34175986a31244478c5a82bb31cc62a8c43192e30bc64c80f587320da202ccc5d186e223c625404d809a0304834803301460304026815d0cbe03d402c810f021b510c60e4059826213847098223212a0164758825104f609f455e810c82bb0134060906901ea0304051803302ba10046068c1b09ae01ac1e5836b2856307a0aec0f5009a0304051803308023074606843302ba0d54610415d80ae307c60d843d0abe113c413881d24e2302a07ac04d0182197c07a95ad002a04c426d933102ba05941838577295a08740fc81d5211a1a444038f2726e103d602680c120d200cc06080f5009a028c32f821d157a17941e8833f16f63aec0b48167041a53dc0fc82510846178417c80131ca503d602680c120d2028c60e86d7009b0304051803302ea013463980f5079e15640d191331879077e40590a28347487c61440f5814601340608175011e03d40ef8c3c81eb03040518175009a31cc0d1801100661344614808f0796048427d836b05ea31e47d587bf04b101360ba81a30182028c01980f522660a3c6498c43192a0134617428f85261004095808f051e12d4622428f8db60a3a149cc9b188e156490f8c3281eb03040ba808f01ea077e09681651f36005486140f58066100405180330182077cb1780a30346))))) (q (q (q (ReplayFast.packedGroup 6 0x98402b822f00524254063926718f6019618591508037004c019801b2dbe32d200dc0130066098402b801b01f6004c01980571a0e013620381f5003a476200dc057002600cc13080fb195a004e03280a300d6013400d8013194203069b2844b086a177c7d78227276e0dfa051c0a300cb4a1403240a3809a004c60e406b80ca4a14009804d192a1004a0b8065809a004c619806501ea510a032c06b00260194130804d014630bc21a8abf003630d49b28029034a02648f882048147013420080a308263092051c06b00260134619801b186a100401480a3185208f409c807f0842166c70e856524ee30da051c04d08021d3c0e7406b809a302a032c0c1019e4394026801b1869013600f80a303d2028c130804d013201ac0628065003e0c7c21a802925ea48ca032c0a300ca01aa062c0a300d6013403280c506be159c2b08d7a818b350c0ba8d4080d7028c1308013009a0264201801b049e361c03580c51b024e444138ec708c200a48f88db305750316130848f0ae647fc6c4806f2c3501ae127840300b3104c6be404d809a431406e404d809a007c03581a901ba100c00f80a3009a01ac062844b034604e4237911d279a20542ab810d0f260edc02c90410926035cb13849883470d7c9198559073905d62cd829e821b15642b28d8481bb007c026806b063d03160ce930c80b3007c02c406b809a028c032c4490806007c247805992e6166c0fa802f10b10136009801b009a09bc6be404d880601343a7949b1b0101366c3840305760134a5d8d80809b100c65a857b091e013402c801126b61084863907b1b1205342b294c080b3100c3b0404d82720f64008401b81ba006c1308013009a026402c80c500ca10fc1e58c25021a10d40fc81751845013606e801b00b20314618804d00ca0f2c03590c5185d01ae2e693c9263e01ac41496091e9251ba0bac1351fc50166032805902ea012c118417580b20374086c01b009a0314032843f021a309461780f32556582202cc065218a037402c41738d4e433401785ad131e472419940dd80360f240264059818a01643a78c2280b30314617804d07965162026c0130036031461980dd193601341f88c58809b004c062801b18660134235840100b1048e30d87330abe1c4c3248a46809b03140098123188e0134968806482470314009801b1866092c06e8c9b22b63b1caea40dd809a03140098ae900ca186c12d8065009a10d406280130036112426d842b1866186c865846b0346016621f95f700024702026c013018a074464a401b81ba10fc0268065018208dc02c8f6900364c3202cc04d00ca3f1c2008059021a01a406e80c5087e486c4138ec702463154621856d224d048e06e921b105210fc279410d818a186c00983cb184a048c61740dd809a01940628013021a03747e38c4681bb004c062806518662b9c575805918b2197c30d80dd04b6326a086c04d00ca3f1c00980c5192a01641f040c580ca028c1308013018a026418e8403003e10fc8e0921b10561e34145859516ae11bca3b8d40818b100c00f843f23822d5ca2e846f218a35f2032c0c50026019406740c5887e004c0518b5728be32d205dc57f1289019660e83c91815004e0b980651f8e004c0868057189202ec032936502e502ee009810d00ae05cc0328243186a11040348437192e04842688bc725990196009810d00ae05cc03280bb2cb6312205dc0650026015c0868c7902e6015c61a86d7193a365c53540658026015c0868c79192e0194a6f812b0026015c0868173086e17649c7817480cb015c009810d192e31e462484010ec1004e0b9843f00ca02ecad9801b002604fc38184372c3a440c51885952bb64eec1ff83f907f6109428d40bb82e602ec5b7804c817705cc032813b087e10dc2ec822f22c64a2c7b0801b042628c41c09139017606b423595ba817741ac3c04065821a01940e88c9302e602ec5fe8c55263a20a43db86c7039902ee086806503a2324c06281e118aa0e8c05d8c2e83c304340e88c7300ca324c0628173185e092c53582851885074620093a480cb03141308173220207440b996370026090c22480c504c210dc02b848f07fa019451841d1818a0744247817308920a440b98261013210dc224962b00ae0a5a0a3c22f028d07463a7817302ff10dc224962b0bb208bc9e940c582e6013402c817f080204340628413192639cc0e6cfc718850316086805718aa49ec062417f880211240b9804d00b210fc086817f039a114441487b7082630bc7e389b318861334b5941cd809a0164060810d039a39b42ca943c82ff04349d18c5482e7043402b8c1f019e05fc0868c0f02e6306c2b080bb181505ce36b8172839b4fd422f953482ff015c0868c1f0802033c0868c0b049605cc219843f243657dc41380011d8e470436b846b1836456cb3e8c0c82e7100408693a51831051e2ec8043042645a4785410d814609842018057021a10cc0a38173156604fcb0887030132203c7a6882b033a114a0b9c14702e604340518261003e100c0bf81cd03a20f5c2ca84330bb208bc0f0831920d507862ec938c83a3100c02b85e5101e2dd4415824f2722360a0e6c05702fe06740a3810d003e100c22991c1105211ac406813b08661764117928b039a17e20bfc6d70219051e0b9814682ef4a6c84a8ee1070244e20b9c0a3087e) (ReplayFast.packedGroup 6 0x1794003840d1d6e191c2ca957f007500ce00380c50096103401f917d00660874100840d007e02d401381d527aa278405f843921550316206808d1d6e478c97840bf881a00fc05a915d041e094cab891a704ea1bd201bd15d221100ce01f840d18e9006e2f28261001200cc130801b001206742f28007081a3adc323859500761ccc14d858708aa20a47a495050d9a02fa00dc00904c2179400d8033812e072200dc009033a09842f28007081a3adc978859508d6191c01d87330536161c00d8d7f1d46382c0aa834326fe27ea00dc3cd0da23d6c10b88291d963ee4af440138dea128ca854009a336001e00980070012305400980070012006c01b843502ce031464080330abe0ae464340338026002400380c51902059c01b84351856110401982610036112c22a88270bbe0ae47d793b7099a30fc0ad806f1725059e00980070012006c01b8c51018a320498e88290f6e177c36393b7187d031601b84351c9a006e00980070012006c01982610bca321421f8167190203146154167802600cc0048007190a30ac125803700362dec0b9814d07fe4a6201bc013000e00245688ad518fe00dc2ab85590ace15946408c51190e123c0d08c850e3e3cf486389352d9e059c27191f31ee60b3435584c514361dca0d0c013000e00246158441006631fc01b856718a21564640874f187e134400d831702e6209c9dc4037802600240038c7f185630540048013000e006c019844108aa209c0d38c850bbe20a43db803704321e14b03403780260024003844108aa209c41787db034e321476388291e9206840bd84410026001c0048acf15a6006c0198029044e3f541228085253e4dac135826d006e00e40f7836d0f0e07644008595079a526491c41a78882004c0038009159e006c01990ef062e3054268960683471c4c06841a18012001c00d80130066314461584410f064aacb038c1482ff0404183801923e601047e441238bbe112c8538d5d266206c496391a281eb00b4225840b214e3ebc20c94e507c902b626c93c080a71ccc0684009801202b40038123183203d455d8abd00a503d600480ad000e306c60580130066098407a801b0bca307c062c16d018a157c068416d905e209c436810c8247002400380ad1836006c09183b11825048e00480ad000e006c60580130066306c0858c1f1f52589c1229361181902b601591b9015904367638364815b05b4003801b002600cc13080ad08163adc2ca810d009a048c64b8adf061231ca091c007002600cc00d855915ca327487783ce821b001c61a8c31024630ba056c00701ea004c01982610036179422a882f104e21b476380ad009a04346498c97053a4e7a086c0070036004c019810d079e042c63c40ad800e30d46188c2f0816048a004d5ab000e002460584411576004c019801b183205fc22a8829104e3ee47a48ec7015a102c35382c1005e303c7a8878328c609146068c1306023e72056c009000e3064056817f800e002455d85670582303a056c009000e307c6058013006603144138ec70652263a004c34b08920022003c0ad000e004c0eb8032815b001c009803304c2006c2f281f5080e02542059399120609fc323806f0e2e4a340da90430e66413c0d88eff1e223d5417388c7124a252449b9379015a21ec4a187e108fe1ebc16a894b06221a5c49741758d1a1a5a003c1750182001a0bac17500265b7c019417582ea001c00980330036359c0fa840702fe356410c8fd5048a09ac7ca87dd082a219481b417f82fe05d40098407027208f49ad84231ece20a43db8fc7042656a4695417f82ea004c203803303ea125c69e4175800e05b62258009802600cc13081db2c72004c019826100110136218963901324d3a004c0992a85001e00d85e5002600cc1308647000e10d40ba90bf0131001e0098033001205b4003804d1acd001e009803300362cc4414882710563d24763878d28de42dc0038d591f8e34aa0bac02904c2089c03d842322d65b0a0b6c01300665b7c6b6400980361794009803304c2191c0158431081610640fa84070916283410b8971036a2dfc6ab4007887e006c2e680130066134472e8009000e3eca0a0c13926b5048e978846b1d6e165400d855906c1043600d8013006611544148fb91e920b8a06ec431089a58e41138faf22da0dfa067ce83263e3a2200dc0cf003604340098c83238a0372086c013019e006c6198c831602325406e810d19364c7c41381231942057c62381211d69048e0098033019e006c64180dd021a326c61982610c36092c1f8864718b2000c17e8122821b004c067801b190603745768b01021a0bc4650410d8026006c0678c8301ba03ee30d834a81bb033c00d8c1c819f03740678013006609848ca40dd80ae006c009803304c2033c77c90b9013204b406e80fb002600cc6158c8518fe32041c98c3e81bb004c01982611df2026485c812d005231ec0bf40cf80ae006c009803304c203ec0098c14818b11549898441186901ae9e5851280372c04009803304c2006c03580c5086200ac11382c71fae5b2c77880992c720bf40d381a103220dfc067840b08323adc9b485a91ffe1f2c323916b000605040b640cf889206e4a56854d2002125419240c580d6006c00980331ad6101c01884412bee114c746882721b23f52051d42f20c901ae00d80130066)) (q (ReplayFast.packedGroup 6 0x2468e856102aa0fc494f8d23048a3ea4a1f801081ab001c025809d04c2017466d809d0096001c02f826100ba10048cd80d50742382206ac09d0096001c130805d2336383c0f2802501a9039e04e8561263a05547fa8fee813b02740258ceb013a012c073800700be466c721810b00224d948878e3c8217017c085809d800e06c4073800702f600fc207809c821710040738125000e017c0258d532336390c0aa8561081e104c9c88e731c7a20c46d387cd026a5024b3889c28213100402f804b000e104c6e7919b1ce63a82075c199000d039e07380070362001c025907f19b5039e025800700ba378202fc04b00063414001804b000e017c130805d1bf2466c7438d6b02aa0fc4746945b090a04240608e8080bf001c02580031ad6039c6fc803f1c56023422080232336103c743805f0ac2055406b80eb2b8a049c7b6800d031212145e58efb1d1903ae003804b000638ac04680231ad6039c6fc803f081e017c06b919b1d0e15841ad8e8120ae4ccc08b8fbf1b7d039e003804b000638ac04685ed17c62c0407582332a6d029e0018d3c813b45f40038201004a000c10e888305f200cc061866d0bc24944053409b886a13840b9404b8012012c04d82a30139035611380c1285e191c19b409d836a02749428d5101aa5ad46bd40d58b3610049b283cf043254740608d82813b001c02e83571bbd026e004804b021e510a025c0090006001c04d826100ba0354011840f033a067c0b6804b01ce4c7441487b70216359c6ac8003000e220c7e3809d04ad042e98e88271d8e001c1f88155010e0914085803f00463f447e381a9884e12fa085c0031faa3952025c007007e103c05a802304c2017402580031bea34f40858dfb28b612c424982b304c505b6003819f033a008c00193650352039c98e8d5902da030472a41a9a6ca10d4003826100ba000c6f382192866001c130805d000605c416d8227018252420cfc00704c201740018d691bee0cb4001800704c201740119365079e086411380c1285e191c23440e7a63a20c43e6882f0fb61584003840f007e0e54a3c81ef00c6035c96e40d5800e026c00480031a0600fc2078007004a000c130805d19a64c7441787db1626012c04b8cad22fa01841f880e701de07bc68380d528f233c204dc0090006001c0d481ad036a01747148dd9174a2e8421d8e271a96026c2c5931d1052209c3db819e836b001c0d8c08d17a906b6001800720b210d49b289ef1c5237642c5931d105220c43db87cd000638a400390591bb2352c0aa843513821b1c0928d9f281204d413980df056e191a0d4c00319c6001c1008025000632b40048d03087a00fc207819722fa334c06b8561263a0554414882710621edc76387cd0d8e021c0c48cc1048a0494a118cf0834f191c0d0d365086a089c7ea85df285e5a3a0cfcec71d5e0bca0cec0031ec90656046823305fd060e237818282e704d428c40c58bde52ac1ed403788fa51d2019c201004a4d1410e9558800703140198007006e0174025800300ae009c65a4109840e4c7a064c0072336559a019c007006e0174001804b0066009e2258f810b5e00fc20680b51df6009c0b940338192000c2258007081a0314220805700660314003800300ae41c468b40c9800e000c01b805d00ae112c7c085af007e103405a8efb018a012c013817319b503160018007081a00fc77d8109018a0324084c003000e112c7c085af007e103405a8efb006e01740258027021205ce2188eb725e216a41ef848307110426001844b0212001c01b805d004e025c0b984ef0ace48f4093966a82e7000c2258007006e01740139071233648f4105814b08b223720b3c227078504260848007007e10340018efb02ce031621889af0189059e08480c9800e00dc02e803f081a02d40018efb0096025c8be909d01920bb406a4109800e00dc02e803f081a000c77d804b02ce0424003805d233613bc66c8cd108b2594a0b3c007006e017401f840d00063bec025907119ae04260af80c59d6e11b497840bf82aa3db201bc36b000500ce8cd84bb1a39000e00390710005006e20895f280270ecc10f83a6800702fc01980090026000c00d8ea71c7a38247508d7d1c8e191c763803b104e3bca001c037017e00cc00980090036001c2068e0f1bc2385416586472626000c0cf8d44806f00dc05fd11f000d00de004803300360a642b38013000e10340e48455012e20a497886471f7211ac01d94310e66161c1a181272b7a27440998dd28027004c00380c50066006c0258d17081a10bc7bc85a30b3a06543be803f016a06dc013822307be00dc339950b09461bd413a828703f61b0410d4013800e0314019801b0026348c3be846b19ba00240e18d1e8027002400380c50066559c0ce801b0096103401f80b5017e336c66c81b70efa0654217846b1ef211544148fb92a061b3410d8223050e00dc00940bf8012001c0628033003602fc3be819508d604240e18cb28213001c206842f0efa11acab3804b007e02d408489310f0620a44138fb9006a331c09385050d9a086c111830d1ab502fe68e81f7196900ce003803f213e017200dc009033a006c2f280330c1a11544148fb91e92072404b8647007602fc3998e3f1c76353c6ee85870e2605544fd9083154102fe2f286470076001c20692f108d602fc7208e44817f) (q (ReplayFast.packedGroup 6 0x45a64239800215c211ac001191908c60008e98843f0004700421b800238d2109c0011c4908460008e36841b0004718420b80022eaa103c0011a1508160008e9283f700045f341f980023a5a0fbc0011d2107a60008d0c83cb00046ff41e38002322a0f0c00118f9076e0008e7883af000473a41d1800239da0e7c0011cf907360008df2839300046b241c580022f5a0e1c00117b106e60008e7a836f000474d41b58002323a0d7c0011d2906b60008e32834f00046ed419f800238120cec0011bf9066e0008db88333000469641978002371a0c7c0011b9106260008b7082e700046e2415d8002370a085c0011b9504260008c4081f300046d040ef80023222075c001192103560008c528193000463140bb80022b6a058c00119fd02ae0008ce4814f000458d40a5800235da051c0011a7d02760008d7280c700046b8406180022d2a02fc001185901660008cae807b00046ba4035800235e2004c0011a99001e22484db0855000e000805d1bb5000600180010012015c0038cb723ba017c0048059000d000e001803d04c200d402fc009048242e4003802300ba05ca001c007007a098402e8035000600046588e85194d00f60038009007a477402e8035000600046a78e851a7100f601a8003087e00040038cb11952100401282012336065c02f9484806b000c01a8261080200f49ba40358012001c01a8059a3ba018a01ac003000232a401a8401001210cc21f8001000e0d5465c856b089e20a44069441268900d60008ca9000e00d46534003814600040048003000e32b46b3806123ba016406a88290f6e466c04e80070012477402e800100065aa469582db1345028e0308001000632b4130806280c300040048003000e352c8ee8cac807b20a44068007004a00242f28b0100ae176494d90950452031c93382a503aa097c2ca82c9056a00f41e9801900c211ac052923b1a920d148a84061801201840bb409d800e098402e800900ae0712030c0090bca2c0407c815c80b3001c02e80a700030274030805904c2001c055919b00c6000422084012596209c41887cd08260322031c007007e103c05a8009048200942f28b0100ae49fca1784bf084a109c15285a50b3e06bc2d9950b091a028c3398eb90dd6018c9de84a31cbe01ba055c09d00120184120805904c20004003919b01de02aa04ec00900c242e408b8241086e001c02c826100ba0004012844100d2015c0018dfb2596466c41488271c223ad40ab942f1c16133c5e34061800e0164130805d0002002402b80031a0e025c66e919b081e100468f8413128e158468c80bb00dd01660008007004a002402b800300b2477489490b9048238b46f181170802466c7229391104e3ad46d4942f047638fa02cc0010012015c001800719da341c200805919ba466c68f96ab0b2a02c202cc007006b02440844001801203ac0c780eb013a4dd4413840100c200d4afb8001274e165400380250012015c1bb403580c20164003919b006903ae03080090866001c01285e51602015c94d909504520d34063926703aa0d3c075825f22060d1416483c700dd0276030805900120274120818900120904085418f8482062600490b900c201640bd8007004a05ce02b816da53642540e2810f868a031c0ea410b80c2001c077d27f01d7001c012800900ae4254063926700c90356001800712624c748cd8e7e8163002411a9063000d01860309375104e3b1c2208009000e42549a282450b2a021400093a680c3001c00491dd00b200fc0018b13214205ec2f28b012336103c681917d0ac2055406b929f0f3a1e6c43687c9109a06241a0948326f6342202cc061080201849d2805880c3016400480eb000e017403080972172466c0128057000637646fb824b26c2035202cc0eb000e0174030809700b21004075800900ae063c075800700ba018404b8059243620a402880092172045c120840f007e0094220806301ae03bc6ee95f70042002c9dd80b10b2a536a077c00701d6017401f840f004a018c077800900c2025c120927f22a1018600380eb00ba103c01f80250012015c0018ef900c2334c85080c708022472075c007088200242f28b010006477408480911606334c8cd840f19b242840758cdf26f6335c02f8401290904265ea800681ab59640ab40598012090485c800700ba000c6ec8df5049649fc09a8de702ae29ac02c40cf8c8646f2064c0070046032400480571d4605548b181171d6a3fbc6e892df1ccd032600480570ace158475140ab8012015c0018e2d1d06159c00480570006001c7418d071d12033c3c1802302aa20c46e087cd25be4cac72a403599ce00d4674409d800e466c0018ce307e2340a02fc0c90415016636b8df680970ef40cd4011886e17648b1938f02890026003805f00960274130805d01aa351465a840100124d9402c400980be0274130804b01aa1004003805d1a8a016404e80070096098402e80d51a8a004465a8435001236042b0931d10621f3405540e78d2e406206ac0d50216039c9b28fc70212017a073c04b00220024087804b00be049407396b51d41043e0038025081e10d404e8009009600441ca844100be098402e812501ce1004561846b021e04d4a179427138a0a0c4dd410f84c2374c0b8814f034e27da085c0d50882012c02f809d2596209c4188ec70f9a) (ReplayFast.packedGroup 6 0x2a405788c909662542049c049004e4e4cb268206804f0dac024809304be2ce4024823f004e2e1421895272705024e18581ed02960c2c16184ef004e012412b811d25f2053c02080928297009c0249629061609a41b580ab01320b0c277812701b6589c039814b072a236480288be8587009c02482c3047e2e14178825e85870c6418582c28633009c02485df22da150c21882068617466c0134093812609a40a180db117e233444680f085870124161820702ba039407742c3804e56ac0244263a0e22ddc103402784c6009c16180be8613048452242c3808a07b61618048817f097c0f496db040d009e13180490896102c013826901aa0a5c0f180ef005610c49788eb7024e11140aa841908d611fc87c883d1d86207414e956f090a07b2013c049004e516c242804904c6015c12f81e904de081c093844502aa15741f4825704be081c22281552ade212c7dc90f908d641bc211904b00e621443cf80bf1bd2035c12290e3261e025a131d2bf009107c6a5a81e4838b41c401581c3a85e470c8f841a5888a133c04287971f72140a0b3c31904190506157835a81c33b9c13740c1879642ca040cd9306bd007e00f83628093015c07081db0092098c0f8857b01c2030401881c3038a06940eb874f03360204210814102cd020683d814d13461eec3cd901b01010a2e0a0807280930dac06081f101c2098c00e8031039a084c06d961903ae049c0fa80490f161e243c787b71d8e1f2420b92690336013c0e7426381c202c20f8c0e103a2038405880e1088a098c060803121ca084c0fa90c503ae0a2c0398fc703e10a2e10c901b21b9098e06080e1003a00c40e881cd01b64e843cc878d009207d418441f1979e066a0c9d01d24c6066c0b7d4b500e5038607080c102de09bc2028bef0516064c10f81a5040a11bc6da90e50435064e1459197237e08140c9819682df0384060823104de101400f90e5043607d480d87948217098c1ea40e181c203040b7848f126a07c43a784051362042c07c84d102424ff4255814d0da23cf406f410b850213bc185810b27fa58d40a6808f1e7a0952085c57b2d9e113412b828f0216023c8f986410e3e0ef424087ab02723f62185c59b223a204c43184ef0da20cb42fb86b121ca0a8a0f8c48f080a465c4d881a703e2055c268812127fa12ac0a686d11e7a067a0f8c59b066a0c2a0b7c16f03e2081c4d890e5041907c62bd844d09b63e3c4d88281034a0d820b7c16f080a0c7a0b7c40502de07c412f416f889a15cc26d8f8f091e0d1c0c9816e863f07c40ce42d18ec22f041d9807281c3030407081e921ca0d02070c0c113620c7c07080c105020d4c055820d080a12d41b282d086a73b9c20288111dc60d4c23784b506ca39040398e6504ae042c0478139046e19042c2804a86cb056c9fe4353a1ca081a18fc0e101820c7c0f28f0103ed0c7e07080c11362101418f82b7003e581492c819c863f007cb0281a7033a12d418540e1818226c407040b9805202e203cc43500f247c403d813f056e05c41a982af11e1038614080c106d602ac0d6820b086a112c1b28581063e00a41a180e086cb007c0d38363880a58120f8c1f124810d861b580aa86bf216c19642db85b652e218fc31f0b321774b2341a58af610d409d81a52c8a0d1a19dc3950db60cea1adc0730e160f140fc8f9886af07dc363815c80db16540364119813e0464967435580d213440a7902c8343068401d40b9a6ca177c1138fd5203250bc05c8f1c856f0ad415b41b38b36060a060c1b3046a09a40f080c101de177c80c82f50b3611bc8518b6d1f4e097408442639086479a12ed62700e506ce225803f27e22ec4012945b0926098c2ef825d036608521a6c80b21e10d1e21a9224868752d407c41f98da61b6c0fc434183a226c40d6433780ba0322199c05d03c50cb636885ee85870dac59c416f89b611347c78fcb0a9a1c9c31782c302dd0ca61e58dae863f1384215431d88d61df218cc9b101dd0c5e9b2807286173994039430986d6084a087d29b212a043c0324307899e12ba168c2d101f10c167e380f885ff207c086411d823a095a15ac14f0569032e065958285f7460c77e42f98f3e021a17bcfc700e50bce72e8797224d0bae06a960b164a0422173c05d03c10b9690f810880cb1764114929b212a45ac1c0806485c7086486d42e1a8de1b6c4f242dd8ec2065a16dc12106e1048e9ec8122821b111c08642d5805a0d1a15dcb3f0575064e493819280cf2d3c03342cf89a2288a165c4d105c1068601481a0804f569401340378afe00da15ec66b05790446274811085870b0c1b341eda14e07b2164c447062d004e0098072858b3cbc39486c50a2507760ec911703b90afe3bb89b90ef10aee2ec82231e160ae68ae90b4856f1f540f242b582aa05ca159c01f080a1d9a158c2192046507c77240e1a6ce01ca000c00101c1011e0008046855f0004a4a42a580024f72151c0010d7d0a7e0008aae853b00049f3429b800215ba14cc00115ad0a5e0008ad88527000474f429180022b72147c00116e50a2e0008bf0850f00045f44073800201ca142c001162d0a0e0008b1484ff0004688427380022c62137c0011a1d09b60008e0284d700045f942698002305a12fc00119a9095e0008cc284ab0004689424f80022fd2121c00117d908fe0008b868477)))) (q (q (ReplayFast.packedGroup 6 0x13bc0f781dd0d1e06fa0f7c017004e01bc0c88fc700e6084410c826d072a089c01486db041e077415085951f8607bc929420f844e3f1c01481dd0b2a11ac03981290db617941078211072a08642fa833c841f089c7e3802903ba1a3c127826b09de06fe37180eb88620af4041cfff041d010e7e384fb28ce3f0c07f869127aa3c9c34b88cb127e060447d40418456005c1108191037e01cc0e3865f0b9a111c27380270d4e4334021802f00823ac41668267029a03ac041426789ce5494427826481d71e6c3e4879d10da43342d6814d1c323d14247844923360e942a580eb0aae3b22115c6a32199083e2d0811283fb3ffc10741bf9f8e005a0ddc01d01b646c43fd407780ee06520c8c011002e009c0c8834b03b506460378011043e466c8e382348023005c013801102f3090477c90b9005217647e8929b021e0d1413a8fc28023005c03784ef005200420b6c22f1ebe008c8ee816c82d3053c72e84ac828f07340ab83cb1cb90476ad080f881db09b40da80e5031d005e8cd802704fe111c037825f04d200c4ad0825709ce036c07680b1024e0a14224848f25f2102c86680170b5a0e3c13785cd023a0534a92927504c90476018844701060bec3ce8557165903b6037825f01da1e2c8cd939d04d103b6010846f101a0f54202816480df009c034806f079601b413f8447028e09bc2e6811d02d2134412c87e90f7e202c076809101c209a2076c0f3014e0a149ae821d0af603b40c8837f02f215442a7842709220ae410741918766358c0de828923e505e610e857b1d760dfca7b88c3084e094c12883c1059905a6036874f04ad051e036814702cb466c1344147823a009c036827f088e01bc01884050446176488e820f21b2202a07bc20f01ee0914869411d804e01b413f806f01c7017405582b304d101b608e8123088e01b402e80c90062038cad8830081c7047403680e30e9e03e2071c11d00da086c037805d019201a409185cd0796111c071406d82ca009c2bd8147011e01b477c819680db15ec0478027028e0594037811d0502048c0b480732416107c21083c1084600a436d85cd051e01b41334169804e15ec0a3828f011e04e41d9823700fb01f40dd81bf084605a48ae91f282cb01bc08e82810af611bc010816500e61d841ff817907720eac22490a729dd05e62bd808f02f241ec210920a82f301bc08e82810af611bc010816500e61d841ff81fd0242027c268812307a20f2c0a6816913461ee476187bf0f4a20f412c80b30a06035c36686d526d21014480823529de190c7b541658242027c0478139076606ec0df814d01ae1ed20a3c08f02ca04b4173867105520e1450b4123804e0474108806f0e9e063c8cd81b5011e1014168411d80de0fac3a7826100ba01bc1e580270a3e06d41848447024639742e68235028e1a9c1ff811c8247009c130805d036a092c223848f089215ec3cb8869131e5774017814d07fa4c842a7411da23a204477187a710163b0c010846f0ec20b6a071c4d12332206a037c28b02460474104851f01c601bc14b804d00e60b8c115406f8af6009c160827f04d6093c1499115222240f42d390b91df2453424f8179149a06442a7875300dd0b0608e82c104550c0673180f88583038c13090db042e5b2c8308bef0581048e091828b81620a2c82881e08517012414580b1086e076c2e684230842107c2bd803120f60534247854b0e220bc41098115048a08841074115888e045404442f18062092c9a342e7811e0ef41d440ed81da3e22145c02701620c0410982e705e21e5c7a487b7051608bc18f819b2bbe4f0218fc12d1ec23fa218ac02900c90a2e058814b05150c06058808f24150aa6096926d1fd109962248264844b3e84a62412f9ffe424a089c21d29ee0c341924111825e530ca118301044a49445ce811108523ffc08982a906290c66267925e8617466c0da43098212466c0b9403f807e00ce207803285fb542407c4033806645f2178c049216e084a16ec027052642dc12582351bd2466c11842c3a33606b215ec47725f90a5e01381b704d60b02024c0490371097686686a72b82001a124c3cb04b108b632c82bc83db08b478540b584c2197c207803f110e02d4840417f80ba06d20b7cfc70331057e16e81da8297076ca3781b881eb09b4a37821e812721840f787f92d1a3f0a013c05701ea2fbc01380490582015c07a826f0126015c07a8197013e08c4013804921ae08d48e283090409048e07182970581038e02e80e31a4d03d607a8123009203740134123804e03d4024811d850a0b0207ac36b01ea012401391c5086201740498057009a01cc08e81230e6600ec7ea82270c5a58f2091c05d009a01cc36d806f0e1600ec11382fd147e2a7c10c8248823b05740fb94b501dd03d6013836b0126012412b81e9015f017413492a70f2e1edc0ad8285014e027ca5a89a310aa01cc103811725061bbc216847b210e137451340a9840e05740fb80ef00564cd40b74093804e1d3c024805701262fbc0af826e81270124013964d004e0dac02e804903d2029c14280ab012a09a422280310152024c0fa90dd048a177c2059043005a03d410a8421024603fc0bf409386d602ac04980a980ae000412e40938126095436881e90ab6015c1b5802700ba0254024939300de256c48a89690e1604bc1ac88e11252) (q (ReplayFast.packedGroup 6 0xe602082b7054a004403784ef007205cc4d187bb0f7e1e6c1c681e323ba2ddc118824903a100e6020801109de00e4123836f028900e6b6d855d0082049c15b82a500220984037844709de0a7408480bb05320b9411087bb1d860c84ab5806d1d961e6c3e28715028a449c0a9818b06220bac01c82d9073d0106021804100ef009c1a54043802201048da802b08623f1c03980b304c2197c03780770086173405b8243081610649788eb708fe020a03bc011236a011c12196db0521011e01582210bb210c4130865f0816106475b80e923a501067e3807301660044020804723ba076c0c882311c460ffc03b40479f8e01cc059804103223f1c03980b30082010c0088027005242e477c929b212a0404082827d04ea00644d98fc30d0e0fbc2e14043846a5b6c1184041802213bc2f286db0082010c03680471e02078a023c06f088e01a4023406d80da0782020c01123360102021c247011a0804021404189ce1b6c03780bd003a036c060804107fe4904aab8791029a208413295250e220fcc0e740c180de465c1ff8040817b17340ac81e08167009c05981cd06963f1c03980110166073413b821f03ca00448da80d500621b6c0158431025608fc130865f08161064978846b08fe06947ff90b081673f1c039812b002201bc223806908de02cc0f284cf008e087c21b80bd1f9a140c0cf86cd05ad02f68ee80d51082203cb734047899e0f2c2e680468167004405981b101a902ce23781911f8e01cc05988111dc655f42ab880b006201bc2e683cb088e0e2a059cee7032101b6b6d81d0801f166ca82400b80160034223800f0015006e12590b72bba456c084805d0fa9002e26885cd088e0bcc12c800b0f7e54ea008c0bd01660044039801b00da086c03785cd034e0b0c05bd04b04e220f2059c01100e6006c036821b0db601bc2e681a7088e009c277809901ce03e4014822710ee01ec253804280db01b442d88611d8e3b8c05b80b305ba087a059c81f00de092c2e686db038e224c09580eb1d8e111c03480b2816f01bc036885b1d8e42dc11a81c701a901b6037802728de03d406681910461006e008807300de009c02e801b016e092c05e823500da42dc118879714d63d244068197025a00a406082172d9601fc0a58423214645aca3540c1a1b601ba05ec011004e0c5205bc01b00ba0044039806f088e01a419b821b00da04ac0188437035a133c1a18d97010a1e5c11796cb178e084a00dc05d002201cc03784470b9a1b6c05b833700da04ac01881ad003604b405e81ad0db6216c41e92650426528cb6540bd80de111c08140b780de51bc42d8ec7103e0b2408690b72bba224c2668333029a1c4413240b3899e4684280800d0a520222023d1d124c9006e26780f9008e396c41983cb107a084cb7085028023006c0378011049602cc7e380b702ae06446af81e4816f3f1c00d806f0022092c5fe819700da357c11840b39f8e006c0c8817b00de004415b95dd0f2e3ee43db801b032205ec15b82a51dd2065c0b996db28360a7488f819a8037004400d805d1f8e01bc059810900da58e415283f5033502ce037824b09a258e40368d5f03c60fd40e8401b804e006c11e934f10d6108c27d83450735006e04c80b3016e3f1c14781890036066a05bc0b7013202cc0378011060e01147e38308816f4f84059c06f0b9a0044125844700d203cc26881110182048404f823d1de207340a383cb004211bc1fa8869083a224c3d387bb1dc602cc05b89a310aa565c28180bd05a61cdc14d411180de092c0888098818303040b4400f801e462a088c06f0b9a111c6af80e701d7466c0f240e786aa030600695a0802301bc22380c1026604e407c81a709a2027ca9d87bf00210306037844700d242e4adf821b042617341e580e7034e01b419b81ad006203046d7879f05fa0212073d5bf04260f2c03790b904361734223835506090046008821b04b2003408e401181f200440d68d5f048a07b2037c02701ce063c075844500dd03ae01380e7031e03ac037c06f036d03ae075802701ce063c13f8141022244cc093826c8223009c073818f049e09ac108812304da044414f414181d605ac0a0802701ce063c13f90f3218244cc09981b904da01cc25a96db07fe06540da416b81d6009c13f8141011e023413696db036905062f2802701ce063c127826b04fe13bc108812304da04b408882271fae01cc21186db043240648b589a902ea3f0a091c02701ce063c13f849b05ed03ae013827f0052039c0c7806903220a4c0db84372172090496f84cf022e04b4039826d2db605542ae81b513de447c10881b91fde2f1c3e340e7804e039c0db82e9004e027c09080e7036e21543dd879b088a09fc268806928ca07cc20e40e7804e09fc091919b004e09b40a784d11dd21ee43d280f304fe06d40769125037101be013806f04da005c7e380730252064436d824f04d617942778029044e06fc97e80eb04220e5410c81410af2039c127826b22d6108c7ff807b0d52533404c40e7a8ce3f0c3488f271ffe039c7cc40eb837e4bf4013806f04da005c7e380730252064436d824f04d61794277816b28ce3f0c2ca82a10d223c9c0758fff037253dc23794b70d2e29d44e4818101fe27e20b5c027002e09ac12782271d6200a40b541bf802e089c0148fc7004e093c13581910bca) (ReplayFast.packedGroup 6 0x97c0aa8017004e09fc2e680a7050a11142f2909329ee09147388673006602243cb879d1e92203443686210b5a4efc2ca90ab0162008407080c5214a09a2019c02f006200cc134407784be002c103806f0156147c0658073024a05540538285004e108c03b821d212653dc8ae910b061a02040418997212e205c5cc8977004a036c13440838a220c3c502832f140609ec4fa408193560c3c4f540778016081c2bf800b040e097c03780ab0a3e032c039812502aa1114040807705f221ba040c423216101de20f825f002e009c13f85cd088a18842d680770f2e4e844ca826880ef002c103842d01620f2c211806f0156147c065807304be055400b802704fe1734142844500d21fb42958521043a424ca7b8eb122ba0c3403b8511061e27fc4fd89e7065e09ec4f840779322272c84b937c80df002c10384e104be005c013827f049600b472382550f3a1f6c8118073026e53747e2406d813e0c6a035d3eb00e5019610c8043802e56d417f87d6805b391c125802c808300c40b240178016009c00b820504de0a4c21a80290082087c113942f032e010c16e838d043627bc11a4043802e002c102826f044e00a4a178197086a3f5c08b804117de009c3cb87b72582096c1184041802e09bc00590c50409005e013800b0086081c13f90770162010407180430016081c0208027050a029c13f8447002e019403684330b024ec412b809f253642541c083dd022e176411481d305ea09148ae827d04f647cc0de814d1d8101962c0909525360e04114866d069e167c01c9153075e07ac098827d04f65432020c00b0086081c013827f088e005c0bb8073212a08a483b80b1014e0a1412f80410cda0d3c2cf9153075e4d14448827d04f609a412a840507320fb449b40418086097c0058207004e09fc2238017212a0914053828500d6095403680410ae607a4016806480db08a42ec86fd0dd605f48354041a53608a4219804107b901ae94d9095070244e411484330dee15fc1bc8041a5de0102032c04303d20554013827f088e45ca00bc2290866029c1428703264a0c0c00b82571e6601040328e610aae15fc12f81e9030a0952032c5812cd9012e04b805d0129010e013804302f201ca021c0431df200a401383110096023c032404ba12a0914013800b035e111c02580ef006202143cc878d2bd6075c9ce819c80973be4045816c80874d94014802700862bf40324043a6ca0904014942f217204ec77c843707ee0262020cf332cce3ccc991806a8073199c2f093d2805b1e6c426879d10da111c389856302aa55a483940178cda196c2cf909a8023139470f400f801e3bdc773400d8e260bc2005c02d00de002c13785cd002e07a4008815b01e6111c27782a31346396c3dd800d1da100b6005801703d200440ad80f3050a01bc223802709de0a8c4d187bb0f6e1e6c425831904aa00b41118643254e09a4020825f012200e2020c0f309de05ec0b88143132500e632183bd0b0a033c02581491cda036437c81cb04f100b600d80aa8023002c00884ef002e00e4005802d04de005c0f4801104be157426780410f2e3ee4093941b09fe0c740584041801600b4137801703d2004412f815500de111c72380ab226e021a016c02d0016005c00884ef007302fc134402d80de1734005801703d2004412f815504ae133c2238069005a09648d08bc90f3e20f42428e47209602ac0399177010e00bc122840f05564c3a016c00b079602c40138411001a005c0f495c51fa6457c06b848508d645940f3950a8023002c008825680271734839401180de002c009826f0b9a005c0f4802700d200e439980d1002202c41e5859b2342077a008c00b002600b401c85850022029c142825304a247cc020917b28aa0b32020c21d081600b40ff86ab03aa423426484cb054e16842468be11ffe044a009c01304ee002c00b801303d2133c058804104aa4c9403986d5008609a415693448087156c26792568083002c01380170022004c2c283bd0c860afc35580a7050a094c12882bb23e6058405083be80270044005806f004e02ac02e80c704d208a49da82b30161004684a800b002e07a426780a7050a01bc223806904de173400880ab00261fac4319423212601cc213842308521b6ca82800f0b2a02c48ed8a248027002c1378011015600e41de8585002e13bc02086cd0db6004a020c3cb016207a402080430e22029c14288b50ee6149435488af091a04ba020c02700da010445e406d879602c4021d423212608b421182d48083442c461403980de002c137801703d2009c12a86450e261b44101800b04de1b4400b81e90ab601bc38985cd099e111c03487eb010221b4410818c8023002c00b81e9099e01bc130824b00ba025413488950529002e01c800b00220104104938103b501061e88011001600e48338073011e01bc2239381046644cc905819102be0a7c1528197084608c41ff815b013e415411a803101ed00e6008800b011e0824a6591332416108c11985e52c75002e0138039001601041a581cc808301bc01c800b03221734020815709a2111c03483cb0fd20d32005c03900de010c00581908087010c03b8038808701040218109238e066a021d19b0073010415b82a500de111c01c815713461eec3df879b00863bf406a40438082004403784ef23ba2ddc10f82490399))) (q (ReplayFast.packedGroup 6 0x17947d0880b01c10066013827f004e084400684350002009c32f81b70ae6136c224825b000e123c19f825d011e000c0089208802b06e483a9071038a03b2006c027001606bc0058207001a002c00081f7004e00541a581d6802b002c00081f7233603bc018848f0892005c2e68447079600542bc8224802b005c005800103ee466c077807303f2003a009c00b0002466c0fb400d801a197c000800b041a07dc143819d046e15ec0478139076601f2006c00b001a0dbc106400d9f8e002c0ae800b01de005c005838d0f2e1e64406878d001a10c477381d6801b0144018823d00524d6c08b809f037500164d88016800704ecab084b724850006000851f004e002c0068003035e067400981d7000a3f1c0ae835701ca1eec077879b04c6391c10640058016000c00981d7001a06740aa8017000201cc0928015236a03bc00e80db2c0a4e841ff87970f364bc475b8f4900a21f242358595030e001419583270bed005600b8027001606bc28f85e5041a00b40684013800200a4001800b002e009c0d785cd088a00340ce83cb220a05740aa828703f6000428f8069002a108c00d820d0026045c03880752032424c758910b01fe040412288fd003237a401787970fda14b429088f511ee461425480d301b603bc2528db68027002c0018001001a067400b8027035e173422283cb220a057400d820d0042091c009401b8016009c0d7801b05ed0056001800b002e009c0d785cd088a00340ce83cb220a0574000801500fe26bc11980730036083200ac00b0006005c006819d004e06bc00085cd088a0f2c882815d026601cc00d820d004227bc009c36301dd000e00b8013000210d40068027002a008c01b826d0b9a585c039801f026a50bc82b82170006010c01982af0d9a15fc04d403780020054011936702aa005400b801307960004222802700e600dc57e8211072a08643678245286a063ca329104806f01cc0008015002e004c1e584450b9a441400d8afd086a50cc07c401b802e0e540324015802e004c1e58001086a00342228027002a006c0da80d50b9a44141c181088037004c010800d004e006c1b1826c8037006c00b85cd00020c5c0098001086a00341c1801f8796111428f82b702ae4c0472d401b803e004a00ac001001a147c00b80270bca026400a80290001005602980788027004c0068001002e471402481cd0426092c0168e4700da073c3ce819b0fb61384811806a8027000400991c515fa0782009c01d000210d4006851f002658149d083ff0f2e4e2c3db86c70706066a009c1cd005653ac03981c503e2055a006c001001a005400d8013006e3c140c94037a38a084a009c001001a005400d80310026005c01383cb006e0844ae780f8806f000483480148037416483480c8802b0004005801520a203ba00ac00b001a0834009851f008a005405481d6802b004c005815d013e135c0ad8017004e06bc2e68001001a083422283cb1cb6096411081170f7e489c07e84231fc1003628f8017004e1794130805d002a0034068401584c2005c2f2851f004e004c00a81a3002e0984449886f0f3e006a00ac02704c2004c000817f031e52d418b40138002147c00b80270bca04b401b801500ba1924009803b0382003600b80270016003200ad1330001004e01f8281002e11142f2800b066e083406f8031086a160490293b108ea11f43668013002a0d248c39418802b50bc00a8ed91f81004e00b80270422173410587970f3a3d2443685f30026085c12281fc807f147c00b80270bca002c01f86490076019c10993930419019e005803f00ba005c0138067001b06bc07785cd0019019e09681c0807f4074b2581d6806f147c0008733002e009c2f2913301a100ce00b946d05fe216a000c0330016081c01b8131272602c401f80730002019c1348091016a4562033c0330016081c01b93930162005c1e5802704fe173422285e500d2019c037881b101e0382033c0330016081c01b8131272602c400b803f00e6019c000802704fe147c03b80818d9a003a03bc0170016081c9c980b102621604013827f0b9a01dc1de905b001e0ce419789bc80ef002c1038581002e009c12a86d3154e442c841941880df1354269800b040e00dc09893930162005c01f807300ce00c4013827f014e0a1414182730a460454122800f026216040bd801700161b3436986d92762145c11c842310a6085432a830d0b123cca033c0010796002c1038581002e009c13f85cd0bca1c4c12a83bd01c2416c007880b06720cbc5e285211379000600582070b02005c013827f0b9a1794055804b00ba0004134804307ea42dc17887970a423d2419888dc807f002c10380a700cd00de00582070b02005c013827f0a3e179412b815b007e02c423d842d006e01cc09e88392506095416287010e2619140578a0307663d3c79c81aa806f095c01b94b504d100fe12b803704d200c400b802704fe1734194403782b6005c013827f0b9a002c103844500ba3e2c83880730162047c1e58e5a8067005c013827f0b9a002c103844504be00cc12b86c70f761e6c9d0826920e202c41e59104806700cc12a806f0156097c00582070a3e032c0398125051a00fc134403380de02ac01985e3061a53da019c00b040e138403b80370afe029c14280331ce23ffa019c00b040e01bc055851f0196) (q (ReplayFast.packedGroup 6 0x402b812d0862003c7d7822706fd005e00b801f000e006c267800b022e000402b801500e61b6c25540178072002c08b800100ae005403986db000a004400b80390002015c00a803b00e5005e77388111dc64e5c7db801a801701cc0008057002a00e41b58009007a009c8688018800b006400280250016007c003801b0ab6000402b8015002e00242ef822720320bd400e8ecb004e0484167401d822e04e4039821924b50016005801f000a04b400c400580320014013800b003e592c0008057002a002c00f86d10e6613bcb1c816300e50016005801f000e006c0008057002a0f4400e88111dc60014720401dadce00e2005c019004605ec006800100160094b058020801700e406d801d0032008c2b4800d0002015c00a869b05960c8c422802708d6218c02692eb001616541964023802e003400080570e6613bc385817b002a002404c83c5207d005e1b5800180320004011400780320004011800701ba009a003c035002e00540178073001a001c01b803b807a002201bc00121ca008a017c001004600340039639004e439400480010046113400b801503ea25cc439802f28f500d600c80138006004cb0c8022801f107c94e8015001e008c213808f007618b47e840178002015c01140018002003c00a861b005242e4120810e8003003c00a9381003e003c00a8013001a001c00b8001006a0e3c00d8031008e0092009c00f002a0004001801323ea11e401a40138006003c00a800d2329003e006800f001200dc013803f000a010403980430272007c2cd8012808700fc006800f001200dc0138005008201cc7e38025047a00a430d935b084645ac80c81d905ea16545b64041800e51bc09583b510c20b843e38ee309a2133cabe80250036155c3a786b50236007a01fc037000610d485f8034806f003c0068037058e000a01bc00f0012003402680730432186c36d812b0696102cb27801a801f003400385cd0c3600fc00180412266007c06d803700e6003c1a5840b00364bc47bb855d1e4611ac19382ee801f00fc001803700e61b6c006800f000d00de0209133003e00fc001800d000e222c01b40418c3600fc0018029001a001c0128041266a007c02180310696006a021c01f004a06cc0134041807e000c119800d000e01cc36d8041158e003e00780268083000c012812109a2007c0a28ecb004e001416f9124807f08cc014942f26ca3e5c00f803501f600b201ac035003d00f62cd81071dcd00e60068006806b00d4001801700324d9401c824d005b009404f80732602003400380db003605c436381510f723b0c3d287c50ff6523c1ca8327001208cc0168978807300a400681c2806b009c0068034806f3c040134021801a001c02b8015004e11bc0108127080a388c085801b009e004201acf01000d00ce2028ecc8063157402d402d8052030c55580f105da0752000c0010475009e00081c8804b00040cc40238002029200fc0010145006e000809c802f00040304015800200f2008c001006900260008008801b0004006805d01460024008803d002e01cc10c8395002a006c025801f00c604a436d94990126494a00fc40f20e2003400a801b0096009400b8011044e50bc05c8039151645ac02a81a8802b000400a805880370004012801700e6004401e800d00120174051801900020864113887709f601ec08b82f5086a018ca4c87fd067500660008058802f000402c8001001a0174051823b00c2005400b936500c63f1c0cc89e103060724af19304802f0004a9e81c9002a003402e80a326ca004c03140158002004401e85950b3654f40e440138002060c0b74011800201640119163045e003402b810e801700042e6800a801b00040d8805880170dac05240078002017a002c00108de0722001c0630003001c00280010006098400b8027001606bc077816703ae0b8c0268072800f000400940058002002c10340018002005c0028003004e09fc02085cd04964d1c388833e8003001400081e8800b0c5c002800d000e009c1a5919b03c10016001800505c6005a006c435217e0014008800d062d00460038027170a096a002c005000e009c00a4005800e009c18580050005001e0008027000e06da006c00304960ac400b40078006092c00382610002005c19981e303ca41c40e8800d05620f3a006c001000e585c0f140078006000400b9365079e0b8c0008027036d000e0038003000206b2003c00d000e11ec2358003003610d400c8001002e07442cd802107b6204c4318ee5042e0d440f2801f03c6008c046807a800f003400d843513de000c006801b086a00642238001000e16040f281e300223bf40a6835d05690046001801b001a000400b8797101a3b9c8e281d0800f000c00d8019001a00042cc8011099a078c0b98007011e079415b838d0f2e1edc77440078006006c006800124de0f3c83480068023006c0068599000610d40008515248604fc1e780078006006400081e503c605cc08f809f01b60e34003879700a21edc3fd83130231001e0a790250719000e016800d09b615cc00d8435004e1124247833f000e0044904865f04b6023c001825c805b003400d84350032005c0138b0504b656ac19b813b042602047a6401f802e3b9c847939c8037003400081e92b5602c41e58017233609a424784490ae6010400c85cd088e) (ReplayFast.packedGroup 3 0x32000400280128003000400c800700ae001400180190172015c0068019007200240fa801500220014001802b0016085c9b280730da60e5c7f59252801b00643998057000a000c00381a080170014001800d233e194a003c00500064d9401493510466023ca17802d003d001600c8005000e000402b80150072177c7e39639004a009c773880b1d8602b2002c005004e007c007800b0049003e002801f00420002005c0330071001600f8007001a00e4b0580250062006c0038005002200340008fb70099001e000836b002e009c006800716720062003c019000e005c013800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39842 : (runProg 6 (evenMask 217) (s39842,get4 s39842 0) p39842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s39842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1027 82),Z5297,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u52 Z1830 52),Z6678,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2792,(R Z7465 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1241,(R Z5748 u56 56),Z1241,Z1241⟩,⟨Z2160,Z6843,Z2160,Z2160⟩,⟨(R u121 Z2973 121),Z7756,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z650,(R Z4788 u8 8),Z650,Z650⟩,⟨(R u85 Z1481 85),(R Z6042 u6 6),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),(R Z6995 u6 6),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3203⟩,⟨⟨Z783,(R Z5017 u56 56),Z783,Z783⟩,⟨(R u91 Z1590 91),Z6310,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2474 108),(R Z7164 u71 71),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3666,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 Z1124 85),(R Z5439 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1891 101),(R Z6730 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2829 u56 56),Z7640,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4355 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z5849 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2252 108),Z6881,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7834,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4822 u8 8) u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1508,(R Z6079 u6 6),Z1508,Z1508⟩,⟨Z2385,(R Z7030 u6 6),Z2385,Z2385⟩,Z3246⟩,⟨⟨Z814,Z5091,Z814,Z814⟩,⟨Z1629,Z6453,Z1629,Z1629⟩,⟨(R u82 Z2577 82),(R Z7335 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3412⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3745,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u82 Z1140 82),(R Z5505 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1962 37),(R Z6771 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2894,Z7677,Z2894,Z2894⟩⟩,⟨⟨(R u27 Z531 27),(R Z4734 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5966,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2270 108),(R Z6922 u6 6),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z718 u74 74),(R Z4858 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1529,(R Z6124 u71 71),Z1529,Z1529⟩,⟨Z2412,(R Z7076 u71 71),Z2412,Z2412⟩,Z3276⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z5146,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1654,Z6492,Z1654,Z1654⟩,⟨(R u52 Z2662 52),Z7360,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3463⟩⟩,⟨⟨⟨Z190,Z3814,Z190,Z190⟩,⟨Z1201,(R Z5648 u56 56),Z1201,Z1201⟩,⟨(R u121 Z2100 121),Z6819,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),(R Z7711 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4764 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1422 91),Z6006,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z6971 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3182⟩,⟨⟨Z751,(R Z4888 u8 8),Z751,Z751⟩,⟨Z1549,(R Z6166 u71 71),Z1549,Z1549⟩,⟨Z2444,(R Z7126 u71 71),Z2444,Z2444⟩,Z3303⟩,⟨⟨(R u27 Z947 27),Z5191,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1759 u97 97),Z6558,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7431,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1070 85),(R Z5348 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6706,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2796,Z7476,Z2796,Z2796⟩⟩,⟨⟨Z326,Z3879,Z326,Z326⟩,⟨Z1248,(R Z5775 u56 56),Z1248,Z1248⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z6857 u104 104),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u121 Z2977 121),Z7761,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,(R Z4796 u8 8),Z660,Z660⟩,⟨(R u85 Z1488 85),(R Z6058 u6 6),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2362,(R Z7000 u6 6),Z2362,Z2362⟩,Z3207⟩,⟨⟨(R Z799 u8 8),Z5060,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),Z6326,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2488,(R Z7171 u71 71),Z2488,Z2488⟩,Z3351⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3690,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z5457,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z1901 101),(R Z6737 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2839,Z7647,Z2839,Z2839⟩⟩,⟨⟨(R u10 Z471 10),Z4563,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u82 Z1351 82),(R Z5853 u56 56),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2256 108),(R (R Z6889 u6 6) u71 71),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3090 108),Z7846,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z687,(R (R Z4834 u8 8) u56 56),Z687,Z687⟩,⟨Z1512,(R Z6090 u6 6),Z1512,Z1512⟩,⟨Z2392,(R Z7056 u71 71),Z2392,Z2392⟩,Z3258⟩,⟨⟨Z818,Z5100,Z818,Z818⟩,⟨Z1636,(R Z6463 u104 104),Z1636,Z1636⟩,⟨(R u82 Z2587 82),Z7341,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3420⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3750,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1156,(R Z5581 u56 56),Z1156,Z1156⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6777,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R Z2909 u104 104),Z7685,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4747 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5984,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2274 108),(R Z6929 u6 6),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z722 u74 74),(R Z4865 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1535,(R Z6132 u71 71),Z1535,Z1535⟩,⟨Z2427,(R Z7107 u71 71),Z2427,Z2427⟩,(R Z3285 u56 56)⟩,⟨⟨(R u82 Z923 82),Z5163,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1658,(R Z6504 u104 104),Z1658,Z1658⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7375 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3820,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1212,(R Z5689 u56 56),Z1212,Z1212⟩,⟨(R Z2112 u97 97),Z6826,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2940 121),Z7722,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z608,(R Z4768 u8 8),Z608,Z608⟩,⟨(R u91 Z1426 91),Z6018,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),(R Z6977 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3188⟩,⟨⟨Z760,(R (R Z4899 u8 8) u56 56),Z760,Z760⟩,⟨(R u27 Z1554 27),Z6246,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,(R Z7132 u71 71),Z2451,Z2451⟩,Z3308⟩,⟨⟨(R u91 Z979 91),(R Z5218 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1763 u97 97),(R Z6608 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2760,(R Z7436 u104 104),Z2760,Z2760⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5393 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z1859 108),(R Z6719 u6 6),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2801,Z7481,Z2801,Z2801⟩⟩,⟨⟨Z396,Z3886,Z396,Z396⟩,⟨Z1253,(R Z5785 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2203 108),(R Z6862 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2981 121),(R Z7803 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4802 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1500,(R Z6063 u6 6),Z1500,Z1500⟩,⟨Z2375,(R (R Z7014 u6 6) u104 104),Z2375,Z2375⟩,Z3211⟩,⟨⟨Z805,Z5066,Z805,Z805⟩,⟨Z1616,Z6332,Z1616,Z1616⟩,⟨(R u121 Z2525 121),Z7297,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1132 82),Z5470,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1938 101),(R Z6743 u71 71),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2845,(R Z7661 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u10 Z480 10),(R Z4657 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1378 91),(R Z5864 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2261 108),(R (R Z6895 u6 6) u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z701,(R Z4842 u8 8),Z701,Z701⟩,⟨Z1516,(R Z6098 u6 6),Z1516,Z1516⟩,⟨Z2401,(R Z7063 u71 71),Z2401,Z2401⟩,Z3263⟩,⟨⟨Z822,Z5117,Z822,Z822⟩,⟨Z1645,Z6474,Z1645,Z1645⟩,⟨(R u99 Z2639 99),Z7347,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3437⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3757,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1175 85),Z5596,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6783,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2917 57),Z7692,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4753 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z5990,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),(R Z6935 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172⟩,⟨⟨Z728,(R (R Z4872 u8 8) u56 56),Z728,Z728⟩,⟨Z1539,(R Z6148 u71 71),Z1539,Z1539⟩,⟨Z2432,(R Z7113 u71 71),Z2432,Z2432⟩,Z3291⟩,⟨⟨(R u82 Z928 82),(R Z5174 u56 56),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1712,Z6524,Z1712,Z1712⟩,⟨(R u37 Z2714 37),Z7386,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3483⟩⟩,⟨⟨⟨Z288,Z3830,Z288,Z288⟩,⟨(R (R Z1227 u8 8) u56 56),Z5710,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u10 Z2136 10),(R Z6831 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2944 121),Z7730,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4773 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1430 91),Z6027,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2332,(R Z6982 u6 6),Z2332,Z2332⟩,Z3195⟩,⟨⟨(R Z772 u71 71),(R Z4903 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1565 27),(R Z6262 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2461 u44 44),(R (R Z7146 u71 71) u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3312⟩,⟨⟨Z995,Z5261,Z995,Z995⟩,⟨(R u99 Z1799 99),(R Z6620 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7443,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3658,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1110,(R Z5412 u56 56),Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R Z6725 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,Z7633,Z2805,Z2805⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z4033 u8 8) u56 56),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5832 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u99 Z2211 99),Z6873,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7809 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4811 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1504,(R (R Z6071 u6 6) u104 104),Z1504,Z1504⟩,⟨Z2379,(R Z7025 u6 6),Z2379,Z2379⟩,Z3234⟩,⟨⟨Z810,Z5081,Z810,Z810⟩,⟨Z1622,Z6346,Z1622,Z1622⟩,⟨Z2547,Z7304,Z2547,Z2547⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z5492,Z1136,Z1136⟩,⟨(R Z1957 u104 104),Z6764,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2856,(R Z7666 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z485 10),(R Z4717 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1382 91),(R Z5871 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),(R (R Z6900 u6 6) u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z711,(R Z4852 u8 8),Z711,Z711⟩,⟨Z1520,(R Z6110 u71 71),Z1520,Z1520⟩,⟨Z2407,(R Z7070 u71 71),Z2407,Z2407⟩,Z3268⟩,⟨⟨Z826,Z5136,Z826,Z826⟩,⟨Z1649,Z6483,Z1649,Z1649⟩,⟨(R u52 Z2655 52),(R Z7354 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3445⟩⟩,⟨⟨⟨Z186,Z3799,Z186,Z186⟩,⟨Z1183,Z5625,Z1183,Z1183⟩,⟨Z2064,Z6790,Z2064,Z2064⟩,⟨(R u121 Z2931 121),(R Z7706 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4757 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1400 27),(R Z5998 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),(R Z6941 u6 6),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3176⟩,⟨⟨Z738,(R Z4882 u8 8),Z738,Z738⟩,⟨Z1544,(R Z6159 u71 71),Z1544,Z1544⟩,⟨Z2437,(R Z7118 u71 71),Z2437,Z2437⟩,Z3297⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z5183 u56 56),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1736,(R Z6540 u104 104),Z1736,Z1736⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7424,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3546⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3858,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1235,Z5735,Z1235,Z1235⟩,⟨Z2148,Z6837,Z2148,Z2148⟩,⟨(R u57 Z2950 57),(R Z7745 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z642,(R (R Z4780 u8 8) u56 56),Z642,Z642⟩,⟨Z1470,(R (R Z6031 u6 6) u71 71),Z1470,Z1470⟩,⟨Z2345,(R Z6989 u6 6),Z2345,Z2345⟩,Z3199⟩,⟨⟨(R Z776 u71 71),Z4922,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1580 91),Z6282,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2467 108),(R (R Z7151 u71 71) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3316⟩,⟨⟨(R u82 Z1016 82),Z5283,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6653,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2781,Z7450,Z2781,Z2781⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1029 82),(R Z5309 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1831,Z6680,Z1831,Z1831⟩,⟨Z2793,(R Z7466 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1242,(R Z5749 u56 56),Z1242,Z1242⟩,⟨(R Z2168 u74 74),Z6845,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2974 121),Z7757,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z651,(R Z4789 u8 8),Z651,Z651⟩,⟨(R u85 Z1482 85),(R Z6044 u6 6),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),(R Z6996 u6 6),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3204⟩,⟨⟨Z784,(R Z5038 u56 56),Z784,Z784⟩,⟨(R u91 Z1591 91),Z6312,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2477,(R Z7165 u71 71),Z2477,Z2477⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1125 85),Z5441,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1892 101),(R Z6732 u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2830 u56 56),Z7642,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4515,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u18 18),Z5850,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2253 108),Z6883,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7835,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,(R Z4827 u8 8),Z681,Z681⟩,⟨Z1509,(R Z6081 u6 6),Z1509,Z1509⟩,⟨Z2386,(R Z7034 u6 6),Z2386,Z2386⟩,Z3251⟩,⟨⟨Z815,Z5093,Z815,Z815⟩,⟨Z1631,Z6454,Z1631,Z1631⟩,⟨Z2584,Z7337,Z2584,Z2584⟩,Z3413⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3746,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1141,(R Z5538 u56 56),Z1141,Z1141⟩,⟨(R u37 Z1972 37),Z6773,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z7679,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z541 91),(R Z4738 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5968,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2271 108),(R (R Z6924 u6 6) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z719 u74 74),(R Z4859 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1530,(R Z6129 u71 71),Z1530,Z1530⟩,⟨Z2416,(R Z7077 u71 71),Z2416,Z2416⟩,Z3277⟩,⟨⟨(R u82 Z920 82),Z5150,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1655,(R Z6501 u104 104),Z1655,Z1655⟩,⟨(R u52 Z2663 52),(R Z7371 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3465⟩⟩,⟨⟨⟨Z191,Z3816,Z191,Z191⟩,⟨Z1202,(R Z5649 u56 56),Z1202,Z1202⟩,⟨(R u121 Z2102 121),(R Z6821 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),Z7718,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z596,(R Z4765 u8 8),Z596,Z596⟩,⟨(R u91 Z1423 91),Z6007,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R Z6972 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3184⟩,⟨⟨Z753,(R (R Z4890 u8 8) u56 56),Z753,Z753⟩,⟨Z1550,(R Z6168 u71 71),Z1550,Z1550⟩,⟨Z2445,(R Z7127 u71 71),Z2445,Z2445⟩,Z3304⟩,⟨⟨(R u91 Z967 91),Z5211,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u97 97),Z6560,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7432,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1077 85),(R Z5369 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z6713 u6 6) u71 71),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2797,Z7477,Z2797,Z2797⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨Z1249,(R Z5779 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2197 108),(R Z6858 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2978 121),Z7762,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z663,(R Z4797 u8 8),Z663,Z663⟩,⟨Z1489,(R Z6060 u6 6),Z1489,Z1489⟩,⟨Z2365,(R (R Z7010 u6 6) u104 104),Z2365,Z2365⟩,Z3208⟩,⟨⟨(R Z801 u8 8),Z5061,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z6328,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2497 57),(R Z7172 u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1129 85),(R Z5460 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6738 u71 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2841,Z7649,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z472 10),(R Z4573 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1356 u74 74),(R Z5857 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2257 108),(R (R Z6890 u6 6) u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3097 108),Z7847,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4836 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,(R Z6092 u6 6),Z1513,Z1513⟩,⟨Z2394,(R Z7058 u71 71),Z2394,Z2394⟩,Z3259⟩,⟨⟨Z819,Z5101,Z819,Z819⟩,⟨Z1640,(R Z6464 u104 104),Z1640,Z1640⟩,⟨(R Z2588 u116 116),Z7342,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3432⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3752,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,(R Z5583 u56 56),Z1158,Z1158⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6778,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7687,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4749 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5985,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2275 108),(R Z6930 u6 6),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3155⟩,⟨⟨(R Z723 u74 74),(R Z4866 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1536,(R (R Z6138 u71 71) u104 104),Z1536,Z1536⟩,⟨Z2429,(R Z7108 u71 71),Z2429,Z2429⟩,(R Z3288 u56 56)⟩,⟨⟨(R u82 Z924 82),Z5165,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6521,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,(R Z7376 u104 104),Z2700,Z2700⟩,Z3473⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3823,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5694 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2117,Z6827,Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z7724,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4769 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1427 91),Z6019,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R Z6979 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3192⟩,⟨⟨Z763,(R (R Z4900 u8 8) u56 56),Z763,Z763⟩,⟨(R u27 Z1558 27),Z6248,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R Z7134 u71 71),Z2455,Z2455⟩,Z3309⟩,⟨⟨(R u91 Z980 91),Z5221,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u99 Z1796 99),(R Z6610 u104 104),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2762,Z7439,Z2762,Z2762⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5399 u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u37 Z1879 37),(R Z6720 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,Z7482,Z2802,Z2802⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3891,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5798 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6869,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u121 Z2982 121),(R Z7805 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4806 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1501,(R Z6064 u6 6),Z1501,Z1501⟩,⟨Z2376,(R (R Z7015 u6 6) u104 104),Z2376,Z2376⟩,Z3219⟩,⟨⟨Z806,(R Z5069 u56 56),Z806,Z806⟩,⟨Z1618,Z6338,Z1618,Z1618⟩,⟨(R (R Z2537 u81 81) u97 97),(R Z7299 u104 104),(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1133 82),(R Z5477 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1939 101),(R Z6745 u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,(R Z7662 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z481 10),(R Z4659 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1379 91),(R Z5865 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),(R (R Z6896 u6 6) u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z705,(R (R Z4845 u8 8) u56 56),Z705,Z705⟩,⟨Z1517,(R Z6100 u6 6),Z1517,Z1517⟩,⟨Z2403,(R Z7065 u71 71),Z2403,Z2403⟩,Z3264⟩,⟨⟨Z823,(R Z5123 u56 56),Z823,Z823⟩,⟨Z1646,Z6476,Z1646,Z1646⟩,⟨(R Z2642 u116 116),Z7348,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3439⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,⟨(R u85 Z1176 85),(R Z5604 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6785 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),Z7694,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4754 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z5991,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2287 37),(R Z6936 u6 6),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3173⟩,⟨⟨Z729,(R Z4874 u8 8),Z729,Z729⟩,⟨Z1540,(R Z6150 u71 71),Z1540,Z1540⟩,⟨Z2433,(R Z7115 u71 71),Z2433,Z2433⟩,Z3292⟩,⟨⟨(R u82 Z929 82),Z5175,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1733 u38 38),Z6530,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2729 101),Z7389,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3527⟩⟩,⟨⟨⟨Z289,Z3835,Z289,Z289⟩,⟨Z1232,(R Z5713 u56 56),Z1232,Z1232⟩,⟨(R u10 Z2137 10),Z6833,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2945 121),Z7732,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z618,(R Z4774 u8 8),Z618,Z618⟩,⟨Z1446,Z6028,Z1446,Z1446⟩,⟨Z2335,(R (R Z6984 u6 6) u104 104),Z2335,Z2335⟩,Z3196⟩,⟨⟨Z773,Z4911,Z773,Z773⟩,⟨(R u27 Z1566 27),(R Z6264 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),(R (R Z7147 u71 71) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3313⟩,⟨⟨(R u52 Z999 52),(R Z5264 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u99 Z1801 99),(R Z6622 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7445 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R (R (R Z1120 u6 6) u18 18) u21 21),(R Z5414 u56 56),(R (R (R Z1120 u6 6) u18 18) u21 21),(R (R (R Z1120 u6 6) u18 18) u21 21)⟩,⟨(R u37 Z1886 37),(R Z6726 u6 6),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2806,(R Z7635 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4035 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5834 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u99 Z2214 99),Z6875,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7810 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z674,(R Z4815 u8 8),Z674,Z674⟩,⟨Z1505,(R (R Z6072 u6 6) u104 104),Z1505,Z1505⟩,⟨Z2380,(R Z7026 u6 6),Z2380,Z2380⟩,Z3239⟩,⟨⟨Z811,(R Z5084 u56 56),Z811,Z811⟩,⟨Z1625,Z6348,Z1625,Z1625⟩,⟨(R u52 Z2553 52),Z7305,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,(R Z5495 u56 56),Z1137,Z1137⟩,⟨Z1958,Z6767,Z1958,Z1958⟩,⟨Z2858,Z7673,Z2858,Z2858⟩⟩,⟨⟨Z512,(R Z4719 u56 56),Z512,Z512⟩,⟨(R u91 Z1383 91),(R Z5954 u6 6),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),(R Z6917 u6 6),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z712,(R (R Z4855 u8 8) u56 56),Z712,Z712⟩,⟨Z1524,(R Z6111 u71 71),Z1524,Z1524⟩,⟨Z2408,(R Z7071 u71 71),Z2408,Z2408⟩,Z3270⟩,⟨⟨Z827,Z5138,Z827,Z827⟩,⟨Z1651,Z6489,Z1651,Z1651⟩,⟨(R u52 Z2656 52),Z7356,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3446⟩⟩,⟨⟨⟨Z187,Z3810,Z187,Z187⟩,⟨(R u85 Z1187 85),(R Z5634 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2067 57),Z6791,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R Z7707 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4758 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1401 27),(R Z5999 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R Z6943 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3178⟩,⟨⟨Z739,(R (R Z4885 u8 8) u56 56),Z739,Z739⟩,⟨Z1545,(R Z6160 u71 71),Z1545,Z1545⟩,⟨Z2438,(R (R Z7120 u71 71) u104 104),Z2438,Z2438⟩,Z3299⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z5187 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R Z1737 u38 38),Z6546,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),(R Z7426 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1236,Z5736,Z1236,Z1236⟩,⟨(R u108 Z2154 108),Z6838,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2951 57),(R Z7746 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z643,(R Z4782 u8 8),Z643,Z643⟩,⟨(R u85 Z1475 85),(R (R Z6032 u6 6) u71 71),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,(R Z6990 u6 6),Z2348,Z2348⟩,Z3200⟩,⟨⟨Z777,(R Z4948 u56 56),Z777,Z777⟩,⟨(R u91 Z1584 91),Z6302,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2468 108),(R Z7158 u71 71),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3317⟩,⟨⟨(R u82 Z1018 82),(R Z5294 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6656,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2784,Z7451,Z2784,Z2784⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z5312,Z1032,Z1032⟩,⟨(R u52 Z1834 52),Z6688,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2794,(R Z7467 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1244,(R Z5757 u56 56),Z1244,Z1244⟩,⟨Z2170,Z6846,Z2170,Z2170⟩,⟨(R u121 Z2975 121),Z7758,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z654,(R Z4792 u8 8),Z654,Z654⟩,⟨Z1483,(R Z6054 u6 6),Z1483,Z1483⟩,⟨(R Z2355 u38 38),(R Z6998 u6 6),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3205⟩,⟨⟨Z787,(R Z5052 u56 56),Z787,Z787⟩,⟨(R u91 Z1592 91),(R Z6318 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2480 108),(R Z7166 u71 71),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3670,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5443,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u101 Z1895 101),(R Z6733 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2831 u56 56),(R Z7644 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4539 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1344 82),Z5851,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2254 108),(R (R Z6885 u6 6) u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7836,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4828 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1510,(R Z6082 u6 6),Z1510,Z1510⟩,⟨Z2388,(R Z7035 u6 6),Z2388,Z2388⟩,Z3252⟩,⟨⟨Z816,Z5096,Z816,Z816⟩,⟨Z1634,Z6455,Z1634,Z1634⟩,⟨(R u82 Z2585 82),Z7338,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,⟨Z1148,(R Z5547 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z6774,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7680,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4739 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5972,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2272 108),(R Z6926 u6 6),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z720 u74 74),(R Z4861 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1532,(R Z6130 u71 71),Z1532,Z1532⟩,⟨Z2418,(R Z7079 u71 71),Z2418,Z2418⟩,Z3280⟩,⟨⟨(R u82 Z921 82),(R Z5153 u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1656,(R Z6502 u104 104),Z1656,Z1656⟩,⟨(R u52 Z2667 52),(R Z7372 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3469⟩⟩,⟨⟨⟨Z192,Z3817,Z192,Z192⟩,⟨Z1203,(R Z5659 u56 56),Z1203,Z1203⟩,⟨(R u121 Z2106 121),Z6823,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),Z7720,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4766 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1424 91),Z6009,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R (R Z6974 u6 6) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨Z754,(R (R Z4894 u8 8) u56 56),Z754,Z754⟩,⟨Z1551,Z6234,Z1551,Z1551⟩,⟨Z2449,(R (R Z7129 u71 71) u104 104),Z2449,Z2449⟩,Z3305⟩,⟨⟨(R u91 Z970 91),Z5212,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1761 u97 97),Z6568,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2753,Z7433,Z2753,Z2753⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5378 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u99 Z1848 99),(R Z6715 u6 6),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2799,Z7478,Z2799,Z2799⟩⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨Z1250,(R Z5783 u56 56),Z1250,Z1250⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z6860 u104 104),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u121 Z2979 121),Z7766,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4800 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1493 85),(R Z6061 u6 6),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,(R (R Z7011 u6 6) u104 104),Z2371,Z2371⟩,Z3209⟩,⟨⟨(R Z803 u8 8),Z5062,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1603,Z6329,Z1603,Z1603⟩,⟨(R u121 Z2516 121),Z7295,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3692,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 Z1130 85),Z5462,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1936 101),(R (R Z6740 u71 71) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2842,Z7650,Z2842,Z2842⟩⟩,⟨⟨(R u10 Z475 10),(R Z4575 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1372 27),(R Z5858 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2259 108),(R (R Z6891 u6 6) u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3100 u116 116),Z7852,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z699,(R Z4838 u8 8),Z699,Z699⟩,⟨Z1514,(R Z6094 u6 6),Z1514,Z1514⟩,⟨Z2395,(R (R Z7060 u71 71) u104 104),Z2395,Z2395⟩,Z3260⟩,⟨⟨Z820,Z5115,Z820,Z820⟩,⟨Z1642,Z6470,Z1642,Z1642⟩,⟨Z2594,Z7343,Z2594,Z2594⟩,Z3434⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3754,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1168,Z5587,Z1168,Z1168⟩,⟨(R u101 Z1998 101),Z6781,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7689 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4751 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5987,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z6931 u6 6),Z2276,Z2276⟩,Z3158⟩,⟨⟨Z724,(R Z4867 u8 8),Z724,Z724⟩,⟨Z1537,(R (R Z6140 u71 71) u104 104),Z1537,Z1537⟩,⟨Z2430,(R (R Z7110 u71 71) u104 104),Z2430,Z2430⟩,(R Z3289 u56 56)⟩,⟨⟨(R u82 Z925 82),(R Z5168 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6522,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2703 37),Z7383,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3475⟩⟩,⟨⟨⟨Z285,Z3824,Z285,Z285⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5702 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u10 Z2126 10),Z6828,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2942 121),Z7725,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4771 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1428 91),Z6020,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,(R Z6980 u6 6),Z2325,Z2325⟩,Z3193⟩,⟨⟨Z766,(R Z4901 u8 8),Z766,Z766⟩,⟨(R u27 Z1559 27),Z6250,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2458 u44 44),(R Z7135 u71 71),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3310⟩,⟨⟨(R u91 Z982 91),Z5251,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u99 Z1797 99),(R Z6612 u104 104),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2771,Z7441,Z2771,Z2771⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z5404 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z1880 37),(R Z6721 u6 6),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,Z7486,Z2803,Z2803⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z3995 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5813 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u99 Z2207 99),Z6871,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨Z2998,(R Z7806 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4809 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,(R (R Z6069 u6 6) u104 104),Z1502,Z1502⟩,⟨Z2377,(R Z7022 u6 6),Z2377,Z2377⟩,Z3231⟩,⟨⟨Z807,Z5071,Z807,Z807⟩,⟨Z1620,Z6340,Z1620,Z1620⟩,⟨Z2541,Z7301,Z2541,Z2541⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1134 82),(R Z5490 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1940 101),(R Z6746 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2853,(R Z7664 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z482 10),Z4667,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1380 91),(R Z5869 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),(R (R Z6898 u6 6) u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z706,(R Z4847 u8 8),Z706,Z706⟩,⟨Z1518,(R Z6108 u71 71),Z1518,Z1518⟩,⟨Z2404,(R Z7066 u71 71),Z2404,Z2404⟩,Z3265⟩,⟨⟨Z824,Z5125,Z824,Z824⟩,⟨Z1647,Z6481,Z1647,Z1647⟩,⟨(R u52 Z2649 52),Z7350,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3441⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨(R u85 Z1178 85),Z5606,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6787,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z7695,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,(R Z4755 u8 8),Z560,Z560⟩,⟨(R u27 Z1398 27),Z5992,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2290 37),(R (R Z6938 u6 6) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3174⟩,⟨⟨Z733,(R Z4876 u8 8),Z733,Z733⟩,⟨Z1541,(R Z6157 u71 71),Z1541,Z1541⟩,⟨Z2434,(R Z7116 u71 71),Z2434,Z2434⟩,Z3293⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5177,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1734 u38 38),Z6532,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),Z7390,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3542⟩⟩,⟨⟨⟨Z293,Z3837,Z293,Z293⟩,⟨Z1233,Z5723,Z1233,Z1233⟩,⟨(R u108 Z2144 108),Z6834,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),(R Z7742 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z639,(R Z4776 u8 8),Z639,Z639⟩,⟨Z1447,(R (R Z6029 u6 6) u71 71),Z1447,Z1447⟩,⟨Z2341,(R Z6986 u6 6),Z2341,Z2341⟩,Z3197⟩,⟨⟨(R Z774 u71 71),(R Z4917 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1570 27),Z6270,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,(R (R Z7149 u71 71) u104 104),Z2464,Z2464⟩,Z3314⟩,⟨⟨(R u52 Z1008 52),Z5267,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6624 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R Z2778 u38 38),Z7447,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3663,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5431,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6728 u6 6),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2821,Z7637,Z2821,Z2821⟩⟩,⟨⟨Z406,(R Z4175 u56 56),Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5847 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z6876,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7811 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z675,(R Z4816 u8 8),Z675,Z675⟩,⟨Z1506,(R Z6077 u6 6),Z1506,Z1506⟩,⟨Z2381,(R Z7028 u6 6),Z2381,Z2381⟩,Z3240⟩,⟨⟨Z812,Z5089,Z812,Z812⟩,⟨Z1626,Z6450,Z1626,Z1626⟩,⟨Z2573,Z7332,Z2573,Z2573⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1138 82),(R Z5503 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1960 37),Z6768,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2887,Z7675,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z518 27),Z4731,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),(R Z5956 u6 6),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2267 108),(R Z6920 u6 6),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z713,(R Z4856 u8 8),Z713,Z713⟩,⟨Z1526,(R Z6112 u71 71),Z1526,Z1526⟩,⟨Z2409,(R Z7072 u71 71),Z2409,Z2409⟩,Z3271⟩,⟨⟨Z828,Z5141,Z828,Z828⟩,⟨Z1652,Z6490,Z1652,Z1652⟩,⟨(R u52 Z2657 52),Z7357,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3447⟩⟩,⟨⟨⟨Z188,Z3811,Z188,Z188⟩,⟨(R u85 Z1189 85),(R Z5639 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),Z6792,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),(R Z7709 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4761 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u27 Z1402 27),(R Z6000 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z6944 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3180⟩,⟨⟨Z742,(R Z4886 u8 8),Z742,Z742⟩,⟨Z1547,(R Z6162 u71 71),Z1547,Z1547⟩,⟨Z2439,(R Z7123 u71 71),Z2439,Z2439⟩,Z3300⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z5188 u56 56),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1752,Z6548,Z1752,Z1752⟩,⟨(R u101 Z2740 101),Z7428,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3551⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1237,Z5737,Z1237,Z1237⟩,⟨(R u108 Z2155 108),(R Z6840 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2953 57),(R Z7747 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,(R Z4783 u8 8),Z644,Z644⟩,⟨Z1476,(R Z6038 u6 6),Z1476,Z1476⟩,⟨(R Z2350 u38 38),(R Z6991 u6 6),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3201⟩,⟨⟨Z778,(R Z4962 u56 56),Z778,Z778⟩,⟨(R u91 Z1585 91),Z6304,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2471,(R Z7160 u71 71),Z2471,Z2471⟩,Z3319⟩,⟨⟨Z1021,Z5295,Z1021,Z1021⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6662,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2790,(R Z7462 u104 104),Z2790,Z2790⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1040 u116 116),(R Z5323 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1837 52),Z6702,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2795,Z7474,Z2795,Z2795⟩⟩,⟨⟨(R Z324 u8 8),Z3875,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1246,(R Z5770 u56 56),Z1246,Z1246⟩,⟨(R (R Z2194 u35 35) u44 44),Z6847,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 Z2976 121),Z7760,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z656,(R (R Z4795 u8 8) u56 56),Z656,Z656⟩,⟨(R u85 Z1487 85),(R Z6056 u6 6),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2361,(R Z6999 u6 6),Z2361,Z2361⟩,Z3206⟩,⟨⟨(R Z798 u8 8),(R Z5053 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R Z6320 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2485 u104 104),(R Z7170 u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z5452,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z1896 101),(R Z6736 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,Z7646,Z2837,Z2837⟩⟩,⟨⟨(R Z455 u74 74),Z4561,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u82 Z1348 82),Z5852,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2255 108),(R (R Z6886 u6 6) u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3075 u44 44),Z7840,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4831 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1511,(R Z6084 u6 6),Z1511,Z1511⟩,⟨Z2389,(R Z7053 u71 71),Z2389,Z2389⟩,Z3257⟩,⟨⟨Z817,(R Z5098 u56 56),Z817,Z817⟩,⟨Z1635,(R Z6461 u104 104),Z1635,Z1635⟩,⟨(R u82 Z2586 82),Z7340,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3417⟩⟩,⟨⟨⟨Z161,Z3749,Z161,Z161⟩,⟨Z1154,(R Z5568 u56 56),Z1154,Z1154⟩,⟨(R u37 Z1974 37),Z6776,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7681,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4741 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5982,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2273 108),(R Z6927 u6 6),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z721,(R (R Z4864 u8 8) u56 56),Z721,Z721⟩,⟨Z1533,(R Z6131 u71 71),Z1533,Z1533⟩,⟨Z2420,(R Z7080 u71 71),Z2420,Z2420⟩,Z3283⟩,⟨⟨(R u82 Z922 82),(R Z5161 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1657,(R Z6503 u104 104),Z1657,Z1657⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7374 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3470⟩⟩,⟨⟨⟨Z193,Z3818,Z193,Z193⟩,⟨Z1206,Z5661,Z1206,Z1206⟩,⟨(R u121 Z2109 121),Z6824,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),Z7721,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4767 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),Z6017,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R Z6976 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3187⟩,⟨⟨Z757,(R (R Z4898 u8 8) u56 56),Z757,Z757⟩,⟨Z1552,Z6236,Z1552,Z1552⟩,⟨Z2450,(R Z7131 u71 71),Z2450,Z2450⟩,Z3306⟩,⟨⟨(R u91 Z971 91),Z5215,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1762 u97 97),(R Z6606 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2758,Z7434,Z2758,Z2758⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z5386 u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6716 u6 6),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2800,Z7480,Z2800,Z2800⟩⟩,⟨⟨Z393,Z3883,Z393,Z393⟩,⟨Z1251,(R Z5784 u56 56),Z1251,Z1251⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z6861 u104 104),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u121 Z2980 121),Z7767,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4801 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1496,(R Z6062 u6 6),Z1496,Z1496⟩,⟨Z2374,(R (R Z7013 u6 6) u104 104),Z2374,Z2374⟩,Z3210⟩,⟨⟨Z804,Z5063,Z804,Z804⟩,⟨Z1606,Z6330,Z1606,Z1606⟩,⟨(R u121 Z2519 121),Z7296,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨(R u85 Z1131 85),(R Z5469 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1937 101),(R Z6742 u71 71),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2843,Z7651,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z478 10),Z4643,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1377 27),(R Z5863 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2260 108),(R (R (R Z6893 u6 6) u71 71) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3105⟩,⟨⟨Z700,(R Z4839 u8 8),Z700,Z700⟩,⟨Z1515,(R Z6096 u6 6),Z1515,Z1515⟩,⟨Z2398,(R Z7062 u71 71),Z2398,Z2398⟩,Z3262⟩,⟨⟨Z821,Z5116,Z821,Z821⟩,⟨Z1644,Z6472,Z1644,Z1644⟩,⟨(R u99 Z2632 99),(R Z7345 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3436⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3756,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1170 u21 21),(R Z5594 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6782,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2915 57),Z7691,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4752 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z5989,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),(R Z6934 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3166⟩,⟨⟨Z726,(R Z4869 u8 8),Z726,Z726⟩,⟨Z1538,(R Z6146 u71 71),Z1538,Z1538⟩,⟨Z2431,(R Z7112 u71 71),Z2431,Z2431⟩,(R Z3290 u56 56)⟩,⟨⟨(R u82 Z927 82),Z5172,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6523,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2708 37),Z7385,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3479⟩⟩,⟨⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5703 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u10 Z2135 10),Z6829,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2943 121),Z7726,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4772 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1429 91),Z6025,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R Z6981 u6 6),Z2329,Z2329⟩,Z3194⟩,⟨⟨(R Z771 u71 71),(R Z4902 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1560 27),Z6254,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2460 u44 44),(R Z7136 u71 71),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3311⟩,⟨⟨Z989,Z5258,Z989,Z989⟩,⟨(R u99 Z1798 99),(R Z6618 u104 104),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7442,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5408 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1881 37),(R (R Z6723 u6 6) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2804,Z7487,Z2804,Z2804⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4015 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5819 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2209,Z6872,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7807 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,(R Z4810 u8 8),Z671,Z671⟩,⟨Z1503,(R (R Z6070 u6 6) u104 104),Z1503,Z1503⟩,⟨Z2378,(R Z7024 u6 6),Z2378,Z2378⟩,Z3233⟩,⟨⟨Z809,Z5072,Z809,Z809⟩,⟨Z1621,Z6344,Z1621,Z1621⟩,⟨(R u52 Z2544 52),Z7302,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,Z5491,Z1135,Z1135⟩,⟨(R u101 Z1941 101),(R Z6747 u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2855,(R Z7665 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z484 10),(R Z4715 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1381 91),(R Z5870 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),(R (R Z6899 u6 6) u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z707,(R Z4849 u8 8),Z707,Z707⟩,⟨Z1519,(R Z6109 u71 71),Z1519,Z1519⟩,⟨Z2406,(R Z7067 u71 71),Z2406,Z2406⟩,Z3267⟩,⟨⟨Z825,Z5127,Z825,Z825⟩,⟨Z1648,Z6482,Z1648,Z1648⟩,⟨(R u52 Z2650 52),Z7352,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3443⟩⟩,⟨⟨⟨Z184,Z3764,Z184,Z184⟩,⟨Z1181,(R Z5613 u56 56),Z1181,Z1181⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6788,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z7696,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,(R Z4756 u8 8),Z565,Z565⟩,⟨(R u27 Z1399 27),(R Z5997 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R Z6940 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3175⟩,⟨⟨Z735,(R (R Z4879 u8 8) u56 56),Z735,Z735⟩,⟨Z1542,(R Z6158 u71 71),Z1542,Z1542⟩,⟨Z2435,(R Z7117 u71 71),Z2435,Z2435⟩,Z3294⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z5179 u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R Z1735 u38 38),(R Z6538 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z7423,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3545⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1234,(R Z5734 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2145 108),Z6836,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2948 57),(R Z7743 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z640,(R Z4777 u8 8),Z640,Z640⟩,⟨(R Z1469 u21 21),(R (R Z6030 u6 6) u71 71),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,(R Z6987 u6 6),Z2342,Z2342⟩,Z3198⟩,⟨⟨(R Z775 u71 71),Z4920,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1571 27),Z6274,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,(R (R Z7150 u71 71) u104 104),Z2465,Z2465⟩,Z3315⟩,⟨⟨(R u52 Z1009 52),(R Z5273 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6628 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7448,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1123 85),Z5432,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1889 101),(R Z6729 u6 6),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2827 u56 56),Z7638,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4239 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5848 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),Z6877,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7815 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4819 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1507,(R Z6078 u6 6),Z1507,Z1507⟩,⟨Z2382,(R Z7029 u6 6),Z2382,Z2382⟩,Z3245⟩,⟨⟨Z813,Z5090,Z813,Z813⟩,⟨Z1628,Z6452,Z1628,Z1628⟩,⟨(R u82 Z2574 82),Z7333,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3390⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3743,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 Z1139 82),(R Z5504 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1961 37),Z6769,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,Z7676,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),(R Z4733 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),(R Z5958 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2269 108),(R Z6921 u6 6),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z717,(R Z4857 u8 8),Z717,Z717⟩,⟨Z1527,(R Z6122 u71 71),Z1527,Z1527⟩,⟨Z2411,(R (R Z7074 u71 71) u104 104),Z2411,Z2411⟩,Z3274⟩,⟨⟨Z829,(R Z5144 u56 56),Z829,Z829⟩,⟨Z1653,Z6491,Z1653,Z1653⟩,⟨(R u52 Z2661 52),Z7359,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3449⟩⟩,⟨⟨⟨Z189,Z3813,Z189,Z189⟩,⟨(R Z1199 u71 71),(R Z5647 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2096 121),Z6818,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),(R Z7710 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4762 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1421 91),Z6005,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),(R Z6945 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3181⟩,⟨⟨Z747,(R Z4887 u8 8),Z747,Z747⟩,⟨Z1548,(R Z6164 u71 71),Z1548,Z1548⟩,⟨Z2443,(R Z7125 u71 71),Z2443,Z2443⟩,Z3301⟩,⟨⟨(R u27 Z941 27),(R Z5189 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1755,Z6552,Z1755,Z1755⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7429,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3563⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1240,(R Z5747 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2157 108),Z6842,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),Z7754,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z647,(R Z4787 u8 8),Z647,Z647⟩,⟨Z1477,(R Z6040 u6 6),Z1477,Z1477⟩,⟨(R Z2351 u38 38),(R (R Z6993 u6 6) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3202⟩,⟨⟨Z781,Z4981,Z781,Z781⟩,⟨(R u91 Z1586 91),Z6306,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2473 108),(R Z7161 u71 71),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3326⟩,⟨⟨(R u82 Z1026 82),Z5296,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1818,Z6664,Z1818,Z1818⟩,⟨Z2791,(R Z7463 u104 104),Z2791,Z2791⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39842 ok39842)
