import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s44203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 8707755018878469062716) (lf 57349)) (node (lf 55528894308389) (lf 9298167903037351002136) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 1062924286836965384) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274597) (lf 720652909012058124) (lf 7047274597) (lf 7047274597))) (node (node (lf 147335430619140) (lf 3244321) (lf 147335430619140) (lf 147335430619140)) (node (lf 103915728511117) (lf 1135030261869674592) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 135801498042416) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090855) (lf 8191075026037589147668) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230220957885309074) (lf 3277149) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1080962878159061044) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 6493884492663606050824) (lf 14967070931) (lf 14967070931)) (node (lf 2023603) (lf 1071941381092343834) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 1008901980485607470) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 990866690986557448) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419772) (lf 846766896878944292) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335431) (lf 141304224555201) (lf 8191291226307494019142) (lf 1335431)) (node (lf 125906229502117) (lf 783718704608559144) (lf 125906229502117) (lf 125906229502117)) (node (lf 1867988) (lf 135799082123276) (lf 1867988) (lf 1867988)) (node (lf 7584161833) (lf 990868890009813004) (lf 7584161833) (lf 7584161833))) (node (node (lf 1450145) (lf 3309867) (lf 1450145) (lf 1450145)) (node (lf 61026184060971) (lf 8855446048566051340318) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 135802974437446) (lf 14295916693) (lf 14295916693)) (node (lf 62129856946281) (lf 7305757411287486660628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 3244397) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1080980470345105492) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 7305577260705321746440) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980582645) (lf 8191147090228696973344) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 1008892088639291416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472877) (lf 8855473106447699329120) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025113761) (lf 7674692286165279014920) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664527037) (lf 1062939679261524004) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1155205) (lf 3383707) (lf 8781713137456840015942) (lf 1155205)) (node (lf 11745419399) (lf 131952939335792) (lf 11745419399) (lf 11745419399)) (node (lf 7047094343) (lf 936847139521822752) (lf 7047094343) (lf 7047094343)) (node (lf 1941613) (lf 8781496932788888633356) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660497448) (lf 8855247895680004816936) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6510272597) (lf 135803645526096) (lf 6510272597) (lf 6510272597)) (node (lf 70926084153425) (lf 1062930883168501780) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 828746454143238280) (lf 3252619) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 1135043457082949752) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 8191047997842755108872) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023655) (lf 9445624766435030515744) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 9150341748868272947224) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 135803645329459) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 936823496263729160) (lf 15772475619) (lf 15772475619)) (node (lf 115457101795695841518534718) (lf 999913472794427434) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2751537159) (lf 3293461) (lf 9445795929609149972560) (lf 2751537159)) (node (lf 101716705222821) (lf 954868684588482624) (lf 101716705222821) (lf 101716705222821)) (node (lf 12175328519692063621130) (lf 98417297391652) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590573) (lf 990868890815528972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657363) (lf 3260747) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320616) (lf 8855464068462118993960) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 991329) (lf 1153042459476811868) (lf 991329) (lf 991329)) (node (lf 1153054011731837104) (lf 7674737332057157451802) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521223397525) (lf 3473791) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 9445453616455050592264) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599019) (lf 1062937480238268448) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454621) (lf 8855247886883911794712) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 1112485874110955528) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455)) (node (lf 70927023841377) (lf 8781587024572645507120) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548869) (lf 116061638501487749844697152) (lf 8191291220809935880252) (lf 548869)) (node (lf 10773348927598900822020) (lf 9150611964845915668504) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197695665) (lf 1071931486091722760) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243881) (lf 7674566187574735667212) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1302663) (lf 3178789) (lf 1302663) (lf 1302663)) (node (lf 130304812884133) (lf 1080990364876013670) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 936852081955274803) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 9445453623052120358932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 1008908582655885370) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846119067) (lf 8117197971152999383048) (lf 16846119067) (lf 16846119067)) (node (lf 1859795) (lf 738678306798600224) (lf 1859795) (lf 1859795))) (node (node (lf 8117288054694580748428) (lf 1144037459110920259) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1423205656265465914) (lf 9150548947436481200212) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321697) (lf 1071931485487185928) (lf 6510321697) (lf 6510321697)) (node (lf 141304224768221) (lf 891802893152731172) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 872488965) (lf 9482770506747171700928) (lf 9445669823322025230406) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1008898685977493544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15302557828) (lf 936847138716516372) (lf 15302557828) (lf 15302557828)) (node (lf 7315742819) (lf 7305703363693911605260) (lf 7315742819) (lf 7315742819))) (node (node (lf 11879424137) (lf 3211569) (lf 11879424137) (lf 11879424137)) (node (lf 11879702695) (lf 783720904437121064) (lf 11879702695) (lf 11879702695)) (node (lf 16443416725) (lf 1112519963132674118) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202601) (lf 8191246162823429537812) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2214797333) (lf 3162479) (lf 2214797333) (lf 2214797333)) (node (lf 1564823) (lf 1117010366875762774) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 666607518621007880) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549861) (lf 7305757417884556427296) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805829783) (lf 1116978479696379928) (lf 10805829783) (lf 10805829783)) (node (lf 139100905971869) (lf 9298276029010826690656) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474209) (lf 8707709954294892953608) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131196) (lf 9445804912619148918820) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3260681) (lf 990906274210873424) (lf 1105927)) (node (lf 26940786663461) (lf 864786796436258862) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047012361) (lf 98417028956192) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441600868458) (lf 8191246158425383026700) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7748434236364146507923) (lf 3277117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 8265006128515753967656) (lf 11879702697) (lf 11879702697)) (node (lf 794711) (lf 1112518864292118608) (lf 794711) (lf 794711)) (node (lf 111225898279995991730552880) (lf 7674566195271317061658) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10404224882845061103626) (lf 3449251) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120639513) (lf 9150611976940543574062) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 9445426594857286320136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 113643749955258445950943288) (lf 8707800039481580060704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1297089471455674392) (lf 864785696656195608) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 8523341855) (lf 693629112828510216) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 8191345235418162102280) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 1153035862406725674) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92919001325703) (lf 3162395) (lf 1062970465587101788) (lf 92919001325703)) (node (lf 792726454291169416) (lf 1035933477881299008) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 98418102239274) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 999876090070286348) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (node (lf 417811) (lf 9150666016837537234984) (lf 417811) (lf 417811)) (node (lf 12691900407449786155032) (lf 130853897093224) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1153054011597390000) (lf 8707755000186771390490) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 103914386186389) (lf 3277185) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665770) (lf 8855392024062220468288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479582) (lf 7305649318299359805448) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816731) (lf 9445795903220870905888) (lf 17114816731) (lf 17114816731))) (node (node (lf 15101075617) (lf 8855301930079440338968) (lf 15101075617) (lf 15101075617)) (node (lf 35738222010417) (lf 936823494652878856) (lf 35738222010417) (lf 35738222010417)) (node (lf 108203214782563847118569510) (lf 6051198665889813790732) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70927023808577) (lf 8707854091473201627184) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286739) (lf 141304358969569) (lf 9445669817824467091516) (lf 286739)) (node (lf 125905424130211) (lf 9298239960631389061144) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545776) (lf 806241099718197260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66528037642341) (lf 8781370831999322030092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11678236806) (lf 3309861) (lf 11678236806) (lf 11678236806)) (node (lf 1062952877965025444) (lf 1135043456009207928) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698569875) (lf 103366106349628) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 738671709728833556) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 1026926279700283456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492374438441861204) (lf 8781280757807751200776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2007157) (lf 990879885126090784) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615890572) (lf 711654513232298008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399665325) (lf 9298239993616737894484) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838161) (lf 7674638242969750470664) (lf 8657838161) (lf 8657838161)) (node (lf 139105067049149) (lf 8191291207615796346916) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483134469) (lf 9482761497348356702400) (lf 8781641079862801956934) (lf 2483134469)) (node (lf 3154452519) (lf 1134999475544096808) (lf 3154452519) (lf 3154452519)) (node (lf 6912925767) (lf 135799618994196) (lf 6912925767) (lf 6912925767)) (node (lf 7181459499) (lf 792710507210866700) (lf 7181459499) (lf 7181459499))) (node (node (lf 936845490254872712) (lf 3375413) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 16040583343) (lf 954857690277511208) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 990906279244038224) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926084202545) (lf 9445624759837960749076) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 84626873552489231146975240) (lf 3342703) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2023575) (lf 1144037462198173792) (lf 2023575) (lf 2023575)) (node (lf 1008927827197329564) (lf 5903651732698609958920) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16443547829) (lf 8781496943784004911136) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671579287) (lf 8264852997332330070040) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697948) (lf 9150621013826612281444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564941984) (lf 8117459179931387346952) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 103361072824362) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 999913473465630800) (lf 13355786375)) (node (lf 57727649128485) (lf 864790094971142196) (lf 57727649128485) (lf 57727649128485)) (node (lf 860169) (lf 1153057305031344160) (lf 860169) (lf 860169)) (node (lf 139104396091627) (lf 9445624755439914237964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801155093) (lf 3408193) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686313) (lf 9371810772940340330536) (lf 11879686313) (lf 11879686313)) (node (lf 712729) (lf 1112519963803762768) (lf 712729) (lf 712729)) (node (lf 141303419363537) (lf 7305649328194964455450) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 8265006135112823734324) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 6936696422425988169736) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905708437688) (lf 990879885931806752) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1297089473536073752) (lf 1026915283241828376) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 17114341567) (lf 806232303356608520) (lf 17114341567) (lf 17114341567)) (node (lf 15906676963) (lf 9445723832432693313544) (lf 15906676963) (lf 15906676963)) (node (lf 9445881521099734106334) (lf 846773493948710960) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 756688309476966532) (lf 3293467) (lf 1062971565098729566) (lf 756688309476966532)) (node (lf 58827831894059) (lf 1008922875233304660) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 135803645329450) (lf 7449862223) (lf 7449862223)) (node (lf 62129856700463) (lf 1071933684510949388) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466515) (lf 837765199745728558) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 1071986465699643500) (lf 6241869851) (lf 6241869851)) (node (lf 2023669) (lf 8191291202118238208026) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 1008889885857701912) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 8855446067257749012544) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 738665112659066888) (lf 6510338141) (lf 6510338141)) (node (lf 9372081034554964132026) (lf 7305703376888051138596) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 35737953509409) (lf 990890333439754248) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143297191) (lf 8781316788803793485836) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926889590897) (lf 1062946276331290672) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 1062952873401057340) (lf 1106053)) (node (lf 125905692598437) (lf 864778000343236638) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602263833815416992) (lf 936847138179645452) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 7674584201973245181964) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1712269) (lf 3162411) (lf 1712269) (lf 1712269)) (node (lf 8707709976289488437388) (lf 864785697058848798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7852499029) (lf 936857582130823238) (lf 7852499029) (lf 7852499029)) (node (lf 1144046262788374702) (lf 1062930883167993876) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 1135012670757371968) (lf 1564857) (lf 1564857)) (node (lf 1567320846489067604) (lf 6051198663690790535176) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 8389566565) (lf 1153009474127347744) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 837755302798901272) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021037) (lf 9150621006130030886998) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212113) (lf 8707655911099364409352) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653533) (lf 9445669804630327558180) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 9445732873716808532038) (lf 11074084997)) (node (lf 11745435815) (lf 116559776546900) (lf 11745435815) (lf 11745435815)) (node (lf 14362927238) (lf 1062947928685772826) (lf 14362927238) (lf 14362927238)) (node (lf 16846266603) (lf 7674692288364302270476) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 1080958479844114472) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 999913478498795600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722695729) (lf 8707800032884510294036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094446217) (lf 3359091) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 1080990365949755494) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232471708) (lf 6936669400828223897608) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974951) (lf 8191246169420499304480) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 7895963151853741735960) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 9298276037806919712880) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8781541966586139164680) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747998) (lf 108858631045162) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 1062963868517335120) (lf 13355901063)) (node (lf 57727649128457) (lf 1135006072613863476) (lf 57727649128457) (lf 57727649128457)) (node (lf 647179) (lf 936847139790258212) (lf 647179) (lf 647179)) (node (lf 139104127639725) (lf 8707800028486463782924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645284720658) (lf 3547567) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12953460905) (lf 9150593959243499175976) (lf 12953460905) (lf 12953460905)) (node (lf 6510256153) (lf 1153057308252569680) (lf 6510256153) (lf 6510256153)) (node (lf 141303419347121) (lf 7674638252865355120666) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 9150666023434607001652) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 8191075019440519381000) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615707) (lf 999887085186564128) (lf 8389615707) (lf 8389615707))) (node (node (lf 15100813471) (lf 1135001674298916888) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 98415417835528) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 9445732839631948070920) (lf 134706081079461) (lf 134706081079461)) (node (lf 9408965512754617893054) (lf 8117504237917893689392) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155085) (lf 3490079) (lf 1153051255569743976) (lf 1155085)) (node (lf 10994736881380117200906) (lf 1026943870812586080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 891811144321777712) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 7674539170375017906196) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516339626117) (lf 3359067) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 1116988376643207214) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 5682227753418909384712) (lf 14967087323) (lf 14967087323)) (node (lf 2007219) (lf 9445669799132769419290) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 139648446742595) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126003273486450842) (lf 9298194946625347829824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 792708304429465608) (lf 6510338129) (lf 6510338129)) (node (lf 70926889492541) (lf 792723701350400036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15235080355) (lf 9371909843336049639448) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241696) (lf 74774777495560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 7305604284502109274124) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 70926889525313) (lf 7674737350748855124028) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 90117) (lf 70926084087873) (lf 8781541995173441486908) (lf 90117)) (node (lf 10773132748219717271556) (lf 9371954879332323426328) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197728441) (lf 1112518859460280328) (lf 141300197728441) (lf 141300197728441)) (node (lf 57731273498665) (lf 6493974566855176880140) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11610988677) (lf 3277089) (lf 11610988677) (lf 11610988677)) (node (lf 130304812916909) (lf 1144037461124431968) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107586579) (lf 1062947930162167856) (lf 6107586579) (lf 6107586579)) (node (lf 140203907735787) (lf 720657311219318804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230218758660702340) (lf 3293533) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1135006073687605300) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 6936606350433440595976) (lf 16846151899) (lf 16846151899)) (node (lf 2056419) (lf 6493992592248802672672) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 1080987063388209219) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 9372062987713613070400) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 999873890375516168) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658288700) (lf 7674737337554715590692) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 141303956119745) (lf 936857581124190278) (lf 1335443)) (node (lf 6641602578041397330052) (lf 810740302372831272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1736836) (lf 1071955127001006092) (lf 1736836) (lf 1736836)) (node (lf 8121032745) (lf 76972793610252) (lf 8121032745) (lf 8121032745))) (node (node (lf 1712289) (lf 3326251) (lf 1712289) (lf 1712289)) (node (lf 61026049810471) (lf 9371954882630858309662) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482325) (lf 1062958375723958342) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202605) (lf 7674692292762348781588) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677910037) (lf 3260781) (lf 1677910037) (lf 1677910037)) (node (lf 1466535) (lf 1117009267364134996) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 7674512142180183867400) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712114405) (lf 792721502327144480) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805829787) (lf 1026906487148806168) (lf 10805829787) (lf 10805829787)) (node (lf 139101174472861) (lf 9150666047623862812768) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490593) (lf 8117414143935113560072) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664395965) (lf 1071946878650482724) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 9445795924111591833670) (lf 11074183301)) (node (lf 15503581351) (lf 136350985846904) (lf 15503581351) (lf 15503581351)) (node (lf 5436399625) (lf 936836691409895456) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930661) (lf 9445579719443640451084) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 1369155863667154990) (lf 7084387486198430908456) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 712789) (lf 1062963868517138483) (lf 712789) (lf 712789)) (node (lf 70926084153393) (lf 1071938082557460500) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 828750302635278472) (lf 3375481) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 1144050656337707128) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451415) (lf 693629116385280008) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023639) (lf 8117504229121800667168) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 783720903363379224) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 806221308240166920) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 8707800026287440527368) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985967) (lf 114356189265962) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2751668233) (lf 3326229) (lf 9445804936808404729936) (lf 2751668233)) (node (lf 101716168319113) (lf 963875883843240000) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 90167940284452) (lf 1925339) (lf 1925339)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 99516071190675) (lf 3293515) (lf 99516071190675) (lf 99516071190675)) (node (lf 434227) (lf 9150611973642008690728) (lf 434227) (lf 434227)) (node (lf 794649) (lf 129754385449064) (lf 794649) (lf 794649)) (node (lf 1085498367919390896) (lf 8117459189826991996954) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 103914654638235) (lf 3506559) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064422427) (lf 8855446063959214129210) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 738665108498317320) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 1071944679627227168) (lf 16980599003) (lf 16980599003))) (node (node (lf 12953329817) (lf 7084387477402337886232) (lf 12953329817) (lf 12953329817)) (node (lf 35738356260913) (lf 846775145363636232) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029942616135) (lf 9445795890026731372552) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841345) (lf 9445669811227397324848) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 155655) (lf 141304359002361) (lf 936852083566051388) (lf 155655)) (node (lf 10773348927599102173188) (lf 8855473066865280729112) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 141300197695649) (lf 1112519958971924488) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032807) (lf 8117288045344570212364) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433735) (lf 3195173) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 1117024659453182064) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 936852088599216188) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 6493992585651732906004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 3293535) (lf 2080579607) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 1080966176693944378) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675162) (lf 8190984947447971807240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1859763) (lf 792721498568998944) (lf 1859763) (lf 1859763))) (node (node (lf 8117414157133615939732) (lf 1135039055815114763) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1423205656064114740) (lf 8855446078252865290324) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 70925010313297) (lf 1152996279987814408) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768189) (lf 8707755005684329529380) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1409359877) (lf 9482770506747171569856) (lf 8191345269503022563398) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1026913084487008296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1112503467102568468) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 7674638245168773726220) (lf 8255283307) (lf 8255283307))) (node (node (lf 11879587981) (lf 3244337) (lf 11879587981) (lf 11879587981)) (node (lf 12819243183) (lf 810742502201393192) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 1153030368271532102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 891794097059708948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677893641) (lf 3211631) (lf 1677893641) (lf 1677893641)) (node (lf 2023615) (lf 1080987067414872160) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 8707529810309797806088) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549845) (lf 7674692299359418548256) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819112095) (lf 1134992878205894680) (lf 12819112095) (lf 12819112095)) (node (lf 139100905906333) (lf 9372063005305799114848) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345375905) (lf 8781496930589865377800) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872513900345000124) (lf 936845484885409834) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 8707854109065387671632) (lf 4764803079)) (node (lf 26940786663433) (lf 1008901984512376878) (lf 26940786663433) (lf 26940786663433)) (node (lf 860241) (lf 135800424300576) (lf 860241) (lf 860241)) (node (lf 1639378441399517284) (lf 891789699013197836) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 8855301938875533361192) (lf 12953460911) (lf 12953460911)) (node (lf 8120967255) (lf 1071971067906097203) (lf 8120967255) (lf 8120967255)) (node (lf 141303419363565) (lf 720660609754202138) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10404368998033136959498) (lf 3187075) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 9150620984139798331438) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186910) (lf 6051252706886319079432) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 140754200477940) (lf 8781587015776552484896) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10625756967207516225560) (lf 954857689203769368) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 806229004821676040) (lf 12953575611) (lf 12953575611)) (node (lf 59930430972003) (lf 990866691792273416) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358756543) (lf 120953259130922) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11342520453) (lf 3195163) (lf 1071977664976060508) (lf 11342520453)) (node (lf 828755251310133384) (lf 1080969474155085888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747535) (lf 103366105989162) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366828) (lf 8707863078881247084556) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117110136283283) (lf 3244369) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482931) (lf 9298239969427482083368) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 135805658841192) (lf 1794139) (lf 1794139)) (node (lf 974965) (lf 8781541976481743814682) (lf 974965) (lf 974965))) (node (node (lf 121506572230805) (lf 3309953) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 9150539929242110165056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 7674584199774221926408) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816699) (lf 9445804910420125663264) (lf 17114816699) (lf 17114816699))) (node (node (lf 8265006124671624773784) (lf 7896161310237346398232) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221944865) (lf 936847137911209992) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 7305577262904345001996) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023743073) (lf 8781641067768174051376) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548883) (lf 141304358969537) (lf 990895279094595644) (lf 548883)) (node (lf 99517413499043) (lf 9372026936926361485336) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545760) (lf 891811141905858572) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584161893) (lf 9445453618654073847820) (lf 7584161893) (lf 7584161893))) (node (node (lf 1155209) (lf 3326245) (lf 1155209) (lf 1155209)) (node (lf 1062946280693858444) (lf 1144050655263965304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981902380739747986) (lf 1071960077420576828) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140203773452463) (lf 891794094777778196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 1035933478955040832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1567305453124927572) (lf 9445363544462503018504) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8389599349) (lf 999887084515049504) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 756690509506084888) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 9372026969911710318676) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510223393) (lf 8117360100739585015816) (lf 6510223393) (lf 6510223393)) (node (lf 141304224719085) (lf 936838889426518052) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 999907975907491910) (lf 2483200005)) (node (lf 2751782919) (lf 98967590502452) (lf 2751782919) (lf 2751782919)) (node (lf 56630687948871) (lf 936847139119169562) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266859) (lf 8707655913298387664908) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 1008900885806055464) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631495) (lf 990906275217506384) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856716849) (lf 8117504222524730900500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929301) (lf 3441009) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361316282518) (lf 1035953270164340836) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 6051225685288554807304) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16443416757) (lf 9445579730438756728864) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819095707) (lf 8855148807692109463576) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 9150666049822886068324) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9445746397716005126304) (lf 8191246156226359771144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2089087) (lf 936857579513495594) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3260685) (lf 8707863116264642429008) (lf 1237127)) (node (lf 31338833158153) (lf 1008905283047260212) (lf 31338833158153) (lf 31338833158153)) (node (lf 647235) (lf 806241101328810020) (lf 647235) (lf 647235)) (node (lf 132507057873069) (lf 8117504218126684389388) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801122309) (lf 3440961) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030833321) (lf 8855392010868080934952) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120885273) (lf 1153035862406725683) (lf 8120885273) (lf 8120885273)) (node (lf 141303419363505) (lf 7674584209669826576410) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 8855301945472603127860) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 7305631303900850290696) (lf 140202833862875) (lf 140202833862875)) (node (lf 140754200477880) (lf 8707854082677108604960) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805829789) (lf 1035922482496585752) (lf 10805829789) (lf 10805829789)) (node (lf 12819325103) (lf 1112477078017802248) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 999873891047030792) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099734106302) (lf 7674737344151785357360) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 106507) (lf 3326235) (lf 1071978764487688286) (lf 106507)) (node (lf 10994520702000933650442) (lf 1008923974744932438) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 12013338666) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 1152998479011577868) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190661) (lf 3277139) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 1008901985586118702) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1112519965682810988) (lf 6376087579) (lf 6376087579)) (node (lf 2056437) (lf 936833391868379162) (lf 2056437) (lf 2056437))) (node (node (lf 88521223348365) (lf 11544002627) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221082) (lf 9150593972437638709312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 8707601867903835865096) (lf 53332690051153) (lf 53332690051153)) (node (lf 2072701) (lf 7674638258362913259556) (lf 2072701) (lf 2072701))) (node (node (lf 6644129827) (lf 8265105198911463276568) (lf 6644129827) (lf 6644129827)) (node (lf 70922862534689) (lf 1112511162878771208) (lf 70922862534689) (lf 70922862534689)) (node (lf 1108016365720846534) (lf 5903651734897633214476) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 70926889590881) (lf 1071953475720249392) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 1071960072790016060) (lf 1204357)) (node (lf 125906229469349) (lf 963857192145567774) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 936825696293617676) (lf 581699) (lf 581699)) (node (lf 7047258153) (lf 738667311682322444) (lf 7047258153) (lf 7047258153))) (node (node (lf 1319049) (lf 3195179) (lf 1319049) (lf 1319049)) (node (lf 1433647) (lf 1008900885134966814) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 1112503470458011718) (lf 6241820693) (lf 6241820693)) (node (lf 1144046262788341934) (lf 7305703368091958116372) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429708439) (lf 3457383) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1144019870012129344) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 666607514460258312) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566549) (lf 7305703374689027883040) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030448159) (lf 864776900563173400) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021021) (lf 9150666042126304673878) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490653) (lf 8781442887394336833544) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224653501) (lf 990882084955062308) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122437) (lf 3318163) (lf 1062958370959196230) (lf 1122437)) (node (lf 15503532199) (lf 117659288174678) (lf 15503532199) (lf 15503532199)) (node (lf 15436669062) (lf 98417028448288) (lf 15436669062) (lf 15436669062)) (node (lf 16040943843) (lf 8117414146134136815628) (lf 16040943843) (lf 16040943843))) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 1116987276863143976) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 999913474472263760) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084186193) (lf 8781587009179482718228) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825639449) (lf 1117024660526923888) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (node (lf 974935) (lf 891800694129475616) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 9372063014101892137072) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 9445624753240890982408) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 1062958370958917674) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 1071971067906293840) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 864793393506025530) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745539) (lf 936838890433151012) (lf 745539) (lf 745539)) (node (lf 139104396091621) (lf 8781587004781436207116) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840614172431630340) (lf 3162443) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607913) (lf 9298167911833444024360) (lf 132504104607913) (lf 132504104607913)) (node (lf 991317) (lf 120958292394076) (lf 991317) (lf 991317)) (node (lf 132507057660081) (lf 792718203792261146) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 9298239976024551850036) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 720650714149552136) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 8707863089876363362336) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813401) (lf 1144008873553674264) (lf 10805813401) (lf 10805813401)) (node (lf 17114325167) (lf 792708304630841352) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1062924286098735112) (lf 15906676901) (lf 15906676901)) (node (lf 2105473) (lf 8191291214212866113584) (lf 2105473) (lf 2105473)))) (node (node (node (lf 147335430619140) (lf 3522847) (lf 147335430619140) (lf 147335430619140)) (node (lf 90068884532267569981440010) (lf 1035951070067343456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513271053890756686) (lf 936847140595564592) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110620845065368920025317422) (lf 6493974571253223391252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 3178845) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 837768498280611892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853203) (lf 5903588682303826657288) (lf 14832853203) (lf 14832853203)) (node (lf 2056439) (lf 990876587396923418) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 1080956277062393896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 9150666030031676768320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 846751500763217928) (lf 8657838175) (lf 8657838175)) (node (lf 70926889361469) (lf 8707655926492527198244) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1017911383462019235) (lf 8412724187497681911832) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 135798813687816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870067985174806694) (lf 7674539165976971395084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70926889394241) (lf 8117459208518689669180) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 155653) (lf 116061638510497148122693696) (lf 9445624781828193304636) (lf 155653)) (node (lf 10773348927599102173218) (lf 8486529178191163850776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197728433) (lf 1071931485487259656) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642343) (lf 6936696424625011425292) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11611119757) (lf 3293473) (lf 11611119757) (lf 11611119757)) (node (lf 130304007577741) (lf 1080989265364385892) (lf 130304007577741) (lf 130304007577741)) (node (lf 102157552558725185994768402) (lf 891816092325429308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192090799) (lf 8707583860102396117012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 1144013272942362676) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 7305541231908302716936) (lf 14967070875) (lf 14967070875)) (node (lf 2056403) (lf 7674584212968361459744) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 1135030259721961483) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 9372081002112122585152) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 74773770354696) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672121417788) (lf 8117459195324550135844) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 89070240841860) (lf 141303419248833) (lf 8707800060372300988486) (lf 89070240841860)) (node (lf 8412526040113757855906) (lf 837761900137103400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1867908) (lf 98416223141908) (lf 1867908) (lf 1867908)) (node (lf 1925227) (lf 1062926485121482764) (lf 1925227) (lf 1925227))) (node (node (lf 1712305) (lf 3440943) (lf 1712305) (lf 1712305)) (node (lf 11142328850567662002214) (lf 9150666011339979096094) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832803989) (lf 1112518863621029958) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946257) (lf 8781496937186935144468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143619768329) (lf 3309933) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 1008923975818674262) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 8117233999950018412552) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114389) (lf 8707655924293503942688) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 1035913686403563544) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 9298240000213807661152) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345474257) (lf 8191201120230085984264) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104127525053) (lf 1153011673151111204) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3211529) (lf 9445804931310846591046) (lf 1220741)) (node (lf 8486285992611741450374) (lf 138550009102460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 860231) (lf 1112503467907874848) (lf 860231) (lf 860231)) (node (lf 13429788193594314408036) (lf 7674737324360576057356) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 1369155863667154984) (lf 8264979106917989695528) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8120885333) (lf 1062963873282097232) (lf 8120885333) (lf 8120885333)) (node (lf 62129454063665) (lf 1153002877058088980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 828750302635262088) (lf 3408249) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825541145) (lf 8855301942174068244526) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 8707556831907562078216) (lf 69825364418591) (lf 69825364418591)) (node (lf 2039929) (lf 8191291205416773091360) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293657) (lf 810742501127651352) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 1112466082901360648) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 8781587002582412951560) (lf 15772442787) (lf 15772442787)) (node (lf 141304358985951) (lf 1062963868517138474) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740061028098481635332) (lf 3277079) (lf 999920070535397468) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 1008911880117026880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1917146) (lf 135800692736036) (lf 1917146) (lf 1917146)) (node (lf 1080994218402152620) (lf 8781641047976964751372) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (node (lf 483379) (lf 8855473075661373751336) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 135805524607080) (lf 8120967193) (lf 8120967193)) (node (lf 9445818464107209818288) (lf 8191246166121964421146) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 121506840682651) (lf 3539327) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576050203) (lf 9298276008120105762874) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479638) (lf 6493992579054663139336) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980598971) (lf 1153009474127855648) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100813465) (lf 8264979098121896673304) (lf 15100813465) (lf 15100813465)) (node (lf 35738356162593) (lf 891811141637423112) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 9445804897225986129928) (lf 61029808136231) (lf 61029808136231)) (node (lf 70927023808625) (lf 8191345257408394657840) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 286727) (lf 141304359002353) (lf 8707800054874742849596) (lf 286727)) (node (lf 95119098552483) (lf 9150620972045170425880) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197630113) (lf 1153019920025387016) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 8191075021639542636556) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 130304812884109) (lf 1135039057962696816) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 936852084572684348) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485287) (lf 7305649324896429572116) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2080563219) (lf 3318163) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 1135009372222488634) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 630578721601978376) (lf 1810525) (lf 1810525)) (node (lf 1728691) (lf 891800691847544864) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615939724) (lf 1135039055815114819) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1423205656265465908) (lf 9150593983432754987092) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 53332555735073) (lf 6936768480020026228744) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105067180253) (lf 9445624768634053771300) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483101701) (lf 9482770506746634698944) (lf 990900776652734534) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 1080956280015552552) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5839118407) (lf 990890334245060628) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 8117360102938608271372) (lf 7315742763) (lf 7315742763))) (node (node (lf 14027202701) (lf 3309873) (lf 14027202701) (lf 14027202701)) (node (lf 16040468655) (lf 837764099965665320) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1153057307581481030) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 8707754996888236507156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410069) (lf 3285391) (lf 3825410069) (lf 3825410069)) (node (lf 1368215) (lf 1117015864433901664) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 8781316786604770230280) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549813) (lf 8117414157129253093408) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966595743) (lf 1144000077460652056) (lf 14966595743) (lf 14966595743)) (node (lf 7084401006900703232156) (lf 9372081019704308629600) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564942032) (lf 9445579717244617195528) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513899808129212) (lf 96764002959402) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122439) (lf 3178765) (lf 8781641085360360095824) (lf 1122439)) (node (lf 57727649128487) (lf 1080959578550435886) (lf 57727649128487) (lf 57727649128487)) (node (lf 663561) (lf 1062947929088426016) (lf 663561) (lf 663561)) (node (lf 1639378441600868452) (lf 8707754992490189996044) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 9150449844055423057960) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272537) (lf 1071971072536854608) (lf 6510272537) (lf 6510272537)) (node (lf 132507192107217) (lf 8707583863400931000346) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404369013426501148682) (lf 3219847) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622761) (lf 9150666020136072118318) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 720650709988802568) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284664) (lf 9445669802431304302624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1297089473536073758) (lf 963864888458526744) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953575599) (lf 693629117391912968) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 8707854069482969071624) (lf 59930430971941) (lf 59930430971941)) (node (lf 140204578824415) (lf 1062970465587003434) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 92919001325701) (lf 3244315) (lf 1153042459476688988) (lf 92919001325701)) (node (lf 828759099802173576) (lf 1116998271174115392) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6375989319) (lf 108863664209962) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 3260753) (lf 86321931657349) (lf 86321931657349)) (node (lf 1532083) (lf 9372026945722454507560) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 140749501890664) (lf 6376104027) (lf 6376104027)) (node (lf 1007733) (lf 9445624763136495632410) (lf 1007733) (lf 1007733))) (node (node (lf 103914386186381) (lf 85772108062744) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 9298122889031309770816) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 8117306057544056471560) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16846250171) (lf 936838887815594020) (lf 16846250171) (lf 16846250171))) (node (node (lf 1335331) (lf 8265096191712208519192) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 936823497270362120) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143526567) (lf 7674512144379207122956) (lf 131407143526567) (lf 131407143526567)) (node (lf 70927023743041) (lf 999895881279586352) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 548899) (lf 141304358904001) (lf 8781641074365243818044) (lf 548899)) (node (lf 125905692565667) (lf 94568604467230) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595480224) (lf 1112497969007476748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129454227497) (lf 6493992581253686394892) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1319053) (lf 3375401) (lf 1319053) (lf 1319053)) (node (lf 1062952877965025420) (lf 1144052854287220860) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 936857579513495603) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 936830091722571796) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268893319) (lf 3424613) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1080969475228827712) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489067610) (lf 5682263782215928414216) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8121131109) (lf 87967909888032) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454295) (lf 94568470216728) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021045) (lf 8855446079352376918102) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838113) (lf 8191147077034557440008) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719069) (lf 8707800041680603316260) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 8707863110767084290118) (lf 9463472261)) (node (lf 6912548903) (lf 102266125385786) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 936833392875012122) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 8781442889593360089100) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1026915284315570216) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1112510068198965328) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084186217) (lf 8191291198819703324692) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84122774184073) (lf 3457393) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 1080989266438127716) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 693629112224530440) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 991351) (lf 7674737335355692335136) (lf 991351) (lf 991351))) (node (node (lf 14966579355) (lf 774711505085333528) (lf 14966579355) (lf 14966579355)) (node (lf 9298010295745849426076) (lf 9298240002412830916708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564843680) (lf 891787499989942280) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023726687) (lf 990900775847247914) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1368199) (lf 3293453) (lf 8781650092559614853200) (lf 1368199)) (node (lf 57727112224777) (lf 1080962877085319220) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 891811143516471332) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 8191291194421656813580) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182836929063844724740) (lf 3506497) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460909) (lf 8855401018067335692328) (lf 12953460909) (lf 12953460909)) (node (lf 794709) (lf 1153035865829670992) (lf 794709) (lf 794709)) (node (lf 132507191877809) (lf 738675008263716890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526425) (lf 8855392017465150701620) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 7674566185375712411656) (lf 123710025195679) (lf 123710025195679)) (node (lf 2056315) (lf 8781641058972081029152) (lf 2056315) (lf 2056315))) (node (node (lf 10805829785) (lf 1080958478770372632) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 806234502379896840) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 8707863076682223829000) (lf 15369789605) (lf 15369789605)) (node (lf 9445881521099733975230) (lf 8117459201921619902512) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 221195) (lf 3408159) (lf 1153043558988316766) (lf 221195)) (node (lf 10994736874783047434250) (lf 1080981568782991446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 129754385449002) (lf 6510223439) (lf 6510223439)) (node (lf 69826438291503) (lf 8781713105571002810380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 3211609) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661720085) (lf 1035923583350390830) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 1153052358504087662) (lf 6107586587) (lf 6107586587)) (node (lf 2007267) (lf 8707800036183045177370) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638229) (lf 123155772080195) (lf 103914654638229) (lf 103914654638229)) (node (lf 1126004373065261234) (lf 9298167925027583557696) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 8781388844198808289288) (lf 70925010329693) (lf 70925010329693)) (node (lf 68727732019293) (lf 8117360116132747804708) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11208532131) (lf 8855401009271242670104) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 74773770428424) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108016365720846502) (lf 693631311247785996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 70926889590849) (lf 1153018270220877872) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 1153024867290644540) (lf 1335429)) (node (lf 125905424130181) (lf 1008893188419354654) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 1112503466565697548) (lf 680003) (lf 680003)) (node (lf 8121098345) (lf 891789696731267084) (lf 8121098345) (lf 8121098345))) (node (node (lf 1450121) (lf 3244331) (lf 1450121) (lf 1450121)) (node (lf 26941189349415) (lf 1080958479173025822) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804051) (lf 1112510067527876678) (lf 14832804051) (lf 14832804051)) (node (lf 1144045712696983726) (lf 7674638249566820237332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 3178861) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 963886880033259604) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 6493920521460625080328) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566517) (lf 7674638256163890004000) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844549658) (lf 954848893110747160) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 106115557138605) (lf 9372026971011221946454) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212065) (lf 9445525674049088651272) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224522429) (lf 8781641061171104284708) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 1071965570348154950) (lf 10000375941)) (node (lf 11745419427) (lf 123156846313568) (lf 11745419427) (lf 11745419427)) (node (lf 126458200121478) (lf 891811143248035872) (lf 126458200121478) (lf 126458200121478)) (node (lf 16846282987) (lf 846753702739410956) (lf 16846282987) (lf 16846282987))) (node (node (lf 5570256915) (lf 3424567) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446953) (lf 1144008874627416104) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553853078) (lf 1112511167710609488) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084186161) (lf 9445669795834234535956) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 720660063086346376) (lf 3424627) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639541) (lf 1135039059036438640) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001999) (lf 7674539163777948139528) (lf 53332690001999) (lf 53332690001999)) (node (lf 2040055) (lf 8707755003485306273824) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 8412471985918548705304) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 9372081028500401651824) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 8117504215927661133832) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634616894) (lf 1153030364848504874) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3227925) (lf 1153035862406922320) (lf 1122313)) (node (lf 97318121824421) (lf 1008908581582143546) (lf 97318121824421) (lf 97318121824421)) (node (lf 876611) (lf 1112503468176310308) (lf 876611) (lf 876611)) (node (lf 132507057823917) (lf 9445669791436188024844) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981059645083369476) (lf 3195211) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686377) (lf 9371954888128416448552) (lf 16174686377) (lf 16174686377)) (node (lf 696345) (lf 135804450832476) (lf 696345) (lf 696345)) (node (lf 141303419117745) (lf 7305757414586021543962) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 9372026952319524274228) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 8707583853505326350344) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 8781650066171335786528) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953329821) (lf 7084360455804573614104) (lf 12953329821) (lf 12953329821)) (node (lf 17114325151) (lf 806241099449761800) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 1071931485487693832) (lf 16443547813) (lf 16443547813)) (node (lf 70927023841401) (lf 936845486496284720) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 147335430619140) (lf 3178785) (lf 147335430619140) (lf 147335430619140)) (node (lf 103915728511141) (lf 1080987066341130336) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079633) (lf 1112503468981616688) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567638062) (lf 7305631310497920057364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6641530511650192507012) (lf 3195229) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 864790096044884020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846135515) (lf 6051162634893771505672) (lf 16846135515) (lf 16846135515)) (node (lf 2023651) (lf 9445723842328297963546) (lf 2023651) (lf 2023651))) (node (node (lf 121508719763613) (lf 123156845822019) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 9298239982621621616704) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 891787497708011528) (lf 6510338081) (lf 6510338081)) (node (lf 68727329366109) (lf 7305757420083579682852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 1062924286098300936) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129454243941) (lf 693631315408535564) (lf 62129454243941) (lf 62129454243941)) (node (lf 70926621089889) (lf 8191246184813662093372) (lf 70926621089889) (lf 70926621089889)))))) (node (node (node (node (node (lf 286725) (lf 116061638510494949099438144) (lf 8117504244514963456060) (lf 286725)) (node (lf 10773348921001831055364) (lf 8855464059666025971736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197728417) (lf 1071955126732570632) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584161895) (lf 7305631306099873546252) (lf 7584161895) (lf 7584161895))) (node (node (lf 94568470126724) (lf 3326241) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 1117018062383415396) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1112497972228702268) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 8781370836397368541204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 864793394579767354) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 7674476113383164837896) (lf 14698569883) (lf 14698569883)) (node (lf 2056371) (lf 8191093047033168429088) (lf 2056371) (lf 2056371))) (node (node (lf 6936696433977169445004) (lf 1135030259721961539) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1423172670715281460) (lf 8265105231896812109908) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 8657838173) (lf 1062924286098227208) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792886373586534460) (lf 8191246171619522560036) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1089541) (lf 9482770506747171700960) (lf 8781587036667273412678) (lf 1089541)) (node (lf 8412490009117514285188) (lf 864783497901375528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15302557828) (lf 891811142442729492) (lf 15302557828) (lf 15302557828)) (node (lf 7449976939) (lf 1071933684510441484) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805682313) (lf 3178801) (lf 10805682313) (lf 10805682313)) (node (lf 11142328850567594852390) (lf 9298275992726942973982) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134705007206549) (lf 1071965574978715718) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 7674737328758622568468) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143619751945) (lf 3342701) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564839) (lf 1080981569856733270) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 8191020976244990836744) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114357) (lf 8781442900588476366880) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 1080949682677350424) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971885) (lf 9372026976508780085344) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890896033) (lf 846751503716155400) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513900345131228) (lf 9445795905419894161444) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1351813) (lf 3227913) (lf 8191345275000580702288) (lf 1351813)) (node (lf 1384489) (lf 139649520730238) (lf 1384489) (lf 1384489)) (node (lf 581641) (lf 990890335050367008) (lf 581641) (lf 581641)) (node (lf 1639371844329750628) (lf 8117459182130410602508) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 14161240211) (lf 3178813) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8855274917277769089064) (lf 11879702701) (lf 11879702701)) (node (lf 5839167513) (lf 1062963869255565392) (lf 5839167513) (lf 5839167513)) (node (lf 70926083956785) (lf 7305631313796454940698) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 8486529190285791756334) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 8781343808202534502408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658034793) (lf 936836690403262496) (lf 8658034793) (lf 8658034793))) (node (node (lf 1297071879269629976) (lf 837764098891923480) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523341871) (lf 806225706286743560) (lf 8523341871) (lf 8523341871)) (node (lf 1053968771944571042) (lf 9445669789237164769288) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358887647) (lf 1071971067906097194) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11342520455) (lf 3424537) (lf 9445732885811436437596) (lf 11342520455)) (node (lf 828759099802173604) (lf 1026926278626541632) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465223) (lf 1071955128611618852) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399415980) (lf 9445723834631716569100) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 417827) (lf 9150620980841263448104) (lf 417827) (lf 417827)) (node (lf 991257) (lf 130849266532403) (lf 991257) (lf 991257)) (node (lf 1153054011731607728) (lf 891797395594592282) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 86322065875085) (lf 3211649) (lf 86322065875085) (lf 86322065875085)) (node (lf 67623924883483) (lf 8265096213702441074752) (lf 67623924883483) (lf 67623924883483)) (node (lf 1008928926708973726) (lf 6936714436824497684488) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17114816747) (lf 8781713116566119088160) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454617) (lf 8265006119719660945432) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862583857) (lf 1112497968739041288) (lf 70922862583857) (lf 70922862583857)) (node (lf 108203214755541699262988326) (lf 5903624713299868942348) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023808609) (lf 990888682024828976) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 155659) (lf 141304359002305) (lf 8781587031169715273788) (lf 155659)) (node (lf 99517145063587) (lf 9150666008041444212760) (lf 99517145063587) (lf 99517145063587)) (node (lf 7121298999747529801888) (lf 1153057303420731400) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047274537) (lf 720652913172807692) (lf 7047274537) (lf 7047274537))) (node (node (lf 11745353863) (lf 3260709) (lf 11745353863) (lf 11745353863)) (node (lf 846773498580074636) (lf 1144046257217454192) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134419) (lf 1112503469786923068) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 7674584206371291693076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838725143) (lf 3342687) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 1008911881190768704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057755) (lf 8707493781512778776584) (lf 68725987057755) (lf 68725987057755)) (node (lf 9224480056518695862450) (lf 936836688792338464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414155484147122316) (lf 1144046255204073539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 9150666041026793046100) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313249) (lf 7305703361494888349704) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180221) (lf 8117504231320823922724) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 9482770504547611443392) (lf 8707854103567829532742) (lf 1409392645)) (node (lf 2751782947) (lf 1116985077034582056) (lf 2751782947) (lf 2751782947)) (node (lf 6912860231) (lf 98416223649812) (lf 6912860231) (lf 6912860231)) (node (lf 7449960491) (lf 8191147079233580695564) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879587977) (lf 3326257) (lf 11879587977) (lf 11879587977)) (node (lf 16040452263) (lf 864785697729937448) (lf 16040452263) (lf 16040452263)) (node (lf 6376054855) (lf 990906273405468723) (lf 6376054855) (lf 6376054855)) (node (lf 70926084202577) (lf 8781541973183208931348) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2214797321) (lf 3309935) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 1135030262943416416) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 9445399573259522048008) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16443547861) (lf 846764697855688736) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 774706007527112728) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 8855473108646722584676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1013431976714698912) (lf 7674737322161552801800) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9335178535360133824700) (lf 936852081955274794) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 9445723872015111913552) (lf 10134560903)) (node (lf 26940786647049) (lf 837768497206870068) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047094281) (lf 1153019921635999776) (lf 7047094281) (lf 7047094281)) (node (lf 132507057873125) (lf 8781541968785162420236) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 9298023796645367906344) (lf 16174686383) (lf 16174686383)) (node (lf 991319) (lf 1071971068510322768) (lf 991319) (lf 991319)) (node (lf 132507192107185) (lf 9445453626350655242266) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404369013426299748362) (lf 3375485) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416622745) (lf 9372026949020989390894) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 6493974564656153624584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153058410315284664) (lf 8191345248612301635616) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225560) (lf 1008900884732313624) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 1112473779482869768) (lf 12953575583) (lf 12953575583)) (node (lf 13134604255219359170596) (lf 8781641045777941495816) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 140203773386943) (lf 7674692308155511570480) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11342651529) (lf 3277083) (lf 8781713149551467921500) (lf 11342651529)) (node (lf 828759099802157192) (lf 1135012669683630144) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449731143) (lf 114361222430762) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 1062926485121990668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 3293521) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466531) (lf 9298275998224501112872) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 140754065293416) (lf 8255152219) (lf 8255152219)) (node (lf 111830139851395718072385586) (lf 8117504225823265783834) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230797) (lf 94568201084952) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001528627387) (lf 8412724209487914467392) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 8191093033839028895752) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 90166933143588) (lf 16846119099) (lf 16846119099))) (node (node (lf 2885984291) (lf 8855392002071987912728) (lf 2885984291) (lf 2885984291)) (node (lf 70922862567457) (lf 1112503466297262088) (lf 70922862567457) (lf 70922862567457)) (node (lf 127008828350631) (lf 666609717644263436) (lf 127008828350631) (lf 127008828350631)) (node (lf 70927023611969) (lf 8781650074967428808752) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 999902478349353020) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 837756402578964510) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933327044768) (lf 936825693676134412) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032805) (lf 7305649320498383061004) (lf 8121032805) (lf 8121032805))) (node (node (lf 1450125) (lf 3408169) (lf 1450125) (lf 1450125)) (node (lf 1062952877763625100) (lf 8855193846986918133790) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241820755) (lf 936857586157355078) (lf 6241820755) (lf 6241820755)) (node (lf 1080995317913796782) (lf 81370840121364) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429659287) (lf 3359079) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 1116998272247857216) (lf 1515699) (lf 1515699)) (node (lf 1567320846287716436) (lf 5903624711100845686792) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8121131061) (lf 1062937480237760544) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 810733705034629144) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399599773) (lf 9150593984532266614870) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010214945) (lf 792708308187611144) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719037) (lf 8781587017975575740452) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3260675) (lf 8781650087062056714310) (lf 10000343173)) (node (lf 6912598055) (lf 105564660269120) (lf 6912598055) (lf 6912598055)) (node (lf 15436792007) (lf 1112503467505221658) (lf 15436792007) (lf 15436792007)) (node (lf 15906726115) (lf 7305757406889440149516) (lf 15906726115) (lf 15906726115))) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 1035922483570327592) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951430) (lf 999913472794427443) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129722695761) (lf 936830093333495828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543157) (lf 1117018063457157220) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 6493947543058389352456) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1040503) (lf 8117459193125526880288) (lf 1040503) (lf 1040503))) (node (node (lf 14966579351) (lf 7822176175558769311768) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808193998979228) (lf 9150666050922397696102) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214430625952) (lf 8707754990291166740488) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023595583) (lf 999907975236206634) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1630343) (lf 3326221) (lf 9445732879214366670928) (lf 1630343)) (node (lf 57728186064937) (lf 1116991674104348724) (lf 57728186064937) (lf 57728186064937)) (node (lf 876623) (lf 936838887815667748) (lf 876623) (lf 876623)) (node (lf 130307900350637) (lf 936825695286984716) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10182981044251920580612) (lf 3522881) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686381) (lf 8855446054063609479208) (lf 16174686381) (lf 16174686381)) (node (lf 8120967253) (lf 1153035862407045200) (lf 8120967253) (lf 8120967253)) (node (lf 141303419347153) (lf 936833390257455130) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 8855446060660679245876) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 8117288043145546956808) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523849851) (lf 9445723845626832846880) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953329823) (lf 1116987275789402136) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 1112479277041090568) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 8781650052977196253192) (lf 16443613413) (lf 16443613413)) (node (lf 9445881518900173848766) (lf 891809490222497840) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 352267) (lf 3440927) (lf 1071986461069115496) (lf 352267)) (node (lf 10994736881380318601226) (lf 1135024764311535702) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 7583965263) (lf 130853897093162) (lf 7583965263) (lf 7583965263)) (node (lf 110621361578709332567834702) (lf 9445804899425009385484) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136316053) (lf 3227993) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 1080959579624177710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608357357961242) (lf 5460866824533992112136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007251) (lf 8781587012478017601562) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682645) (lf 131951865233475) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 9371954901322555981888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 9445471630853560107016) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492573) (lf 8191147092427720228900) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235063971) (lf 9150548914451132366872) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 98415418343432) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108012517094375590) (lf 6493947545257412608012) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 70926889525345) (lf 8781713125362212110384) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 8117504250012521594950) (lf 1204359)) (node (lf 99517413499013) (lf 94569275555880) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674885) (lf 98415686778892) (lf 15369674885) (lf 15369674885)) (node (lf 66528037642281) (lf 936825693676060684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1712265) (lf 3260715) (lf 1712265) (lf 1712265)) (node (lf 34637904994347) (lf 1144008873956327454) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510330785941) (lf 108863664488518) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 792714905257377812) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 1008922876307046484) (lf 2023609) (lf 2023609)) (node (lf 123709890977949) (lf 6936642379230459625480) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852433461) (lf 8117360113933724549152) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613844549654) (lf 963856092365504536) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115557073053) (lf 8855464099248444571744) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490641) (lf 7305757404690416893960) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104664527069) (lf 999889284209819684) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 1153030364848783430) (lf 11074117765)) (node (lf 15503515811) (lf 126455381196902) (lf 15503515811) (lf 15503515811)) (node (lf 663623) (lf 936836688792412192) (lf 663623) (lf 663623)) (node (lf 1126030764565946594) (lf 8707709956493916209164) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430824) (lf 7084360464600666636328) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798001593970114710) (lf 114361222627408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722499121) (lf 990873288862040084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 828750302635278484) (lf 3539315) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543145) (lf 1144046258291196016) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701903) (lf 8117261021547782684680) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089207) (lf 8781541979780278698016) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 8855193843688383250456) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 9372081032898448162936) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 8191291192222633558024) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711701987074490430) (lf 990906273405468714) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 22541666164743) (lf 3277077) (lf 8781713142954398154832) (lf 22541666164743)) (node (lf 92919941079177) (lf 1135009371148746810) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 90166933217316) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 8191345237617185357836) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645284720644) (lf 3244363) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16174817457) (lf 8486529186987256873000) (lf 16174817457) (lf 16174817457)) (node (lf 8120868889) (lf 1153042459476590643) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011731837136) (lf 7674692296060883664922) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 981886983952621714) (lf 3441023) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9150449853405299277976) (lf 8855301948771138011194) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122610245099679) (lf 8781370829800298774536) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114833147) (lf 9445732852826087604256) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100813469) (lf 8264952076524132401176) (lf 15100813469) (lf 15100813469)) (node (lf 9371810785588751483038) (lf 792708309194244104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 1152996279988322312) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023841393) (lf 8707800048277673082928) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 17985282058) (lf 3211553) (lf 17985282058) (lf 17985282058)) (node (lf 130304007577765) (lf 1117015863360159840) (lf 130304007577765) (lf 130304007577765)) (node (lf 16107962577) (lf 98418102698032) (lf 16107962577) (lf 16107962577)) (node (lf 110621361578709332299202606) (lf 7674566191972782178324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822122132367603810436) (lf 3244381) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 1008905284121002036) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 630578717441228808) (lf 14832853147) (lf 14832853147)) (node (lf 2023635) (lf 1062934181703385114) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 138550008840259) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 9372026958916594040896) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 936823494652805128) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 7674692301558441803812) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29139809902627) (lf 9150593950447406153752) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557171377) (lf 1062947927477813256) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 8781343810401557757964) (lf 66527500755045) (lf 66527500755045)) (node (lf 70926621089857) (lf 891816087292264508) (lf 70926621089857) (lf 70926621089857)))))))
set_option maxRecDepth 524288 in
private def p44203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354a402d1c508ae46dc3248923125a240448f894d089a024c6cf8095115211541f682c305360244049801900a6354c2cb88050a2a36c2402c9671aa6165c40287b317ce11a46d984f90ada12ec24e8422a38b115c8db8649124a243442a891f129a22a42398459089a471404d807f1a09472606087b0a38b472402691c50121475601491aca3930ad405851c585360b0c1f683f51e5146de80083ed23a6025480083ed238a11a481a87db08e60ad420a8f3d0b2e472481784f9236d474e80082b51c9a473c4a688a905860b1414d824701220064010804d1b6e00a4127807d1f16215448688cb23a30e3417982950445473e7268459109e01fa8e2d00107da11642b791c9205e471449291bf121a393442a807ea39b03048e5c50502b147268e38e4d08aa145448188fd121a253449288ad10fe0b1404980951b6e46e403181d0a38f116422a90b6a38b15bc22b864920020fb423491bb08b216748dc91bf1c9a01fc42a884f121a25344b5887f1012139c0e851c38a5647060428b18a37f024c8dec44d1b6d46ee22b8649206946e622b86491e7946de2b48b71236b1a0c37251b3909e247c22b86491b6e39348d8c02900f946be8bc88eea35b115c8cb51ab8e861cfc2b651a98e861cfc2b251a786461c2c2fa51a584c601c28d1cf3d231e381a763c1ad036a3b1a8d0c5931e6d467e03d80b7226921be496886e916f1b4c34c410d829a053c08688b7033d46763e38568a33700ec03847978f161e5c387519984a2430a8a7c175229d44e648e89251296243443488552271465e8c1807ca32b145c8c9c5c923231254213518f8efe4636324918ba11a01fa8c4c649230f459c481518585e20bbc0125183a11a19228c0c90d124a19228bfc5850b263d3a860c02904b243028bec121038a01c412382c4a2f720c4345882aa2f324344565177835a159a8bad17522ee15e42c29066a2ef45d4827857120ad45d62bd85910b0e411a8b9c01b010d45c602284a5084501ee039802f00f545be0d481ab066545b601d8424a2d700bc0409169a11a191a8b3c90d124945960238426a2c70d640a1516188c6159a341c68308c9457e08c84b8a20b1cfc1eb91048fab1cfc3ea515d818200928adc2eb01de0d3c187437385da0dca8accd9308a23f9a8abc4a10e1d45560f7908a8ea31cf43a851538b3a14d28a8c5c9085123964728460a29f0c141d8514d90ae2334478437387aa0dca423c941108d452e1a98070a23344644ac5149929a247a8a3c5eb08751d3e1ae874ea28b03c4211436b85ca0daa3a9c73d0ea5450e467914192b625623a6c73d06b61d3289fc329082d44f60ee8414a27702dc0a5513980f600140a5513788a23fd289ac14b2267423c4265131890e12ea897c647225b172421248d791ae23644ab512b929222d2894c0d105f523064ad88c0a24f08ec2fb51258e7a1d32891c6c70d7a1ac482f51218e7a1d3a88fc3cf082d428639e90a0a23b1c143d5510f87b61a5a867c729221d22de18a90cf10ed20fe41f88b685f70b8c17d511b8e7e1d7c3e8511992b6250a88bc8d3128f25244a351158e521eaa189c2eb0625444e3af87a8a2230bac1a5830ea21f196c3d44945a20e2512886c1c92217213c49bc94d10fd219e4a48866923724dc48d49398e7a1c9c1a8874c9083210449c86eea21316ec2fb510792a622ca882c76b0fa922e642088b90629245e4ad8916926b24dc49a51038e0e0cca880c73106210c36175830c86230bac188436985ca0da287fc62d0c9143f63af87d2a1f7275c26b89caa1f3045c0a050f783ea091242fc92d10bd1ec627f815886170bac18547ad8f621bcc3d650f585da1d941bc50f38e86045c24384b8a1e31cf439189f0a1df1ca43d790ed8e06177a875c2ed06e543a639e90e8a1971cac3d7509587760fec18a9095119d2b4639e90ca88331d0411f85c30be905163798705095504f60a2831d0279105620c831908292b365688ac90fce2b32874c35b0e4a1d42873cb77174e1ffc5d550e596f62ee43f18bbaa1c705dc2528530a1c303040ac50df961e1fa459850dd86b209b286dc35304da43661938410a1af0d5c3a950d595b21cf44dd90cd15b1434e0208424854b0a9418a90d1914a433e4a488bca1931cf41ad875284df045c0a1426984d20c6c13749f186b61d42260d0c913e227dc26089fea19b0d743a950cb86ba1d42864c9eb13e613144f649eb8996135c4f550c7848616ec2fa50c58e461d2a861c031218301f485fc2c1217b213c4a688a8a17701dc13a50b99296226285bc07f216b1454859c853216324b448050af8c6a42bc00e81fb0bee176c34a84290cc61da439584890e1d42be11f823d0d2d42b6394870e907720ec45050ab8c6a1192448c90d112142a6280870ea14f1b3431a86649137253444d50a58a0a1192845c031211601f6039807ca14718bc1508274a1430d6c3a7c7210e9d427e1aa8416a13b222c4a68844a1371a9c32350998c5a191a84bc315116242564ad88b8a127049c0e450919132252c426508f929621a2846c925121a2152845c20721132144446c941111903b62e6864681c303840768024843b084410e8024a10f014421d508586aa078c0a15083a1062edc30a8ae6a10717f43018ae8a10308ec2fa507f83b6064283ec11709712e6639c873b173141ee10682170049) (q (ReplayFast.packedGroup 6 0x213c4a6887f009a44e28ecc8050ef211ac3b982b5016201348ec91f509f230547288e4f0b3647143e385350a5e06d40db856523e6061a8fac3eb245e321a8ecd1d91c0e321c426894b23e948e61148303066548de20a9231852a28da8e7c2b50162013422c92311c8a3cd4810807f07d62154427890d129a22b443f82c3053602440c991cea463013422c84691e7248c47245235a466409c2389020a46711ac2349036a4630fac03f922f90aa213c486894d115a21fc161829b227344e4048522d8d1648ae14a8b14a4530b0c1508fb2a44f02dc06a511389f247148898568a44b168c8ce52238f9e15a2910c45908ae34146db918f1b61487e3e38698a43b1b4490dc2951481485e2928464a42b1c843d752138eca0dd2908c5890a29483e0908064a41b15f409781d0a4170d8c1c4489990d2226489d91bb1d2548263428464a40b0d5420751e386c646ec1c488991296231a8e9c5750a2946ee22c845723c522d685c891c900b22d404a8804a3733abc2388ea8a277116422a913aa36705341b18fb2900b22d4402809b0146409472291d51b5d462e909814c916b20148c591b9100a462c45a91b32376064c04c91d2a3db3bac3688eeca3a70fac22b9021204a192448f894d10fe473e2be81cca37746cc1f588052316026490c8457204a192448f8923242225344968ee11152232416182c5071a0e2414d8247049e0bcc1b080911f06007c00c802102ae021411151b3900a482c8c5c8052316400471b8ff923aa027c6cf518b900a474c45a918b07d6473c0c991ed013e46cc4a6887f1152071c0e682c5240a15f48dd520582420fac22c8923124a24b448688c910aa0e3403f82f31c9237e46828577049e049c7238e171bd6010c060816b01f9474e22c8457204a463472251cf88ae473c4a688a905860b1414d80910032008402691d3048e0ad422c8923124a24b448688c910aa01fc682824f23a2385a8f6d18b116a115c9028193241239348f68648a40b0fac22b91ed23a719248e951ed88b22494486885500fe39240cc91fca3033b8475391c9203d22d68c08805116a46e604c8ff8916b460422b920d032606d445a83eb237248147748649123e253443f91eca373201422b921508b2115448e894b10d2483c0a64ec7892a145a45ad20d0326116422a91b91d8e22d448e520da30248341f5880508ae485c90a891f1246253449688a911920b0c1c4829b06c2024404c801f1dc214140af5219812602646d7521788ae484490ac64901324092909c3631f754846491892d11920e24907c36301323eca906d181100a482e04c8f34a303116422b91812002463471b5181900a115c8c583eb2302064c9048e451c9a192448f894d10fe071c097809f1a0948268c583eb100a116422b807f10aa213c486894d124a21fc32481c7204a04bc8fdc09f1b6d46068c583eb08ae473c8fd894d11520b0c14d8091003e46046fc8e4d0a0a057c324836112460e24903c92d119146068e7894d11520b0c14d8091009a116422b807f240e21548c08db6a3f7116422b91cf129a22a48c583eb05860a6c048804d23f634148c68db6a3f7115c9038e4d0c92248c49688c923f60e22903d1d523a5462e22c91b92316381a8f5c8cd10ad46de2ce84f921c544e60c991b6990f116403f4805900a064c234845908aa321c0d681a323763b9404a91391c913b761b18fb6990f20140c9846908ae47ac7fe90011e5206d40db86491dba321c6cf91c7012638da8e3c45908aa44e2643c4570c92248c4968901123e253443f891d129621a48ea8e37190e11ac80184691ffa116422a814b016e3a848e38ffb23f240142cb83f5039947e63e384f90302166c29891f30ac947ae234845923d646ec492890d10aa47e46d9809300fe39228fcd1eb08d23ce48dd83eb123e253443f8805032647b609781c6910724b444151eb889a20140c981b523f247b48f55205812634ea901c8a9058547b622b91ed0c92024c6db5201913247fe4a588a6a3db0fac8f651eb87d620140c9845908ae47ac6fc918d1dd147ae22c845723fa1924726807f23d6213a8fec45908aa247489c894b10d205348fdc3631c3947e6402819308b211548dc8d531d8e024c89c8e06a3ef253447e51f186c63ed245ac94b10d247c2375c8bd116a0c5437582fca3eb21a40c9845908aa3b1c8f8d1f1029947ce24f84baa3e30d8c78651ef803200848e851ed923e47ae4a6887f236f164c0e6480588d620142348457236e3ff48029001200619248e289231ff624b448091c71e52026c6cf91d5012a38da8e3c45523d546de235880508d2116422b91b70136471c6db91db1b62463c04a8d04a3bf014c25d51c788d611a440291b723be02548e351e98ad614048f2c7430975471e8f28e4d205e11d48e351e588ae115432491d51246391c496890123c9477e04a91df23d2471481a91d51c9147a682191d51ca1477e82091d51c9d46de235880508d2115c22a91df00f2024c22691b71b6e476c32491e91b6147ae2c68514a3d316348f3c923216214528f2c4750a29478e1b18276a3c313e42b451df88e60ad48ec83eb239e253445482c305364776048804d0161473e22b891f0c92473a8edcdb31b7236ec8e2c4f90f8e47128ecc46908d6116422b8f411e723cfc8d187c71e6e475e27c91c58b3615a28dbce070126) (ReplayFast.packedGroup 6 0x394672784bf206a11c48208e4d194632940bd88050ee63b9427f8ee91ca2116422a8199233e45c47564ee5a31614ba76ec4a3093a3ef2728c0a31e79393e25f817b100a11643bc8e4f0b4e16947a08e5120720fac03f884f129a21fc906809f1b75393e4028779097e05ec15a845908ae115405191bf07d6393c3368edd09fe3b9436891ed1ca240e40cc919f23fa47d47584ee5900a1dcc0bd84bf0ef2028c8df82b507d6393c76e809f1dca243442a8885190e39249068d049dcb13fc15a8457124a191c2e48ee50a46486a772c539085201140c34edd8ee614d429784a50946061c14a8edd0da2105481c857d161d3b7658a8b2b013e444409e8b0113aa0e0c0e08b0b02a22a72727c7730ef2028c8df83eb08b2115c7c384ff1c9e11c47248ee500fe2154426890d1296249443486471dba17248dc8eeb894a46ca727c45908ae115472790371dd606648cf91c7237247d632384a5008a45427c3c45908ae14bc25291b923ea11c4724903322d617242e68f8723ff011c21251f588b2393c81b807f0afa47c609491df90a6220c0e851bf9e723d042388f3f237b1b4423f51b3808a10a28c5c4a3230312748ed4a9fa356159c25d8119153d3e3609480d69d5320b44138357081d32b62b28743023612ea54fd1ab0ace15a425d87c5064a047438784650b8a009254dc02f005634124f1c94110b927764ee838313c512fe0bd8099097d286e11c82b2897f05ec05188050ee605ec2cc84f90a5e116425f8f3d1c9a0fac03f8855109e24344a688ad10fe0b0c14d8a1b0326071c27191389437329427c85990ace024424391de897f20143b9817b0b3213e42978535097e06d42528186897f20143bc817b0b321dcc27c852f056a116422b85670ad212fc1f5809f143639446dd807f10aa243449288ad0c8e0b0c16285c90536091c127809123b23e3250dc4f923560ad48e281cf8f96073a440c091003e057c29ec2ed06e9073e24381ce897f166427c8567090e15a48d58f41238a1f2c0e7c4bb065a014c159809082f720143b98ea9110240948d1877f0ef240a40bd80950ee63cd41f584bf032614f40b784ff0a6a15bc90c812f039e221448688ad058a0964811453d83263cd41f5845908aa3b840498daf142e3a9c0c0853d2479285e093913b1133071c40ac8690a7f252c43e44bf9e6a48d40498daf097e051c0b784ff230205640658127003e04f404884650d0a269a25fd0211e6a0fac91a8c9b08b2115477081991132024402984bf0a7b15bc89c887f129a21ac8d944bf8a7e021429a8a1d09f614f425f8a1a8a7f2a6454d8a9d0a7e205454f48999dc20ac444c81811f6643ac1b18a1682f740a42cd84f90a6a05ec79a83eb0a5e1254656816f1dc2060475380b702f63cd40498daf024e00ac06b885d128222ac9144cada052166c27c853502de05ec81391c5032606dc65651539e7a1dfc79b4881900a22047548093237a1dfc2268db091033aa404a88809dc713e48a948819d52220423480931dc5221e46688869dc711346d9488188d63aa4402877308b211544408193036a06dc65687791e7a3ba42cb913910fe2534435918a995b13e477191311e8232ac6568eed07d646fc75881810a6e129c24f91db9f7a11928dfd13b10d2252c43e81c7024e024c6dd513189f2166c3e3852f0aca41163a191309f7b18f431d870e91330a6c16191ff11313b8e27c90451e7e3bac2cd83eb0a6a0604757913b10d2252c43e81c7024e024c6dc4881900a1dcc75488810ef246fa440c4f9056a22048e284151e820fac771816f02b229ac00f84650d0a0242771ccab1dda119431e8fbd06f20d8c583808514b5220623584690126476c27c90451e7e166c1f585350a5e06040b784951d5e3bac09380b70056035c42e8941110211d40e84ea9900a116422b8ea923e6468c771809b244247c48c7844f207547c6227902ca39f06b491251a3a04a1dfc80f4ee3900a3aa48f982b508b211548d183eb190e2154426884f121a252c4a688ad10d221fc161829b239e47740c981b52272163477191f1029947ce726877f1c8d468e22c845723463cda89cc3eb03993aa6402913923e63aa48128e450ef240a42d4877308ae48bc27f8ee1190e2154426890d1296249445688a110d2191c8fa85c92476064c89d923f1d4d48ee0488019084948be3b9845908aa14d4297817702ca125491d4ea98ee611642348e49206a1de481c85a9245e13fc772807f109a252c4348edd1d5248fe0bb923d894a14e276ec45908aa02dc76e814ea45f1dcc22c84550a6a14bc0bb8165092a01fc754922f1dc947ce3b9845908aa13e42ce85350a5e05dc0b2849523e6391491dcea724763b828f9c46b08b211548f987791c9a3ab4774923b80fe48be01780b7109a21444a5894110d2217491751f3835a026c27c853b08b211548f991db00fe00a4426885112962504434885d247a4714758923b1dd948f622c84551d5e3bac91dc0b7245f053c1c180dca3eb116422b829b05863ecc1c08276a3b3006401091d8a3e739449128e4ea3b30a541135139a39e20143b982b509f244e48128e451e6a1de464383eb20522154427859b121a253429a88ad10fe0b0c162829b048e3cd4058804d0122064c0da81c7030e048401b8070a2730ad48ec80b11e7a0fac7268c8710aa243445682c30536))) (q (ReplayFast.packedGroup 6 0x12ea531cef723923aea219c17b101a334c7fd82b5082a454c1f584f908de119c8c1919f032606d42ac8b6d14d6298c23284330d0229a25b6c56f08ce06042958f7d0ef22df45b6846508661a045bc4f7d9d7a3df477c519f87d613e415a8415012646ac8cf8a6b08ca46d4342863d0ada024402984bb0dee121c3d48536a33f0fac0c0813d233e1de48e1519f9b8e04bc04289c8a2a7119c049913b888e35527fdc17b101a334c2cd8ffa9efb44ec094853f90d214fc0e54cd38ade454c2cd8467056a467c1f58cd31cb23df46434cd388ce11bc2b791530b36467c1f584f9056a115c8f88193036a334c3bc8649123e253443f9138a3e310548ee9183052a482458a5183a0c61b943bc8a6b0a562df28a9c46d08ce0ad47a283eb22a63df642a884f121a2534456887f0586073466cc29b03264772406c17b101a460c15a841508da119c22b8cd920ae414c7a2877907da192448e891f1246252c4a6892d10d222a44648f7d032611b4237846720aa116422a8389071a0bcc8f884ff1de244ec0a58eb5016600f40c081050a4229ba8f8c361197a32e47e083631de205bc537815d0a621194063872b1f793df61c4838d05e63df266cd183056a10542338cd91e920fac23384f908b211549108193036a3bd48f88773241648a61c4814d211e231a905c3631f8947c6233846f20be33246628ee4a37f1a442324cd989f2460c15a841508ae482c1f58cd90c92247448f892312962534496886910fe23249148193036a119c1f582b5237e1b948f8818114de14c4232872b0c7a1ea2914c2b5244315a48da91be99b311bc23387730ef23364831920d99aa3b92905d18308ce115c7a6877907da192448f894d1152024c6aa82c504b23d1a8c1d20b08da119c22b905720a61de48c19152a41711bc23382b509f2467c1f58cd71d43330c6638e59190e215448688ad05860a6c8ee8193036a401477a4cd787d611bc23384572416064c0da8cd30ef2192448e891f124624944a5894d125a243443488a91192215464382c50586306c6fd82e5846211bc22c845507120e3417283390782052c1b180bb1d41334e72e8cd719a6401477c520b87d60ad4237846708ae47742b4829b24161de4324891f129a480a905c415245a418a8cfc4571e923d34704877921a31924492890d10aa321a406c17b08de11b4233880d198633248298cc720be3d248e283eb032606d40db8ef5200a39648fc84bf1d721dcc89d886912963f14463920aa00b0fac22c8455190e2154426884f121a252c4a688ad10d221fc16182c5029605340e38231078202ec1b183451d430c5486882a6901b05ec7509005101a3fea7bec3eb012636fc16182c50536091c12780911f22007c00c8021044602143d88fc106c63bc2406c4570c92248c49688c9123e2534454887f123a252c434846f08ce13e47be919f101a1f1c8e28565032606d40db874323f247c61f580930712071c8f88e79024e34f28f8d13b06c63a52406c3eb08b2115416280931b8a093c7cb803f101a064c0da8ef7142e052c1c681c71d7602cc1798121030203f2406d1d7101a203c8dfcb15010a29aa8cfc46f08ce31147a591c5032606d40db8ec923f244ec73f500588ae3a843248925121a21540bd900522a711b42338c871ca940160bd84571d421924492890d10aa3ff448e894b10d2119c22c8455238a064c0da8c871bf605341b18e1ea007116422a8c871bf644ec0a5838d038e37b405982f3024204027fec46f08ce321c72d4ea19d421dcc0bd8f7d1ff7119c23680931b7e11248284f878b92191a7bec46f08ce13e425f85350a5e3d2c0c0816f07d63aec77b84f908de119c0498dc5142e064c794c0410946127454f4ea182f61dcc237846d08ce0ad422c845708aa3a8482a8e55197232f47a283eb190e21544868925115a191c16185c9053647740c990510b9a3e44772804709fe10a477884a5233e3ad2750c4bf1cb60ad47a583eb190e2154427890d129a22b443f82c3053647740c981c709c6073271bc7c71f0d20161b18fc682f705ec051915282f7454c0bd9001100a3fec75080991c6d3a8622b8f2908b201fc42a890d124a191c42b88cd120a172422a8fff0b9a3df40238429092a16242894805a2a602640bd91531e5238dc402856f0b4a40141fa91711d4247c403d480582f63ca440287732002454c8df8ffd056a400c802841507ea160c5878299013e3ffc6cf82591592085c10c8424a00711c48de9002a3fb06648fdc57d23eb04bc0e451bf813246fa8f9c1290056035a8dfc59909f214bc794845908ae38dc03f8855109e24344a6892510fe191c8df900507ea129475091ed8b2a473609481d0a37f166427c852f0a6a1294251849d1ffe061c2e681b51efa011c54f51b98a26462e8fb88e8a2a705ec7fc844b1ffd44c60da91cca06f247c4a688e89f0f20b44138357081e06e4158856908c61a62728c295161d12fe8e281b7226105ee0bd8099097d216e4a6885a897f201425f817b1ca240ec8f98459014601fc8a9885522f20fac1628259013e48827a0c1b50319394640284bf0efe47cc0bd8e5101463cda728c45707d6321c42a890d124a22b432382c50b9240b412c916d2441393e194840e897f12fc04c817a897f12fc0bd84591c9e393481a8e510b4e3cf41f5807f109e253443f920d23f5) (q (ReplayFast.packedGroup 6 0x1dcc2978779013e46ac2b4817b08de0ad409281cf1bc90496086859909f2159c3b9852f0ef215a40bd846f056a116422b807f10aa243449288ad0c8e17240928f6b07d60b0c162829b048e093c04891d91f51049627c91ab056a073a086c17b021a0494233809b08650436092809502190f8e2d187c723d2473a086c12502f611b4233810d032606b40d18ef11caa116422a807f109a252c434814d06c63f0213ac8cd115d0436092809b02f6119c13a846d08b2115c0868d071b7e370c1f1918f1b790f8e04d845908ae47146e383c18ef24632086c10d02f6119c092846d07820f8c8238e5520a61dfc8ea43e382f6049408683c108ce0ad422c83e91cb201fc42a890d115a232c16182c50536091c12780911f2a006401083e323a10fa60bd8125021a0f042338275056a115c299846708b2115c22a87790efe394c827807f239e21544268505121a252c7779003114221a40a78fbf002209e21e0c46708da11641f48e5500fe215448688ad07810fa62338275056a11642ce84f9238a46ac1f48cc51cb201fc42a890d115a232c16182c50536091c12780911f2a006401088a523a10fa623382b508ae0fa4299d1d50c92247c491894d125a22a446482c3058a0a6c123824f012247bc70c43e988ce1dcc3bc920c821b049404d817b08ce09d422c8457021a0fa46838dbd231e370a1f4c17b024a09d4233809b021a0f8c1f4817b08ce47542248e5687c7119c1f1877f07d3112482c43e388ce32ca086c3ed08da119c0868dbf238a371a086c3e307d20fb41f0846d08ce11644598e5520a6415c8ea80290b5201fc3b98381109a213c428894b129a2504434884510ba0434778816509fe14cc3d881eb092a02cc060812101ae3ad2086c46708da32ec65b804b037a116422a810d029e092c05b80650dd63ad2459c3ed08ce167427c91c52356418472e8cd523aa22963b98ee484eb115c233846f20be396c2369055035a026c6e2802900fa215448689250c8e1724428894110ba213c4a68845109a252c43488ad23aa11648c7904d056a09d416182c50536091c127809123b23e5a406c4870e1d09d6236846f08ce41542ce804b1996333c0de845908aa0f841f4838107c60e1413a810d029e092c05b80651d761bae090817703d509d677b81650f6207ac53180b302420352092c27502f6049437547b9a3ce1922375c467012610ce2238da084eb05ec23381251c724034237900f191211b48048c8d056a116422b845500fe2154426890d1296249443486490c8e1c6413a8193036a3b7c0a5814d017a1d6c3759007031a1ddc80887c7052a291c3dc895d2016254c2e584328dd7115c795845900fe215448689250c921dcc427894d10fe323c64584f9097e40441fa81cd0ade3b92219c93b0ddd09d622b900d124a191c2e488a1115a0ad422c91dd05360b0414a8faf048e09d40f681ef1efe089c01c80b0824b05ec236846708ae10cc4068125208e414c7a2877f0c92247c4a688a907d6024c6df83c1858a09648284339a4160bf622c8455245104960bd81251efa2032172c4471b850496406843302f632bc75081b503260fac233845708aa454c324891d123e248c4a5894d125a21a443f88a9119224041c49003024a145a153cd3d06c635fa092c3eb071a1c7c1c4846f08ce0b0c16281c701a2024c0928bed05ca34f2092c339078208c41718125049e0bf437588b31292254c45288bb054e0c541b18c34a2a70fac22c84550efe3bbc801814d10d2252c4539049058a09640498dbc9d430fac22b91530a0a3a84324891f1246253449688a911920b0c1c4919f85360d848cec091003e057a8a9c09307d6119c22b8ea10c92247c491894d125a22a446491530711460e77c83631f91454e1f5915306c634f416282591de5454e6bf82c504b23f0a801ceef06c63efa750c46701261dfc66bc4471b79334e0108226996711248244caf886605ec233845908ae11547a1877f0c92247448f8923129625344968869108a23244808cb3032606d47648caf029932ce0bd846708de3d2c2198f43101a0ad422a8515196615bc1c483611e1e0d8c764850502b615a43e384150f5a4702659c17b08ce11bc7a583ed1e9a1f1c62284331e86203422a85170a2a12542b785690ad614142808cb3093612ec73f81170232010407f4cb388ce3b241f183e9012635540258c3f188611b422c8455031600f4657838b021a053c179824b016600149078102995f0d8c787480d886605ec236846708b2115c40690471caa463c829480d82f6119c219880d07d611bc15a8ea102f6119c219880d07d611bc22b845519a6064c0da818d195e1dfc324891d123e248c492894b129a24b4486886910fe232448088551d8e400a657ccb3195e394c8028eee99a705ec233846f0866203466983eb08da0ad48ee82b1052a335c8a984150f5a2c643bc877f209d454e3ed87c71ff628dc4128a409ff706340c881470a0a03048d5856d02be0bb41ba87050eaa12ec084831d081e2a6458d83c90e6e1ee40d0891192c621e6488887899af0ad4233846f101a334c8ee829505620fac7fd818d0a0a467466b4ffb946e285451e840f03820d544ca4cd388b2115c826918f1cb5203622c84571e923d0c8c78e08886720347fd85b502f6203466984331efb119c5bcc4470126370a5b6c0c7018a) (ReplayFast.packedGroup 6 0x321c6fd88b31c3d32be22b8855121a24943258c8d8b9245b2578cec91e1e0d8c17e82bb15e132265898125056a313414a859b024a31348e281b503261a7c15a8e370ee61e241bb8c4f0d7e11e47748fbb18a30d8c5844c4f9e6a3b847d983eb1165313662690250d8e410a626c6bd0d7e40a261ac7c7238a023434c4b13824a05ec233846f20be21a635c905a82f705ec812846b208105ee35386bf204d0496092810d02f621a45894b21929a213a589c46d013e3694224901690d3043404c8868919308641344869821a028c5908125021a05ec15a8b13186a381471d8e3f119210543d68e4307ea1ddc43448c98b3e232261ac17b021a04945908c34919348747a088c8986b027c61a809f056a116422b807f10aa24344928649189e167c23e8415189a48ac1fa84471b59313e589845900fe115c42a890d124a192432385c9013e11fc3688c4f0b9a11248ff8d66989f40743bb9012989b3ccc3bb8f2c964305ec0868125013e2c8461acda908924062590c10d013e04945908d0302f6112471e4b21821a05ec092859901462c4c22c845700fe215448689250c9222063b984f90a5e14d42528465030e18f40da856924461a444404b1388de111c04f8daa962313e429849118f7e24440cf4125821a028c0924b0b8ed21f52531c77f0c91259e014825912bb01f485e82c4923f009c21148ad8936035a1f4d0bd05850496086809902f611b40868125115a247c1f583e90ade25747358c87109e253443f81d1013e04bc6ea495d8ade0fac3dc8e5f190e213c4a6887f03a2027c0978dc892771f241588698923f3d3c7ad809908ae11648c78e0c915b0494086817b115a0264236891f088a41c248fc46d0b4a15bc22b893b07d625743bc8649123e24944a6890d12ce21544048c870e8e39a24aec44520e924ee7068f5f0ef247544ae490186aa393c09d48ad821a02641f4437785da0f541bb43e982f60434092846d08de240449d809f14c60fac2368e6b1baa321c42a890d115a0fa48384a63821a027c0bd812508da298c68584491cd1298e086809f02f60494236846f120224ec1f58457190e21544868925115a19243bc847f0da237641f49074927711b47ad8e0d1276257604f8d58927711b48ea8779237a3d7a480cf5d12020264736490187d6321c42a890d115a027c6eb83e920e512fe25f87ae8f73115c22a877f0f7122ce1b182fc914b1c0c31e85f70d3912fe37b84ba824b043404c8124885f22a416243c18b1e1452092c42f0782049408684bf07d6043415a88a5036a063490e9236914b0ad44808415114a11f491548a5856a240420a88b30a0a14ce0c69230897f0ad47a984bf036a063490e84150f5a3da41f6877b14dd12fe7a982b5120210543d68f6907da1dec434442f856a05ec08681250a66229425f841507d613e491583eb056a0a542328681085e2c4a457c2ed06ed12fe0dc83eb056a12fc14a86d10b3248ac90e8b2b081e14b41aa8b2109b22752452c533032604342cc83c1024a0ad40dc81b5036e3b3445784151ed20fb4915893b0ee6229417e48af9d9a313425f86d10f120ddc14a8b0b114b0d8c78b4533821a166427c83c1024a0ad48e28569082a14cc1f582b5114914ce15a8415115e3da21e0c125021a05ec23783c10a6625740c983eb056a06d40c6921d082a1eb453787790efe33847338cdf200a3bf24aec3eb056a027c531859f082a1eb41f582b512ba21a2531c09f119210543d688b30a0a0634537895d8ef21dfc6e8844920d922ce45285688a6714cc086859909f20f041f58125056a115c0da81b711661054915893b0ee61924492890d10aa321c14a8b0f08ca1a0c31e868116361ea48678b130e422c4458b87e70bfe39ca49dc4f90a6a14bc0c3849f0d0647942b248b38b3246f2299c10d0b3213e41e083eb024a0ad48e28569082a22921e0c125021a0ad422b83c11166064c0da818d243a10543d6853314de19241f68ecf238e384a459c2b5013e22cc480c59f119122ce22c84571166355c8c78cfa91931f1c36885690a0a063490d48b3856a10543d6853323aa384c1f68869852a2c62299c7790efe3d5a1e0c125021a0f040c9859908ae06d429988690c922494486885508b2027c03f8cfa90d31dcc3bc84bf013e3582299c45908ae1154299864923aa24746f9894b10d205341b18e008a6713e43b98779097e314429943c18b3213e48e285692356116422b809f116633ec1e08d6091670ad420a853323aa384c457c3ed114b0a543418b148a671dcc3bc8c4f1dc904960bd810d024a026429946eb90d2035c4a588588a67064c0da846f088e14cc04f8d11181230148028d468a67027c6af4125821a026409243e984b20b120e7c3eb05850496086817b08de116404f83e9024a04340bd846f0a66115c22a8649039e248c7088e65125a24049084533813e11bc15a845908ae1dfc7aa8e651b9e0fac03f8855121a2494456864705860b142e4829b048e093c04891d91f3904960868099024910ce27c8f28824b04340bd846f08b2027c09283e99ece39d46f083eb00fe215448688ad058a096483b4125821a027c0bd846f08ae0494324891f129a22a40e78e111a220fac16282591ce1073e22b90d0824b043427c91ab0b3215a42b3817b08de0ad43b987790a5e04940e78e76824b04342cc84f90ace)))) (q (q (ReplayFast.packedGroup 6 0x4422644c73d2199314639e90c4989f1cf486b49f18e7a27c2626c741218d1f4639f87d086f70bb41bd437985da0de23ecc73f0fb11f4e39f87d28e971cf43a547d78e7e1f5a064c2f101910c3e175830e8bef1d042fb45fb8e8217ea2f9c7410be530d63a090808beb1d042fa45f98e8217e20fdc2ef03f52e663a1907c896f1d0c25b44b98e8612e225ec74309791c0638091a696db20648504b178e6a2e62040c073016e44d40404b13866604dc18180fc95e3011c2518a178bba10a225fc4fd097d256624a8422925f3684228900a90bb250442e80d692230aa487b48fd921a24ba459cfaf114301cc316916a90af1ed433e484f89f216748bb41ff83fe0352402c043044d14ce313867c89771114805422d8efe1452092c12f0b120742041c083045a403409286b9201508b609284670d7e4002112c22d003a089222cc4890a150dde0d8833281070494041837708b212ea25fc4fb0e1d12ee092808306ee409435c902288f3001c23bc00d00c9116623690530d724142216d23508da11bc82a437788ce11a435f903486eb13e42ce91bf0ad10ce68c3864a85fb20ec438417b85360afa041c125056a020c17e8095013605ec3d68c4d08ce10b425d8339052a29140ee8b188673119c25d845908aa0af41f68e5d1b8e01fc014804b10ae213c466894d120a211428a851709b201920bdc2fd013602540d681bd010614ec092869f056a1f6c2d1837502f611bc19c87c7244a118c2828503052a24ec875837703ba078c50a8a47132a28d408583c30e6e24421bbc82d242a20ba0bdc1ad0d3e11640bd8e4523461f1c912807f0a0a11dc42a8fb31dc20aec48688a123750dd617e85a3012a06b4092869f056a119c35f847902f648942318505052a3eec49d90eb18a23ba217ec083024a0ad41bb8c4d08ce11bc58982fd07d610b425d84150f5a2c641ba808514dd12ee3bd877f20c110b682586bd209d0dd620a80b106ea06d42994375809a10548ee82b1052a28dc0c681910a0a00dc060802502be0bbc1ba87cd0b6e15a21bbc8050f8e12ec2b7837708ce020c22a842d0126256457888fd032606d445984bf039a249428a48b39e1e22cc76448fd95e2119c47e8b1690d7253443548fd88ce115425f8515120623f4486894d119621fc1c481d1142e0d8415381290a0a057c0608d22962f11546228f430a2a240c48688cb07120d8478783631d9214140af8b6d0ad92bc623383eb2275256623384bf0efe0b9225fc46719ad10b625d837701060ad425f8559036a063414a842d147512fe25d856f06ee119c40287c708de1f6c041853b024a0ad48ee82b1052a12fc4ac83eb1ff629144108a3692b3116422a8f43216e382225fc2b5052a1f6c29d84bf07d63fec50a8a47146e1cdc1e487bf1046103c4ac8a43066a0d4c4ad8713143e250c30f8748897f3d243bf8f42897720143e38083024a1a7c15a8e37097606dc04686990d36118c31e8741097e159225dc1250106201415a869f1c6e1f1c2b4856b08c61404281874312761ebc390882f081e0c7425d4a9f86a6103a402c37708de119c041904d1e96417c3bf83eb100a024c6e28a1788aa162450b493783a2249649b88fc900b11bc233905f0efe0ad422b845501623ff442a8857121a233401d8925120a10ce8ca864a86ef020c092869f08aa05ec3e383771e6a468c80f83eb0866486423b88050ad215bc50bc51511fa04bc4a6888190fe0742402c193036a313a23bc4630a0a1a64770829b23c63eca219cf3508aa39146438857119a2414908437788ee0492041c12509f2020c0d6859d235615a41bb8c4d08ce11bc17e8805198a10ca402c125189a119c23782fd09f215a48d586bd19aa10ce772846522261a44395872901220064214437789f2020c04d8125239e05ec233833988de111c6e24083824a0ce40418c4d08ce024c7be86bd088e371a17ed12320c5020e19c809309f2049434f82b50b3610cc3e391c51c6e30d42b28193036a06dc044808d0ee61e543c4874323f20ddc402846711020fac04182fd186634f473c8fbd024e121c09e89c9139e207487d42fd87d60bf41538363142e3a52041c743010602142988487230a3ef2440c74318822bc47de8085090e14c2402c125189e1afc79e8ee91b6e3ab41f58a1688670ce4092817b08ce11bc7a583eb0126371421987731102064c0da8ef7100a0bf2440c7951e96166c8eb880f110228dc54c8b0f0302070409e89c8910313e42cd8567010602142988487153d10ce23784670b3613e42978535030205bc75d8ef7142e064c2194339824a3224233833916260fac15a841508b222042b78b170d7a396403f8855109e24344a688a110fe44e40e881930252477475c829b052a3f1451b91bb02d63bd258bc3eb056a105422c8e5d00fe2154427890d129a228443f913903a2064c09491dd1d7a0a6c14a8fc9146e46ec0b58ef896273d2435e8f4c91030ad419c841516263224233812511023d2483083eb195e1fac3fb87fd052a2c6458d8b170f9a1c843d44caf87d60ad47284881856a0ce45898c8908ce13e409284590d7a39747a6807f07d6215448688cb11020e248c18465036a15a434891dc86732c4c6448467024a1a7c15a859b238a38dc0c981b5011a1dcc3c48377052a2bc465783eb06723bd2657c467056a02c457883eb195e) (q (ReplayFast.packedGroup 6 0x16ec52187230bbd323e8b88c8b9c72083c01891d71d4638e425d892f009a322c647803b0876108c8b685bb094612742e4809d097e1c3c7e784650c4a18e47de900d201e48a63538912a13700dc2528eeb01fe041439881390619402e25b84af1649402608d84bc9f5f189c84d4f7f813a24ba72fc4f1242615dc8478e5e9c87218c28948b38e52177a107c4bb125e01347bf88b3013a3f3c71c820f01823ebc01c802503da3fe421c807f10aa20ec8059167206a403431686b92176191c14d8e4323ba12840da81b1097122ce71c8ea3005e475c4978f7f1c7200bc10788b315e248f424e916d10aa459c914420f9c72083c429807e841f49448038ff91e564024497820f0b1204d409c81211dbe13c402684bb0876323c6458f7f110642c40e4851303261254048824322ca0ccc1588c4c841f3b7c928900709e238e47fc818d125e3dfc804809d1f9e00e40268071048e402c10780b324a63da480652538d7201fc42a884d22f2423c1608cd9029549468b89008a49f11c445d50099c723a8c0178f7f00f640248eb486390c62412926c50907a614f2925c2af05620cca924c49f2269491e0db81b9066548a66458c8f19be402c284922908c922ce7b4900d1c7224bc04e8fcf22ca172480586b91165491624791e49ebb15dc7ae5243856e2aca8ebce39200e3fe4795807d10a642c4441885113c61624751849b0252144c0e484eb09e2064c8eb8edea483002c06b523d80fa38e2804c85113c621348478edf125e2bc401c8ff91e563a8c0c38129016e484c06b9009092a13e42988537085211942cd87610bb61ea291dc16b0182057291bc7050a7948d6232815d0eda14f2919c4f90a5d48be0c98090a45b030c915c4b3092548a631285db201a17246458c8f1f7a403c910c6a10c8d48764a78780a43306644a45215863206ea909c19909e6052a0ffc1ff1065484631790baa41f014c02a8332a41b011c284850719be10a21bbc1b306ed482e13f8224a41301447fc8f2b0b12322c647803b22da108c2eb84951d5a144c80484eb087212cc8fcd13508c947c6494815ea3df24a42b651e9902a07228f3c9590a25475e7fc8f2b200e06448eb8ea2a3c718b413c909100fd47663e385b6a3af05648e8c0b31f1b126c7c651c780b60cca8e1c0b701ad47061ea853ca36b02cc0af51a78f3e129c29b51a38c6a42928cac53702ba46361ea88d89efb176c7be51838bb63baa8bbc5750a2103360f78203019a20d28b5c28b007e021a8afc07d22a7217c429420f81fa083c012513b869a0c3289ac639224f18dc387510981fa03fc399830ca1fb1cc418940db804602cc11182f301b543de039862f2362435e8f588e4a1a312fc387863908c9433e0228424a19b22fc48450c78cca19a43cc86e6a18b030c24948058046089a083c805061d0406083801b020118ce3198276a16f068c04850a38a0e1c3a840c79f097e119271fc1a31c7d41f61e988d89efb18d413f8f7ca0e720ec4305043964201f27fcc09b125d12ee25d8ff8a0831e6433150358bb645b2809c03103de01f4802d0910e91400e1a68733061d400602385db08513ff60e980909ff70f5c3b587d89f7716ec2fa491b90161eaa18ac91b06293da60238f689f53121c25c4f9d8c6a3df636786649ed721bc2304f698bb610927aec4ed0a253ab62768eac9eb747ac03e4f41909a01f279ec5d70cd21cac2144f338e561eaa796c03d02093ca63e385649dfb459c41c4ee9816e052a767c7730c953b360f790ba9d5b15c42894ea1884639de39785de9cdb01440124e6b8eee1af4324483d8c5a07bc41e88e49ccf17248694e519ca242ea72fc8fb0a25394645188e49c8717242e691651efd38fe0b090e09c77213403f4e37855614f2709c0571c1b0a6c0484e0583ea00926f9c4f1029936863248ce188be145266fc5d50bba1c3a66bc50524492c4e39185bb0bbd27ae3e3882c92d7126c289496980862c4a4a6d08f09e225340a5495b90ca257a4a9c4950a25254684784f1029e253600988ba929702dc0a7494989e602024a0c133026e0cca49fc057012124f627d84fd0baa1c3a496c56912531dac1eb853c922b16748f048a58df62292489c07322d502060178080921b13944f5427380ee09ca13cc07704f1179e39c85e68bd31ce42f4427b80ee09ea13bc07704ed1d2603b90a28e6b1cd43a447bd8e6e1ef23dfc7370f7d1f0639b87c08f771cdc3dd414980ea05220a7c075029d053603a814c829701d40a542f785c60bda17cc2e305f101fe039807e91b30bb4909442d885a119c919487b91b221ea46ec94911b921964a48864919b252448a483d919a20f2451c8cd1145224e466889290e723344394863919a218a45fc94d117d222e4a6888a920f254c4a848f992a6244a461c953118513de4ad84f691ef24344b548cb921a232a242c92d09090446496811091e724b44b44835928220d2471c94111ed22ee4a588ba9067252c41948e1929624a246fc94b120d1bbe49f86ee91bb24f437744f791f213da242c8f309091186470846091b7237c23048bf91ba118245ec8e308c122ee46d8460862b22fc18a4865917a0c5241bc8bb062904464328110802f20dc00b483d907a005a41cc839002d20d641a8016906720cc00b474f8e7a1d3a667c741224d332e247915e99671cfc87e4caf8e82) (ReplayFast.packedGroup 6 0xfac09253ab850e021a9d4c81525f14e9e31792dc86b30d6413240cd80ee0332185c34f06154e9602b811b08714e8e09481c8a34b00e48d2467f80ae23bc33f88fd08be19da4a8c07506c618bc4a853a1824207429cfd18b0a29334e00c8cd2a73b008420c843aa73719ec498c8a312610eee2dd85f2854b0eec15250bfa17e01fa9ccc4f10101116e22d801308ba4e541b1939790e220ec13c539586c6053a9c9c34d06154e461828222a71f05a4898538d817e04d4081538ba16601fa2ecc5d90ba61c3a9c4d2f500f519fe47788e711fa237c2a68547032612b4048843d0536178433f538783b202429c2c573270711a423d53818efe189c8cb537f846a179a4b4c043060a08a401182ef03ea25a22f3c5b90bcd4df61d087aca28f015c8a3537b88d61a9423d486f844e08940fb83070e1d118603a862d06c6118445e886f1076053c00892f0a6f30fac16253778aee13b411653758d7e18b423d90370c8d4dce23186510a6d4dc61fa934ea6df17442eb84bf0a5d4db63d28186a6d7121c9b4c11b09714d9e0f79208a6cb14547adcf5b12094d8e28284b30927031c24953618b3e1b5c23f52ffa5fe01f29afc72b09554d763cd866aa6b713e42cd9280a6b34bfc03f51c780b2471a9abd357065a43729abc06f06b204ea9aac1b502bd2d9e5b384db09aa2dca5b5c36314b92d9e5b384e116d54d4e0208428a6a32cb426f8b1ea69f16540e8534d824e265e17a8996a697015c21c5349822e47929a3c3290632050a9a2c2d508294d0e0118228a68300ec214533f933629440688a60a67b149c99dc72b0f4d4ce61ee87d6a66f061404340f588764792072c0f501ca0092260c4b909814cc666f9164a4b728d4519837f146d2c3605b802f13ee053a581c2ed05d64cc257dcafb16322c0c1bf8b0c95f72bec583838315f92bee1c0838515f520fe03b925a822b03dc41f4113822a044c0124f2d85d60bc4796533582fa4cce3ce8538a66305f4203879d07614cbe2258fd6a65b094417a820aa6571b2c9665329823200925cbc5eb087927de437885300f920fe39983108993132441f89f309c227da41fc4e709c62e5a264c4c9099e13444ff46ef907e1bba84ac2b704624252993c3170ea135ce12c82511ae54c964ec89d50c862742991c4630d96198a803c717200d255e41f89569267251c49953219182253a98fc6070c3a1884573531d88c64c6e3a0873f0d294c6602c843a971b22a45c4cb2100f52e1e02180fc921b02fc07e44cd888a112c2288dae898313044868b87099a131c5c64b87971213645cb490d89be24342698b86a4db010c08080ff05d649b298bd317263218843098ae2a6334c5c574861b17654c5e30e86230c2e2b8298ac07f10aa214c858851322ce4c4e24a9150a623126c980530f8c4e11ac45d530d8d7e11ea8a8d1510c8d22de3e388b6a61711346b8454f832612b42a753098d4e1922983c175080e07aa982c4e301ad4c0e278814aa60301ec97fd0b30a254bf60288438917f13b423488bea4a301dc92852fb82ca1ec297cc4f11dd14bde24d8eaca5eb453423d52f382720c0407e52f18c5a09e2977c2350c06096a976c7d70fa20c643799124a5d71a24974c2430be94b9e282815aa5cb00948c2823d06654b8e3b0876308c94b861ae8142878f0f1c3dd52df8032008411552dd854209da878d0f121d2109a93cc0310b9a49e296dc75d06d54b663ab87baa5af3d847b287771ea14b563f192d3877e0fe2968c3bd07f14b3e34187d2a59b18d433352cb8ebe1f528e9c4ed23a54b2627c8464a58f00c403e52c58d9e1a5a961c7c70d35225e4618896a5830f743ec52bf8926449a95ec7730a5d4aee1b08276a57314c429c84eb0ee64ade45d891d0c914ad68b0856507ba1f4a959c6350cc546568ca8158a56313e42b352af88c61992956c16509fe14c2955c4630a614aa639a911707ed4a9e2cd8f28a54b02cc3d852a3807a060404352a18952455a94fc4ff02b94a762788512a5372c8403f5299a162144294bc161034e4382893c66b0cca1d84893529586322362949cead09da24ba948c7090c7d4a3e31c8637251b128c24e870ea51704ac06b528989e222ec4735287816e13c441e52858d6e4a0e31685cd0c8e49f4449c893124d4a063cc852ea417176c905527f91b2057a93ec1ef040d49ee01492798c8e423403e5277835a15a293ac5bb087549ce8bc82c4a34b04e48d252718b3614d2937c6350d3149b605f8332a4d70a6c13b522f853648ba934d0cd0a91499e2578548a4cb0094073822aa4c7002c03252618b761c3a92fc24f136949762818501191d496e316864724b3459c45e5257847a07ea92ac50308c9494e31688baa43b210490e52518c5a22fa91ec5bb047e08540fd52098c5a42ea8ebc15d231a0562807c011217540363bb858f0a31401e19e87349ff30cb415949ad8f6a26b27e7c5350a621cac3b0870e8ed702dc90943d78ed60f5c3e94f7f83260722795c48709553b7e0a2863e9d4714242838c8f8ba2175c3874c8b816e22b2497d0b108c112ee8a48fae841f083c049892e841f083c25d892f191600dc0fe804d0876323c06080251c7308fc2e181fa991f24bc02684bb087638e46479007041e00c47fc8f2b1efe01f442990b1191600dc0fe8edf031a13c42c492090a260a6424a842709b6))) (q (ReplayFast.packedGroup 6 0x493aa92c3eb2a2d530e15094c2aa47091c11454efa9de44e2a90c36314b5547e2b98d58a4e313e4938551d86c20e22a8dc6270c9154662cd852e9b431dfc6d047718f9a1dc2a8bc2a1058554562ac85b4aa2720ec9b350cd80ea13cc86694c6aa230e941144ff986523fe2a87c3851289543617582ef0451542e2c68fe4aa13001498155078bc652e28d7d1af058154164359302906f1b1ca284263864e06ea12fc26304be0cca14fc29d053e20daa81c36104f554060b4815ca9ff12bca634135826a02fc08f54fd833244e2a7dc1830a6153c647788fd29e111862788460a9f31adc3528ff2a9ef1adc35d8ff4a9eb1acc3629076a9e738141e9c3d3056553c671294b98c5e52e2a77c2c329db064c70954eb856224faa71d1670c5a538c84c54e98536539e0f69208a9cb332c01253d5a4fa3f0a977d3d525dd538e41d889124fa0ae476654e18c5a49f4449864aa9bf07444928518a9bb0a8433e52b78c4e1a9c95b486d824e1dac438886d29b72244a0ec8472839536618283aea9af004406e54d5803e05bc04487b0a9a70ac40dcc1b9012153461fa85830399533e9d8894d11cd4f0e31388e912564dec9e1867ca99b03140af53c38f664f0aa65c16f299313fc29b46eb824e1dac05b86ea85fb0d8c9d382fd28fd531e0cc84f30a913dae03a84f31ed61daa8c4d3770efe4622a62d1491151530e1f58363058609cc45354c18f6a2dfa5c3c0c102d22e1aa5fc16f297b13fc0ad526989da15dc934548580ea5212a35c50528d552ee0b8815aa9730a8433d54b782e214e2a5ac167280552ce1fa82c4a96315dc9bb8925227148ee27f923aa95f013401c9184a95b3bbc3b58eb2900b006c40254ab85d60bbc11554a7a8fa529c0ae54a982be0bc4a53c0c7226952960c8946b0319528e2788514a9433e3c82692111f7d527e0da919ca93b1cfc3a181ad0ad9526e2318666a9331d043a1949780ae10f2a4ac1a302b54dce33593730cd1524e27884ed1a81524623584671b71523e23384691b653d7e2b9858b1ebd52363a0843ca9170a0c9e8521183de4842a44c66308c614baa43cd231a7a1dac6df548589e622eaa41c2dd0449493e276862f249d51b6130946ca90313c42768ef0a8ff13cc0cc814ca8fb0bc4176815ca0cf16042cb9066a8f706d41638090a8f312549ac5477818205a402183050209428e28490a2a70716049c1547588c619a2a39c8e9270951c685891d2a8df4bd403e546d85fe0892a35c0c102bd51a62da8534a8cf1d0c08d8332a8cb0ebc0a883b6a8c71e6c96548439066210aa30c7a502fa3b8a42bc47110ad4e561828224a65b00cc9965095867e42524a6c07512994aa688d92a88e2f0af438b43438fea0d0a8c7c073231d251619e8944a5e713c49ca41af8b4606ba22dc01508b5121601b92f2883b1074242538d806e4e329fbc3bf27ed4f9e1e293e6a6ff180c9bf53358b524cd2970c11725c14b6e1e292da99af069c66b545f83720f6c048545d8082108a08ac34f0229332e3a18ccaa8b71c8c3a654598c5e09e2083c1070449515e27f8464a8ab1e6429a545389fe059429a545187ea0b0aa27c7a5286d5136353867aa8974e74012544989da1522a23c19302bd51060219440a21f443c34a54458b7630d2a21c4f90b3a14c29c8c043272151061828e0512822e1aa1fc041010d47260b591c8a87b169423f543b89fa323aa1cc6b90c8d50de27f81710a6d06960b1836d034a055aa06c1a70a0a058c0ac501d89da4c02808c90523d601ea6d6d01d2022503404f8daca86b4ec4a19d14d00fd50c62c993a2a03b112c80e542f911a2272071c0e3004950b628e8464a85713b428a542990821e0e4a78782a84f0a2c334542582ce44c2a11c12723854a160169284a8431c943a5541f88be191aa0ec065001a081aa0dc88d1155506624e851b23b5505e2e491fea82b106c276846d1175504e2e48420a50b095494252978a0a4a5aa08c1271325503e01d8422a81b114480e540b807a021aa04c59908fd501e24384b6a80b13b492752218c4e4882a00c39920f92516a008945200d500e06081569c0b016c70252a98fae44141e883b291af1d6c3c14839868e1cd238bc33f0c3e1c5c3ff92a88e271c4c311873487f3224441c42fb8e3a0bea1a1c3430e260e043ad83f911ae1e02a00c71705f10c36396830c903b20741ab91209dfb18b40f78efd0c8d4ffe0be93e8a7fb1c843a553fb8eb60daa9fcc3db0fad4fde3f193f58eae1ef29f9c3b127e30f4c1bd53ef87a61a62943c033250d09ce85c908f04ee09cc22f8011029d42268448208a7db16740f553eb87b64b2a899c4f1029644cc03f53e98f3a14d29f3c75d0f794f8639393e0a7cb02dc06e53e386a20c3a9f0c3510ea14f7e1a8872706194f769038852a7b707bc10153d9a112080a9ebc6d90f36199a9ead14111294f4e4238064a13b080c84e8064a7a31e9433353cf8ade11ea9e6c2c3279742f403e4ad1858a42f403f47cb8e4a2b420d7c7cb035e15a29e4c4f106c64e5417e93a6a78f0e7c20a53c58af211ea933c4ed24cd4f0e2b78568a7830b0419f82c2a77f061401f53bd82de021a9ddc1ef0e911e8e3d1870ea75713e49d553b9849e0b129dbc05708754ed605d810b02954ece02b8024a75716642b4403f807e4eaa9d8c58d08f54ebe1f083aea75b) (q (ReplayFast.packedGroup 6 0x26fcb3d8a0b2cde180c30689fd140e283c2cd8c50abdf114472b55b380ae049c336807b10a6220caf784f908ca56cc0e48193127e0aa421d967b8b8217d2ad9d5ef09f211942b7967b2b664d2ab3dc56f00ae190433685690ece18fc2e0843aab6757bc25984b509f2049c03d8853110621444f18057293200ac0c981b50ac6071c06483e108ca189c336843b273a1c042e080250bea3f3c023831b030e1e4429784950946035c3a880b710563bcc76995b324f157be33686410056015c04e934b08764e746658025008e59ec25c831d065a046c1358fbb0bea24fc37a829b059e1d4498b95eeacf71bdc38484870bbe1082b3cc1c92892237c43e567790f22352b3acfb32ce7172445056718f6205c4107566f93d2070c4d9566d8b12413ab35d04f0aee415aac6c2cb2b1959a67c794051f2122b600888acaccf064c1bf81c6accb42cc28c5169a2d201fab31c4ad218959862ed90ceacbf1254a2e565d888e341ab2dc43f088e0274b2ccdc108561332b2bc1b50121595641d9208aca714140da8566a57b2bc402384290b92175432284bf257959462c69388ac9f1a943558ddaac9b1e64a44564ba5c61c3aa1dc4fb2875546627c9518ac930b2404855f983321dac27995f8ac8f12542105645897e166c297882d093a1f1438756438db216dab20c36102bd46d61b081932369467e0f79367233e4bc2b1fc1b525cd58f62cb86af08f558ee1b09458ac7314140da8158ac6f06d4a35563586c65162b19c4f10781578e3bc95e2ab4f1ddcad3528780ee4a1ab18c77f0a3158be92788fb285558b63968312ac5744d4ae556298f3a50da654ccd1293232a42208ceaac4f112c6505625889640f2487c07d23d6243ab11c8930c8d5856b0a876aac43172493e55fd80f657f4429561f80764612b0ed03308964082b0dc44b1e7558662de863f0de6177ab0bc7471745584e21f9612ac2b531c439890eac27111472b5611888a3912b07c5c926814e6e317939b2421583630a8202ac17184c310927c966717345995609950a28b41008a54ac0f1c143d455f18b9a57c2b02c0332c070bd406a5601895e2e5208bc117097951660f79458abff164c9bd539789e60d8c0f7862f272e252aac8c2f50411422617a908900f940de81b9590abfb42c497b55fb8f6a2e72afcc86b121215327b5c4711ed533ce37e81fa966f217c4474b3396662ad43068b3699e333c46798332a23b1bdc88e55f782be05640b1853cabeb1e94ac255f38ab212e2af8c6270d42244aaf7d0591f263f0c03e909126cd1e8e3ce95848f231e443d150678b1a419aaf6c58f208d440e37d9102abd70e1452255e98caa14baaf3c355027d579624f80c301fd05260a4814d0022117c13c55e387de0e22081c3a502055786059940cabbf0c6c0a055dd84c20974199501ba0361abc6d655db865a0c6c09f4241a5ca0904199405f8406002c02f80d4abb30d8caebc45508ae57560a7801104f1574e1b09458aba31dec8e9535d85064d72ae7c4630a6d57363bd85189623166458852bfa55e4afa1cac3950209572e3d28668ab9342c4a5155c795ae2b743f68ac8a6e71e949b955c587a21a62870c16921c148e612a927ca39307b49c84021808654340108053247146368e4923b231a5322488c05704ba17c448855c38e060deaae0c1710f6156fe40d8938a85f50bc93e55bd8c7e1192addc50b08c956e69278f40ab6f1f6cad986b520b5546e3bc951aa8db09f4a3655b5a8e2214aad9c6a10d464172ad8d0b10a2d56be38287a6ab5b2fec5fb8332ab57471c25a843cab5329ac3fa8a8aab4f189c3518644ab4b189c3508644ab471cfc34d55a180460074082559f85d60bb41d6559d88be1442acdc4ed1b49566635186272b2f1de48cb551b8d46546a9cac27d2729565614d93671f85564e39e873f105d564631386a50c8d563e851815eab1b2364494882cab170d8c1398f40ab1316948de5587833253421e0c77707811ce639b87390ced561627f81710a692e1e1828b86a99305aca644c9da9323272919c5992465036e00d80daaaaf555c25c496982ea25a2ac1d5631e81560623894c6a9ff15f4a7f542b8aee50aaa5bc79d296d55fe14d90c2aafb0d8c139549f8a0a527a898c16b22614cce0c19332aa5302fca94557b82ee14e2a4ac16509fe5252abcc777232d55de75b905112923bcaa42c46d290955d61bb893e90d31a9c43449f793ee484aab9c3f503a155c60fb8024aadf18b47e154518d7a5142ab6c619150917e612185f8aad713fc0af555b88d6556aab4c17d0a71559e36386c520f1559698e91aaaac711c4a42556186c64e9aaafc3610ee60ec2aaec1ad0121556e313867aaab3461c3265557890e03faaaac4ad03265122181c3030201554e8f2856caaa318bc6c3554f8e861cfc2b5554d8efe1932aa5c2a10c5e07bc728525380ee494a8e2c1ad2389203e4078cb2a5f7068c97d5549a1fe33faaa3c293076d5516665843caa870f341595227824e0bd491355418c4e5012a9fc3ed1e9954f67d4826eaa771dfca6f5539890e2e6407e552baa562054a7e55378d4e545a49bc577126e4dda44cc19911321daaa9ac62708de22eaa99c3d10fad54c6232952f8eda0de2a96c5f1087954ae1b1947eaa5303040dd426f9996041407f834f04dd49c63ce9270aa4f07dc2e3524f80ee) (ReplayFast.packedGroup 6 0x3242041d69929b2592c1f58c85056a0c8418b840f00825a3c239832505d60bc40448057010630e463a8291010a286407e94d90d7e0fac18b82ef064a0bb4175813b038215bc23d88e911de45248bc9379048e08a42e4864d26ea2774b458c248383266c0e08a6498eb1c1c37c8317064a0bb4175943f15f62a643d7852b1e5a2c3c09d81c1139130e61f587070df20bb41758c752a42021457d8b070f5e0d8cacd8c38aa430bb417881572a4230e2b3ecbe5049e3152642d4d92c960ad41908317081e5a0401a8be32d1e015cb3e4035806a32142208c90ad035a5ca6c83eb2d3e5a7401a9680ad3b53641f59697056a0c8c18b826517aa5a7412c8c60ad3f5364b4b82b506460c8418b83252d320994b4e8251049e56b2b4ecaaf2d3702145135699809a5a3ab4bc041051659fab25d64b17a200d461e844118915a565e8844318795a4e22f8516ad230e0c978568f80824612b46c1ef2b2300ccac84035806a39b2b45c12717b10a06140943e9e5b1294796568991ce4deab43c495281d5a0e03d8853110650c2b40c43f18a959fe17782eb0bb608aab25c44f18915366a6c964b013a11345e8564ba9b2027417782f12cfe592c02b8025008a011c2268bc3178e2f5403d885510a6164c094883b110607240c9893f05360ab45ec9211180d592e226964aacff025ca6c567d88863212b3ac4b9269559be2268be4acdb126c72f52c5855a18d49625669808a0092b25c09d087e2f92ae1c2ef05e2015c0208024ab6702742268bc29cdb0bbc1788e6cab3705bc970550585de0bc401b8e6c9e5b06047965501809a587aa72ca6f0706296aa6cd4d9089a2f72a6cd61f00a210fc63c547d8e3a235a07ec14301f94bce1468086a5c313fca3e52658332287286bd08f25e52026893879f0cd50386070809d21ae2024aff50d7ab4a0382866c04511e53b3eacd8da291e7015c9a5939d29c9202622680e1acb602740708453899a408a12ed1912c61072e2e48ecf0a5d03860e586270cda02740708d0717d620242298dc10d42097493c8d6a84bb09f412e4453901201cc313866d013a36fc23880451b821a849328dbd09da15dc2d788f31a7a433422988fb0986144a479c57700ae03040b4802514fa25d420c9291087a064c256926890135264313809d041e4b846e086a11012463c6de480997d6129477584f9245a172423286470b7a248c86b88f31b8e16541f787790e8e20229cac5892c614b8604e8dbf25c245c46de52e180e6189c9bb88fb120a50148f595b284bb09749ce939084bb015ca4c825d04c24b82070c0e12bdd49960228057094a3bac0c1826f087a1064a6c5193923a23ec32391930a2547262ea863ea19b423cab18013242527de84795d912a1114e2bb8199219a531c0099505121103be06083712a0103860e58627005201148b884532cda01f44298883239259d410789f70ade16dc202964b005201f4429888300ae499409781c9032624fc15482ab058e465c3b98a4113aa038407781fb2b860eba932c02900fa21548b3827d00ae4614a4c864714821724932939528da07d4970d2472c9127de022802922e24724b3a820f00fa214c441885522ce189c33689f725c2592e948819323e94b868e49675041e00a403e885522ce189c53e966f2c9611447c949f780ae0274b40927925c209f4182967f13ed4b862c48f8e93ef27dc202827d25c210f420c9668a5c327dc2c48fbf025e43fc4ea877325c220c2b3ac0292702114482451c9805201f442990b11106215441d80570c4e1a8482496811de604bca5181c90efe064c107893f2c920a6c1638fc31d9a48248e48f92acdb015c31380c1271e06d4a358025041e0d840f691e31f7e3f0c350918eac97191c59582d1074a2b5c1008b56a8970b1c49f49f78b2a59b2229c1cb005245c402280570c4e19b42d7967d289627dc03e86a124f221544269167211e592c229843d0832009405996691da6484c7c8566984fa0c149c894450455114e46f967d00e6189c25696752d063b4cb348f9108a6531ab41c62704fa0c14b3fcf87290559d60398627130659a4b37c27d1655592e0c68a7d05ae28f2a25c0570cda0304a2550d789f2166c29787952c9527de0398ef320a213cc4fb847100fa004c86b5529a80a2132a6ccfbb189a00941939529127d156e13e94d8839702742ad81cb2b4a57fe2258d0cab67002403e55a5a86657fa948c2cf127d3dfe2258e609b5f1c14948455b889a072e0e58eb7013a114469141cbacb619b404e95b31a0e36bc6e0802f00ae01ecaf8885510a2214c6b5916713c6220c0238f7f027a04a40e58dbd0936035c059944a8397027409480471b821a845f58bef0c4e190433684f908ca59bc0c981b51a7a02dc06b8495257a10a42b7859b0ab617240e58dc70dbe284c3f195a49eff0274b2d8daf1b821a8404e8dbf027a04a42be8f7f127e0b3c16389d49eff01ec42988831efd56ce313965b2b66391481186a124f23e0c81186a12cea47faad9d5ef2b6600ac093807b10aa2144429883b13c6220cb3f9683127e0a6c22890491f86126c06b968580224822b41c09d027a064c0da81c903125a0435089a705ae2652b40c589209159fe03d88531106049c04e813d0b5e59f40e48193127e0b1c4e7567d8afa162482355b3ab6657bab37c057127e592415482cf0596))))) (q (q (q (ReplayFast.packedGroup 6 0x199434a879324c15ac676e92c8ad5f45c474856ad8abe1192b55c58d0d7e4ec447491f722923682b54c465089a140c28094111ae15a9e7339374a9a30a348f3c79b2655475603f885510a6459c8588e6b08be0f024a7c0452162479a233c59f237902ee8ea8f9f08d23e4c23380bb014a3de44a78e1b013e35c4014807d10a642c444180a31e1224fc0c984711f465344b518e90a9a3049ca6881c91f4a15bc8de56a3a2e201147cd842328a312547ae40bb929e386c8ea8f9f08e23e8c2348f9308ce015c05d8fa105360ab41578f792696451c0fd80a3013e3c246b891b110aa45e4a288fa52b123e6c66595fd004a0114748494fa3aa3e7c234894ea3ab119c05d91d51f2611ac7d196a326155a96a128ed4ad47451cb4f56a1889a3e4ab4fd16d1cee503a8ead69f1f36475405d8fa108ae026404f80a51c3635c47bc91b110aa11fc8b3859f1cd63e92b4fd40923ab1a7c05d8fa108ae11540518099013e3c2470d8d71236221548b386470b9247547cd85892622433c74851d58d3e027c6b880bb1f42026470d91d50ee6119c02b843b08aa13e491984650b824bac49f84a5032606d474880811da91c6e0518f08817702ec233cf8908ce3e4c04f84471ae102ee38d8f9f08d23e4c2388fa30d9a42ac31a8c5f1e1231946308099013e029470d8d711ef202ec76a84ff0a0e14247cd91b110a642c4a1587732377323c331471b98be3c246328c612d32386c38d91bb1f365a7c7c9846b1f4642ac36785030a025044058569f813e029436b8d711ef23e948d883f510a6220c09251bb8e36015c62f8f0909f2236c2328fa31ede18dc329846b1f2602942cc86d71ef210ec7d282a125d61654579471b8e363e6c46d8fa308d650247c9471bad32386c62f8f090e363e8c2358f93013e02946b88f79236204bc429888318c74a249b08fa48e375a6470d8c5f1e1218d485590a518c63b5449f829b1ede01fc42a883b23763e04b4f86630ee61e6c38d858f1f495a7e6328c6124b95a664a7947f81264c2a631c08d0ac21a6262fc0a31f26255604d930a929f02647c948dd88d602747bc86b32762026c784471ba716528a318c6b308d611ea1b4c1251f3502f63d2923281775a541be80991c36190462f8c63033213ccb4c947f2426004400280bd017601f442a88531076220c85894d11f4a5a747cd85770a2614540e6875b0e360fc41f2878112aa253c48388dd11820da414f863121755a7636b943cad33423c43e809f23fa35c2b4ac0a51f02026470d8f7907d65a54426885311065a2c0978447038e3e240c9893f053655f47b75695a3625a2e04f8d70aa630de43b79530ad03026470d567f810a28c2b3ec16d007d231e0268090870f0d8c13988c7070d59be03f885510a6459c858964b99c2192a1cac18301820e5491d4f2b8e4a3caaa87c7f52a1d577e0df92d0abab1d2c3a986f5063617d2ab9d5732baa2dcc3f68baaabab1fac4018b82aae71ffc3fe87e516ed548602183050455536619695dea823323c8b6501b9b5a1b0480d53b38eba0da22a9c55308c94de63cc932aa513163cab9448f891e046406448a38e4a4492439c87311465752943c49522c9497e2f094b8a03b001c3a44c558a0a0bb41788c549e5b1e94ab44ac185ea2b0277ec2ef05e24eca5f1c323062e59fc642827f04d920f65f182ef05e2540401280571079321617782eb0bb608a263ac4ab26a531560d3815e80bf003402f4be3807611345ff803b008e2f540208bc3002e01145e380a117ba4b1c42a883b062e0c8c1328321064a0bac5ec81ef0e92301c62a828f17c60bd455582512b59315631a846509d6010401d8bc3008e2f5400b8019008a2f1c0508bdd062e0c8c1908325188e2f2c040819301220a6c29295ac988f0bb417881a302c6055a61dc79b051d30e63a482a1185b48041604c278ae64072612c2b508e602c241ec83d2cdd236e27c90aa80db1f64413406980da01a4012483d885611041918321062e0c9464f84432a0256b241ac49711b91496362919882a7149407ec1530319005e23994d9002e0ad4a8080b081071e6c3314067808e0a24b3f403585da0bc40ab80892309005ea6c82b506460c5c17782eb2d1e010401a8017050e088c033826c802f5a3c026968f11b65a3ca6c82b5006a005c14680fd010620f418b832304ca012441a8bf117b22f1c5ff959b00ee00cc35f8bcb016e015c5f2841b1cce3bf241ad4d9064a0c5c01a80fd02765a3c02b824f106a049c4eec085132520f601a80fd2d1e20f446dcbd10886015c61e40fd80820c5c19282eb05e205fc07e483da9b20c5c19182b504ca00d400b828d2d1e012419282ed05e204ec41e80570112055c46d824f282220d246dcbd917962f1c5ff8be50836119c943483d810a005ea6c82b5006a5a3c024804106460c5c192943f266e27740b6817f2d32099409d8057011630b400b8c3b184a30e45ec4017864a0c5c09d94d92d2a16346238017178e20d62218c26802f16340f780770066049c5e58be509e202dc20d8467002e20cc41a883d2162239c46d8bff0a2a4ec431287730d3e199a623c077062e0c8c15a826505da271c4da896f138609c4127967d05722f2c233928908f530b619283170276311c6168bf11873049c92f49ddad1e0134041c05717aa110c62a4035810600d40418be3089e) (q (ReplayFast.packedGroup 6 0x51f61c1947ca9ef0d04aef54f58d7656daa42c41b290921a635f8868a7671afca7a535d8d7e53e2922c6bf29ed1bae01586ea9ebf16347af434387720d0a642c04719090f161e293b2a45b140491641358db24d72027c04f026942d608d90b4823304649224c41802e3102662c83d198907fe01981fea88305d4a204e5180ee394233fc4710cfd21bea86886e9f9f118c7e7568b8ece11929e9c24f00524b1c8458851001a4f4a920c851108e278c92080649b5336a4b45809f041d40662c493589b5336a4228901892d716144b556958ed616048f4c12723d1556e352955aa89b189c238944caa6b106ca9a568b88964062b40d25f276d405e0f782511871369680b8da50896083a733ce6724f9496631392591f5d597e38485de98731ab461c563d8cba434aa8bc695221e2c2aa88c3f51b594c263139308a8ff1b0ca5954318e121bd425553cf8d46189cabc510398a250848d94da5a206027c6d253a3808a108a9a7c3f5025e4d3a985c6891899440e2289016a16b15647d44b8f93de139c5c74f9fa2061f527cdd0b500f53e4e25786b917293e2635085e30c4e11bc33d4f81aa22089a7bcc68b07b61f4a76ac70d23c93a464aa90e51ae325546b84c279d2243944aa8c269d231f943f687df170135c63fc8bbe92ab1ffc3f48954984f1f943ee8b7c92ab1fd45de471b8fba1f9c5ba4173864a1c3425c40bb8afa4e8a043c17312aa3e4c38d8c271ae200a44aa8f93010e3e7c05d812f088e15f47c4934b095a332c0528f7900fa213442988df110642c4a6396a31daa3a447d091fb03a23e6c0c983eb0f6205c47c04fa189da4c4270dc68f048659ea613c955013e3e4a4aac08712aa113421f8d711f1200eca07805128fe386c61384a1013a23cc9a593b709722e642f8831d04ce01c2077c50901dd3c268b6805124ea5a7a4aacfa112aa3c227d0c0871f3e3e8476a96af102b0664a1888150ed53e869858fa31d223e840438f9f0af202ec04993891c35435e094909ba21a01ea7d1c03b018205ac252909b072b0e54a1b4fa189fe435c7d086a51f4611346b884650c765a7a86bd0d726154cae0b78285287d435e7d28fa30d6602747bc4fa589fe42aa613ce91010e3e7c7cd9687184d3dbe86b88fa98cb17249a94c63a6a650fc330853698c3323c8694c5fa93614d2043c08718be3de246ec03b22da108c39785bd0bbd20de34e86970f8e1ba21b4c361274d021e0438173ad32386a043c07f010e3e841b48f930d7e05cc6b8916d0b9221548b390991edd0da6b45817398c25a8405180871f4246c442880291e12214c44189e310aa23f48b380bb276e178409781731f46189c7d785c9084210940228e910d4e19ec14d893f092a06d48e18ed482e7119c9b88fa4810f20dc043871a817b1b3423f408782e63b5405e8f9b09e220dc0438855107602ec04f80a5013235c47bc8e1b06d21b347d188dd1edd31862238f8891bb43dc00a8748817b13e441b81731daa319463080a308ca3c2494780bd2d290da641b808710a6220c9b0847f1f4a16641fa8368906f20dc31a8fa308c63e4c0438b2111d202ec6328c6111ba3e6c947935b08423e9432a86af279e14ba476c63900a2503ca088487087123767c981731daa021c42990b109e21614289844d092a503c6b848379f26318463296a882e705cc748808710a6220c41b8c631f3623747c980a3013e02944768f0891bb318c7cd8087164223a48d18fa311ba4c2a631c087164223a405d87a52bea05c477185990b363c247c98fa5234658f47d14837906e317e052809d18c520de7bc88372d320a3a41bcf8118be3c241f581731d2206d4282808710a6220c41b8f9b265635c409381d10ade16342b48f9312520264a52d4a525cd4cae7cd8087164223a404f8f9311ba468c7d148379f02317c78483eb036a05cc748808710a6220c42889e310aa45e49958d71013e231c7c9829b106e0b0c7d286b326f23e8a995c5050056049c0e8856f0ad224a40af801f0166517c8d1846501ae18e424a935b0fa5318eb508d7091db35c47bc812718c505ce7b7808710aa20ecb1b81b506c24294312863504ee3e8c14d82a1127e3de47c480a9814a596a043c08700fe386a043d5172656009c04380a91e12029c0b9968081534cac0139517010e23b47cd80a91daa026404b80931ef235c40158e912cbe05fc7c040a9a656009ca8b808711da3e6c0b3816d1d2202647c0802b1f2602a46b85517aa2e3c244768f9b00fe386c1428f79051a3e04995809901265a94b40cd7100563a42a8bc07f012a386a476d32b11da5b3c013800701325a0414288db1f263e047b78f791f461d2435990b9114e545c1f580951e1123b699588ed2d9f386c01796ae91db4a8c748802b11d95a061469336a6575a04995807d1c355b360bc828d287d5a96b2f96a4a6575a84476c0931ae102a62c680bb01523de41f5812909364734a6f88830ee61dec4768fa527624cac3598fa2acbf13c47c9858d07d6024c6b8812510fe47dcb2f8512ad0301f4b4056cba51e1192b64c2a100fe0fd41f454fb8b3253eab63c01900b63eec21256c5ad6a035ab61c87311c95b0631386a714c55afe3928750ad7b117c32456bb880a20b2b5cc1b50ad15ade00c8422ad6b1724b2349eb8b4627aab59c46324ba1992930c5010a06118c3e386cb2656) (ReplayFast.packedGroup 6 0x43041508c6c968f0ebc8ff829295f3329c2248ce895eb026447c491991f2027c5ee84410e0231fc22493b718f1182e8d8908d1f5d180648c86010c162be432e8b4892332bd45a5865d0c2e2d1a47cc4410e02314c9db8c972a025c622dcc5b9123223e42e74c53888220f432086e298230a4c1d74ac38c5a189c63b4abf805e465a555c2ed05d62afc1c18ac2888311046088aab18a632fa555cc112a0211045558beb18a7025400b4aabad1e113c5554c11813211025f8cc6f089631ca5eacc190896307a4aed4c505811b562e4832306420c5c19295ad0b9a2ad45ea44418d3e0c8c18b82ef05d611044ae84730daa1b346418c7f182231a4316927918a65404b8e826d005201f442a804722ce3e1c114495daa0211044ae8cc517e231ec5ee8c7f18d25c5c9428efd008e314a63dc0a1002d2fc6220895d198a1a7cb8e8cbf183231bc63d80290c5a1b4c03e9279232e335442a8c590ef2459c023820f0c8e09f42e494aa92bb1904367883d18f5110634f8323062e0ad422086410d9a20f465f950104da5c844ae8aab80ae112464b495d84b2190441e8c190c6a0ad46428465230a31642758045185255fc60c80910162064c0d180811865110634f972517e2540438586f912ba2aac2ef80471dfa32445f2844117d53246224844f192d2aae4ae831706460ad41368aab156b011ca864aab862e0c8c15a826d2e3e0a4c55a85cd18b2113c5ea495d862e0c8c15a826d05da0bac5fb8c1f197e31cc014862d232e1dcc2218c9f1dfa011c022971f0526021c617895d15560bd41f083af192130f64008aae97e30c5c37c86d1224a0ad43858323064254041368bf1008e177cb8f8293156a2aec23e80a31566105c5578617100233b25f8d5012e4a3bf42128bf10c5a2f64639844918d92fc6a8086d10d3e17245f88bf724f6307a5f8c5c91dfa540434f80a308462fc461e8c138892304a61ec44912ce32ac1fa8c3c97e32f0c6068bd123aa191c5f88927094a47ac03d8bc6ae4b0ad4191831719c654041368bff2e4a011c77e844919455c966718259062e1be466286d1224a0ad438585df05265c8e55a861715755c8641e8beb0d9a2ffab8fd69506460c8418b83252b5a09445ea571d97d61b545ee571b85da0bc427584f126aa30cab8cc44717d55c5e63c844317b947e62eb91f88c3b1874517862115151876311861d14595c1e79097071e3d4c7e3bb8ba497634c7c53f8bb114f94c7e98f8a910fee2a2a98fc7fd263d5c56ae793d0ae27011c21157118fbe2a4ab87c3cd0596105a409c3d11026105ab86c6bd0d763f6237fc6ff0955454e3bb858f165d1e1e01787869c2b0f3497248d79a0238c412a8e148f0f01ec8a980de8eb71d6c3c388d6ae17208420a57098fe61f845494a859456188454246138c26186c51657078aee15cc78e570589fe14ba8bfc57922fd5c0e1e781ba952b1f9c54a570194fe2a043ee8a82aa5b016ca96556b97661fc43ee8a8ea63f1fcc5464bb18fe22ec2841c73d0e7e209a5d9ca8d15221f9454a4bb195221ff45404ae795ce4c7c305862315c92b9e98f8bb70c1e2ba2571c1e702852b7e0c8956b030d24d649a86010c36185c5734935926a182c3078ae2926b2b7c3118bb08c0f24d43038baf0c3a2ec2303c60b0c0e2eca49ac6010c26185c5db4609926a420c5d9860917615bfe30d860115c95bf631086130c0e2b7a1e3c77f2cdd03ce017938081c703cc07143c58eba23048a083c505420f1ab7dc02b09364a2a1fcc1ef07f249f243ed08f10fa02ea8b0d1e5090e5172348c4630ada458434883db0b3e1f4ab79c63d08c936366c6809f2de55be62c3877729455bde3bb91d2adeb06d449f55e9a51e57a49a94fd1a51e51726c6cd8d08a23f42b79c20f08963f42b78c74b18a21c8433156efa3be46c2b76c89b24a20a8400a9208add716fc01256e9a012332c25b848d02bd5b9e3b387d0adcb060c9b956e388ca13aca9a555baab617849db55df8b521e6429c420b805a0192102c20b000e08127bad6e11eea577c6b656e1adc23f9c1278dcaadc3094412a8d92adbf12a49a950ed8de643b2b6ec5bf03f55b6e38487030a15592e8fb91492c9548e60169238ab7756c44914823904616c24b0c1fb0e121c0c2e295ba8c1318245714935926a258457085ff15c9258630c860d175d24ce4998734926b187c302861115bd10d66658025086a047425e46c98f761b2449a8960adb301740a1540b82fe502ab6bd0eb0a7a0304284923484cb0c9c18c8264adab49f4449c893213147e692e91f8ada721cc48256d1894212a4893546b8cae1192496c50528d6438449656898d321a5412185f68f5313e477584a529f648cc232872925c619543d4530fad0e3d7289bc045191e10927f1d30f2d11367689b8d9d013e3f8a81bd03726f53f8e7fa8fe2ad9f15dc98056af8252470a7fac44b1fe95aa61588090a8170a34a05532181ca01c2499c9330d91445e3ad87810f0f4c841b547858402543a376c7850dda1e1a803c6931899205e3f68bac8faf205c3eb43f787ee445c80356a58fd21fb457450e58a7645d24aacc2721ca25545bf56a386360cb40a156a18ba24342b4fc0572aba02c2b4cc03b00a201c2adbd5b72d2b093caefc259010d56de6d382511acd53e60cc9694984f1ecc613471b8fd21c6a5f1c04717c5))) (q (ReplayFast.packedGroup 6 0x204a3ebc3d10fad157e246855e901f0f4440750af8d4a4f0a436d31d215d0336015886c80bf223406640018002017ab3cc5772cf1560e0179582a8d313eca3457398d625b22aa5c0772a9527de85c89f6ae6f00bcabc402180aa0082ad5c31d2b5535c634f8d7081c306f40705227805a489aa54c4632951529e23194a6ab8b0f34ae2573583ae024286cc31b21b1314e19b8c52ade70d8c0a454e58e660c4a1fbc33707ed087e28196f28427084c10f8024a27f0c7489f4ff78d761abc7fb4a5794ae29543f88a5894bf53941bf838514bd57ae51995eb146d581e37b9606ae6713c44b5573182c64b9e0d392e699d318d4674572f92525ae2b96d0a509713fd63608ff4ae575c5c6578694adff111c81650118e821cf45734b43a022145a59cc5030bb11886b7f8b4316621f94596460f8c42183c59c572998a22b9a5a1c7eb0ffa2d0ab7fcb3b167e1f9c5954bafa6d21092570d6ff15c2183c5d75559a8ba434c24a85c92ab2145aaced59d1cd5458e0379162ae4f0f3416581e3240943ee3b287ae89cb43ec26c84e516455c9678f85851e395ae628296b8ae43021c13f90588ddb1bb44ab82f8abe7046caf9571f866e0804629571d89f214d29e2c46927895c6e0f4882526894b3eb4592cea41f483c04842fb86760beab8cc3571145427e0f1909eae2f1a541218698ae2b176c33255cd8b1e5732b7dc3eb15a150bea1793baadc70e0c51956a1851219aa871d2e30f4d24f677590e315e224f2a91c1ed2a4558ae144962a9947328cae755c389fa4b8c29b55b3835a07aa634c28918d156b62258d42ab2f2e8c5d287f516e155fe6a1844b1a794fa62d493e886df0dbc1d855218a4e503aa55d2f5258d39b6a07849d094645b4028803b09fa526473692750e1d453603e914d261950ee25f8530a84f50eca3a541988a23bca9ffcbab175a1fd45bb53e38d9e4b329d2c5eb2a4d460625f9180a737195423253738f4a5c52081c10301fd0e5602284a507294da692e90aaa2ef05fc01f4a9f89da1ddc8bb426584ca2a7a9aac72d061d4ca60c29372850305b41405327864e0c64136437386e628d22afc55f26d14a6631a86cd2de14a1627c93fea4f7112c043524da74a06ea90bc033016e0fe263dc62718f5469e0d181611c7e4934a014413873e104a84bc14526a540762288f609d973d24764c44b1ec13a463628f609a6302fc12f449f8186010c0c18305093e041267ac4511e29328e23191a7249131e66518ec9013e31e2678c49d2d4133b6628874715d1016e02d85f1087533a6366869899ab178c150939a99571cac24484aa985b30b49dd4ca7a532248a651c44b1d95324e3168a62992310144144c858a52148c2968ee4990718d4367948a98ff128ca0c4c7b8d4249e263ccd3108a23b2a63bd01d00f931cea0884a1281d31b60228429245a47e2635c77f26c91d8e3b191d698d340042ed84a90942548489a81f70cd21e3c3874c67aae21c3a632c2e3077a425c6294c5f86ae4492629c71d070a0be261ec08503211c9e39393e2984705441b94c13823a4ca25eec48701e92d26b73911b0ccd2be68b585db20024a3c296942695eb12546324acd851a06143d28c5e958713b42b88514957b1dcc9b24ab780ee18bc23788e488830b6c04e8441014a0b6a220c44105b631ec65f42f185da0bc4282935495531dcc76349358052246603e88f990a2278c385c0b72df5194688581c68883110416d4601ae3613b465c4441814a028400b845117d502b622080ad014a3062056c0ad2b86596c64b4441802e02acad942dbaa020b6a177cc271d222e1216ed41510990b6e63f845117b90b4e37c9326859b17f455b426b8c02027417782dd198a2f8c16e82ef107a180466286d919aa0c5c37c912506421c1c22087d3197e1c04328820f0506027416d82d3064609ac62c8255156e2af455d86750fd22aa41668aae8ca30df417786010e0e1be417682eb05ae0b7c052925b15f6331436c8651242e1eaa32dc59d035a4782177c2dd05a6180404b80a101c2310216ec0a50c010b6e5f586db17fd0b4e300844105a6333400b82db015e301a16dc44105a6113466642d38c02027422086010dba33d418b86f9224a0c8419283230db633c467487010d3e1c2c17782eb180e0b4c49a88f90bbd0b4e22086010db61b7416e870706460c5c17682eb05b60b4c1359713267a0ebc57d8c9285bb1104603860105ba110430086dd19ea0c841928323062e1b6c6788ce90d3e0bbc175865b04aa319c47cc0ad184600a4023822304fa324c56195968cb7110430086dd19ea0c5c37c912505ae0b7c5598c3d1575180647c809f15f211043008ca719d21124603460186421c1c22088f915ea1b5c3e9891906460c5c5a4841708fa027c1368601159a3214b8f4601862e0c8c47c8af5013e09b419086d71692105c37c912508821c0448c82ed05d624d432e865b075e2bec1598c6b05421802566c3170df244946248ced07ea2b325a4c0a311f12bd657a88f915f2328c6718449013e2ffa57cc4410e024eda57acaf511f2110404f8af917861c0460f93b718252be647c84410646027c56189190d3e0c5c57c8c0717b20a84380826d0daa2fdc9db864717ca24744708f8895f31104383870b0c7e246434f91b1109a01cc38093b715f22d24b718c9e969713ac2324b498892) (q (ReplayFast.packedGroup 6 0x2540c5850902aa1eac57d4843808218d421f841b08560a34a6880951236024c7b4884311124c6c33292cd0b925cacbf492e30faa4da4637968f12ae30a42208c3300ee01241289216908710fc20d80871fba37047e18eb71e8e3bcc1278033009601dc0f78127016e210c10548898d3e024c7b4809529a2112421f97e71a4635fc6b58dc71aaa094401983f5058a506c73343f992c2009424880c8874f18d444486cd215632ac1fc90a7051e18d436683f90cc6429c04f90ab195609a43cd83a107560e9c0438e311a1a39cc12780a31c1e0fd451343a78d9a18d404f90ab19560fe433187a10f36429c1d383ab04d2288cbf58a2b145a18443a58a2e9447340467e8a231a250fe631a86cd2636027c85586cd0c6a1724655841b088a021c7188def1a1a388c12780332fe2012c03b83f9016e37f2bf8cea3088e2f0a655c5db20022896655866294471b0cb044383946228941c18a22911310fc72b8f692fe210fc72b8e2b1c32094401d8ded1c3e07bc21280330c6a119460c8c1d0b924da41038e551112423c7518dfb0ed6026c70457f18892341a056c43f085602b2bf7c7c70b3e15a2bf6d6951fba09547b957ebad2a235a056c0ad012e5facb34d2c501421d04b3457eb814a3962bf4c327195e443abf3cd91012638aabf2d5c326615f8e31a82892e295f8606082b50882011c13e8305249255c42ea92deafbf176c8c657dd8482483abedd7d72ec95f664f182f301b15f5e590889b18ed5a860be83fd03d5492607792a128ed46363d296a0894f129c9244395894a0e548c657d5808e5d8abe9c7db0b694a9e27c92a70b361e743a18ee4acc71254b3157d18512572abe7d2a108455f3631a86cb0d2922963e688a484af095c1f882c4af1f1b2cbc757cb89e208b21b8c16306e2056abe4c49d20015f1e27c96caa687006c9a152558c724952a93c6372a4d537631794dcaf8b02746ba57c3991e3baabe0c3dd2d515efe27e8464af7b064c4a6542987061c74a1457bba2e23b0abdcd42708c95ede2c88de4af6b129499a57b38f6649baa39c6352ed922fe45f9472af631ccc25557af808a2ebaa28c03b0136108ca28961aaf5b06649cc53a1848e0af49d08070af571fe40e857a986c24bc2bd3c0c702bd5e963e78698a73f13b42b9939f27095e8e27c91a92d615e866d383631b0905e60bc803eaf3f1634b0d427184e20b02979c17925e51cc63989352a4db059c8b54303860649b2961c6d3258547be9c796370a0a06d48f7579d9826013abcdc16d23955e6657a9630af2f19ac3c99126af2b07b4a81579385262caabc8c5c92d190526435889b02915e3e31a9040af1b164c81b578b87d647321c3c2a1070d5e262c0952aaf0f54446ce83ef1b19328e32c8ca2af0b18b419c575780665d5aac8c0112b215e0e2c9937486731dfc020945d084a12542e483392c615e0609e8129134d5dfea2e849525395b7e2b494670ac9455e9a996df22ad5df6150920892a742ac275936912a64d02bbdc4471a195de617a80d8aeef1134684551187d65442854d31b21521192bbad3bb1b011e3e367878eaee709fc80085db093a4a3c334878d1d011e3e141878f259922d6971850a81db18b49b388b501d95dc63e385aeaedf1584ba54f579ebe3d5abb6c28f0cc903b635b80ecac1b5834b46519582de031c8ca576ba86210a2b11c01508ba588c10357698542001c904576788963d42748c6bf1d210de63b78378ac3710fcb0d446188b61182bb2c92b29715d8e5788425084617548c055a38e82568a8ecd1d90ad95d86923920e892713ec24e8492a54f13e4953575f87da0b12b48c5db0cd559a67ce93e3055a4b14855936925c632bc647832d06360c9c28397469e27192cb4882089e0f064c0da92f918f130b6150824f18593a06113822503ee1ccc3874443818259a2206c16128050b9e17382e9106508ee11d8cae881315bc320883d0db21e642e885d7210612fc297849d191e1024947948b094a176c2c985c900fe215444885791b4a10347898f072d1a3a02206c40d10621d4418e80af1f52110cb22c44b1ba5110e2278443269640ca204d0832c8a10243e28751104d535e4f194d69d433a848b6575d8c6e11920e0c1c1038606fc4d0575b8a12476a406c72f10195d665cb81faaeaf0bd4a6b9590aeab4e2422a930081bf14a429383b681b3037c00280d8a99346343d294c8aea7164ca37575187ae236c882574f852a273a659c3a10529202e24e853085b3202c659426585b20992ba6cae7189a4c5aba5cb0b2d161f52ba4d317195e2b9aba3c1bb241d5d166ee82511ae95b1e21c96c7086d3ddeb4a8fed04b209547bb4781870a1e02ba1c40710615d0635c8966ae7f05fc058573d8316062404283ae9c9f0c74727573b87424d124abc83d18b11e0638e8c5312ae1e0248dc16d25e50d66195841680df01bc1ac475f8ebe1c8448d5697863e0cac20755aba7663f744349058a7674ecc9ae8ff0a22f0ee488b55998c0a543aa7fc31d065a09b288cd1e5023615a239ad1190e6942260199088a56b118c95a53e9864a56aa7fbc6c71fed4ca60be93e88e270a349944347868e1c4a9ebc28327ad4a162cd9284a2530cec8944ab788362ada57cd69715f12b8e1aa8ae29ae31fb46b854fb88da53fa9e1c4f929f54c760179598a1f30d7487c481386ae) (ReplayFast.packedGroup 6 0x20ca6b4debaa5a5d6264ec86b242505260a4927a982b00bc74641498126052240ac9530c6a119473697472df905260a48641107a20544a9c03b2fd520560a4809d0c6a503c232934b00b61224b0442718b1a1b1c7bd41498136587c320883d006a09c446d8149193a20520a4c0352c36052496388532162190441e858d089632844a9481580762eba138c0352c3e026cb0d814904e24b1c426908f0c8220f431a8815182a3b9c6509033205a11943b584fd09f644dc7554c15a58e2c844748855112245e401886c504a251fc9c190391f6e40acb10978e902b4b1c42990b108965142138c09d265d0526320883d013a30547148df9007638740a48baf1c91052672582510d8a05247239171102a37aa0a4c19908d2533c9d888e911de05248bc8270a8a35144819561f8c6a4294bfb86352c3e3e9401a86350896190441e8ca11c9640b4819858d09da00ec0aa919126b15fde04d86352c3e586abface570e8e3972bf9ce6d21555fc62789018afdb18d4b0f57e785ea126c0948786ac3f0144b0f97e708c95faea4c8baeafcf45b4a4c8ea2af6700dc8ae577b9c7210f2bafc44b1c1d5d1e028940f22da174421c805b2932121c406878f2c115bf602886350076503c8b684650bae10e4a4c84891d4612ac6658b9909720634884c31d22115b5e0aa916cacd34e8415f565d810e112c7c1565988963ee2570cae10a161234a964ff58d8a3fd2b06c28f0cd55826879969904ce0c7425c51b98ae613b48dc9384ab6f112c819553f889640b27b7c0b71edd54ae2258e4aa9af0a3c655490d80860c140ba8133121905860b096d71615506e1078e2b1d3a3eac17a81ef27b201ea567cacf1a19504631a926108c94f762ba8f9aa65b07bc17a80332c1920d624c88349edf3dbcb9952ff9f7e57f47e0508985ea4b1c84494d710a1485e0b284ff242e295259bc03305ea4cb459b80dca58b501c25b84fb0a6d49fe27892fea4e719ac957927e95872b0c6de522f806200bc747521786261ccc3cf8536a3cf15f4a954aa9887e2aa2854c5db2fa100d621f90a9006a42ac27e84fb088a330465f9410a27b0a3c9bc50a9887e111cb2c438d85ea01f49ee838c9efb30ac614870e9617068c2064aa9888e35fa3afc21f215115861fa858f039915360c9808d2f66153201ac035087e485a248c43f28363f72168c4451fb900d655486350c8210fc215803508820b447ee86cf1efa42ac939808709d6198c018877300fa214c85896470a2d0b4655484410856124493990cf245e12447be86cf0c8200d421f91e7041e2aa422080790c6a10acb3482ad215649bc275807f10aa214c44890b124e6198c3b9875f0a2e12542148019014202440c882d107ba15845118b0b0f260c4c89e84492c1235fc69186152d1949ce36782ad0c6a4c6c962936902aa5fa4657832d06360284ba3522f813a124621f91e7155249cc74e941b008a2aa421f90ab09d6190401a820f085601fc42990b1092248ba655c6351e7a199433486cb1955124663e844109224da43658fdb2ba23672939caa9087e479ca0d8aa9087e42ac2758641006a01e431a842b262249cc6ce86cb09223da4bb651e79552110421591e7050659a2966c0452f9d479e5548641006a10fc21590ab09d64b3474e8045089236448f3953f245f10a424a9019245d54fe32e8490a3cf18d48f38f3d1b3a1d2c2c38747165a026c2db52cd955210fc966941b88923642966caa9087e42ac2758641006a18d4215931124e63674365879b0922198a939c58f245f026c78e5217888a412289ec4491ad5399e1fa858f16e12aa615a8641087e10ac01a80791cce11147b48087258e214c8588aa9213b111c6e04aa9a15613ac824863509224d043328663092a0a3c3b9879b0a22161c82e486d9552198a248d501009a00ec85585d1213a21b4248509d8c6a42aca80931b2e561da492e8ea30a153dee03f885510a645e444183f5058648bc0e64e678c8200d431a843f0d961114824905d088e161c2328dc109d62de601d947908452b862858961092312440124acfafd6094467e40c3818603042854aabadb61192512d6fd15c105567518464815b1a7c9394035806a02b404c8154908709547bd43838d865d7a0aac0ad1cde027c2248d0e815b10fc5bc8e58806b055401a809d014a02b41428382806b210c04c8034911356dc6c640359086502c8558095007a3da431a843f0856024c1348a2f219e2894365931b2e561f1c44481670069222621586352e5642ac3b485d1007a142c38680c310da009402a8888944b083c31a841501c62abc32e86612fd22b3c5558a2481c7038c1074a2fafda44f46e04a25a15618d498d8e672e564da45854843ac26027c1d3c4452ef5038ebc3953f1e3900860fb8043004255c411480e301ce03ac181415582aa025c052809d070710fcb2e4155874e02644218f69012a0554049843f041e0e0c0438fdd1b823f0c75b8f47049e00b402581ef05ea049c84e4383a156024c134843f0c6a44f41c18a2526a5288e5168a2b0c2228ba1c1c42b144618d421f820f0bae1984b958313125202141c14035806a3a8a89ed7ed1b2209446b54e67a6a6198c3958caba5c61eaa511c635263642aca1f8665012a062c75183232d1e2226657808b0d2d0556855843f041e18d4365963d00823cf4a1f8313227a)))) (q (q (ReplayFast.packedGroup 6 0x104855805715c21da431a97170d2a258421a934a92af5a547ba8f771112255c6ce50a38cca4454a4d4723a15618d43e397cd0bd61d7c3c986630e46209c2a8934a9efb19749a991750b5a12ac3998085145229e41008a52990702b4320883d0c6a52640aa90d28187010428385090a0a455c0618b9717324424b964c6fad2a3c8a46cc635263642ac283804102aa10a4331872b0956059c98d85090f56428c49d85eb0b8e236434b8023011a055a56ec58d2a3d114e05690ab0c8220f431a86cf26360a14a4d92e30cca1ca43d5941108a61536285852589125172229c6352636190441e815487071144043420587ba4b2a056c0ad010e020c29280ad08a235aa0b0c08308a502b62928083006a114c292808302c202b46838e5704aa08140418c8304d2149460e8d071832015c85588db22e213f427d8e551bda323cbc794511cba5fd42bd812b21aa147c2da93870d1210f45cc8992840b149404180ad1a0e395c12a81611f4a015c9268269040a1532056c03100fa020c29281611f4a00c40568c83145e0e0c46d87a50c6a21548bc889121ca2b747be826b18de58843314f7da15613ec27e84eb2932015c3d28c830a4a020c647917128a21a7c160829b127e02c40c981d90abe0204ab48b9709463df2872c89122f21e940188fdd20a24f548b8869f1d6e0b04a768948946328c43fd8a289c932b747ee4383a83234f2056c52500620584041924d145e020c9268525041e44f40568add00fa21548bc838308a2371a56ec4511b2102b692690ab09f613f4a4c8525197e3f7482e8c8f00fa0fb4a2880ad10a90586041852502c257ba436cadb0fc62b72102c0830162074c102454d9bf6083cb5496fd1c3d08161478a1e82c3020c2a682690a4a28bc4368dc11b7a0584102803100fa21548bc8d9100ae392434f86cb23320b146e3829b07ea24fcb4f8d5503b2074c8728dbe9c9300c403e8855112245e47248dc70d8651fc8cc8a2d05363ff46aa4e498c6a1e6c7248662840b14941078031010634f403e885522f2364431a83831b8e1b2c49d96fd1afd058604185250a9a28bc134886d1b2237045f58aad053608140b050e58aea28a2102d0e5040921b6228886ca8370a6c9c34aad80ae42dc05842058c6a52640aa90ab0cc61e843cd90a32de217ac3044161806201f442a889122f242ac28480570a4a020c10780b1216e0a6c158853d051e058455682052836439634f9198840b18d487282bf0cca17241bf8204a1cb526431a82db02aa5db2436d0ab09d6526429280830a9a28bc31a8cbf20923f748d8885510a2214c8bc889113c642c48728ef32ba24144b4f936905361c2c8618eb70d3e21b48d955d18a4a3f7402b8031010609a451786352ba202c4bd793d50d3e1b2c861905d053615d4bac53d58cc617249ea57af8ee61e6c8e9905caba31494779808304d228bc31a820f2ba24174365893b2dfa3f0a872c54d0a4a3f748248cbf2932015c0418269145e18d48d1815520a25ebc05890b705360ac486182bf0d3e0f84331879b28c643942d695c720b95ebe29291a320a218d410795d120ba1b2cbb657599ffa4e1c514574785363ff2b7ec363051e43ac556561f88a2341a2a6c5250a9a020caf7d5ef1a0d153629280832c3e15346de4e498b9249f46bf454d80621b3c31a8057055a42ac72480a1012249bc2758dbf1aaa064c1ee974b00fa15dc9eb8855109a214c9b2820f1076237c44181cd1afe15341c081ef08ae09e2b0fc52508a2587ab67c55f08c9587e018807d10a6220c15680a11c9224fc7a39051032647eab05c08329af4c3c6b454518c6a5142292c083089a00d429294ad899a36d2292c52528e7190441e94992156451c27e84fb097e323c2518420a8a3198c3d29472a49b1b3c7d282ad1c92028449f926f07ba4932292c52524f54c3e22780868a4b020c2928fb7889a3e0e2258dca9bf31e6c416456382aa198a292cdf9102a1494226844b010614ec9a593b71c7210d4afe80451a5114966fc88150106149422685631ba65a7c14d85851ba65264320883d1b0a4b1c42a883b1d9a117c98897af1a51158e36782ad24de24fc2b18dd28a4b37e440a8083089e3e0c13485851f6e5a7c14d85251af240ae018807d10aa2c84448883b11d23b3422b960b08f53ede6ca82510a4a0a6c49f80b103b2074c5144f83a93218d436782ad014249bc49f819307ba39246ac858d0062190441e8d5900fa2134429908f11060734232974b09d64f5c9b28da50ee60e043318df302aa35022a6c54d127d3dee25685469c9318d436782ad127e1a642b1c563269537e622680832bfd255e3bd939e92a71d1cb7885ad174520560418035029313342268db48107024c7248df9037a020c0a486411ef63e0c7db89571f1e3b4c2788953281e20547c884952d9e3a3a7dbcdf9037a020c7db8815aa0a20527dbcf7b006237e47c18083029201f44268853211e42c48158fb72a02254a81cc25128fd40ae98794ac9f6f37e40de8083029232e440a4f83afda020a7bdcdf9037a020c0a48c1910293926bf980829bf3020c04d8c411029020e0a480351c8a325c64d80831f4a236c8558ee1204213f427d809b1e6a06644a497c31d4d020e01a81491c8a02747e98f830062026c79a807d10aa22448bc86350076408c7d9825128fe49f481485c90d96) (q (ReplayFast.packedGroup 6 0x153e02b87b508d215fc47388570cfe237c14d85e1127e153c21e4b4f8b6a57d25a2c2b505422d149fc8b7f21b22d3a7bdcfbf1f1e19f6150867c969f0ad41509543169d3d7ebeb892a9e7b3f0cac58ef29e6b38749dd8e1690af015c357857f08e21ed447788e70cfe23f446f85e110ae10f422f8f7a968b2d3ca998b448cfb18bc9dd89310cf93cce3bd936495db2b2cb528aec8b2f3cd479e8f5f1fb9139627285968ec34004b8a87611e653f965d38aa10a8a2e527cec52720013df6ab983431efa20043f78bba9efb0d0cab98b7f0fce2dea7afc6b120b51ff6a6c90dc85df0bbc3fe87eb15253d5e826857520a93d3e8ba85ad0685078629781e10a6d3cf635486c31fc13cd63638ff50d5e3fca32fc65f08c93c1ea1090009d530ac4bd24ea3a93255d24aad52f12a935c602e84cc99ab1ab4a834cab89f64652650d6952e89320e0d68f0698d30e0488b4ac598a22b1246cc7f711b120be3fc882e80cf019c634480d8e86203263ad29900693196280922a8e3718f438d471f8e3e44a22e9c5d32a4d318623590ae80bf00cc02f46ed8e3a1bb25d7c33718c92dce3568cd496c3118caf44837806a20da59cc035218d1d163a2956a961357f475347ab8dea1c0c3d54b07863e0cbc1364ae1a68603acbd84adbac363cd254aca7f09ce26822cbd351139d020e0418597152a57b47a24a49974629245d24ad98a022ce2562c939219208924abc7f712ad020e041966b1e992a562c185751e85165e2cb8f5f0afe3d3a543c1a302b12a161ea94ea8b172a142ba858b1fb52a167f2857f1fb1297e9f0882894b35c1c2c0950a8fc72e9c5d287e316e1294692d820e949f20c4bb88828949b287c52082bd146d29263ee8ba69447393caf340ad80b602b2309c613150928865848aff06fe2c3a4b0c48f0049255e3fe880317010ade15c8a6b145a0adc52642b992ae0aec15c8a2692af288415e8a4892ab24a49f790ea9277565c49d8ba90ffe2dd249dc7f90fee1fc45b948d990061fac5c2482f8fbe1fdc5bb481594be293c52c838114a11dc65978b2d0fea2c3a391d7012e122a54548471b8a061dc2367c1b32d51187e9ff871b17521f8c5b946158e86523201acf69006915761f68b708a9b121c21e43d987ba0f6434c4525948a5b8c51a43f98f8e168c4174343aae6439c5d187e916e105860b08a2285df29fc3f28a8282c3058430f956c82c32a2c30a8a868187309c17789551ae21fc45c140ada8ce471c21c4083a0ce3d5a01ac0c3006a05840568343215613f431a94570106502c14681850f4a572c1a5837b06f30d2c18c83cb22020eda1a5c3b507660d2c8804083815a0104061808306860de45178269215613ec27e9499012a3bf4647978f26a6038c20a8c85144d0de615a844106f10d0e05683f900ae5a3c49d834287f315742928057015a5a3c02094990186020c5178269215602542a6821f07f214044ab80e3082a5a6a2a6c0572156030c57085af0ed24b8c46c854c8abb02b485585070a12015ca4c968f18c11536071841522ea2b22292c0ad056a11041428f9d27c61ca436790ab0c6a1534292855d0ebd153605682b508820a149f192e321561c8c2a680ad056a11041428f9d0c6a1b3c229d31b1d4642aa061c81528e6030a1bcd0ab11b618d4367828527c64c6c9bc90810bd6545a061c083006a030ca6b80c3010e02b41bc94d10c8220f404180971fea114c49d8d6d281634646b7878f893646e21bcc03501860de4b05465f8ede14f21bcc0c3010e02b4320883d0f1e1c8c8d190ab010602541bc83f91fea10542298d771ada359c6998d651ac61dec1f6836316c22c1c32f8b5e92af01046478caa8f1f020c06184531ace030c04380830c8220f405680971aca1b146b18d6d1ade2f5c855938511d247dc04a8d4b2f123d7469984951d464d4a229d30f0187190441e80ad010600d431a878f043e119428080c308a62f9c6304453818602b4229878e8187190441e80c30f1e24ee056863508ca140410f828d2816010479e9499191e31d22aec5eb0d2a157421b478f815a030ca688083006a24ec3c78db11b6636ec6da940b1a421b049c2804111d24bcc48d886b2c361dac69d493b8f1e02b4061940b006a0104979891b2c36113c8198ee729f23aaa3c7c0ad01860d0e02b8041123642aca0583428a4b42aca68828d0c6a1b3c3c793e32636545c3d085eb0a4a1c3a061c0c3102921b62258db48e4718d4232821f0d9e0a1498d886c8d97113c7dc44538c8220f401a844f1942255a061c0ad01865264320883d12ad0fe636587228317112c6cb40c3815a015c0c584532156020c061826900822b84379876925c602542d7917f07f223647ba8889082a1d2c49d93ff0ef61c6c5d4493b9bbe09446ce43f98b5e45fc46c841507f22b24bc38d6091b318d4365893b1d51030e056949900ae114c8558641107a020c31a850704d2010446c81550d9632ac04280c31ef9255e0208bae90db504485143f990da2b221a1c05b07f1062e05680410c8220f4a4c8baf015a010402b8c8321562b841a18957212e1974a1f80950315255e05690ab1906015c0208ae10ed218d4b8b83f992c20fe4609934a868702b48558c8300ae0104570876f25c6020c22982690c8202542d7917f21aa1a7c36584152206255c5628adb15b22b24bc38342a1ab) (ReplayFast.packedGroup 6 0x2cf404282948687414c7ed90510686162c7c8837f0b5d0d261a48fda8b170d0c8298fdb20a21ae42d781791caa026c6df8449218240842bfc29b00ae4e1a1a1d053208e3f6c82886b9068615fc2038179105a39543e187c9013636fc8d8844921822134810829b211e24fc02b8aad0326074c778837b26060ecc1d880b3042515fe82990510aba414c7ed8e551e8a01fc42990b110aa459c0fe86b9196e32ec7e0909921fe1c642e587750b1229f4595858906fa0e7c1cb83a516e22d8c5ab83e518a622c4460884127f6125c94e455d9e8a3f6c82886b9050e45dc75a838d812636fc12c812715724d5c4ea437f812a0d2672a85cd04a21ae418ac03106290d0e82990511f2217347ed82510d720d0c6df802d06290d0e8288f09088a408218ad6d51f810bbe13f9690815f0ad4220827f15e20d0a055c7db006a02ac2cb80af046b1ed41a440af815e02ac11a857b006a416c7f087db0b2e1b043d2820f07da2dc440e9616815f00d43ed80ab0b2e08d405787b508e22e9c2ba87db0b1600d42cb82ef16922cfa177c7db006a0bbc10783ed168a3efa177c2891ef502be01a87db0156165c11a8f57015e00d47ab905b0fb62cac32c8952815f00d43ed859706fd02ae04b80350fb602ac88d823505de02bc3da857b0f4a083c01a87db22362e9c35480a11e8e0fbc4c3831516ed02be01a8e5b0af61e941078773006a02bc7a583ef0aba09fc3308f971dd600c41c68eba8abb188440e8b0e8687176cbe49126815f02bc40e831585aa1882177c0350fb60bbc3da83150d5215fa18ac2ef0f6a00d43ed80ab22361dcc11a90490aea0c540508f46862b2624b178fc285df00d405582351cb641347ab84ed068600d48268cd10ee61f6c9b28031005e3e5c75d80670ec102be01a905b0fb63df478390a1015e3e5cae382551b8902ae15a8441046a1f6c01a82ef050a02ac33383150b06020c6228b60862b19ac2eb87db16920c545518c5f14910c5633585d70fb62d242ae874f18be1f92177c03505de1ed418a83498af62e9a18ac31505de0ad422082350fb600d43548cc106910c5617787b50fb600d418a857fa2ea2e9a18ac2ef0f6a08d401a86410d52412472b84ed0aea15741419721062a083a2aec7db169219ac3a78bad0bae1fc462f8baa85df0bbc2bd803519d62caa177c035046a334415a84410fb60bbc1a4c349251e5084333857b127654cc40b4349a6de5222177c235006a396c8268f5709da0bbc1a1c28304fe083c7cb831580623cca177c7db006a2d24335874f0bae317c3104235846a1f6c2da8235006a1f6c42b911b06860bbc3da81e514262e4c2d642ef846a215c17795210fb616b411a42ef846a07640f4843f006a1f6c42b911b06860bbc2d6879f0a4e14743a5900104d21abc576893f194250b49cd8ff31c36182211ac0350afe0d0c5d387b50fb6215c88d82ef046a1e8433f84150aba3c9a11ac0350afe0d0c5d387b50f6e1cdc21f87db10ae446c17787a1062a026c3ed93fd046a2e8c7be85d103c6436c5cf8eeb13fa2b5c30c8ddd02563b0a18ac0350afe0bbc1a188570fb6446c21f8ba70f6a1e843db87370f56026c11ac7db27fa2e8c7be81d703c6436486d8aa113fa17d456b810b06922e8430682350bd2339c18a47a18fb61e843a58f7d074629f242bc3430afe1f6c01a837f0b6a00d42bf834306fe1f6c8518acd1e611b063ed8ba5174e2a8c3ee898517451abe81e844f1b710dfe3ed8ba5174e2a8c3ee8c4f17450d0e17787db006a165a177c0a10afe1f6c01a86af05de1ed42da8ba685df1abc05082ef0fb600d41a1911b0b6a15fc1bf86c10f3e1d963ed874a86ff15fc320883d0fb60dfc360cf7d05aa2caa1bfc7ab223a1dcc39e89390e4220743878b5716e21d945b1837f273e40521a1c03501421abc2bf87db0b6a1f6c5d38aa30f6629241ab8ceb06851abe05082ef0afe1f6c01a86af0d82406c7b183ef2fa6215c88d88bb130f1f6c78389392142207404395c716a208045b78661161d22ee3108f7d0fb65cea42bc57f0fb622eca99885691771b04357857f0fb61d3c45d906b130a1f945d687f117551f963ef87e517512616b8c8c5f0bae522245dc57f0e9e11a43ed84ed0ef614544c28bad130e23ec3f288bb1752189462f90af8bae198a851c7db20cf50846288420974f1f6c5d395332236215a5c9c79f0a4e1d2c5c984df17753cc60f480c295471f6c5514ceb8fb60b54551c7e310af4bb449d482f8b5a188240bc2d50e9f20bc40b8b7485df028417787db006a0a0c5a4857f0e9e16d4833474f81420bbc3ed85b30afe0a0c595434398be44842eb866a85df1f6c01a86af0d82428c1778f6319d63cc442b97bb1e02486473842efa1461f6c2d986c10d5e00d41418b490afe0bbc1f087f90fda0d0c5d68f6322421d3c1ad8a0305c206fc0468aa285df428c3ed85b3006a1f6c1418b49087e42bc36086af0c8220f43ed8c4f19d640f4177844d074637744768666a15f1f6c1418b490afe0d0c4178b750f421d2a851c6af037a00d436080a11ec5425e0189364a1030a84beb92029e630ad422082831e61419e14187a529361f6c2978a492e321f8a7fac16f09fe45cc3d881b324693cc63d2944f02e24f4433594690e5e44d2566d6e70fa21da4232455d8aba3cc242bc5b5159919fe20a978716e1))) (q (q (ReplayFast.packedGroup 6 0x20ec85882b9204608842b8822d041e0c14203817515da0a6c7e1862d21fe557c13b4aed80ae4e1c53e4ad39cae24fc55681932aed0ae68d8884d00e62bb202fc26f01a605e456986b920ba025435c80871b8228bc1348e5723622154428883b0572017c59a829900ae3f0c9b3829b05765cd45574b35880e24dc3ce817d27c2551a02fc8471b8200b4811841b009601948b88eb700be3f0a15cc6b91b82395c8d888532162021c134904909da08842b8822d041e101c0ba86b91b82395c8d888551076565415c4aedaade5052569c0d3012a2b4a56acf8f05ea3aca569c26f145e09a43604a75a0ba32fc1a44989a71608b249bc5a90f3a5d0a410c6f72cbd18661108e5684df026c069422184424122069c17901a61864109826f0d7221a465f8cc11e8e3704a2e84951042127425184a523b63adc27f86eb1de520866e08f47025e15f42d79049104224dc6e08f47025e04f457689ce904316bc6e08f47025e09a451789bb00ae04f4879977b01c909be30c826f1e8e11446aa426f81a6186453a826f094a04f44c489d5010a269a137c0d326a629d430c82130082526477e8ad315e24efc2ea820f097e0fac137813d131227544f48085268a14dc410853084df2bc49a985d5097e01040c0826f218a5f92569c05704d228bc5698b35030209bc21e8ad5162613145744b35827a26244df4a7582f2034c30c82130b5e15f4266c04121a6517402b934b276e49d421a8e77042a2caa109c4cd0425254e22390228c33024c06944cf899e283a069c0b101a605e441f86191cae382472986b90aee16bc3f2940e8c33034c41f81790c321ae47a3904910af5a1c551483fa81e12748b6872f1cda5404a4c91db0d5d18660698179281e16bc30c87e580a22cac9a586af21e6121c665805b2d3241ecb0446198afa15c47a14213a13a408a069c0b102f2034ca0782130987584472b4213893a129425182130d7221a465f8cc11e8e408c75b8fbd0afa11b4257961528ae3bca109d407094a1254109844515b63a9c2be807b005e04a4426885110a6423c4f188830ed6035c05d978b1dc202cc0c9967084273d1c811857d095e2e542948a7481a705e410980d285bb4124222901e842716bca0382130ae20b7472b8f931c890b76a0382130ae213b424a85af05ba1ae45ca8aa3095e2b6a16ed0191e8d084e82486b912a5034e2d7803b02f2034c10985710c320b7472b8e450d7212bc5c58b95022e12dc25e89fd0dee0c7426f875117450b7603982dd16562e2c14a8305271a12f42618b948c3305e410985710b5e186472b86b92f2518660bc8073042615c42d7829316560b7635c90231f860b7403f4213809a16bc8248f430d721f942be8b2b022e12f46658103271a084c14c40d38b5e2d142b88b610c3213b459a885704421ae40699340844357f475b40d38b9218b459589830c8e20fc110892708da2d5c8f58ea701a601f230ccb490c312d8672b8ded0d72126c5c54b4980e648bc03e884d282a18b459a849b1d292d162d790491e863acc35c87e50afa04a408b89fc966b01cc5518adb1cfe3c3c03d82dd8c5a0b72528c3ad14a124de8bb820f07d624da584c4ed0ae21dfc2884aed810a2682551c4ed20312a861b083b094931dcca294a1789e60a9c5864989825e04a46914987888e2b6a4c2c12727a5254e2d787e4917718f4be74857a5fe3a5230cc619203d205e4fa84e717351f967a1901f0afa58023e4c293167518665848e4482f305e430c844b1fd91b061498ab88c33186422581788c3305e430c86c08f6f3ef49d24619813618623d7ce3908691eae869945d276e16ec73b45dfa932015c020801721a651749a593b724ea1cbc6658435090e12e42ef821d08320c74bb187510b5e45fc5d1862315ad18660bc86190f43112c838461982f218643b0c44b0d8311346e9461982f2186430986af807623ca30cc613089600ec0288439087610d466586150d7e005c7ac85930c32021cbb185af165641ec10a969921e64d0230cc051087617ac01d81fd1d41184e21f95b68c1b332caab45e9828a20322c5d5912c090e3642a845508ae459c98993588687323484c4315848e3e020bcd05320a205e418a834286931e745788047080e4ca499a85a909fa13ec25f883119be07dc9f090e904510d0e7ed8e551f82414482a8c7b1f22011c35c82a12fae43044958dbf1f1240849a59087273a10d20bcd05102f20c5604984511b7d05e68298fdb1caa05e482886b906863e4412885cd06290d0e0238cbd19725d8a13ac02f2d5d05e61a1904720a641441a481791b4a3f6cb60892704ea1ae47e080952a4a3d120bcd0531fb641440bc8f910b9a488448e90b927763f020bcc28702f245dc75a8f451fb6414435c838c8693414c31390471fb6414435c8e5518f63e441a4918f1b490d268288fdb1caa01fc42a91672442172441d91791f82011c35c82a12efa0b040f682471f02184a1a1c3431fb6414c82886b9069215747c890ef0b9a2cd486982988abb011c971837f8f5e432c50b43498ee63f6c82886b906fe3e442e6864d124222348288f910b9a0d240498dbf24723f021bfc7731fb641441bf81791caa157404d8dbe8abb1ae401491970c5a3f021bfcfdb20a21ae42ae8e5500fe21548b390ff1f810d0e82a905120ae0d0c82990471b4a1dfc7ed86b9151a) (ReplayFast.packedGroup 6 0x11346cb48d3887e4cba41fc831119e02c441f82d185a23f4a467c09b1c9120c64188d8d119e38b4718877f0d6e4e7a467cd8d0f76219e2258fe6906338ac6c68fd909da15c44c447bb89da15cc4c4475d822a551a37fc6b9058905260cc8a9c826320c41e8882682071254081405f80be052409886cb887e18ce225903a826304c404981490682017a2bfcd2b0252357215cc12b1d0904c609882b902923314227c6af281e12748b6872f1cda52648ed42b9857202c21a0c44b06810ae602f81490eba017c0a4863300be0524098817908d215e49e294ab11d22c8415c82690dfe113c7d342b9857246c46f142b98b520ae42bf41318292017c266805f029204c430cc44b20d104c602f86cb0262014401d81790ae61eec7488439210e16bc66584350c323c223ddc57308d24e1447788e722f2237c3fe8ac31e111b2e04d8130899b112c73741318292017c09884cd02f202c4319846908f623a44778b2122f2015c03f8d0f1cde096414a82c128362caa098c0b100be052409886338d8a0d062268dda82630df4266805f029218cc065804502ea04c418288d0826306f413486ff15ae07940ec81e9137e2a5c565810b068253dc4698867026118ce02f817908d2133423d88e711be23bc47e917911d2226c59081bd06fa052436587bb08d24edc92f86328f77398c8d88dcc8c674d2c256846909da1ff4a248547053618ca3aec44d1a1d1bfeb4a8d731bb518ce1e482c327824b4446791410f761d7431946cb9c4a4e2474c44cd80be15e40bc42f78de21bfa0a4c2f70126052217bc17900be052417b8095099a586a2c0c003001222fa266c43f0b0211a486985c926ea1b2c6be444f8b522b5a098c44d02610bde0a487ab02920bdc266817900be11a42bc8a1708d24c34477917911e2221cb5393bf0d7e113c567c3eb29dd285eb538a16899b017c0a482f722fe1afc2d784cc889f35ec2278fb0942f33d46a642f7812a052602f8a1712b2052417b8f0895870a6c9db934b00760b0412396990b5e43cc5959165042a10d250bca170292017c35f817908d210fc5618acf2c3616049c19435295645344748f85000a00bc43592131d1a2b4e7d18ed0959f2b0c78481489587017c50b817905ee586c35f8a85a8664e0a17bc14900be285c00b803b0d7e05e49a59499276e15e435784352ec616bc17b4a7584a217341034a17813605224acc43f2a551b064fe84e7174505260a480b085cb45c42258d288293017c0a4844d0896377a0a4c05f02f2052417286c08ffb4d2caaa893e8d831afc134826f0d810b96234844d05ca15e42d486bf29564534595802f05325ed468c42e58d7e11a42bc94ab261a45346b688e9001213b49288d628293017c172843f02910b9602f86bf02f20b942d482b90af215fe14a8b2a85cb017c35f817908d20b942b7930d12b21ff46848e6104b223bc8bc857f05811ff62b7895908d215bc98688e909da1ff444d9251002a15fc904495988d2254ea19930c85cb017c0bc86bf08d20b94bbb857309da4e144c188e924a21ff6711844f19fd0b9635f8fb728664e12137d695159d034e9c48d2080bf017c069809305c9041624392fc81a7017c0bc8e5901a63e54018826f1e921ff4812846d020a00ec4a9917122da108c75c85c9092a15f425781292c2a01f477a885510a2214c44889e311065d5c06b80bb1b5202cc0c995c092a705e402f80d304de041401d8e591e92412c4ac8aa2820b04143fec7fd107e39647a48f950062370c12791711d72049c03e885510a2224442389e30416003400596c5040d1ff672c8f4920962a8c24a940f01611f96803882885cb370c2289058820b0b9481240d380be04140694349af1600bc821887e81a7017c0bc826f01a639648258f490aee011c1a480b100a210e484385af199610d430cc07f1546214c24a888326824e8410e821515650d260588f49209615dc023934b276e16bc21a82f796561f9410a934084df017c82c809b08a2370a110c361080e453a082c0d320b2114441f8dc281a74094222905880bf05e4069826f00be088435c905d012a1ae46e089530d7237044348105008e330465f9762820b21a435c8e5705ee412427691b110a642c40828aed041d041602b90492362214c8588cc1197e011c203830502ea04142b8952d172e492477994a31d5a1dcc24a83b102022a144a042f78d721862110c0d3012a09bc110821285732c0c20385a92b260d22110c22100be09bc06982b905ee306472b8e5d183a341c12c85a9127a37b4095829515721ff44ea42f782f2034c137805f04420ae417b8dc717de2fac2d4893d1a46083c14a8a4102ca285c69e42f781a609bc02f822105720bdc228905c85ef011c77e9499005216a449e82f715a60a6c10782951e7a059452042f780ae430414d8ffd24350ae615c8dc717de2fac1a442b9a932114453a422180be09bc069817905720bdc10782211a0e36f43bf807f10a642c4561422182f2034c137822100bd2bb62b8822c94ab390c38542f785ee0886228822091a304149a542f786fa011c0fe81bd1b8e341c6de840709da015cafe85711a460c140ba8d7f020a10f42f08aed1b8a29f452a8a6b270e0cdc34982f7151e441c46892d295db11c4b769764820b332ca9c8104857309bc1094221a0ba370472b9049236213b442a885322ce)) (q (ReplayFast.packedGroup 6 0x6d40ae83dd15ba3f7c7f996451a7a2b0c03d86b71a510f766858cf71f261e3a0aec057055a02440da81b10326028423980352932110c0ae83dd02d25f8422dce391d2210f21eec50d07ba117c76784ed1baa1eec8c743dd95ba0f7422d89891f462b0c6d2445b9baa34f403f43dd9aa226246ae415d88862b7423980351a16343c67d8f9308d211ec47488e723ee237c9bb8ceb1a0612b4bf08dea81e7113422080a102ba31842c280f30e2e1614239845b197613c479a93111a5503ce1ee80f30142143423982831e62064c3c98d111a8e4e646964793abfe16143c98b8909e2435c68a4b8988d62e240408d290d561dba1eec0a11f163fcc239850d0b5e524c56e81892bfe0f745c492652c89318622080f3014252640228c611a22351c6af84f10b1a433468f8de11b1218b403f935910aa12548b38fa722a1347e7218e9900ce0a0c8fc94751aea1dcc84b4c618142526423990cd0b0a3c1c630845a997731e40708d4498c352642358f072c9e1dbea19847a88b7343c0708cfa81e702842c2845b01e61c5e6888d470ae634b2079c58501e61c5c3b78d450ae634aa38bc7170b0a1e4c63084f11a2a34e4bf38f691a6531862358b892622347c68d895192a238ea5c4d3111a291e4e63c8d170ae713c4988445b814215cc2c2949908b634446a38dab09e226246f0947918d9116ea4c847308d63c1c22d80e11f6d116e6a284f108b51dbe67c8d030ede343a2b9c0a1219a15cc6888d471abe375cbd68d2c8ae7524c079846b08b61c5c2b986ab1ed23cf46b78da51b0632ec6a047179a063d5c67b415d88e6110422680a100ae5264286815d06fa38947a0947b036a14142c2813d252224fcb2482ab05961e4c5c48d111abe34b454b81290936426c3c389c9136a272c9a583bd0e2e3cac4eb4b89927e0a6c2398f4901c2318467d8b891a2d3d262358d0f2c9e3d227a0ce251e823e2e6888f8b1bad3d060508e251e822b7423990071baa34ac7d08d0ea00f03847f9ccfb1ab23f8eafe8d169fbf34ac6878d5d0afe426a7a0c46b1c4a3d04aff4ea1836a47448e5415d814214340ae81b5127e32dc746c2ab0cbd03ce23986a501c2354467d80f31a2d0576050850d1d1a064456e850d08e616bc7ef81b31d4205727efc93f058e28f222dcd0f1b0e36a46a280730c5e0d8c22d96c29f6f35446a6846118f116069c288e9164216027d8c44b1bb53e9e35b8ddc9f4736a435b8da68f771adc3dd8dd29f27343c35b8d0c9f1757f46964f89889637727c2d3d7026a175c89a4e6d80ce0c142ed8e6c9ef7112c6ad4a5f85061e6c36c8a5f076d3dbe927801504f53d5e67c8f6f19fd3d266ae96511a553d062b986ab1ba63cf6afe8d288ae715cc54b8d268ae715cc8dc938928de125401890011a313cd603986a508d63f8c004946e8edf16149bd918b2f951db63b6876e9e63015ca4c9291127e0aac3c94f07a4aa3b4663684a1226d389602b94992fc23a1422142b9825e0ae2555c8fd2ab5292e2eb8e2487bb015c336847322fe16bc0468a4b1da206ec19383dd150619d45558a7a9da30cb408d843d155717d4b3d8aaa8f275acc23287931c3616dc21e84b323f25e5a3c9d2550ace11942b484b3226a1f4c8fc87930cd5057632f815d003623ca750c55f2695197e29e876d0cbd3a6692a8c6d2eba4a82748c0452a793a3602b939d08853a1671c93b69cdb4b7c30a4e4991de4e12721c4a12459389689a81549ae712549d14d3d8ae611a442688df0ff933d685a934a99d711a42b994489307111c72548bf8ae6260c45f4ce78536544a65cccb90459334680085db2da1331694e8863238532ee278862f00ee58d441d845b117932e61b196d28edf1dbc2324cb78a0a529260ad4ab1f1652ac60a914c884f193432485c908be3b1c2134ca7806a3c2262fd2531e81234e66f91fe85a3234c1684c19a31e117c4c44bad852a1392531c77f10aa214c8b390b12d26298a5d4c02f21112e9e243852e97430e049d34b9f8efe329c5314b9b852a28e25cac7b50cf91ba637480350dcd2e4e128928287d30fa403f4b8b805e4f325b1c8e911363cd240bc031258e46b497a44cf902e13442674b618eee01ecb9b885308be56c25abc5872e6e117c9884b49a4a6247487f4b45951a077c5d24b35889641da581c44b1ce12a5e24d85852ea90ff620083fd0665258621c939d12c1285e4f193048397072c214483f8d5a56aa418c43f20610416a07916d0bae041425545df87765dac2f9444f99965baa098c3b107660a24188406d826201b2053c0a700be062e7ef817988963fc2053c0a702f2017c0c588d30126285c35b85de8317024c72440a780be05e422780a7089a113a053c0a70315113e0538e4882f3017c41f8857152e02c40bc805f106220fc54b88d30882113c576934b095a15e42348f0916061adc7f384ed15462cd498884951db651dc74f4b35a5362424a634b0395da2b0c4334aed88963c8a561c46928692a5e04d883f00be2a722c0c62d0b0201f242bc44b1c6120fe418805f1b3a05e441f80b11e3a38ac22088570f3a113c7e9857d08da12bc8b88e9d00f604a4017961510a2214c76c89e3110605c4a1b80bb092a064c95280d690af3c7471588571fb1233e35088a0907f017c467483180be05e4418883f152e2a762258a16952f110422788d2942f) (ReplayFast.packedGroup 6 0x11ccb4f829b152e1d842268131008a011c07647618af2115c22a80d310da04c435f93148b2301148a2457989aa10fc226876112a615e42c285930b2236cc6d8961b238a36ea3b0c47301a60ad4436807909aa254c4788a9b0ec224560d684f9122a46fcb4f4a9b889a3e0c2c2895289ab3094436843f00f211344788aab0af216146d98db1109e46dc08c8d2125f62a6c03d8d3b10a202dc26a4aab984a30e406982b5026219042398af301a621b403c82b508e65a7c14d8131155601fa61cc44d1f1130964a9844d08d63e224a9c0d310da254c09848f181a621b403c8c24907b15a42b58501107921b6478843f089a21b23b0c5790ec12bce2c88add8dc6029a4b0cda70b9a359a478c44b2932113409880d30d7e19049a588f1228e2fdc68687ab0082434ca2e97631b0a17244068dcb2132087c8b38e491ba523c62268d0d089a034c098809521a617246ee8d5b1b0a11acbc1483d8a062b72405c4b90abe202a362d4ed0581179e9db8961189a595a2dcce8715e50c4684c90ff0e325df4a5c81f104c316e42f3413182621134130843f1ed211340988d6901a604c42268db504a211cc01a8db9062235f21a0ce1b08c904c61a08131089a20f42398035008223cca4c86c51fa24b22362cf6908e600d47c4809508e600d4362804101a627a42c2863111d223bc47891f7113645e44438c392816246c6bd93bb1a325ccc6994d7b9a365ccc69a4c3998724eec6a595251acd30e66a68acf1af527a615a8d6d1b963dd46c0831183de30e2098c83d089a3ec47b4847301a60ad405880d3056a27a41888473026127a66f589e908e600d436295ff00fe2c84474847b08d25912743d243161d37ae0698473006a0ad4b4f8e87276e31346f54e87a4aa52647684deb884234f6a1892e88d8b034c35986c51bb9347e7af8d1e953b029c3ed85ad1e9e4b2c49d46e7a70e5cd47be45ef856a0a4cb4a8269157114e635991af0c61090e7fc8090835304bc54e413183524edca4c928f08ca128c25f9171026217bc6f5893f063a45ba0d4d3b7293245c4239803500ae034c15a88f3003604c449f8ffd270e06a4aef95c30a723cb427d855f0dce1e7c1478c8f257d04c601a8e1b25d2313412186f516720acc1e9828f06320f343d2817d02610c46239803501a60ad41884d1f88d61accb404ca385365a7a1a8c35106651b1e15a84730d3e1b1c02f4c6187da2e2a54ec12b1d0d27a62c28e9090bb060465192a28cd311ac2348fee847b18b411e40d381a62a72204c4152f0e27a2188c0572d3e13e42328e1b087a12cca4c928f23f244d4058935b0f3e5184373960c835324fc05881a903b2074c6f5853085cb05f4a2140d3889a034c21f886c85af0d849354261887e36da09acc61258d034e04b80d281db34a468c80ed1a35034e22680d31f0604d4aff82ad127e064c05082610896356cb418d2884c3032c17241358882034c2268f831e0e0284a4c82612bfe45c409a8d5f1a5a10246ee97c51b1204a481594ed213504d6a4c826100ae45c42398d1f05ae0a0c3d2942708ca4a3c33485b50db204d420285d706220c6cb3d93b685af0b94017846b00fa215444882d710ba1aac6c280871b4e5e442104d1fa93213e469e8465251e18dc68f4f0786820284239844b1e0d2176017885d28dd102620497b69e6331ec6a5485d8af200bcba98d5889ab138c26a885c9e0f37740708d5a9d9f3da46b64e918af2372273dc21f1c861eda717d22720e658d2398c31309461cc2712c2f51389318684896348cd30a0c3d28c60861f24fc131c32d04c50b5e251849d251e434423285d10a4219a416b866284c32bc48c197c9015e09fc2ed8261290658ac18743118ea20c444148ffb075d37ae24e967484c3011c13097729a3f4d2c27c8d1e9a7b13e4232949900ae4a4449f82c71c3610f425991f91011347e259855921a21e7c2974aab95562152675c7c5105929265249196881315bc3cc86d908124104841928f2c9919a63348615226932ee29b8615097d32e62d48799247d3186a13852e81a7034c54e4b89892a400256ed045266108f62788cb8807b00f4a5a823d22b921be66f886e8f6f4cc466f84a90f6e4a82306c057127e3ff40d481d50c19153e71a854f1c5d0f76286847307b91eee097812b1cf51e4e70d954484833fe402b949905660c6c12182408f1f4c9c50d460d808a1832120c43d1996090238bcccb0972141c0ac423d847a0f4a35dc4730d3e1aec05343dd8b1a5c920aec5010acd03ce239869f1fee029a069c44d01e6025c21f84731a0a034c01a82ad1b6e0284b0d979f02ba367c1ee8d3b09e21c5ca478d7d00fe4d6442a884d10a6125441d908f2162575cb1994a306c236ec3b986d3080a1f1c96188292e6634848d9855b16251c5e156815d07ba34ec2788473006a36dc6be862d00fe4d644268495129a064cb5b809087bb367c1ee8455291e4e3c9888d2087bb11cc01a8db70e2e50d20aec473006a0f746db40d39b72341423980a12c365e7c0708db71b7252446da815d0d56034a38bc6b71b690f7603f885321621dfcb18966f092a126c2e491b31a41057621f8db52cc21aaca558d6881e7025c22680f302ba57fc0508f7b0b0a015c1568091032656b427883dd10fe072426e935887bb2c84435950900f9057602b82ad0122064c0508473006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d9a1eec0f308e600d4287834f0d76113431983dd01a6026c79085811e150e36843803b00a21ebc21c434f869e113423a85390d7e034c04d801708f601440798439096a185402d94d306662a5c1c691a508d50e3622680d308ea1afc1a7803b08ae112c04392c7071a52aa23ac34f01a611ec07984730a1e026c00b8051087212d430a805b29a60ccc08684b3006a18c404990870bd611d42c2825f234a5a641aa85930d3e1adc9228a4f1d3e1e5c9af849b20fe2e6a2c9c3dd08991616226850f08e6034c079803511ba161434f86b7248a021c90f92c705362154a898fac8b0b143c226834f07ba11d6069809b15d9115e2c2834f889a18cc2c9847301a6026c00b847b00a203cc21c84b50c2a016ca698333006a18c4bb3847504be4694b4c834f286611ec06996990242113435f80f308e600d404d80170c6200ec225930d1d7e3f2c22b807b2136244c42a81930b9220ec49f94e9045111d6226943308e6034c04d847b00a203cc01a8017089a10e425a861500b6164c31986bf0966421c2f5842b0076112c986808708ae4b1c40b88550ee6459c41d915103f611d401281ef1d9a09e414d83612cae1c6c95080c88c6711cc069850f0136005c23d80f3006a18c4433410d807643c4086459381a603cc23980350136005c23d86310b265d9a234d2eb127d113631986bf01a603cc23980350136005c23d86310126421c2f5844d0ec21dbc36585af089639a47118469270601dc31688e7117e237c33446cb8ede1d8423980d3013611ec04980f3006a005c318844d0d9607f431986bf00a210e4256861500b6534c25a825f06665a648d28121089637bc24d883127625aac47488eb23ee216c471900d01b22514274483189361afc22a845712d62e7c47f890513c6238c44380d909d24a244a2476f81a6026c049975e8ec311cc069809b08f6024c0798035002e18c47bf46cb88e6034c23d8ca701e519a697587fc8c67034c04986328c63014430a803b2ec63c22309c83512bd11ee069809b2c3611ec3188539087e54fc309843f2c4e034c04d801701e600ecbb1461388f6034c04d961b0c6214e421f953f01a6026cb0d85930c621afc23d843f0d96184c2349383229a52ac4748005193a19a2365c47301a603cc01a88dd259111ee23d89588d6706d48ec96528d570fac8ef807e82f300d40bc46a588e603cc01a86ca8cd311cc079803501a62b4c60a46338a1e215a318c43f0a1e4cba23acf091f710d763cb8a4e821b0d74b4c40f381e611d421f810d1ed2034c079850f0126179cb2c927b006201f442a883b27764cba2f3ce171c52392c80b8e1c821b03cc31980f3021a179a301cf710b9a3f5a2f3c0d301365e34b0d40f381a603cc01d805122e215e68b6854f8bce23ca235c44b1d0503ce079846b106203cc235843f01a615e42a780931c8d15e6069809b2341153e069809d1faa18c447497d71f6911ae21f846b01e6589229cc6bf07b911ee04980d288d710fc07980d30a72027423d846b01a6026ca1a961a8a7303cc06985790a72024c2a7453981a6024c069809d01365e7c7148e4d1c96387431888ef11fa1acc23582a129724dd430185388af303cc0fe80d3013a024c069809b2f3e38a45b186308a9f3da470b447b8d661aac7eb4475887e5892079c0d3007623cc287847501e6034c07685790a9e41bc7318f531fd211ac2c986b308f623a4beb8fcc8a9f15e423a850f01e6153c3348f251ece161431888e92fae3c5a334c47501e615e459a850f0af2153c23594350d564eca2a7c54f0af3034c0288439096611d400b8615020a495489b454f88ea034c076844d210e178428780f31cea38cc23586b329e218c2287c09d01a513560778c7288eb026c06943dd80fe2c84474858d08f6115422b850e821b17248b680d281e7043432080d308e6027404983dd01e619a423a8a5908f6029c2a780d3013a11cc52c876e87bb034c04e810d07ba115422b846b1fd63c9c069809d012638d42c9935d0a1d0f76069809d0126043426a83dd1e3e569471643dd8d4a189c06993b70bc20274049805107ba4dec47488ef164223f433d829b118e595c0c9807f1c06533c6fb44d581a602740868feb1e4e034c04e80931c6a4d74a1a447588e61b8a086c10d0d5e034a226c585089904360868475021a13542bc846b089641aa2bcc45708aa1afc287c0d300764c5226ac10d01a603b42358b02826342e48c9410d821a04c42c285931e2104c608686bf261a23a44778b2123ee23f403f80d301da421c2f080511c42389c31390370cf6172414d93412cae125494e8df4821b034c07690870bc204340988d1f0b0a164c7aa41318c5a1afc09894b912564524b7686490a1e11362c98e0a826338442c68e64821b034c07690870bc21afc028930d26ea23a447785c9164247dc47e9341297201fc24a8e111cca5aac94e8e411bfe4e3c69e965681db014421c84b3210e434ca2e872f288a12ac8cd80f101ca48f4a1f40d3889a04c406986bf0c8211cc21f84d50af203b45f28be7021a523c3b08db12d620b9447847618b0a1134436843f0af203b4a47845711e201fc3b088550032011c41d955d1ad20a6c7668d7c81db15e4234844d2c8a23c407684d501a621b403c82b508e62452076c57908ea15e4234844d2c8a11347c180d310da04c403c86bf056a) (q (ReplayFast.packedGroup 6 0x2aa66ac46f19a908ae37c822a9de31b34bf14ce999d200d2777c0a500693b868538034817b02f401a46cd8d9a00d276cc4a323013a06a868e8080431bf40104ae18df65d6a245c48b15c1398e7318dda84571bc437b86f309524cc2113c227200608aa76bc4511b793b4e22888f09da357f46384ec9abfa23aa75ecdbd08a236d275dcd1f08a21ada5cfc571173d3ae624d85870eee144275bcd0d1d6b11146824eb3a5ee23ec47f8eb3249d0dc628483709d67278c00980d69c0f111c7034ea7888631e2431c0092c451446278870b10c6144274ed1872b4d3a562eb84a923653a463da843e9b6336c422896fe9b63372c2228db08717114423a41a78936083c96382f510aa2144afe88cb13c63a3c9f280dd025655fc0598db518e214143bf81a72c820e2a226c44d08e93a3ebbc820e9d0f24e4a1081009cbb04ac72e4e7fa02622fa72ed2c710aa214444889e32ef25ad4ac88e5c95532aa442b4e79a026361273ad017117d39962228d529cc711146db4e5d8062580a72dc4451afd396622287969caf05bc107899706261cb439994ca9cab04bc0948c2a9ca727644e48381138d3936094899696e711bc5b94e49a77620c2722cd97088e3f5a712c1291c493906418844510ad38d68ff80472d8e108c2ea8487097238ce19685f526310cce9f483329c5b030c57d8dac8f4716943d1446b99fa11ac68643a7874e34142288e4a9c571664b8e4e27a776370a710c4470ec1387e80b8dc2892312443634a519556558462e4017802e294256ac01715a928be00b8a2e9c3b005c91740e3802e038a70cc0172901385e00b97f4854f005c1534601802e1802364c0170d9124ce00b89329c13005ca504dff802e521a5f4c01717d12fae00b8bea998f005c6634dfb802e417a6fbc01720b532fe00b8cbe97df005c5f74c37802e30da664c017199132d600b8cb4841f005c1074c17802e305a6fac0171cb5306e00b8c1a9bdb005c72c4c99802e326264bc017192d37ae00b8f4a9853005c6144ccd802e3332661c0171985325600b8c9498af005c62b4c3f802e30fa62dc01718b5310e00b8c429a0f005c6834dc7802e38226e2c0171bf5370e00b8e1e9b83005c72e4dbf802e3ada65ec0171979311600b8c449b7b005c82c4db5802e370a6c8c0171f2935fe00b90249afb005c7e24d7b802e414a6b5c01720c135a600b8eb89aab005c7f04d3d802e3f6263ec01718f934ee00b8e529a47005c8254cb1802e32c268fc0172091330600b904e994f005c8234ca5802e395264ec01720ad326e00b8f4498e3005c6df4c5d802e3a5262cc0171d6930e600b8eba9867005c7594c2b802e348a612c0171bd9307600b8ebc982b005c6154bed802e39fa5f2c0171d392f0600b90549757005c6e24b9b802e41325b1c01720c52cd600b8fda9607005c78e4af3802e3bca576c0171e992b4e00b8f42959f005c5e04ac3802e31c2555c0171cf12a6e00b8ed6952f005c77a4a93802e3bda542c0171da5296600b8c32949f005c778496b802e3bba4acc0171df1254e00b8ee0922b005c76c48f1802e3f72477c0171b8123ae00b905091d3005c7a348e7802e417246ec017198122fe00b8d7e90db005c7d54867802e3efa42bc0171f6520d600b8fc09063005c7e14829802e3f2240bc0171e1d1ebe00b8fc68f43005c8134797802e3a9a3b7c01720451d8600b8e448d97005c80f46c7802e3f4a35fc01719351aee00b90288d6f005c6de46ab802e371a352c0171aa919a600b8d908c67005c5f64619802e3e4230ac0171ee517a600b8f988b27005c6b5458d802e3c122c2c0171ed9160600b8f8e8a73005c747450f802e3862266c0171f2d130e00b8c58896b005c62e447b802e38aa23ac0171cad11ce00b8c1c88d7405c67f4457802e405c7874213802e084a226c0170136587a225c017098510fe5668baa87bb50c42f4435d88a23c8a1a7c0172bdd0b7600b82dc85af0f4c0af427191225a320bdc8250dd105e60fb90d0821b1d1c3da8a9281e70a6c72840d3893658c2028d65702e206d416b94bc802f11cc0798035069e005c3d0847301e600d400b844d08ae10fc0bc86c71585005e086817b01a60f7402884730136005c0798439096a185402d94d306664694226843f069e00d42258a971d81043623980f3006a0d3c2268179087e115c2c683dd01a605ec04d801700a210e425a861529a6097cb4c81210d5636a402d833306aa043484385eb0966143434f835d2acd05ee2258179089a10fc22b858d01a60f7407984730136005c0288439096a185402d94d30666043484385eb069e00d401d8087258e2154429827122f2220c83c87c708d236a41f59139159e064c9d0817b127d11a62598797080620ac414855908d105e607984730a1e0d3c0bc445788e603cc01a80d3069e026c764444d81e60d3c23980d3006a024c266443f869e11cc069809b002e03cc01a843f0c62186221fc44d087e03cc1a7847301a6026c00b803500763294bb1902e889b11cc079803501a63c241eec6a5069f0f7422684570a7211cc079803501a6143c04d834f0d7611ac2c0844b1e2911ae22680d301360d3c22b83dd0a72112c7ac4457889a143c23980f3006a0d3c35d8457150a11cc079803501a6026c1a7847b002e18c4225906488af11cc079803501a6026c23d80170c62) (ReplayFast.packedGroup 6 0x2541078ded0a1e341c61296c10256126c49089e31d1d0006107809b1c3a000471384cd034e30e2000ce1d1a7a1adc2c08c3315aa01f4127812b10aa2144448884713c600040324e279c3a083c04d807d10aa459c71396c10c2a069c5f24e279c3a35a40d38d90884f083c21380951bda143c6fa8d3b08f65b0448e90b91c4d109e107809b00f2011486a8bab1aaa2e6c6fd91b10efe2154426885322ce42c422387a1084e017c94b969f15260a6c86cd57d0f5d435603c809b21aa348c69e86b70b021a9c12790c30536111c365969f21af18349a550d5813643546da85930cd21a9c0189380a1ab00a403e885522ce435430a818b2702546c34f80a7252e245409a886ca1ab00a403e885522ce5b04863cd91202635f2456cf691159403e42d889b201e035a862d1a715592aa615093c9000a562a2e9c5d3254122b604d8f93115a2aa404a850ea16b025469d50af812a341a554caa9012a11ec80b8474955302546e148ad841e2aa445690af01364b1c42a883b27761242456c09b0b0218542c982a1200a00a403f958b0c3221544288a85252e20ec4f185390e9204ac45650af841e015c31792c710aa04d441d93bb1d9a245414d90b69553026c554807900ae0a3c04d88bf0b0a21b4127883104d21ab450f9747218105e60bc8226a14f1a9cb6094c52a494016014847109da43dc03e80152009428e2508422a143173428744538c6a114a60ccc191b1942768ea8dbaa12b377c6cb91d51b953eae7d580a691af1a9435b91d50d5509be13788d688c357642305089a12a019283fc5c90fef18b4450864b0fee5eaa7e6c58f1f9929be20a87ad14dd41e60c8841514d541de1f5877f071141ce653876b12d53eae82c8faa99d742646c4478b8f1633aa837c7772095418e3d2852120020a3a830c6cd0c6a5cacbf4974aa0bf1b3431a8695221e518a82ed10527e233a2515c5930d6e083c3bf8269145e23bcb3f85cd21de28aa82dc49b1611416634f86bd014d415e3bc877f198133863bb858700fe21544299167216233847355055808a44b484c505380360f72828cbe5126a24525abccd716ae1af4355504f888e41363cb893512a5412e24d966500f5412637b95aea08f371469d8511184908b63bf807d232e214c22f90b104592d5e94b8cd718562d5c3555043a30e43fa81bc09b0cd140c604d8c70a05f240c8b39548a05718b48cb502988a22372813c45111d53b7676e9456a04b1ddc2c3959ca04709448aa4e899ac204ac74450219e4a1a9280fc047010d28760c68a198d9a18d477083ab0cc526462449002838307044c88a1d143122d645a8464a037562401a5015888e40f27c9cf931755401e27f8465094e5322801d35f215e12aa7fbc5c922c93fce094807b005e21444f191c29f0f1ae47c34a1d838a28727e8c5890252126c7e84fef8d721b0c6f14feb856a48c27f4c5950b1237427f0c2b507d61dfc51b8a452e1628f27efd1f70efe5e64b254fdd9e1255fa7edc8a9058101a6060804524920c145c385d503ee01a41144fd99ad629d635c88e68f0329d468c44ef8936162409493110f0e01ec7d684ef10a607f444190b1251207443c085189ddb3bb42238d489fab15f42c48ca69fa7111c42b4cad8b3213e465693aa9fa30faca9d4fcd87ea1ddca6f4cab89fe119431d8ed919563ef224fc183093e1e447154fcb825e55fa7e4c5cd24713f1e094812f19ed3f1602381ca9f8718b445f4fc18f5e08f45494b2f8c7a18ec950842885ab2cbc16a8b749c8f111c7234de9805a00ac6f44fbf91d611446384fb7888e1e827abc4a52785398e7ab8e62820702cc0814fb59ae64a7275fc4511d7d3b7e886807e95c350c476f41a9835204a469647b788a23f5a115c22b27462b84a4c84a10f6d3ece8b88db09f63599c0af4e5b9cb636f27d6cd911ad200bc094858900f64c4442a885110a635f422f84eb1076278c44181ef1f1a07248da82789f571ad44784f999f322bca7d3cdf71f4711143d04fa183da45727ccc44512a53e5e0c9964123c53e562868589032207241cb94469f2711446fb4f91888e35fa7a4c5891e913e3e76986689f1745c47964f89888e1b2a7c1d01711d127be4f6847d13dd396672c8dbe9eff2fec2228be69ef7374c2228db29ee70fac1f4807f10aa214c8bc88832cd120fe8b886ca8ec719b441f437fa2ee059c0608a8d0ec60dfa7b8c4b311a53db609785892ddd3d9e223845120653d5e223845120753d5603f908d24413d4eae584a72dc93d3ea4c8421251e3d3628d846487bb108c1ee84249e9750842104f498efe599403e4f4788a2111c79d4f45ad663a627a1c4511bdd3d06008950302bd3cd6223965c9e5b114468f4f27a1fa0c4c39993529e4b11444744143afc22e1c198831f0285383e2288e0e9e4758c4b2a89029e4313c40984f1f820a112a78ecf5b1d593c5662c870b149d392672480869e1f18649dd8834846b19b411a405f8d3e448c02f451189361442784c45115e529460a3870b14a13c1eb60877f2b753c166c893bb1af93be62e6802d04aa538277bc5390e162a12234c74108d10c46353831094bf101452f467f837a19fa1bfc04706fd25a648689689deb00ac9454ef380624f3a318d5010c6115fe15c857e9cdb0a247364e8788da499a570c70515c132266448e8680bf0ad402f40ab8a76))) (q (ReplayFast.packedGroup 6 0x23b4b6b48c580ae01fc42988830b1244e40c985cf127d22f66f58c791552205a3dec0790161173e14d8f72881b01e402e80b08003000404d8eba877f21541dcc83b1736219c1508e09060a06921b7cf8b0d6d0006000836986d2026c8574369812a0e2a130c6271b8a1d846e1807509e2106c23781a511790906278841b08de552a0d2c2a10d4e459c8bc883b1f5e0b043a485c92a4500060d28001013606f41b782411b6a19a45d58c2b00f657f442a8c71107606b4130957f2e620da445f426180f621444f1884d211e21548bc95fd0c4e1a9c489802f232e126c03984f1016e2c3497c953501ae03741e194ad024624fc0cf829b10ee0b04161912b2e3d090601482411aaa2f94095849b20a221b4759807d166a2144a0689e301663bd2120c241187246c424d95fd10a22f044f1870b1dea57845494241848207f4014837d013606f4206814711a2189c35391b1232e21543be87750eee459c41d8faf04c23f4c150920921024e9c86081f307720dac2e788cd118909868d8885522ce3ebc47e91790c4e00a4353919700f210ac556829b21820b0416193c10496098433c944d077e1ef48a192d491a335a46be95fd00f635ec42a9731115b20ec1b4440da09e0e248d8885113c6215441d840d1556126c77a80112efa2a6a206c389236221444f186a700f2026c385840d2d3e0a6c8608dbe881b46c442889e31e2a401462e438980522a5c48c8d68848309045f2849b2bfa01ec59a885113c61c2c77a95e1122909060148241099a30e48d8824f0256126c9204241813609040d190c707120a6c150893f1fa50e268d8885522ce3ebc42889e311fa45e431380290d4e465c3bb87750efa111c86082c327820b04125824f04c2315c62d85390cf2513424d8ef5077e1ef405a895a8483111c826807904822a5c5428aab0d4e093cafe90c31946293a120c02900f201f4426885111be278c3858ef71ad2093c35390c305365a7c1208f1486df026c0228389121a0dbc5f78beb081a026c1b78669175605d41c488bf1b6a0c14abf844d8d4e0a84840807f07c22154426916704e6557c984436f813605d41c4830506de111c3d08d551bf6011403c88d12d3e0a6c456440d83462e1c060840d06da04dcbee436f9da60e24486804506de311c0d18b87271e0304206836d026e5f74561900519790dbe014817507120c14039844d09e201f41b78855109a214c8f591671076423c858892112d2189ca9a93092df2239442b87730d76575c2038aa092d335fc55b8d7c9243005420d8d7f2efa215a226c029152e2a6c31386a723620a84840919710aa0f843b9883b25760ec21b7d4990052026c0ba8389060a011403c807d10aa459c8bc88d12d3e0a6c22686a71f5e4c2485f82c30b921dcc12383e127e60dbc4b4444d8ec643046de438981360e242c986691cfe2eaa1c4c389099a35541278dfb2362111c3d08855107601e404d844d2d3e0a6c9b387ae915b21a48608df6889b015c02f90bf08720a6c306442788e225321c4c02902ea01e41c486150316189c8d88ef310aa36748b3883b080e0a4c436936728b20d8458583b3122a1dcc278864912e619c462f438982ea026c3718a2f04d21d8c516424188e215c43fe41a580020694b66844c834f44b493e41a581363e4c7b48001034e185481b8031034a2f94095849b126a24544368eb300f62cd442a9731107658ea0d2d03705b65b3404d8045071224549c780c1034a111c363824115590e2630a817500625b3404d84f110da18bc03e885523d620ec55b8ecd0d8e0a6c02b969f270e28bc1348b350ae228a20d3c09b034e39fc2c941a7a362215441d84511c9100064568001034e348c85a8d3d1736083c04d86b72362215442891671076278c7d785c9088e1b2c1c48c3322ca125477a80112efa219a1c4c079008e2e6c04d838912d6068c060840d29e62ab21c4cd3d2ac2219a16bc14f02960e040c98e1307d1069e0d38e27034e026c16b8ad5084e42bc10796c1124642c4903892113c6211c48e88e121721a9c3bf81bd14a202540d18c1b182e3094095849b0056034c82d8ef50a2e15bc2c38ca50166002c05a845509d65ae40af87b306c214cc844838894a32944555849b1dea2e7e54d80110e91109e04a8dec85af083c04a8ded17aa11cc23d86270d4e0b5c6e28e3f252e13ac9068ca5092a2e7a16bc09508f6083cb60891d13ee370a0d3c20f013601e40d38bab1bf61dfc8d8804710a2214c4f190b1084e30e424d95fd088e1c2c77a851717821e8454980b309d606b416b969e884f46c442990b10efe33346548427152638fc2758ec72419109e8d8884d211e215441d84610f5d069e10781a7084e40dc5f2818b093601ec3bf885110a657f482589e321622cd42b7870b1dea145c0d68915016613ac8f896b8884f069c107809b084e36d46158e058c4e1dfc3538abe884f01e404d91b110aa21448b389e32d8235a4023849b2bfa111c3858ef51af635fc54b80b3035a5a7c28282d79c0a0b5a0d3c20f034e40dc0c5802900fa4e04426869f0d46029c94b891513ee21b20d3c20f0136069c6da86270d4e463a0d3c20f236221548b396c11f22083c8d8885522ce5b0403c809b034e431454b41a7a36221548b396c1155235f2000c427000242d40d38e27812a37d20d3c1a715ab025423d41a78136) (q (ReplayFast.packedGroup 6 0x163402b878f004a0a1c402403d82f6034c01e82d10b12024c0988df50f5e157424b8a928abb37ec03f8853216221548b38589253a12542ae84cd10d23fdc84c455d8062583ca71413182f600f406982d10b1204c424bd38f00be16bc0b486e314f904c60498589006e0df424b855d02620c14130c589026237142788dc30542305c60d86a70c4e09840d2934b276e240c4859193095a17841e08515253a42e447082732b0219e43ba977d27ce07cc30941319b8a13c46e186a70c4e143c09893ba8abb00dc03f885510a6459c8588faf0b921b14182824b0aba2a6a362c3c70abb464494e44978b12331c6618ded152e35f4b9c807f09e20a8442a884d10a64d6441d82732162125c24c874906ce528c0f9921c8a671a9c16193f70a6510be278807f26b2215424a91672c1e3eba168c17b007a034c6f58ecb102e024c6e3803720261634182824b885e01fa01ec17b01a60b442c480b102fe00fc2ae94250b5e092c6da8bab117e164c6388627054207bc23884ed1ca22604045803c8497017c3628fb704963cd2362c0450c03015c742915c8bf31a9c616455d808a04945d584cd025e093c7db824180ae517486993b71c7251140728992824b16240928db5117e164cabf86270d4e3c849dd4125824a090479a86a7049730b47e942419b222a5c6bf82411af9049609785890aba1a9c3008c5718b62a142c284f10bf20a8443f88a911ea4f042289371024a072416083e5032a092c45c945d2ab24d2c4a184950efa12b441c84e88c031a9c1278c2d153617e443f88a90d8a07222fcd1f722924a7457a8fae8ba7268451496a300dd15766c88a971afa4eec44f90b12efd10be0d28854881b54a496342d19bd63b2c35286a7016205fc40b803f04bb30b42c6417b82f60974206810505a110360bd8b0304ba2f9424d858901a619a405880411236245419cc4f114a909760bd8c7d05b63554069940b08f601cc0338615006202c4436862f00fa213412e8b350d5e5054363417b82f6103419c80931e3d0ce619c817b01a604f472a80b1051a3da45178269136910360bd87bd020a3e9c3de817b020a3da470e840d00fa215441d84451c91103642b90132cb90f1e2178a9a86730f1c0bd8bed00f6215447e87bd020a23420bdc0d3281605ec6fa847308ea019c70f850e82f705ec06983390b12103465487af1bee019c2668031204617249a084951e3a49fc2ae440d9ed200dc2c4840d08451576549938f178110be8098a8482f705ec069440d80fe214c858885510763a5424a84a115464d6494e8f0f09d618049c78465186e44d219cc0d31bd631140bd80670b1a23a419c86af15b62dcc40b4339988a310412ed25518e505eea0580b081a70974069847b02f60ce4581437f8aba2a0219ccd550316189c10785890671034e0bd825d041e0dfc206858901a6024c1078e551d7a0fac2c48fdf1101034e6f68df5184a5b048c380d2881b371c6f58ecb0ba62fb4353891d1246126c84788e121623c1c58480d308aa13c464d856f18f2320cb5c80930f661a94299829b127e261a1bfc17b04ba083c20685890bf2024c107825d02f610342c485f9041e22f41f585890aba1b8c1bf8bab1bf637dc12c8fdf10d210ba1bfc20f07d616243b18ebd0efe1ee44c5898d16fa2e941bf92b71c9e2b8c2788fcb142122f62c4820f052250fc0b388bd1f8237ea45ec589117a21fc9d68db5214e22fa45ec89b1fbe3c122fccded1bea5b0431386a71246462490390b1194a41dcbe583612c6e3712206c0451b8e024c10785d3123a42e46f58ecb0d4a261c02b881713ee5df47d08c7882f709740bd847b01263e3c0bdc25d081a17e445e809302f5231661c85390f2e36fc5b98c5c82f7083c1f585891bea0644612849b02522314a1881050be611d43b086ad0bc605ea462c99d1446298245ec5f9081a04f472a8f69145e09a44da8c3d132505ee5448a6902f629ea2fcc25d0bf2024c6fa84751b86405c81a850e8bf33e4c107840d04ba0d3c2fc88bf11de1ab480b94c30b2649b4abf45f9841e4eb4228887f11363da4724403d811a00f2206c25d078f371c049902084bb083c206825d078e2c0c0c58be50b121dfc82543c7841e0f1c2c483eb00fe215442991671106473461c96c11ad10f1e6f58bed1c0a3b2a12ec20f0bf22c0c0c580450b1201fc1e388530b9242c412e45f9841e01fc42a885322ce220c2e98589275a44e40c985f9006e01342c485cf118d17e66da96c11755174e6f596c11d95103603c840d0322174c58185df97ca00bc2c4807b2bfa4c444288b3509e2278c75089148ba7083c03c840d032201fc42988830ba602c42fc858907d65e2c61c8797007636fc2ef86ad0bc629a45448a7b2e3628fa2fcc07f10aa23f446845d3881a04143de440d881a174c33482d118fa0b6c63992550d5d174e03f8855107622f4462804d0ba65ecc0f68fa70e9239022e9c8c5041e01fc42a883b117a013447e88d110a6220c2c4913903260fac01b9185109a23344639255053617e41f485d321b22a4a2e9c6ad1c9223742e9900091a337ac56d881719aa23a2466c079031a162403f8853110607442d78e1914ca406472784c7097a29ca462c8bd041e01fc42a883b109a10345d594ad083622fc55493a7249e55fc1b0963718e122f610794990f7a541401b88c5117a) (ReplayFast.packedGroup 6 0x31e449a8bec807b028415a8441013a00f40728dc708e6341c2c4812f2cb61d8474c8c6d1c8604940698f851c2e440c53f80f113fd034e6e280d31b85049615a84412c86155409240e581420274072813102b205eeb2d94ac82b316248d888532162111c7da89528263596c56d40e5814200f415a8441013a526407286a52afe13c4636849520310396a4c80a1007a0ad422080e5050604c463c8589236204bc429888303923a640c992912d6504c6a4c82b508823c942c491b110a642c494e849518d90416a4c82b508824a447a240e58142526401e82b508820634082856f0b6e1b640728c79025e3b7c0c98e99024b512cb5940e5841e00a427880e523623db44269365211e0e046f98193289624fc51a82ab21d504160828c790b1204bc76f8a3d0326512a082c20f0052027427880e50b1204bc7b6936513420e049a390eb14b903961078deb102e562c09a83630536163449f827f06e500f6050809d0b5e00f41a740d3841e0634a988b6a807b027401e86a5175655fc63881992cb611c4a5688bf0c5e25444a6820f109a39b49638592807b00f403b844715b6019c4a94077acb6587201ec03d00ee00a403e884d10a6220c069819301ca326c076c58923e903968fd8deb18f218bc21340d3805201f442a883b00ee0a0c948893f05360aac16580d3178239b4908861881a700a403e88531106215441d884d1c3219042b88f1d01564d9424c87732936034c7b691fd18d22a4c3178f6e81a72bb4232882d0c721f6203bc817106a2a6c033d1b1221647f201ec20f031a00a403e8855109a214c41d908f1106019c01e81932de631e48fd8a4e807b512c49f8a3d053615c401e4067902e20d48fe8a9a807b20d4ac58a4e8003000401e806701263aea03ac24f1325019e5698d3d173634ec0338c33025200bc03a8d230c4e1a9c03d91971226215442987191076220c9b8807706fa034c0a3886721024e9c1f2875a81a734f469d8c331a4601ec42889e3173600bc4b58189016e0354179844d10cd01de03a80b1007601da03ac0b100ce041416e40679a7a34ec65a8b9b1962019c1b7803701a6348c03a820f00d216041df92c680eb1a9c56983eb00e9034e1b780671a7a32d465880d309aa083a069cb9b1a3e1ab402697b303da2b4c433874924025492033cd3d1a7602c401b80671a4601fc42a83b900ef34ec5698d3d1a4601fc429888310aa45e45cd86a7041e073c14d80772272064c463407787d60134463819322fa071a033cad31a7625ac69e8cb5173601dc033820e80ef347c35694c310cd01d6840886680cf019c2c0901310cd00f600080d302f600f4581818b0b1201dc5f2849b0252039403a891502da024c09e8339134101d66aa807509e202dc94e8cc51cbe23ec0158b352a6a19a407686c681cb2c0c23d80b1009a162424d8129005e331448a8f1d00f62cd442a88512cae20ec4f1829b1f1a0044904886c80ef05ec0c58d5501a6011403b8915271e05a42d780e5012600fc33484470c021b1a072d38f166a05a458185890c4e31f416d847b016201cc0348975081a185203bc0451606162403a8077012605fc334886d007e04bc30a81ef005a111c3638057276e51741208e39092a0094072929d016625b447d8061106501de581858908f602c42788b78807b000403b80930002092c069817b007a01dc092804d026205646fa8c39005e01ecafe885510a22f043d7883b13c6595c7c6829b2d090566000817b007a034c03b8125049604c435386270076051c2c4805d06fa098424d81291f9a05646e182a10402143c12e851925ee144c3ba8455034a0364430916722f223f432382c1278252e49778532834b0a84353862705e6069444281d107ca314c45888c122820dac9fa82771262537212ec90311fe5f640d2420185421a9c31380332776403c44e90b91152278c48e82c101b20804323415981a605ec01e8077024a092c01d813104c204a43538589009a00bc988807b2bfa3b7c275885510a2214c0c9883b13c6220c7c680b3002205640af977d1f2a20d412e96572bb60f4a130c6a70c4e309462e807300fe0a848098855109a42fc29c91671076091c3238749274e172400a81ed06c250147c0963f18b104c60988d68849701dc04980d302f600f403b81250b12092c6fa8c390ae62a4a125c17b007a034c03b812505a200ec2c4842f093604a41308a9b1b8a0f1c3c382f304950986094849b00761624278929d262223fcbec8260885f30942178aaa85a316246b48a970ae637b2092c04d1bd63b2c5f686270d4e00ec0498dc7024a00bc489807d2bfa172442a884d193620ec8478c830a0a595c14d90bf048e205c8098749274e16340f683611f02056a092cbed18f202dc24d8dc7005e01f493f8a1710a101de01e817b01a604f403b85891caa3af4058812502da59f41688bab18721334127849b0ba60ce64ce85af15c24292168ce55027a1a9c37189a6824b00f403b8589024a2eac61c8a9309360ce2092c0d302f600f403b8ebd0d4e04f472a80b100820974143812484bb1b8c4ea413189de37b203bc17b01a637ac76586a50d4e02c440b807718f259f412e407782f6034c01e8deb1d961a94058881700ee01045f6802b0256126c35384f10e163acc43088591936459c41d908f2a6a320c84c874927762b6c49f85c903da)))) (q (q (ReplayFast.packedGroup 6 0x181c5db8675169a109c0cf887710ca17943b785a11e75109e0de970e8827258c43c819f167606f42098a8a867b28443ee8a0e837f0f240df89e11422283c50393f5067a185c39a41bf8792139c5dc93f512c621e40cf8b3b037a06fc545841316f510661e494070aae14ec82283250212121c3a184ab0b6e000402281bd0cda3ef4609819f0d2a170c43d870f12ca1d543e04117897a045c25b9407063a1bdc892840d971e136c26e8a0e87f72eec2738a12878f2b345ce421b84360efc1e3809f1a790f1e04e83bf8d6e086c0528d9287731734128895d0c8d086e10d866d013e000210dc21b0d5a372a10dc6b704360264684421b843635b4963885510765dd21c0c12926e1086e10d8dcd070221548b394171f5d0e066e58d8118ee42e448e94172441086e10d8d8105420b0c454889b27763b3a10dc6b713d20e0435b83b91b460a240fe86410cda0fc41fa8dd10dae1e6c3358b3d1b02372c37682a116022bdc10d8c4d0c1e2ae21dcc6b707d60e060518d5686e71e6420a436f9d3a403219fc7050a0603e488c856481f3140cb4540e7875e0ecc07c80e700490ce635894c085bb094447442d180fe423498442618b923d5212ec045214644da125c24b1412186c4e0424b8c2e188c4de42418902120c06b42018eb213dc3c141cfa51e522a082c6a70d42365a01ed73f041d0006000803d020906961be83632a622662082c09d1d75036eb2d8d7e807b000404b8001014200f407980db0262049422380fd8f4203846bf40f39b8e37b40708df481b7015c000803d01420274079813d01fa16240bd8e55005246c442a885110a620ec4f188830392064ca25893f2c920a6c08280db01c230e43d796851f19036e2c48dfb1ad23eb46be849b26223e3406d862f09d63d02082c189132903f6000809d014203cc09e8073007a37ac3528bed1d9604ac31380fd020a06d42d78c9b0ae213b497b847112e224ba082cecb01fa051c04e86a50256126c0148057056a512c948893f2c92205c16589b51d6626bc4e489d5067e0ef435183fb2cee067207ec09d0d4a31e447c810481e7015c01e80fd0b1205ec8d88f6d025e215442983e11076220c0e48193289624fcb24829b01e606946fd87af29ce110a0d2c0e11afa110c31781ed217503ce0bd91b110a642c442a883b01e6083c0e78dfb15261ebca51862d26ce1dcc0d284cc839f038454b8d7d294618bc3b981a5242236420d2d3912f2a156a079c17b0052069407080f31525069654b958b1af905ee04e8db501c22eaa07ec03d014237ac76580fd00ae110c0f6817b2c6e0d848f1881682f7027435280290b5e326c2b884ed08e231ac1078169102e25d462f40fd813a1a947658045005231e4278810510aa21344299167107642c4b7c8aed01fa390c0bd820f080a073c49f81a5102e0a6c2b7936526ce09cc3b9858d06c2156a0e7c405211e13c40228ecb0c4e0274352802900ae064c4a68df302960d840598011004a205c9048671232e1dcc2ad8e84834b1014a4c8057056a1104a259291127e592440b878b053621bc9b3858c82f7189c3bf843281fb3b2c082884d18f213c431385af193615c423897bd01f9041604e91b10d4903f604e86a500523b2ca25881712fa317a079c07d21665f2a01ec03d01a70274109403d807a028415a8441013a015ca4c80d301e6371c6128fc70b12126c08280fd2cae429415581a481fb37d404e813d0b5e32944f6814501fa4b0450187b51b821b643cd96ba81fb3294948893f01560aac1658dc10fb237e2079c0d300ae00f404e80f31caa03f46158bab093600bc45f862f1d6631c40da96572c920a6c03d878710aa0bcc41d920b1d9a164a082c09d027a015c0c889a1133a16bc0a281b52cae38dc65b40fd813a034c0798e550b12028409e949900ae00f415a8441005246c442988830392064ca259291127e05ec15580fd020a11940d2c1a50b6e3e1470d854d26c5069692a94992ca65ae42598f850fa504162d789ce81fb06444ca40f381a6015c01e80a1013a37ac3528bed0052126c09588170c5e3acc64d81b52cae592414d807b0f0e2154179883b24163b342c640d3807a02840698dc71bea162407e85af194a03cc0b480ef020a4b0452f8dc11c2e440c7484105a5224384055846327ae3702079c09d1a0e04bc6fa8057056a110465284710886106421e84ad01e6064cb3c40f380ae110c060949928964a4449f8cd105560aa4b6e927281a700f405080d329320ad422080f30a0a3a62079c09d0d4a16245d5807300ae16bc63884ed08e222fc3178443083207b421e84ad01e6064c93494490012243a079d44b127e25f407940d3807a0304a4c82b5088200a40698589025e46c442988830392064ca259291127e0aac0bd90e1020a49ca0bdc4eb157a526a082c0c11d2a174432f958e81a700f40508deb005203f42d78c9b01a615c41418169147903f602b81b528f60412069d499056a11042d78c9b0ae213b423888172b7201f44be8975109a214ca2580fd11be42c474a819308ca15247569663226900f601e80d3024a413c0acd65b0ec1049604e817a81a7028401e8189013a034c6e38c251a0e3f1c6e28589093600ac66240d3813a034c61586a52afe039624d8129005e162466240d3813a04f40698589236204bc42988830392064ca25899481a7) (q (ReplayFast.packedGroup 6 0xf7e2bb876b033247a20d2c12f03490f163209058874320ec42a807c85af423c279956300260b5a18ac07f10aa20ec90481ed22ce426485f85c906290e7612886ad05890dfe2be834886df11c43588b94868f18b48b4411d86f6047219dc33b139a2ca426f8b1c86770cec4e584d316450cee26384c513ad037606e807e8477027411d883686131e649b7430395f65a5c86843018f3a50dca8c81ba85f7165c01a82e31b7a1af447842e38d861ad40c5429d902e2b6c474858d16e637aa124c87d0ed5084635c8b92832f126c6624175a0ee232c9038903124636820b3c7b508e2160cafc41378c5a07bc78941339faa04cc4b58d3b194e16040cc92c71dbe213409788df007a53ec1c686ca82673f5470c851311f6241484788df23d6221c0998dc5194a53ec8fe8761071a00f2099c07d000a00c454292130c3104b6b2d895281db46c4429888301d9040eb2d879680df326c0708bc0807b00f40df8db4807b22fc35b803d185601bc6388103025a0254afe8d06825b31c4615957f016e59b435241038c5a1adc320803d185601bc63881031a0e025404b86a50cd241648c4820f2cfa164c01981138b2623bc517928282071adc01e8c2b00de3b4201ec6b700de000401a81031a0e044c01e820f22ee1eaa01ec1031a0e1adc0378c71000200d46da8095012e00f4a1f85af0ae20df43bf837f145500f633486a5007a059ca5881992afd040e35b806f0002044c47780351b6a31c42b884ed025a064c08186a50b5e1ef476f807f26b2131c426885311be220c858854b039a1454b7b87b307c21dcc35586d31059040e01a8db5008a068cabf819303b2074c0ea898922664d6451e8103041d04b603c80351b6a31c42768bef17d624fca75829b055a0abc4c4866920b202c4107919902ea25042c994790605044e01a8db518e213b4a56841b08da22fc929884d022601fc6834113a95a31c423680351b6a106c27688bf24a6247404b866920b2415206ec46d095e15c4276884d10a6237ca0a90b11d0e151c314862b1d5a5bdc28a83c90c264b62037c0010d6e00d46da806f1856126c06e80970cd2044c35580950d4a39547e64123a0861462089c06f01ba1adc61580950d4a04f42c48e550226064c0da81c9275255fa089c669006a36d43e387db0cda22fc7e8820f0b12126c29d8123198a044cabf80b32f35048e3198be9000e00cc2c982872cfa26bc4ed957f032e06543df929d12be240c482883b110e48240e8829d07e22192089c589093633147c6957f10c259f4282883b233e164a06ec6b71856126c01a8db50a7618cc5f48d07005e044c355807b10aa2144429917913c642c40998669016206f45ab91cf2afe13ac05b8b0d0102145c06b80dd07861dcc3be877f025a048c107819f117e101c43b89eb2256219434f82f9053a09241604133985601ec42889e302261aac017849b006a36d405082ad0d4a22dc45f85891caa3e34231927f1dbe02cc0088f972afd044e01a8db502031ddc2c3904a80df1adc108806f02021f1c5f78beb022602c40d685a3239e4c1c2b58501026e04cc9a4924b2d3d044e0228bef17d60ab436992c3243e170445d41019a0e1f1c02280351b6a2fbc5f5820f0efe22fc316918f00fe1a7c42a884d22ce20ec847864b08c21724abf8b2f252e1a6415680b080df1adca12957f09e20254352858904221f1c02280351b6a2fbc5f588bf047a083c04b817f22ee19a4a1f859305c601bc412839d0202125425484a10a263ef44818ce70d31040608095a102264212037c6b717d62fbc01a8db50422025435294252afe162445f823d041e025c33491770b260b8c0bf943f09e21f1c037830907220c04a2e84950942144c7de890308ca20ec2aa936705360f7c907406f97d62fbc01a8db5043e025435294252afe162445f823d041e025c33491770b260b8c0bf862d09e201bc24a84a90942144c7de8903120a20ec439936706c20a6c1d8881f243d01be04b866922ee05fc04a81012d4601bc9a3837b076223bc517881f0d7228b2171c17f287e08f427887c72efe2a0c31687db0196240c48291671076221c439936706c20f1445882e30ee60cec1f0839d03a20bec529433b876220ac18483010ea10b8e540864907420aec5324211806a36d435b86ab0422341c04a94250d4a55fcb19890322ce22fc31680971cd619a2108c6b70d56161c01a8db5117e084433480a10b6e0b8cabf81b512590b8e3bb94a31206459c87f86b511dd084601a8db50c5a1adc35585870eee235c7358b5712465724abf41bf806a000208ed73d27e620541074109881a133c2438743092a4114a038325065a046c08e81bf05c61b042a8855702120fec1a384e706762ee420994090b420844255974923362ba4022806308ca10947de91350b924b5c6ee8fb31bbe0dbc6ed4413883214a45454347899e1034822811b037e501c17186c10aae0fec1e481090a76047419483250e86283c19d8a11067a4fd44af8947068e26fc108841901225924b588a1a84230cb4243940909560114609842504225b7219dd4070aa2411419284870e86149c232913521c50b8e27084e3141d06fe55284e71365042620684cf280e155c1fd87370e661cac39786f50e2214ec822832d06520c7408483c9037e309c19e84e716b22ee4171833b0eae104c3e0866d0bf6) (ReplayFast.packedGroup 6 0x2fac09a88bf11de405c2c9928f2fa104de3978cf0826b1cbc5f78beb19e200f2092cbef0072083c01e8035037a049402b828317561e945f59171284e1194477928f0a5e04d435586a91caa04f43a389d513ae4a44aea9515087904d601e8039041e1e941418beb17de509c01a81bd08ca4a3c297856f286e55fc45f81350b2645c46158bab0db24d6c72a813d18e237fc4ea847110e257e441d866f242104d601c820f050600f43d28bef17d6400494797b8824719ac1b98b14807300e409181350b2600f45f78beb2fa9048e09a80390b26011c01e8af117de2fac1be8123012e05ec80097c92306176c13f8178824700e401e81350b262fbc5f586690246400457c928f2306341c9648c2b06fe31c2091c0390cd20fac5d581350b26011c01e8af117de2fac6da86a7024610a42e485d5097e04dc45491490c9a1dcc3bc852f0d56166c56e41378cd22eaca9b88be824700e43348bab1b6a0fac01e8495094a395461588bf024622a4a9b41238542189c44d9769201d00e609a837d281e02740918137295e00e404981b907d609e4252829108960bf419d822706923962113c49d094a15bc2ca8add25920cfc14a863f19be07dc113433b838a111446e42fda81e06f4252809d05fa0cc418f9697182a04fc14a812913910bf6a5797d4854f0a541134291809a18c42bc42799ed204da0e2d4990d7d06e67b48093013a11eca078495031612945f2802f025201ec42a885110a620ec4f1888301ae470c06c80b30022245427f886d084e4bc209bc093013a18542c283eb098612d4a07850f094a14e470e834906fe01f42b7861910aa5e8cbe39179099a54dc6c84123826a048c2c0940f092a024c287807f10a642c40008589006a58c46c84123826e00dca0784a90942024c0df940f092a06e40e28d3b1b8611d46f6877f0d72162409141c5809a06fc0dc83eb0002503c0e28cb51a3e348c35c807f2df60fa442a8853048e0a6c8b3883b110602440c981cd1faa219c11ec6b9230a18b4a1c90ff0b921dcc2458412838b503c24a807f1546214c85895cd038a08f434f9395009a46146648d6b0b123ef42e7921e847b214c85883eb281e125402683e914c60a6cb2b8589253a2a5a0e2d40f092a02740538d7b0d3e298a0dcd40f092a013404e8d3d08f621b40c5877f0b123d2428c823d000e240c48a8f2322ce0a6c64996570d3e3eaa09bc093026e309404e847b1a7606fc7e88dec826f0df40de80930322027409b85df1a7904de1be81bd0126064409b81b9037a02741be83eb146e10543ed81bf014e209413c41b9812606fc04e837d052904de049807f10aa45e41f5837d037a064409a8137038a00e40dc8a36838b02740008035052906e6026809d038a01c4b9381b9240907161238353057e10cc20741378b0214e404e8615000200d47e88d90826b04d401e8001006a02741be81fd052207140de81370b5e024c0c882799faa28f20e2c13703fa000401a809d06fa024c14c940f071a501c0de85af1faa28f459280f109a2273a09bc093000206f40e285b70f8e00d401d804d013a503c0fe837d053209e409b872b103e432c87d81450c7a58dc34a818d1c72496c0758024826f00d40fe809d06fa0a6402694d3037a00eca07813709520a9c0c695eb01ee44ec03842a7809a4574b1b96570a7a1c0c92b4279809a534c01d809d06fa09e20e2c001009a534c0de803b013a0df40e28279881e48148a541c5837a000401a809d281e07f41be82790f5a1cac86587c321f60514b5c80930532063451e8a37038a496a13cc1bd006a0274a07837d026e0a9c049837d037a07f414c818d04f10a9eb97963684f357ac51b8a3d038b03dc0e28994826f0274a0781fd06fa53940498191053257aa09ac1350126503c252813684e34b244794137813a0df40fe940f29ca0a3c153813704f21254026803b2a020bf463e8be510da4a3c17a8129167203642e4827110c10bf624e84a3006a0df40fe94e5051e0a9c018849500fa113442a8851167222444f185c92eae153c462427986fa06f46b4827903150a9e1be81bd184a11ec13cc2f51c4a0fac5118afc826f503c24a803100fa21548b38891107632340188ba9026e317209ac1351b6a09e445f81ef0676341c8f18361054e48ec17e433b826a09e41be81fd052206f4951813d18561cc47124279826a36d445f81ef0c5a0cec1538279107621549638460867745c427f88bf026a36d40fe837d037a395409e8c2b1cae0bd40198d07052e01f44e2885527be0c4ca72883b0676139437b95f3233d04d65f78beb03fa0df40de813509fe0e1c0928057200e515c72a813d185622fc99582f51a0e1204638947b2cae271416582ab2c5a197c72944818c4a056e0f7803306fa06f403e885510a2214c41d89e3110609e4b0280bb06c202cc0c98adf02b50e1e09a917105fb07f41be81bd1caa04f46158e57016104d601a8bab17de2facabf81350cd20fac45f82fd27760e1c638883b05ea13e442a8c2b08ca21749638d06826b55fc45f813508c3025c6834135806a04d45d5444d806a44d46548ac318fa404c2394433853606e2217c76b0332160c29f442786c23ec220cd5d3253d104eab880250e1e07b4bd4871a87f70bd4019824f024e082c06c820310be003442480648417049c447889110be212cb02800b0415))) (q (q (ReplayFast.packedGroup 6 0x514a078495026630ccbf88aaa826706f403c940f092a013404e8129005e01fc428885313c6220c85880d923860bcc4b5858926223b7c28c81d11c32064c3b983e129a604748ee40ef982a3fcc61b40eb806a18c4a80940f2d62503c24a807f109a214446f89e301d62aac3cb94fb18b103ae094802f23863e62074c133009e03bc092800101d603a404e8037009a00e41078135187235a4353862718ba01fc840885507ea20ec0288adc826b0494017807b0252503c24a809d10a2214c4f1888301ae4dc4059963915b904ce07780e9000203ac9708037024a503c01c820f0266305461c8dbf18ba4a3c80b90a90a7104ce0758001024a03a4970940f026632a46fb928f25921abc7d14133825203a401b81bd02661d04198831f038a237409f85e3134904ce09280eb0002503c07492e1251e515a077c125000203a4075809d009e00dc6aa8be502520274017940f092a21b403e885510a220ec4f180d70166004420c40eb824a02740278037281e125407589151fe62f92075c125009e00dc077812901d503be01d804d22da153c72c40eb805e503c24a807d10aa214441d89e32386035c5cf8a9281d304948b68125006e013c00080e900f23da4a07849d2a021cbc291809d026e119422684b481d3000401d916d0522172404e80e910da35f43d78c5d0c4e48a2074c09d0b9203a472d8869068d03a60c58d5511e2233c5f2404f824a024c092940f009e000401d8bd508e603a46f6928f04e2112a074c1250076013c00080370c82584c1488760809f00dc092804f0126143c23a80351bda027423d8c25006608446e1404f824a024c09280352a0200dca078c2508e637b46e1804f194a15f40748631093a128c3b08fbd08da12bca2b96151b8903a6652809d08f60f146128d3b25ee240c8b38342809f00d46f681250072370c3168037184a04a404e847b08e607f40de803b2a02503c24a804d2d62534ca1881451a7616240278dc50a0a1acc0da9657095a121c406829b09561ccc038889d113e42e44f188e31106247406c84e9015a4dc44a240ad8c2e50e2038c62d04ee48241b081ed299a097c114404fa81e125404e81bd253a331448188fb000e20ec847920919b24be201bc125281e1254026809d0072083c0de8037230a013c03880350126129425084a908e611ec6f68d3b0b1202b40348dc31b8a4a744819167107603a4a698475017f18b401b91850d7250e487f85c9017d03a6a0784a50b5e04d422540ad809e04940de8071006a024ca0784a51a761624250809d0a1e370c14980ad0b5e32941c6900b0ec102b60f78035024a00e410780931bda18b4a0784a50952013401b9185094211cc7de8d3b013a11ec24a938f1b8a4a744819167107639ac9048dc10536487c34f90990b9a11d2038c071281d013e0278125281e12940008125281e1284252804d006e46142c48fd5196a02b406ec21f19be1092056c0351a46027469e85810062347c1088866809f0494a07804f00e31294000404f824a013401b9185281e125404e8039041e00d425284a10952013ca69938f015a01c406e8d3d1a46219c03f885522ce20ec10f92a11a3e55c4698823c81bb503c254804d006e46142508495094a02b47de8b4b26b102fe3b98413017e097c24540ad996a30dc278935880e3013c092940f037a12a425084a500f2013401b9185013a00e41078fbd01ba4a8428187cd015a0c6c09c807121e203a4046869d114a1a649a584690dd103a618e856d2aa615a45ee84690b6d02b601b804d230a02b4157808d249607ecbce40ada81e013401b918525421f3425484a11f7a534c04e91dd0d3a5d840568ccf047e4c8206ec125281e00d4254804d006e46142508fbd0072083c027938f094a01e438180dd004a03ac07480bf026603bc923924b0bda421c2e3823b048903be01c820f024a013401b8079006a503c25284a9009e4e3c38180dd004a03ac07494d3013a0a4c1bd80ef002d04ce04e88c727e2492c14983ad01df0ed420187a681bb04942df916c809f0494a0781bd0942129403c804d006e461424a8039041e16bc09a84b701ba04cc0b480c12f6603bc3678485009e05e41bb81f9254105e61978cf2809f0134bd980c1006e4614048804f2fba1bf492b40dd824a503c0de84a5094216bc09a84b7095201e4026809d01ba47740c991a50ea213240908ede81bb0494a0781bd094a16bc09a82b1281e06f401a84a1096e1294254866d00e6013401b9185013a46943a881790fb6029c3448b17011a013c9258cb519922b3c0e280dd197905e63748417153904d6a0784a9094200d401b804d013a421c9a5838d086a12e45cc91a502365a643a88091041a1a243498621014d049601e9171026a049404b817b055a05e40dc893f032631c42be8d071856395484d41b9a95a00f40de81350072083c04b8d0722e230ac72a813d00f62134847817918e237fc2578171133e2654b748399258905e601c820f007a04d404b8d07024a36d40bd9171185601ec429888310aa459c72a8bef17d64a9cb5886ab084241fc45f4135826a06f40584135824a00f401c820f277e1eac1094125807a00e410787a5026a50dc09293bf030a502c14687130a6e0d2c1bc84fd06f5049609a81250cd2341c45f80351756404c8008592826b00e4107803d024a19a401a8bab17de) (ReplayFast.packedGroup 6 0x5f520a6cd4d011e35743169197011e357435280a51a9e1ae46ad408f9a9a1b3431a90ab04f2064c0478153029a3bc46a8414d98f213ac1b1814d211e23ec80085db092a198c3b985210a2e355a0a9c6a50132023c31a86cd04f20f6413f92e306f635347778c7921560a2c6a8828f06c6054c51a427f9a9a352c0f78eef1a9e18d4366827f0cc50a2e31a86cd04f20f64855879b2ede0234937408f8d4a18d4366827907b242ac27591a31f4a0a2c6ac8d570cc619943b9829d05220a3482f879b28c633ec71c8d6124de15d40478f9b0886345a14ec29d21550a467778099051d09e613c90ab05220a76283850917a62f4446942918d9a18d413c828b0cca198c3b98fa51aae468c6ac90ab09d63bbc0288cfb051e0e6450c879b280635849ee8d16851742ac28385091dde353c6a686a517a62f442e485d91a96356c04c902319f509e613c85db1dde353c6a68d4b03de09fe6ad8d4b04a21724028908b19f509e613c8c791dde353c31a86cd1a9a198c971827f1ac2417414587a51ab6354420a86c306c60fb45af428b8d9a18d433192e304f209fc82e8d610cca31e4855850b223a0a24148427f84fe014467d427f8d9a18d4331879b21564b8c13c904108b21994777807922ca0a3a13cc6a526c209e492a86350d9a3aa41bd92c918f23bbc6a790ab1a9a2f4c5e88d6104fe0a2c1448ad9143a354420a836307da296a13fc27f0523352c7778d4f0d9a35346ad826904a21b0c56383631aa22864516427f97a62f449b442799dde353c85586cd17a62f44770926115b235846ad82691a9609443618ab884e309e41388d5884f31a940528d4f04f2358413f8d5d1ed2352c8098d4c84f31a9413c93611ab909c635280a51a9e11c429d866d2bfa345c6ad90cd0d5a354c2f1827084f309e414842658d4a02946a786a7013233ec6ac866d1ab631ec6a582651c6a178c6a942919ab20a146a784ed08e201cc33682912a82496442685c900f6433c68b42919ab23f8c20d90cd1aa50a1605286a484f31a941428d4f0dba09e2142c07f10aa459c7d785c91ab647fc798427f8eee0b4213cc6a52812355c23f80a50b3e353c6708d6084cb11c413841178d4a026467d8d5f04ca11fc0528d4f04f2045c6ac427984f2354c2378f691a9619f46a64279a76e015c9a585e10aa2156423280910c4a353414d97d7125619e208bc6a5014a353c04c8cfb1abe09943ed8471022e354c9db85e104e35f6c6a641178a7610ac2578117078d099635286b1048b02946a7423f80fe42cca154227a64642aa0c0c1272ddd03bebea83dc81d7015c023854f23fd03a6017902a807300e4352407580ba04f2028c23d06fa026401a800101d60144b1e8ff480a3026401a8001012a025c11e807528ba148c294805115f230dc63e8c45158646a48f38cbc80a308f41be8099006a000403a81810e625174251849d092a03ac34f8095012e03bc01c805d027a03a4028816f047e09e20b7c22717c903be04c8035000201d40c0945d01d609ac04a823d1bd62fb42c68817188a31e494793972592326a075c093047a0df404c8035000205bc03a818101d60a2c398945d094612742918495012a025c09e80ef04be0914138803901d20144132827987f63552138c035053a2c0a132c097013200d4000816f00ea0604a2e80eb051608f404a80ef0a46097c122813d06fa1cc4251849d092a03a411f8050848b00d44628be4847f00e41fd8e2f10d903be52c84c318522fac6208ccd1c5e2fc2075c099006a00040b7945d0946127403a852d0302025404b823d06fa19ac33385d10bb643f4a97823f060501d60208423012645ac04c80350002025411e837d094a539409e80750d4a2fb42c6812b132d01d60498099006a000404a84a5027a08f41be916b29ca128c24e8495012e00e40778e5501d203ac03a805082df026401a800102de13fcacd8c63048a097ea4c96ca848b02640498212847b010411e828d266e02640df423f888233342618cbf202e2fc211ec099041d08ee1ed974a844f14e462e8c2d1871086e9f8837b07aa02420fcc21b1b9d06e6b4a8ab282f70bd410593da806700cc127812724c647ca0bcd695058104fe94e892523f904e6971933c826b1cac87141338d9a4aca009d42127fa48ca007c013001e5502092c7770b1e1af47338a7d07462e92077c03700ba04f41be8be50c2a3c9c9a640eb806e017409e837d2726099407583eb17ca393430a40eb806e04bc4cd40e9806e2a14555812705ea0fec4e282851229014601b84b50a72130c89a86eb25921862027cf5b1eb900de092804d281e00e410781bd006e013c074950101d603bc0b894571dba18943a18331063e2b0c60a81c5027e01ec094899f10aa12bc41d8051197903be02680eb0d9e06f401a803b2a02503c24a9431028a0bdc0998c331ad2162403f9359154621542758c59107606d4359965718ba121c406829b233e12ac0778538826706f40758079281e1254017807f10aa2144429883b13c6220c099812901ae004409a8193036a3f540e44135806a348c04e91dd053648244334133837a01fc42990b1110621444f1802f281e50c40758147007601e424a804d013a3d7409485891f1a1e1c76f81d1209602cc05a8193077a068401291dd10ee495c89581fd18a503be399807081d7503c24a80ef01d6)) (q (ReplayFast.packedGroup 6 0x557415781ad29a60bc428295f7018a52741a181dd07fa14f497343438a0a5274178955d035a534c10f95f7018a492c66b80a3013600f404a80a1006a0d0c0ef92770ace1a4c9db811886870cd428295f7018e008c00d81470a764b9c29e834305260e44a008cdf04520d6c17b83478dd20becad48a8c86870df40de8a37142a0ef40ce887710f244ac46a92d106861e9c396935f0e4228cc51c8a430e3e20044ca81e514790d0e51b83b7148a24e43fa8a4286772aaca518c3286071f6c17d86e915710bf617e80a1006a026c22384911afe1d8435d965d236200a435e824f10aa214442990c322ce211c858829b2aba0124032812b09ba1e5c812883e85fb02840d6809b006a24fc9db914725d628bc134829315720bec17bc45111cd0b4e1e5838f0cbd0a7e02e812f1d11081e127812700564b1c42a88511122211c4f180650066003424a9413040d0a7683a829d08a2376214ec09f19390a462fb869a851b1aac01b809b15d903e6231869101f215b2145d7391b0d070601b809919f2029469b828b033645c40e08d3e851700dc1138d49014a34dc1fa81bd051634fc2cc87a91a2a04f42ca8129139e279c9e389a0851700dc04c8cf9014a34dc0e0c1c11a85089e01b8227014a34da113c0371a86089c04c8cf8850b35cc9ac4227844e351401b81c12d3a34fa113c1c11a7e2f245e686b900fe2154428916722f220ec4f18257044e1f6c69a862d213243fc93c85c91a66459477584951a2a00bc09480d701b2004405a91e321760a7c483947c844f35241fa807f10aa45e4a3f82511a66089c6a381c11a7e2f3c5e597d4844f1ae48408d348383089c6a291d503823522113c03700fe21548bc88fd044e351c35682851a660a2c22a94931a6a5ce4840952529ba35241f08d390f661b5c2cf8df8850b405c69a422780fe21548bc8079056a42ac275828b1a660944142947f0b9235241138c3b1dc10a2e5c49018850b09448aa8d348383162435c807f10aa459c0e08d47050a426469a4285806e1b4403f8853216214345e78bcb0b921734699804722ca125455193590a32350427587730f8e167c2328f29104e2cbc79541c198f63d54a0b8d32833700dc0528d371a2a33e40178d41037a01f44298883027a15f409495fd06fe02ec9b881d11a7e34e40c9819b1a920f843ce85a5038228044e783a5072e277c4f2871d0eb509266b790131b0506660cc824884ff374c13cc7b51bbd055604680a300424edc9a58279037609ac36d86d702aa3d3c210849d04be43cc25c855f0a4644fc0e041558c9e05520ddd171269652647b493b700ae029423f85a502e62b347a785d70ba231340aa8fbb18a204dc719893f0caa195c18d8327197606eca1b84172202308c7164279811a52649a5827908ca09fc23f856f014a18dc31c81f9276e028c02887012cf6386c71992cd06365a8c49f8fa9032610842eb8751050a0a34145840c851b3404afe8d1c85170a2c3568f3d1a190a2e01081a91dbe3442142cd951ba6375c356840c84ff18dc31c826b0c9e4b34138c421090e09c213cc08d26964edc0518463091a05542108425008a09c625c94311c650556a4c85d1189a38cc2fa8701127e0c9c0aa81ba811b028c02886cd1dde18d4855931b011a09c49db8f690be24d2c05e8269091a09e428588b50de6198cb6e8021097210d418e80450ea2062430e8d0d1ba6350c90c8d2884f34d2c24684fd285a05cc8dd427184e2406c85586351dde1b3402890611dc2418c331427180a23adc04680a321565b6c366863526363bbc02882712d121da422c850b20021c3413480bd04ba16c440881890c3a3cf46e54271a15613ac05180211b92162480c9311092a4e8c693408d8c6a1b34046801900ae01540458697195e1092060cdd31546372a046ceef0d9a023422985db06460b4c0b98bf704d24d2cba4408d9f4a1b3431a931b215609c4214899104e210a48c286cd0c6a198c77086cf21561424777805125420304ab8808c84e31b3431a86631dc21b3c77780510036011c046c28f1dc228641cc946302ae02346744265805e0a84ac5424582520fd42174153837a032cbc0411782e2197a010cd5b1cca1a940a680211abe026408b8cfb0dae09c423f85a51aad045e0748d590042357c6b087b51ab64edc35287470af6045c23e95d5087d045e0108d5f1ac203a46ac87b5022e05366ae80211abe0994074c6a50042357c04c8cfb04e2355c96480a51a9e2f4c5e880e91aba4a3c6a690011ab6405c6a540e98d4a00846af809919f609c46ab80a51a9e1a9c6a6814d162238ac252877301d2345a0a6c6a5014a353c0108d5f0d4e026467d908105420b44809807f1a962154023831510762e846a840218d4a0264010408f8a0a06d4bf7402199f6356c0a68021011e35746a682851a9e2f4c5e883951a2e00bc10897d51a9500861428d4f011e357435c8d4d029a18b45e98bd11aae49e48c78d4b1aa2054c03d8d17170e4924b51934721ba17540104153811e35746a682851a9e18b442a9167282e50e20a6c6a5048a023c6ae815319f635340a68d4b006208446ad415381321a920a6cc7902a6355c278808f1aba1a9404c8cfb04fe05343bb8d6104f2345cafe84671ab109fe0178d1704f3011c6ab8bd317a2109421185d5092a4a8410f8d590ae24d620a9cbd317a2) (ReplayFast.packedGroup 6 0x584331808d04f642aa0b0c30b011a005c8d186cd0c6a058485592c9143a09ee05e85530aa24d2cb95416185461e943b9808d002e03a413d84670d9a18d498d90ab1d5213ac0b08661062a105c18b925c862b1b3431a931b016a567c56c82691499058663a86cd1dc20a2413481611b96021c7f490968547023400b80e92346119c63a81c10c6a1b34bc3841514d629b492a88db222a3aa453388af0c225e8452d427b811a119c046801701d20c2c68686350d9a02d463a8d1307ea1b0c3a38b7b151610541d193c70ccd06862679407081903966c197391bb102d633482db17c20c5407290a5036a02d46c997c727564d6c91997510f3e52a205ac30b1a0219a4051802117c20b6c18a80e5214a18948d18d9b036a141492a853b1af22f6c5ef8f6904ba359468e807b0062215442888531076278c44181470252126c2c48f8d01b207240e880b3002202d419b83bd02be06841b0887704f60a8c43240e59a6e19a418a925501460b6c5f0833b1b26039412e8d1c81cb0c2c680866901460394010433b8cd20b6c5f0830b25921664be3917125564db491943158cd2028c0108d95062a364c19d8d3722e2066468e433b862a364c334808d1b3605546c780a300420b6c5f0830b28ae401c31b928f1a3a513c800828f1b2e17cc09e85e30252274a18ac66902aa363c20d808d1b3636546bc830b1a02493c71d430b812a008404c8036835f0a840d743038b3e11f4b948a2485fb429470d965685b3095412c8f02833f042c0cf41afafae3f6a0d6c4f923522c442438fce822b581c5d340178146005a07accdf05260c0a00bc115002e03d418a84f9109e11943b387d30652517c00c805702bb4114211411581ea196c0004017814603d400085a3035a478400b81dd101e3b8a00bc0f50146000427c81af014206b404a82fd041e168c8f0892902ba0a3c00b82d9022a53940bb95b285b3028417e815d27be03d40518001012a0a3c2d184e5236e0c2a00bc01715f6076c16c852d09c90bf60d680f50146000404a815d02fa1e74203933528c21d749f642a7ad2a210a0aec0a302ba0bf424381ad0b46553c023831509f2025494291e115e246dc23287c50666028477e870f04be337c2e282a68667121c08c9045064a014c633431581ea000217ec1ad0b4603d40239001000213e48f0842908ca1f148e442af814a00020aec5a3035a4ac407a80a3000103d604a815d01ea015c00f80a101360abc18a80a3007a0ccc17e81010a0a077c54343338136057418a80a3007a00d415780f500ae110462a833319610bf60d6954f01420c54051809b02ba00f415780f500a6015c00f82fd107a1f343e78343020300d47c48333031611ec6ce810117c90cce19d8333184a371475c8dc0866700a41a583331fa50bf618a815d01360bf401e43438a0a57da181c6e9145e09a41818ab91fb2367218ac0f500a6015c0d683e2855f028c15784650c76527404d815d043e03d402b801906290cce35e818e862b00f421192a105cb325c2248cbe855f118c07a805500ae02848678caf011620da0c7c62d2af10576427859d11b613e407a805300ae06b48f290450dee0b94889852e81eb06b4aae837501ea4e8c0ae40f5843e028c0ae8495008a461494b809b007a025407a856f055e4a840c78424855f11cc61b8cb5005249fa0c7c18f0146026c01e80950baa0bf207ac15d094212a40c78045230a087caae82af035a534caa7894125420c5407a874b09910c56867815c831f05740229185043e06b404a80a1014600d4aae82af29a6026c91285a30f8e1404aa7856b12824c1c14a818f2542109407ac5bf0b76304c07a418fa66209a45178ab1156613644da415d814606b404d803d043e00d4aae829b29a6025405083430436057418a92250b461f1c231856b1e56063c40c86950842108c0238b12831f05740d680a1012a534caae829b043e028c04d803d0686086c18a85a30f8e15ac79590f9244a140439e80350666063c0ee89eb04d64cc49f08c108667168cad98407041e0a543938524862b028c01a893903c60ccc1498295062a07a40ef83b0862b028c01a834b008e24e462783b103b60ddc1af812b17ca31746128d690d7a0c521bbcd231a7634f4433970d06290d7e2c38a010eee0cee1c48dec86670ccc0ee8357076a1042199cafb075e083a0f1c7210f4d0576051803502ba0ccc824935f067607a40f1937d09c90cee050809501460d0c199815d043e00d43d3872d0df21bc4824935f0ee6086c04d803d06be15bc0f281df208e00a403e885321620cec095904b135233043a38d1e86bf028c1af8373a6620a4a1afc35f002d0cce0ae80a3012a087c0d680a1006a026c91285a30a02553c9af833307f209ac9988269145e0a4c50f835f83b61392199c40703c62eb20aec0a3035a557415794d3013605742d187c722f6553c413840b04d61a24199821282bb0d0c051809b007a02540ae834b998230746e0893512b10576aae815d03d207745d8868b0e45057605180a10dd2028c04a8343014200d40ae8295031e290c52087ff146d057610f8343043605741d981df0ee2255c58a880116750576aae80c30d2606b4ab280a3012a0d0c0508035055e534c1498047230a028c04d81ad068e0bec0ef81db074a05741af83330211057683d94ff091e05740644343843e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca42144007800e00e47b48d62800f3da40034015836a5ae44948cb6800f001c04680e5004200dc01c830b19fa35b419b8d75021a02d403f820d10aa213441d8749002a493c9b08d6e800f03940108037014a3da401c80e5004200dc19b8d75011a35b41858cfd016a01fc15097392fae021c42a88511aee22a4356883b13c61b5c16181af2a4a1d249d38af707c22224003801103da0d84045879b01ce3e3468c408d811a04360728021014a00da084cf9d05dd023605a80e5004200dc0468109042e00e41858f6919fa35dcb648d7482130394010969d006d039605180391ed2164a01cc10d01ca4d8408680e50dae00e40fe830b047e02d404681091b4e36ac356828f04f504260848123021a08fc04681f9006202d403e884d11be47ac07280a3004207f413480730dae1e6c0aa8d891b06361423884ed0aee0944356897b217e239414d86250ce61ff433183bb15c905560848123021a08fc04681f9016a028c01090131bae377455196b520450426185810d19fe0cdc6888d0d014a405c05a40e58246043401c81fd061604246818d131a12055400b80e90b1e029405a826904de0fd4072825d08fa2aca12ec0a5002e0c2c68980e9016a0fd40728d0d066e34443548a2d15960e8c166866a82ab0434052830b0212344c685810d066e344415180b48213043412e8109002e055419d80e8821304340918155077e19b40fe8acd047e02d413492c710aa45e40518021021211f410682791bb240e46e942798aee2acc598825104f1042633680b5042e07f4134810d02122ae459f825104fd0556086825d006204340fe82b5011a37746f28ca100fa21548bc80a328fe0082091c10d03fa0c2c0aa8021066e08fc05a81231a22377465080312d3a37949e5947e82470434b4e823f016a05540108123067700c403e901310aa45e419d83f51b15083601080b5041a0392091c123047e02d41858d130696194c1a1434b861600e4681823f03fa09bc5e2812304d609a405a815500420d2c3278f531f8e04f44da434b8616344c1a1d2c91a160a8e1b78cfe824708fc05a810d066e085c0fe826902aa0c2c0848123054609bc166c30b1a2633b468642a3847e07f413480b51572094473c427b83fa09a44448ab88247008433587a52f0e048a11fc0a502190556051810d806e008401c820f007a00d45d588ef17d62fbc08682831cea02d2086c01720621e940be8035284e4ca429b828d25525084086403982aa00e401a8bab007a09ec11f82a30b521e6465c86d928a630ac05a957f04ca22fa151c23f02aa1ba40aa80a1007108fe0aa8039002e40c401a8bab007a23bc1be81fd047e0a34354917118560bd445f9397242e55fa11fc1550072005c8188035175600f42d487991972514c615957f272e22fa0aac0a502a9089ea2b8493251e292c214415584f6028c010833700620df40fe830b016a09a41f5807d10aa214c8bc889111060a8c0aa823f180e302c6eb8ddd194251fc1628de50d3e089c31b828f1b1217cc166927c844f028c1138020847f09ec01880a3004202d403e885522f20fac1a14227844e07e42d29041026e0c22113c577047e53f43b98563044d0a8e13d80310146008405a807d10aa45e41f582a30687404c19dc39d1b090a8e13d80310146008405a807d10aa22448bc83eb03fa09a419b837d0616301c6058ddd19420b14151869f0b3e0a3c6c48ab32d6649f4996858908ca172469681f9094e593213dc30b1a0e09ec19bceef011909ee052830b1a223434051802106fa07f405a826904de0fac356827b054710540728aae84f71b5c1478ab884bb029405a40e5816a0234084865d04ba09ec01080e51bae37742c1847d05460c568ff826881cb042405a808d04ba09ec18580e51a161ed418a802081cb008405a808d0212097413d80e51ba61ed418ac583159a0c549e3847d15050c5623e8b7681cb097405a808d04f6008410b831503f2163c03f885522f223dca3f80e50f6a188c40343158212097405a808d0ca609ec010807f10a6220ca2b81c12b0e039213dc2171bca0c2c68990811b15097600b80e902121974329808d016a0c2c23e92c9214a07e412e858f04f60a2413482a3010e343473c8ddc85470a8c9e38b6f0c362b22151ca290c3629e213dc415031a299212ec08d0212194c185801725924294074865d016a085c6898ddf1bca0a8c13d8dad031a5bec30d8a66842f09746ef86ad1bc908361fa95111bbe09ec6f2410988fe083400b80e9016a0c2c0848d0d1a261b0c3a383f520ce04865bd93c715150426046820d0b3207e400b80e9016a01fc42a885322f2220c10b83f50ac24a240c9812104ba0b0c14d893f20ce042212ec6b10d86377210bc20d002e03a405a808d0b320c2c6ef8c0d181e379492a86ad04f65e1c12e9078841b08340518020841b023418a8de5016a377c356829d0afa09ec33f8315016a377c0468de505460cdc0de86ad0b62083432b88c908ca5d3428f82b6841b4c5c303826929fe458c1068217086a133a19bc08d1bbe4324b78875318a20c6cb3d8a24862b023405a80a300420fd419d8ddd0d861d1c18a8336867702d4051802107ea02343588acd062a0ce46e98747066f419c5bd4315989e44fc842840d1f52133a151c0b5037a105413dc2891b16405c6bb4161a5c642b2046c6cd0c6a) (q (ReplayFast.packedGroup 6 0x3de009830b01ce03ac75b40f1836a5e9a073c30b016a004c680846b1a210236072830b0026005c0748589011a1dfc6818115271e33e4073929d1206459c0888045084a172484c8cfe81cf137408a8d730616004c072808d0efe340c08a938f19f21dcc00b80e9006e039c2cf8589253a241444381d103920f840c9811101f603c42c88a7081e3005cb5180e9006e167c1858013016a03c407b83b114fa1b441e9893f074d03ee4d089ed13fa03ec36883a7084a24fc62693b6822b005c074803701ce167c2c480130a1a0c2c5e18cf7027a3f1c056849b2d72594c4f687c52862203479589fb13fe185c686408d802e03a401b80e70b3e1624009850d0616023467b813d1f8e02b424d8a012ca627b4243935e811b0c2c00980b51a02005c074808d07d6340c01b80e70b124e3c67c84f10a2a240c8b3811508ce344208ac30b016a004c68080e50d4e5522046c01701d200dc073859f0b120c2c05a80070242045404682951479048600b80e90b12004c1858cf71f8e126ca6f4115802e03a42c4801301ca0c2c9c78cf909e2145448191672a920446009830b016a3404072810d8d723432046c0e7002e03a42c4850d061602d40098d0101ca00dc0c8818d011e02343538d1081cf005c07485890026143418580b51a0203940038d1307ea1af43bb80e714de0644046818c81cf039418580131a261ddc05a8d01002e03a41fa85890a1a00dc00380e7021a11f4088839f0746454a088cb7525c6438c0f1872b16cd043607380e50616004c6898777016a340435e801701d20fd42868007024a04345be92e3267a078c5b484db16f5043689f90850746284427384dd17725c645c840e781ca0c2c0098d130eee02d468086bd002e03a41fa8589006e001c0738125151a29ac971913f210a207499e840c81cf11f45328a81227e421440e8a94815b062409e8fc71341023618580b500263404072801701d24e3cb1b8d0306c205d2009c0e5002e03a401b80ad0026039c03f885510a6459c858810d0b3e11f40468115088a044208ac7770d6a5af41e04111843e0234072801701d202d41858d9d181e30346dd86b900ae451c96693b71a5e0bf40c48152821b02b400b80e9006e119c00b80e901ce004c05680e5006e02d4046847f021a111484e8d8e81cf004c05680e7002e03a401b847f021a36c2073c01701d200dc2cf90670026372c00b80e9006e167c6e88747016a364c1fa847d01ca1ae40908b3a811b039400b80e9016a4252009c0ad002e03a401b85990026043423f4013815a005c0748037259218ec05c801309f21664003808d04d61a0c0738565195a06b48228115030604f42cc92330756139205cc01701d2562401b40ad816a03940568d9b020a189c6cb80b91a3a57c448994171ac902e68b8801701d202d40568d9b01ca04140fc85891832005c07481f90b124e3c0e084f1050902b6072801701d200dc09180b91bba1ae4056938f038201fc42a885322ce42c47ab81f90b124a7424a91b30b9233aa056c01701d200dc69681a9005e01ec42a885110a6459c4f188e311064dc46f280ad038202dcb578f8d092a07e43ce9232815b005c07480370b3e0394b2990a50f4612b431281f90b12126c05684e88173005c07480e5022207cc0e08f550b9202e477591b303f21254bf840b9802e03a407286a7022207cc03f885522f2095c42990b110a2278c47e8f550b960b4438c85c90ee60704091837d006e02e40fc9233092a09d40728c7b1a3634640758cd51a4102e600b80e901ca31ec313877509e202e480c92871a3107ce072801701d2044463d86a70c4e048c1be803700fe2154428885322ce45e447e89e32162192432382570ee61c642e590a503e607e43ba938f041a02e601785891f1a126c094851305d202e43c3845505f21ce4377420d81ca189c32385c9000e3464570916483e71664ac24111847e2fe45fa80e50d4e189c00b80e90a7619243238719041a070403f8855109a214c47e883b211e361484081af20264e9c3a4836706ca0fd41f8800d002207cc0f8825b042e225448b884111724dfc27a84b1032a4ed4088420d81ca1a9c313864902460df400b80e9028e4e3c694807b10aa20ec6c29081035e404c9d3874907e20f949fd81f1112e096a091c01701d2039401b812328121a7c9648625041a0facb7d807f10aa459c8bc86470c363774a9b8d84841b048c00b80e9006e4b2431294090d3e03946d38dab18f6359c106823f924e47ac03f420d81ca0556a0b8646824703940fc807f10aa459c8bc81231b4e36ac7aa85c923fe2582091c0e5002e03a4b6083eb1bba1ae437f861b2a9903960038d87000e005c074803701ca048c3688de10fb6376c34f80b51b320c2c6878c0117fa14ec150815500ae4edc2f082fd1a8a0834160824d1ebe085e84083e507e20a8431794b90cf211546438855109a20ec84782730e924f9c008895f02960654432420d9152229c59088e1190e52e20aac0071cc5048e00380e5016a1b84731810da28e4edc9a592eb0d025ab449f40e7863a0ca419692cf2dbd0396003801701d200dc1858d0f01ca378405a8d9908fe167c1458de281cb001c6018bff016a366400b80e9006e0c2c6ed821f1cc6119c9a58fef1bc6419c7b887470f9102d600380a5006e02840a6408d802e03a4a0480368073) (ReplayFast.packedGroup 6 0xf405a8007006e0534956957f0616341c3348db500e6004c1e28c71000a52b420d846d290a4ae4426817700f630aa002c003007a001c01b814d000a2eac1858d0717d62fbc009805711de002449391eb00f630acabd893d23660114459844f172d002605a80070cd236d400983c517d62fbc01e80030c8e4af42e68592800b00f405a80070616341c3348db5006e053400983c518e2000c3138005255a55fc0048c2b2b0601ec20d884d295a2afc3b9956905ae083a004c005002631c423880071b6a189c01e80b50616341c3348037029a01cc1e28beb17de000c8d98177127a172495c8593145e218a002c01318e211c4336803d016a001c1858d070cd236d401b814d00e60f1400185a90dca0a343da80052afe13cc0048c2b2366172492c8acd131d0026002957f016a001c336803d006e05342d486e51b6a189c1858d070cd2004c1e28c712b06077c4bb4005802631c401e8007006e05342d4828d0f6a02d433686e50616341c3348db5078a000c8b884ff292a05946158ffb0a6e4c7459f8399041d000e00980b5000e0014021800300120304215841b001e00dc6da8c7117560f140a68627280e12bc2528c2b005e560cabf94951ff629242d486e52bf60a32007c005000e003c06c95511bc10366007862508be004c060842b0006501c25280090a1a001424a86270c5618a46eb8c09180a34b423284af005e0364a2b851b0a461484426885110a6351c5398a77211e278c05b93e5129615ec20e942881b301ec004400f80061294060800900e614340218005092a004c003800f1baa375c69380a30d4e00bc010812900f6465c489884d10a2214c38c85c92a6a278c44191ff04825abc06c93711ade0bd4100400f81ce004c060842b0006501c2528005000e378405184af001e008409e857f01d1039e0018043000a039c34f86a70d7a50f46f240e7802603042158003280e129400280e7014612bc010813d035203a62be89f508fa27ca073c007017200240218003094a039c2e48647123a249c85c91eb00f631dc68d40e78012004c060842b280e01cc05a8007061647fc212801b004e01f442694852a6a070407382990afa12bc593847d1649039e00980c10856000ca038005016a001c18581710f461ec41499339148e150c51d40c18012000c0218005002602d4003830b018236dc6d98db90d4e189c0738021094a04f4690857d02520d2448981991b3e17240e0817123fe0a4c4ca40e78182028ca5640c1800612740028013016a015c9a584b90236090a007c0030086001c34f86b108fe16946f140098616341c00380b900260c2c685857d037a0014688847100062f0c05a84a5093a33dc7e3813d001234149a584ad0972585418e832d19f23fe4751400980060c2c68380051a22004c685842b095e501c4f985a51a262b343da89f880070304185800319ee00140098d0d219a3ad2001c30b01820014688849503f2001c68780e70042004c685857709da144c47d88ff001e278c7c6800300125502060c0c10086039c00281f90042004c24a8aa30492004c0028e351ef5039e051803c818300140fc803d092a004c0038dd7154602e2021c005092a004c05a80071b2a36646cd862708e2010c0fc830b016a340403980131b2a4a4c0048f1c808702d43348007017202d42528d1d0cd200146cd80131b2a06f4094813d008616942948acd135a3672021c4a5037a04f418580b51a3a04a40098d950afa001c6cc80051b36189c4d089710a5a3dac0e095852e9d001624a8013016a010c07b8021000a36545f082db0afa03042528c8518fe04f468e8129134103060748020800b030400280f7094a04f40108013000e2ffc6018dd50afe321463f857d1341001606084a5008602d4002831706462fdc5ec8bc704da1ae436a88a0800b010c06080f70042001407381c100fe213446f97d5002652645f394fb17e5039e0608edd29323dfa002c0c1094a03dc0108043092a02d4003830b04d2001476e87410dfa1cf45fd8bd7052639dc59940058026070403f8855109a2144448908f13c6001413a8d26800b484c3b58011000a1e0469440c181ee008402184950026039c06086b901f62a8c088811510aa459c84c8d80822b01fc021411181ee008402184950026030407385cd282e35b207dc02101ce004c6e4901900fe117c42a927922ce05546b740f78086028c5f58bef007a03dcbea84a51c3a164c0038db511de084445f40f7816a028c33440e9802602d46ca8aa31b25039e00980071baa2a8c6e640e58d7a52ca021c30b074e0c2c05a8d01000e343c68686b91a0e010c68986d10026342c5e18bc500ae4edc9a580a319963ea4243811b0042024414d868f19fe119431683b919fa011c46991ff004a142410a814919f1010e18580071a1e039468480b51a02004c6858495153e1af402140e58616004c6858bc3178a31fc6428d0d011a344ca10857b0e8e29fa05cc0a30299023618591bd1a0d010e3bb902e80270c2c00b80e9006e004c5e1808d1a12166402197a30086005c07480370616004c0468d090b3248cc68680b91a261ea49fe85950e8e04f47e389fe80870c2c05a80131a02344467f82a101ca039c353801701d200dc0468d09259218945e18bc501ee44c40218cf92986340c0c1849f060a38ac2de85c504521dcc123895d0c91))) (q (ReplayFast.packedGroup 6 0x1c404c8053003224fc05c8017019606440ae91ee8197527c0da8091003e58e428291ab05e243841b68397241e0cd406580710a0a11940da856d0d1a594c23e809f002e04f4312949f0122007cb1c82d30132012400c893f0006023c8d1866d0046039c7038073005246c442a884d084a459c06c85c90f7615fc74486bd0c8d039e09e893f0006039c09789cd13aa274c4e189c908620aec71440e7827a000c03980292362213409780d9939a25bc4ea89af13a6270c4e4873b021e0b9c11b82bb0549032e0da809100a6006449f815c8183273c4d781c3139102e628282f1036a16649d592c92ca6488c8df863b293e045c0d64071804614140da91ab05e2005c0388edd281e02e40588041299652fca0093bc817306d400b91dd29aa0242038c071002e141435981b50172024449f805322c102e6282807108ca024c70d93b7042501c603880170167371c23a808d88a200da038c0170a0a1acc8d18023036a46ac178807923ba0a6c15880b100ba00eca078037090e3b2c40b88e915a62c0c31686b924f2463c2c6820f21c205142558bed19be0c1c03d909100e101661cd907c8047008c02c805300ae005c052850500021acc82296b68047029428281b523560bc40118091003e00640af92c90eda109421185bd2d625f1c31f4023813a005c898813d0a0a06d48d582f105560b1c16780232f8e513c32f80f114962022011c097013a000c00b9131055a02d409580f30052141423282ab036a0b2416382cb011a05c432f815f0036008c05980b904460bcc8af80d48173083cb0c84290a5a394a046c09d011a000a05acbed1ad2038461c408d8256265202cd657055a0aba021c021003201642128fa91cee00f62f584368043526421c843b02e617ac76c40138b9a224c7e4400f8b12065a004ca050c0a2822003c44700050016228800381b2001400780091a4a000c42a807a8007003c00280091a4a00bc0038d810c5a02d46c9800322ce004c6b691651f0e372a009c0b50042364a004c00f000e02d40048d1d1a36004c68c8031042234a2009c0032e2500260078013001257f46c14009801e01ec42a9167005e001c0018013016a18b40048d95007a35bc8b28f871ba500f600980b51b2a0086001941329c50026afe800e800f00140078013000e37546e695fd1a55001605c800901b20234007803d0042001468a8043016a347435c8d28817750dc0b887910926031c80487b0800b004c69380b51a3a001403f88531106561cac48d2e8173001c00480b8811b0024003808d017345c4695408d811a002406c8d1a811b023405a8105001e002400280030146008405c8d971a5242041f583f51b4e03046ef40b9801202d405c91711a3902e600781af0c363d52046c00901b234b2004c00f005e004c00380b900fa21548b3808d00123752046c00f005e0014051802100fa214c44180cb027a000c05a80070616039c27f857d025202ec04681d1032603d4bc340e7801e48640e0408d8b4a023205cc005000e02e407480e7001e00bc03e8853110603dc00983811bb103de074800f005e01f44298883019606f409e80e70006004c1859219033613fc2be8129017607440c9951101eb52eca1b817107322652074c0e7001e000c00980b5000e36546cc8d791b3a00f4010807b02522154426885322ce20ec84788830ed634dc27f80bb0fee064c2e4919f22ca3592073d589000902363d1974e801f0014003830b1a1e036467b80e701d2344c07a8d090b4a1e8c046800e81eb0c2c06c8cf7007a00840098d0b0aee001c68780b51a020014001813d09363f1c08689ee81d30c2c0038d0f19fe18b405a8d010026342c0748d090eee39aca38892281d30014073830b000e02d40098d0b17862f1400180e90b4e05f4ae1853109f615ec1b98a3c81d3039c18580d919ee02d468080131a1600841fa80e9048a33e2074c0210616001c05a8003286e05c409e8fc7132a32cc4cd40e78616001c68780b51a0233fc0098d0b000a0a5468180e71a261de41f680e90146008420a85831fd62c642958b0e81d30c2c68180071a1e344c3bc80b51a021af40098d0b1a121eb4276857512fe1ee45a440e781d20c2c0738cf91a0602d4003829501b233dc68080131a16001400185a501465c14010879507d615f400180b5163e2c3c4809111139e034457f40e98616340c05a8007052a03646878d010026342c684803d004206442bb8fe081cf0c2c68180b5000e0a5406c8cf71a0233fc0098d0b000a051c27980b706c6053c438883b2ac234443688955146a028c0c340d980064e8a060c5a52665010ea2b86250006010c49391eb123e01f2021d4130c8d003e1858cf9016a34040098d0b000a000c0038d110c4e1a9c238800f10e221ac8b388fd1212010c2108423276e1724023934b01461784589864d095a008433d86770ee656040b3829b0f6615bc689893f1056046cb8140438616004c6858d05007a53ec010403d81460012007c30b19f2004c6858005000e1dac05c40098006004c05a8d951bae504c7d740058616341c0028c2b005e02d400386691b6a004c1e28003117e00248b28112801302d4003830b1a0e36d40028c2b0cd2004c1e29673117d001601e8007006e053400285a9016a2fac5f78003061646cc02281772b8603d40f295e4800b001c6da8fc30006) (q (ReplayFast.packedGroup 6 0xab404b80bb8006084c228893f032602ea063c0a501a502ee68f847501da23a2057cfd515a615c464d4077814a031c27f80a1056a110404e800322e204f405780bb0db2042403b810d0a52097c0e794e50206083c7268f348177025c052809d22e202bc72a80a1027a02ec06384ff00460ad4220800301e6111c0e280fd022e10140b8879d2c5233d4a5d893f2522512c3d88ffb06da0aa406f80c506a2324208bc56f041e027400180792362214c2238883039207440c983e101fa512c08b852b132901de3cc80a5289e083c06386d902120144057809d22e2000c03b8c251b86143c6f482f503de11d412a820b040501de052820f013a45c40578e55014204f405d80c70ade13fc01180032362214c4418447039207440c983e1022e01dc08188572cba056c31787a0822f512c49f8e8d1ca502be05291710176028401181311bd62fb404b8dc7015e205c14d84ff08ca189402b807b10aa20ec90890bb0b1a07b40238793004902be05080bb014a04c404b8dc722e2008c6f58c45056a110408a893f0366046404e800317da00ac6228301041e045c76586d9015e205c474858d023f01f417a81ef04aa4f6208bc11722ca098447440bb8142029404e80031e4a13fc232863b013a02840529171027a0ad422086d3055a568c76e8115012e00d4063856f0046000c72a80db023e12f4bea80bb09260a5c1078fbd23621e5442989d9110607441f0838505c24e4c4e2411f927e064c0e4910b2361036e052809d012e0d3a063c2b5014a110406d86d3055a568c08a8035012e13fc0508023013a000c8b88edd1dca119409e94b70a621dcc3ca86251f7a124c06384bd00ae24fc367819302a2047c72a838b014a083c15a8441013a000c8d888531106071c1f0812122ca011caee8025042a0b82090d62d052e271c21389c4823f371c765881711d200a403e8ef910aa16348b38fc481b713fc0508023056a029422080db023e3114098805708ca14d4298879d0f121e5424e870f0b8255148eb411f814a008c050809709fe036ca2a806f0afa45c408841199f524d2a088c09d000604bc09e89a080df01bc6bd40db89fe008c08880db09723ea43828709250256f208bce5d0b19036e05280230142025c0b5811101b6064c9a5809d027a000c25e813100ee04bc2be91fb13e621fc2578b2123621d8206dc111014a05c404e80a102d604f404b84ff00460ad422080030232057c00d8ccb269604c403b8117025e15f439f89f3095e1e84070822701b504667fd8117252224fc155958c822f027400184bd026201dc097857d1362280c2a289f2822305c404e80a102d604f427f8023063a0ca419680530362031408f8111022e48dc25b4117856a1104948958d1d45044e0898dbc822b0c7419481b1241d044e0708df6822306c4a66410fa12635a2086d65b038904167558e4b206657f481640fb9ece000a07cc44708a240fa07bc09d000903d6223903e81e317f43088a0c81cf176c13440c185b231ba056c1f1175d023e04c80338066027c0018f43002e00cc04f800301ce023c2288e60811f005c019809f0006030409e808f0312162424d80ad133a167c23e9421134e26a42288dfd1ce61fc428840e7813e383c00140c1825e04ac6f3408f8066027c0018099011e0364723408f813e000c04c8033002e0bc4011805900e204f4282846520a658e40c881b502be0e4c3b6836d07360e3c1cb808f025e030424a849b01ce37c40da850523560bc42de863f1496176c6f793630892179a060c2f100b201c48299639002e02640c881b50a0a057c1cb838f07361db404f813d01821192073c0d901cd03064e580c128622034570847d0cd5039e02c807100461094210904500323fe4b2b408f9c22379c7058e0309363804150812b13b227244e289cb138650c4795880d1436275c4e884510f0a26d2019c017011e0bc402c807120a606d4282815f06c2008c04f8003005201f442a883b08ca1894019844701b23c6c78692dd1e7d023e04780cb813e000a05cce83089239f2047c0170066023c2288f50811f00cc00b8c79002e46c442889e308a21c2c741403380f2005c04785890066062404f8003027a04bc07680b91342064c02b893f276e10e42a883408173162400b805d005204bc7b691b1088e04f405288531342220c858859f08fa269c05c8e9b25123ac205cc5890936003c28c87f91dd900ce047858900f2005c0da85050046016404f846500e2000c31284ad025e03b47b691b1088e0ef442a885110a620ec42389e311c642c406c81192c72057c0c8836106fa114405c849b0f0e13a428c950f0fea00cc1fb40b99d5e3a6c96e8e92811f0294047809f22b1023e04f800308a2023c66d8db100ae10e4103901f07b9023e04f8ebf000501c62828465036a594c2b680f90b3e0f5c8ce40598a0a032c8df96b900e2027c00b81b50562036423280f90232057c32f90e1027a58e41c9839705a6016434786850172000c047866d0046039c1348303025e03a64ea89af13b227244ed89b507921d5c3fc96950d91039e0fe8ac501860a7c4ea89d913a627144e4959913ad03669db805705f902e6065829b00e202e404f8003011e468c0118505036a005c232862501f2026408c8e0702be0d848d8885522ce20ec13b8f0b1e323c447358f16819706d4048801f2c72) (ReplayFast.packedGroup 6 0x109402291ff0da245b400a813d000609a498b80c101a704bc0958e82801300245058a0f0bfe281a004c0f1001103064d189a70c8626aa05dc47d084202ec37d87070e063b6486781448177034c054916d014616c400a81392842030463f82eb05da0c5c19084172e960c8c1368ab50175030600a831f160e0d6406040b5802a02d2069c0a92156146c05185b08153434c05440b5862e09b4a8640a98152433c05a40c18e821cfc30480c319dd02ee00a933d05260ec471640b58b3200ca054d0d3084a108423f804504d65e8c01940a59ce641d47b2804f20d902867b090691cde2a8c838409d8c3e02743f987e710022e1204ec09d0fde1fec5df409d97021f845c14083802a0302037ca1f00c62652033c293002b0294037801501ee36fa00dc7df0679005600d8eef0002028408682b508825f1c00a92550106027403396b70435027604e8003002a02dc7844083813a028400b902080cf006c777809d000604ac00080a1021a0ad422097c709f2019c10787a50a5e15bc14180db005246c4428885313c6220c06a81d105e64eba033c09d0142005c037813d00363bbc0868001056a1104be392c909f2036c03c801500060df40c380670a6e04ac32c899480df006c77780a1021a000415a84412f8e4e8a033c37d00ce028400b80db00f2005404e8003027a061c5f681a518b9019e00d8eef0002028400b810d056a1104be3935b00ce027400180db005201e400a8c79010625640378c6d0169028606980a10176037c23280a9276d037ea4c801b1dde000415a84410abe13f427d944b2522323c40440bba696034a054c01b1dde0054b3d8e1b061d019e7b4801b8142029400d80f711d1006e00d80a501b601e407b81128037029406d809d01be0ab4001802901e601f4429888310a2211c42a883b00f2038405481c500ce0ad4220812f0036587464c8c9501761b2cbea92c92cba189442b81ef1d9a478c1b1820f254e1aec2ca8edf03a2064c0ca83f301220a94024823100c902ee05280db013a000c014807d10a642c400a85891f6a413a00dc09d014a036c15680790176036c06f809d000600a403e8853110604bc156893f032607242b780a510aa459c05481c5056a110403c8015021213e496496b102063b94298863b003601146328791030d042603380a5013a3efa081c4f925925ac431281ca80cf0284052809d01e6000c792809d0006019c06d40f3802a029404e8fdc81bf029407b8dbc818f386465384f312d503163a28bb32e222a2a04bc63b0521020e00a812c80ef0c7490a40238fb21d9cbdf40158142031c00a84ff012e0294062820f00ee0ad4220809d000645c4011825f2002020c06f88e91b8e2fb42c688170052047a06fd001000602d4015806e816b000c612853918ba36fc8d888551122504c91c406f841e02d423a850f00de370a05ac20f07de46c4429888323d9020e57688e71b8220a460e85e9005201be12a817a8047015c01182ad2cae0ad405284412932045400a8edd22e213fc0628077013a16d409e8ee52c0e4ff42604023802a45c404b8077014a027400186df01be02d409080230b6a04f4037857b025627f200ac0a5037e0294062809700ee03cc2b78015010503ce04b80a5018a083c03b809d0006040c07980e1021233044738b631b82262422482ad09da1aecb7a8c9c8213027400180a500ee03141078097020603cc82b87ad07de042423a86b50b6e2dd416f8ba482130294062820f013a000c03b809701e60fbc82b802900fa215442988cb1106578c0e68361032632dc2d982d482070294062820f012e01dc04e80031bda3b2c6b58d230052040c03e84ed10aa35ec465810881e72bb44748dc715a61ad4014822c818b025c07980a5018a0562079c0f3014a00d40628077013a000c04b8dc108ea37b435a812304fa0442091cdc3006a37b4009850e822303cc05280c5012e370c01a8ded0c5a01dc6e084750d6a028415680572cae24fc0c982b50882526404e80032fc224446128ea307fe0bfca3694650b921dcc088887f22921912088cdc71b8232942c1909281e7025c08881b5014a0284062807701e616d4afa80008223044405280a1018a01dc94880971b8203cc0118ca50b6a02aa088c0c5014a0a040ac40c581420312087c1251ad1031605280d3018a0ab4052803500ee02740018057127e595c0c98123021e044415a8441055a526408a80572cae02740a1845b088504460528077010616cc04e813d02222bb45698bed20de3b2a087c083005205a403e8853110642c4098810f1d9504c6041812521262bb464d96f715a5049660e8c592dee30ca091c0c502e213fc15680572cae52640528077056a11042da8edd0a61044603b80a5013a3954088829d0afa3b7a088c09d014a39542ca89a0818b01e403b80a5055e05c401180c50346048c36f80df00de04842da857b046a37dc6f58747022232245d14123814a03140d182af004601dc5a740c5855e05c43d880c5003e01dc01184ff2976441403c80a50122028416785b50e2e57d406f806f024215ec7f24121a9ea37ec3548dbc81bf01dc0528aed01be2d8a08bc93b12ae045c3fd87f316f5045e4ab8b7d10022ee2084c1b5041e32dc1f7877b2a39040e0148c6b1e6635aa027c029009d03f63a787e281bf03846b54077813a029405080770002)))) (q (q (ReplayFast.packedGroup 6 0x1f940904043804e027c00180290042172402180f902d603ec093807b10a2211c4f18065001647cc24a8423008e020c043407180e203aa07cc16b0086039e07c917101cd03e60228441004e027c0018021088e03b406a819300ae4edc2119275012212543978e1b189a4c2c027875f0225010e02191710042027c0018027008605ac07c85c902ce021c0b48ec1185e30c430597d51d85059e010809f0006009c021816b01f217244c28ec10c16059c76195891d8903e62e485db0ba2175c0438985185e30c425f90ab1d2e404c761404382d6008407c85db004e027c00185c90086021a07cc16f01f2027c001845120d23b0404795fd20e105be07c8027013e000c01480210b9205ac671906919ca04bc03e84470b123db49e9885320760fac04390b100ae49d49d18da9092a492494e8efe81f3009c04f8003004217248d8860b02ce21444298847216205bc2288045004e027c001802900421724097844727a601940438049084612540b8902d01f240f40278467206505c60228423094212548c280210baa009c04f8003025e52649db934b259a05c406c821f1e0241ac2c4929c82e32e646658435043a08544da416f813e000c01085c90c16009c0b4816b1d8604bc22393d31d5601c4043416b813e00120b4c09f000646c442889e3108e009c01480210b92049c4c28065001647cc24a8423008e0e0a0b3d1b1217a039200ac0150789057e00a816e82bb00541a34101802a04020adc01505c5056600a8adc82ab00547d54153802a40da0a8c015223d053e00a8408829b0054b0640a7802a029a0a4c01505f5038e00a80e2828b0054bc34143802a3dda09ec015227d04e600a909e82630054409412d802a3dd2092c0152dc1048e00a8d8c824300546ce411f802a477208cc0151ff102c600a80b0822b00540c54113802a3fb2088c0150dd1043600a8d3c8213005476d4103802a320207dc0151d3d03de00a86e281eb005458140f3802a0aca078c015082903be00a841681d3005447840e7802a3f9a070c0150529037e00a828e81b7005443640d5802a3f5a069c0150d8d030600a8266817b005413640bb802a09a205cc01508f502d600a8e30814b4d2c013809f000604bc0de8021027a0f744e0841f013b136c4db4089805a22a4455888b2839020e42a94db10a1010e09793d280670054963807b1d15009e051809f0006009c04c8e0e804f028c013901d002a00847a393b70b765264019805d0bb6039c2eb9695008645c409e84511892034c25f946b1369010e01980210bb65a547a380570052172422880871ea24f4c84584e309ba034c0f6927f1d4d009e041803300863d1c32080210b924edc2f580271cee021c9d180d327a5020e0148021008e175402184511e8e108c6258c4900e2125476c8e7b04563d447ac8c790ae249fa038c04729324d2c77e80ee808700842e480330c163d8c22480271e7d00ce051801506b9009e9a580290042172435c807d10aa43048b3829b287224fc31296ce8043433cb238421002a009c019809d0b3213e48d480a322da04f404c80210006020c021826900e20c9418b826b0e023b54b5f80a50c12034a038c0152f8e0a4c05c89b48087128c24e8599067e13e48d4802122da011c0218333251a01c49588089036e0324ab84083802a128c24e833f09f246a4964813d0006091c05d8083008e2ad474083332f8e4a3414a92b503ee3e049384083802a000cb4a82db2f8e0a4c03789d1088e180a013c015006602742cc84f923524b24051916d027a026401080032d8e4edc21080eb084a502424387011c361704b3d84a3251e09a4013870f127e0c6c370829325c61f140c996bf10560f8405a826f010602ec328807c816b02f4b9180d2813b005401080b52d8e108404e936b1ff224fa05ec9c109c226ea05ac033014645b409e80990042000c1d380b51e8e005422387b7025e114480a8eab06fe06647ff8ee70f4605c456689ad207d02d68b680fa806745b404c803301820e9c8b680030052026401980c1014602f405a40c1804209c4b6340bd813245b400180331ece2a8c6d840b5888e3ce478e8f3681530054722406f802a5a541538ff08043028c03791bd004102964dc89c1099626ea021c323016900867a58043014a4b8c03780a900ae108401080bd2675027608c84208087005403780a9008602949db8421269611fc3438fa9227e027204bc3cd07a2025cae240a580de02a48b6842508420114a03813d0991010e00a8133015245b400180a51dd604f414f91ff0842010c134824b01e90296b2380a921a645b40018005014901be869806e817700543dd825901a501be86780a300de02ec2948420817700548b6831500de06440c48a19015216c4368916d027a19b400180bb10464f8440d8811018205441cb822501aa034c07440d5802a04f400180d5264a0a9c4da40d5802a000c3dd82b90d7217ba060c0150322208c9f085b110362d1a05dd16d027a01bc05485b10da2064450c87db0cda000c2128015008e0a4c98b808701a626d44eb89d113aa5a5412980d480df1084867806e817304bc09580b880df02ec060863500dd035638a893280df00542d5916d027a000c8ff829304d201ba060c015092a02ec2d286d10b5602a48b68465091247fc212804520064d7c2558725018209a498b80a08183) (q (ReplayFast.packedGroup 6 0x4c01f802d011a37da01fc037008637dc00986a7008210942e4803f1152549410793bf000100fe25d8012805b0a8435382c1115222ac44d884708f25df2010c005002600b43d786a7037a008401b800700d603dc07d402d800a00dc010803f005a010400985f90096211444581a6809700dc032804b01521e8201fc03700261614266805b0d4e0a8401582c1115222ac44d884708ee5df2010c0372d2a004a006c005008200dc009803f00de02d407c80972d2a00dc00986bd019a00ac07288a91156226c4238065001a10942e480210b0a1d242664097816a0014009806f0d7a00fc01b81112d2a01ac4df8acb0272025c1e794ea816b01bc002803f01f2044405a40f9825e00da05ac0130d7a00dc0de8007016a0a1c58a89d5027a0d5402e40b580261af40de8037000e01d405a406f800a00fc414862d006e01bc02188e680df0104009806f058a22a48a4912e80df29d4009403f806e004c0de800707ea038c037812701f200fc2f4824f0222239c03586b901f701d44df40f9806e01bc015818502da3304007895881eb386ca4b40ed95961fec57540eb802e00c2074d39b0cb20892073cabb09ae2ac2070c0371b8d036e002800081b30c6c18c80f280bb017409d40bd80ba050205dc05d017901ae02e80ba800701ac001403b8076000a04dc09b00050136026800281ab040400040d3a7760c42010c24f0041033e003810e819b001c0af40bf8236202a04bc327012d003e094800e80371dcc00d40b9a0e601fa05ac1bd029d02c64b38012815f430400940a980a21eaa052c1ab2d41017e02f8012814352bc5f14015802a004a04fc017206102760d1837081331f6c0a44093800e3872047c0071b7d02260038d688107001c62c407f800e30ca038c007184901be0038c1c80d3001c5f64061800e1e5a02dc0070a71013e0038c28808b005c0da8c78808709640094025806e3b2a00cc5c11f9d004e002801301ea03a422881528027001401b845101d1001e00380130032017401b80248033001c00c80b0806700dc018c05d0161009e34f81551b7a1a7c0ad80a6800f01140188efd003245c40008027002e001c0e293b72696451c02d84350c1a332c0fd82b10d121a4ca2080a701c21f6c562882e8063026c1094013803200c400b80070ec2435c00c80b908ea00c404d800304b2009c6f686b922e234ec14d8dc3058218b400988a90a1e452444d8c9321fe39ac13b820f0ee608846e04031803202ca013d171037d00668b881bf000e024c00c817f007e009c3d580d2804f024c00c817f007e001c01387ab1afd009e049801902fe00fc00380270f561dba013c093003205fc01f8007004e1eac42b4027812600640bf803f00061ae400380130f56597200cd0d3041e025400c80f5021a04542c4978501b500662e4820f012a000c79280031dae000c0308f2c800f001c00c8447006d001e04d80068033001c00c8dc7004b23a4a0784a5000200d47658c41188a2b4c012858d102e18b407a86b9094212a424a804d231e083c0348c7909e201fc9ac8855015e459c41d94d3017d009601a8ecb01ea00c410888168033111c008c0930005001604f80190022026400280b480430224162401982d6026404f800300325a5405d8011004e008460f8c21009e392c9db934b0b76009425991f902c243b45898e7724664b340524025a6964edc02b812f010e00b460f96950b9239a466580331c4638e4a1780251ce2011436684531bde03346fe40338b7620845898e77173202744e04019813e000c22880990066010c01085db0baa009c04f80030022172460f8e6f184239842c480611c7a49246fe806f1f5e39c400c93a31cf6125409f8e6880df13c40138589129e248a030c5890efe4eb4b25887e809f027c0034043a2e200ce04c80710033027c0018983002300448b880330042010c04f800300325a542ed801104b2009c01485c919b641a466e807d0c16214c8358883088e40b473d822b20ca47f477d40338042010c04f800300325a542ed85d50bba004412c8045004e00a42e4807d088e3db40768855057a064c8b3804f276e3bf49d1893f092a4c2c6268e1b0ebe00ca027d03b21323ee2019c50d00f206f4050941f203100660b580e70023027c0018451004200442ed85d5008e027c0018029003201c40198599259213e419f86252352111c81d8c9f00fa4a3484681ca8067027c001802900fa004400c8071004e027c00188531106111c06a90331d564d3c1bf9219207e3ffc3d18ee68033004404f800300f201c4047844702090046021809f00060084b4a8441002205ac0818019026e00ca00cc0190067010c04f812d00065a540b580fb011e57f40a140198086027c001969502d6040c01080110bae17442208027037a12fc232939b2156193c91981bb0151004604f800308a2009c04f800300865a540198853110621444f188551122459c4268029004203ec00884951cee508c2de810928ae4294096804f02850046211801900de010c04f80032d2a00842e48027010e049c2c58123005201cc03081ff002202dc1048109019e020c22380d48107010c013809f000600849db80d90b76050c459804f286e0492037c09f0006010c0378027024e5a5401085c908ba106c325891301aa1dcc34f93b708fe2c4c2b781c903a2064c1f087f90122) (ReplayFast.packedGroup 6 0xdc474885522ce002c0028025006e205c316803b002644b4a1c400b800a002a007c451011d002e00d80510062006c0288019002600a4005869f000a044400e84470ede003c14d807d10aa3da48bc8178803b114400dc09b019600dc009800b0d9a37ac4748f6908ae163200cc0050032026c070401988a2001423a400f8b52005c02b8ffd127e02fc9a5400d93ce27f415e89ba80170014005800f001a003c00d97df0015003e0078019001600742008035002e003ca99817d0f4a1d4c062401d805a002c0be800f006a004c1be823d0f4a0084ae793730cc60a2462885c901860074146402d802e003c01a8acc8043002c00787a52842030c00c401d9b822d8c41485e92d2a024ca17400f806a002c3d2800f003a005c49b9335265216a43e584fd105a02943ec401d804200b4005837d047a371c034802f102e5f7c00e858c805b0034005402180160df411e80330016463400dc01b0b19007601a8deb00260a843178ecd113a22342e482dd24f9003e0058407001e006cbef858c803700d46f588171f06004a007c00b080e00361be823d0065002e00581bd000a0144019400b800a003400580170039002e1078051006a004c007800d0016371c0348c9b1bd623a401792c90d5a195c40b8b3d05422e2c1d08ba0801f00340058133000a0144107801b188a003a00dc013002e027c6528083178220d4014826500fa293c42a88ad29290036002820f000e0144006853b00163da40a690fd0bae174401088dd11d2023c04385a905ea239c6288a570a52006a010c00700a2002c7b4814d0ba2175c87e820f006a003429d802d009e00842d48c5115ce006c3808136809f3da4028800b005a01ac026803b230a108c94780df0ccd00b618f832f0182404200dc035002616a400c809907da01b400d82f5009e0174047401b96aa2d4c5ac8b5b005a079c26f801a80db0264261808700bb12fc3a381e116f500b65a987d716b9008600988e900d237ac2c686ad04a22b02007c00b0cc605340169164801b11fc055820f00a200d4006853b00160064841800f0042198c0a6802d81424a3a010c53b006a003c24a85c90bb6107c4798021088a004c56d965d28a62cdc05b895280431114030400fa10614bca44830909fa175c18b875100d90036005847f002600d4028820f11d237dc23a808f28a62bcc13288308017002c3cc800d001e03c400b801901560076813809e801f003401a800b0f321e3410793fd0032004c1f680991efa2dc45bd87d10b2a1d1c00b88e8801b11fc005c7990a3a14ac006800f1b5a00640518465273603c432c800b2b7e448494a925a80330bdc146400f801a14743cc800f014611949cd80f10cb24ff4005400f8a56149c028900101be0264520400d8a561e6400b8599259203c40718659146d002e3cf87991dc22b34010800b0a5614b4007800d01b200fc112915b09c900363cc802100a23b84566800b0a56003c0068ffd08fe00c2005c021001a1e647708acd0cca1e7c3c6802d0032007400591c10121007606c8119003900665668018803b5b6401f8225020e20149aa801d03ea03cc07f95e506563a0201fc2390175003602a804d25be334c1a680ba80171e647708665159a008401680510c6e4abc3cf8091007e002c10781231b5a36940658f7d0a4e01749aa8075001a03a40a28c350c0e3cba02ed23b04c602ec15b400ba4b6002c06593552476098c05d804b856e004a01fc31f294e01da005c031001500b60518007041e00fc92d935506360d3406c967b19a6182437388e680431e647708acd0cca1e7c01080a3000e083c189802d24b600fe87a907d25f6007c85b402d8146083c00981650a5614b4a97800f144201acb4a80e680431e647708acd004200b47be800f024206e4b4a803f0a5a039a01fc7991b5a4abc3328531007e496c175830d2c5a0c7c253403f8f32048483e82b6805b1e6400285b480432b340358019801e032c2da400f9efa032c146400d82460ce499f8ea48017004c01b828d01c201a46f588170d620a8463040098012001400880951e49002600280091dae00da004c005001202344184009800a03e4004803700d6004cb4a81bd000e01d40164009800a00dc0068009003218b407c87db0082003c053801504d60084005804311d600fc21485dd00964efcb3e8d1f07be2bca025c013041e0fac8c488991a3e32ac579403f806e12543758af32cfa3b7410791891a3d002e00a862d006e004c025820f277e59f40638015006e00ac0208013084a51742e48495007e211443f88a900ca0b04024800b0536035c04888590326423c849814b017215dc527403f806e00ac42d803f23862bca025c02b07d60b1445488ab10b6211c032800b28ba12548f9403f80264524a1c4021a05200da007c1bd006e001c007804300420cc418f832f00ba02ec016c9dd1369008600381bd006e004c35c80430042087c020802d0e12434ca2e880d269635c2016c007037a00dc00986b900860374010c325062e0c8c135805d017626fa007c05915e6237465f80370056003cbea8d1e803302340474009800a00dc0978005006e00b4004804310610026002802d10620014009802d0f5e1a9c5f88ac3004200343ed81bd006e001c0ac80f700ea00044df89d515e24b242cd821913e202146d78019001100b60108005006e))) (q (q (ReplayFast.packedGroup 6 0x31e440b829b093613c405b808126ce482428b93e501ae042c056400d806600340048dc6801b002c0104003800a002c00680030fb600cc3d6400d8016000c3b9800d0022005c0518095002a00b469d40158016004404d80a3002e000c3b980290036005481588670022005c051801b00061dcc04d8029002a40ac41a95b52361006e00580110146003400b80030ee6348c0448d7b2b6a01ea008c00d000a002c0048013006202cc01b802515a601a440b86bd0c5a5cda006c00b01b63bc4002800b00be00441be80030fb6003401a805b012a019c00d8163013a007c0f18a47003a290c0f487e9146d006e005805f006a0df4008800d00b6025403380030fb6001c00d803927d624fc06a40398fb6013c02f837d0022003402d8095006a019c001801d07460ea40ed803921be273c5988b0f165a1fb45958b6d00c62aca01cc00b012a019c00d80c700061dcc3ed804323622154429916722f242c40678039160a2c6c4ed880301a22d0c69190ff10cd00e600987eb0fde4ee454c85410c31007600d8013148e285451e80430fd615043f78619049e015a00dc0030fb6075c0ec81d3040a28dc51e87ef148d004600580110196026c01b80e1002600d45698093004a1af4023400d8016005c00187db006208f402090e3026a00e2001c01b0006075c04d800d06a602ec01f80550121006e006800306a60f843ed815101de012c00d4003801600140df800500260034123801d00f2026400180510062013401d8e0d217d000e00180050fb604440068017013601240224003800a1f6c088801d0026014c1fa800d01860d6ca2d88a300064594035809a8007002c03c801300622b4c765806900061af48c88b60803b001400687db0222026402e945b0e9a434c392801d1bda11d48b290a11769017600280990fb6044408b856f0056001400e8b450165014e00287db0222014a02bcad10025014e00287db009e002c0028013001a091c3ed811728b6434c02b8b7d16e20074029877700fe2e3416240538016004c6918e670aea014a02bc0050131014e6bd80171d95013e00585b7002e16b2025c327063202ea024c35b0e9a02ec37983270fa9010e00580950146005c65285751a75007e0d1801702c6027488287d10faa055c00f97c0801b010c05187db0222003402481df03d20572024c043001a045c0ee8bb0808b05740ef81168087002c00680430022032c0098051006e00ec569801b008a0af40248777037e0092024c00b019600dc569801101c201a4026805100760244009801b07ce0fb43ed80e3000e14ec0248801209501260058bb916822a445538189072e051c5b2819d10ea230c1b592db0eaa3de45df40458086013400880cb00a200ec048829b01c2006c009800d217e1fe43ff8aee8087001400c401b809a004406580e1002600dc034809100f60a6c42a917905861af43588025006a37aa00cc02b006100363ed800d0032075c0244019801a006404d81d503b2074c00d80631462289a00dc9ab13361fec4d040198036001402b8005001a006401dc00b032600dc0088ad300d201149cc80e080370014019400d800a00cc00d800d00761f6c11d400d80161f6c002805d012a00ec04d801b00260244088804f0086012c00a81db03be37b40448d231af600a427685751e664d942dc800d2602083c3fc83a501a22d42027c05500a60d5c1e88f9e8087017402581df009e017404d8005008636f4005805d0136001449f87db007645d498f8f8880bf002c06d405d8076001402dc03300af0024028c031004500ee00d80050016005c09880070fb6000449c803500b21f3c3e68009023a047a00dc00b000a1f6c00d8017006616dc2b580090016001c79580310076108a00dc00b000a000400580050fb6016c02885ad0035014600280350012008c01881dd00ae016c013805080b700143ed81108047026c011405780161f6c0f485b280a329f454687e1151d01261ab81508037012400d404f81da2b5a024c69f11b203f2023c18f102d00f600580008067002c0df402d802637b46528dc30d7a410c8e9402b80a20022011c00b006e326c070802180d257f4569401d801634ec3bb8dec8037006c07e87fb0fde2ef200dc0fd16fe1f845be4019801200c2005c00500360064018800b0011006e00b8019000a001c00e80210046006c24e80d9023212e405e80f50016017c07b96bf0341006eb89801a8047006cb8980230a461192011cf4d093a008c00c8005004240a400e80070036011c06c8119017a515c06492e51c2a06ac0f5402381160072010c00500360064011805705ca0082011c01b008e001400c9185004340a4bea401d80362bc4023801d00ae526477e8ffd00424e1c011803d1db250ea011c01d127e06ac00d805715e2001400b800b01ee056401187650dcd007604a800500360064009801705ca40a4bea8005085a00647108447003200140058d7f0f4246c442a916711fa20ec22880d310ad006e00280170036005404a801900260074038805b049e430c14d844700c2015c010934a803b00640099695000a025400c801d0715008600b8091270e3ff405f401d803204ac0158005002e006c00a8013236221544289179108e0b04032829b009202447fe81d500d6264a00dc00b000a3b5c00cc09b00160024002803701c201a4017807d000a) (ReplayFast.packedGroup 3 0x3ac004c00b037e000c0538159001200441c58003001a005400880a70d3e003c05888e9011e23ac2bb8180802b000c0068011014e1a7c007836901623b2404740118056008a007c00b1a3e000401a800d0016348c009802b1a765d0401b809b15a5003600681bd000a006401b400d800a0032004c6cd0011003600683690016003400b803d006a009c0078d1f0022005436584490135005649f829b015e026a008c00b00fe005c6538193034625244b5400f801a026c0068017204e57f4007400d801600140068c9b15a601a401980091b8e01ec426908f1906214c858885113c6215441d802f1d96310c01e8059023e)) (q (ReplayFast.packedGroup 2 0x5c003807900020622001c00b0012005c0078037000631e4000c0590001000e00680030016002400b800f006e01345698069005e01f4426908f190621548bc801301220a6c15f8345188630fc14680730a7602dc2788b0d1dd24ed41e1819f10ee21ec4328965046608bc9f3883300021f1c4bc400f80f2) (ReplayFast.packedGroup 1 0x50012005c000802b016500060058009002e003c01b8ad300d200bc03e885113c6001c0018001191631e2000c00b00020022003c00b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44203 : (runProg 6 (evenMask 217) (s44203,get4 s44203 0) p44203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h71 h72 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s44203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,Z7702,(R u1 Z3 1)⟩,⟨Z898,Z5040,Z898,Z898⟩,⟨Z1644,Z6019,Z1644,Z1644⟩,⟨(R u36 Z2650 36),(R Z6933 u85 85),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3471,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1135,(R Z5176 u14 14),Z1135,Z1135⟩,⟨(R u57 Z2070 57),(R Z6480 u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2833,Z7197,Z2833,Z2833⟩⟩,⟨⟨Z508,Z3746,Z508,Z508⟩,⟨Z1345,(R Z5439 u22 22),Z1345,Z1345⟩,⟨(R u101 Z2313 101),Z6719,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2938 121),(R Z7393 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z4395,Z715,Z715⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨Z2444,(R Z6812 u85 85),Z2444,Z2444⟩,⟨Z3180,(R Z7518 u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3306,Z7771,(R u65 Z26 65)⟩,⟨Z927,(R Z5074 u14 14),Z927,Z927⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6088 u116 116),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u36 Z2666 36),(R Z6965 u85 85),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),Z3524,(R u72 (R u71 Z387 71) 72),(R u72 (R u71 Z387 71) 72)⟩,⟨Z1152,Z5294,Z1152,Z1152⟩,⟨(R u98 Z2152 98),(R Z6588 u116 116),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2860,Z7239,Z2860,Z2860⟩⟩,⟨⟨Z565,Z3813,Z565,Z565⟩,⟨(R u91 Z1383 91),(R Z5477 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,Z6755,Z2361,Z2361⟩,⟨(R u121 Z2973 121),Z7429,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z750 u7 7),(R Z4914 u14 14),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1541,Z5843,Z1541,Z1541⟩,⟨Z2470,Z6831,Z2470,Z2470⟩,⟨Z3202,(R Z7561 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3341,Z7794,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z979 91),(R (R Z5098 u14 14) u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1824 36),Z6318,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2753,Z6990,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3589,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5348,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 Z2224 44),(R Z6616 u116 116),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2876,(R Z7287 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z615 u108 108),Z3854,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1400 27),(R Z5506 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,Z6774,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7460,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4949,Z784,Z784⟩,⟨(R u27 Z1564 27),Z5922,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),(R Z6859 u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3237,(R Z7607 u85 85),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3418,Z7816,(R u36 Z151 36)⟩,⟨Z1026,(R Z5139 u14 14),Z1026,Z1026⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6386 u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2797,(R Z7023 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z486,Z3666,Z486,Z486⟩,⟨Z1249,Z5404,Z1249,Z1249⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6671,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R Z2907 u116 116),Z7362,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z698,Z3884,Z698,Z698⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨Z2424,Z6792,Z2424,Z2424⟩,⟨(R u121 Z3136 121),(R Z7483 u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z819,Z4987,Z819,Z819⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨Z2594,Z6881,Z2594,Z2594⟩,⟨Z3267,Z7665,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3290,Z7707,(R u1 Z7 1)⟩,⟨(R Z908 u22 22),Z5044,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1650,Z6023,Z1650,Z1650⟩,⟨Z2654,Z6938,Z2654,Z2654⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),Z3488,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨Z1139,(R Z5183 u14 14),Z1139,Z1139⟩,⟨(R u121 Z2096 121),Z6501,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2839,Z7201,Z2839,Z2839⟩⟩,⟨⟨Z512,Z3752,Z512,Z512⟩,⟨Z1352,(R Z5447 u22 22),Z1352,Z1352⟩,⟨(R u101 Z2322 101),Z6725,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2942 121),(R Z7407 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,Z4671,Z719,Z719⟩,⟨(R (R Z1524 u14 14) u22 22),Z5793,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u44 Z2448 44),(R Z6816 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3187,(R Z7535 u116 116),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3312,Z7775,(R u1 Z36 1)⟩,⟨Z933,(R Z5081 u14 14),Z933,Z933⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6202,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u37 Z2706 37),Z6973,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z391 72),Z3546,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u71 Z1180 71),(R Z5313 u22 22),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u98 Z2163 98),Z6596,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2864,Z7260,Z2864,Z2864⟩⟩,⟨⟨(R u44 Z578 44),Z3818,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1388 91),(R Z5485 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R Z6760 u116 116),Z2368,Z2368⟩,⟨(R u121 Z2977 121),Z7435,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4918 u14 14),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1545,Z5850,Z1545,Z1545⟩,⟨Z2477,Z6836,Z2477,Z2477⟩,⟨Z3206,Z7566,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3355,(R Z7804 u116 116),Z88⟩,⟨Z990,(R Z5104 u14 14),Z990,Z990⟩,⟨(R u36 Z1828 36),(R Z6334 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7004,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z455,Z3602,Z455,Z455⟩,⟨(R u72 Z1233 72),Z5366,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6620,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2884,Z7299,Z2884,Z2884⟩⟩,⟨⟨(R Z639 u14 14),Z3861,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1404 27),Z5574,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,Z6778,Z2404,Z2404⟩,⟨Z3074,Z7465,Z3074,Z3074⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4955 u22 22),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u27 Z1572 27),Z5965,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z6869,Z2541,Z2541⟩,⟨Z3246,(R Z7611 u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z175,Z3441,(R Z7837 u116 116),Z175⟩,⟨(R Z1038 u116 116),(R Z5143 u14 14),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1960 37),(R Z6402 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),(R Z7027 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z492,Z3690,Z492,Z492⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5412,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2246 44),(R Z6694 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z2911 u116 116),Z7367,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z703,Z3890,Z703,Z703⟩,⟨Z1469,Z5721,Z1469,Z1469⟩,⟨(R Z2432 u103 103),Z6797,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3143 121),Z7487,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z823 72),Z5008,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1617,Z5997,Z1617,Z1617⟩,⟨Z2619,Z6903,Z2619,Z2619⟩,⟨Z3271,Z7675,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3296,Z7711,(R u1 Z15 1)⟩,⟨Z913,Z5052,Z913,Z913⟩,⟨Z1654,Z6054,Z1654,Z1654⟩,⟨Z2658,Z6944,Z2658,Z2658⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3495,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1143 u85 85),(R Z5190 u14 14),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2109 121),(R Z6518 u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2847,(R Z7211 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z534,Z3763,Z534,Z534⟩,⟨Z1357,(R Z5458 u22 22),Z1357,Z1357⟩,⟨(R Z2350 u38 38),Z6729,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2946,(R Z7417 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z723,(R Z4904 u14 14),Z723,Z723⟩,⟨Z1531,Z5812,Z1531,Z1531⟩,⟨(R u44 Z2452 44),Z6821,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3194,Z7541,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3316,Z7785,(R u1 Z41 1)⟩,⟨(R u27 Z941 27),(R Z5086 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1773 36),(R Z6220 u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u37 Z2719 37),(R Z6978 u116 116),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u72 Z405 72),Z3563,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u71 Z1194 71),(R Z5318 u22 22),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2185,Z6606,Z2185,Z2185⟩,⟨Z2868,Z7264,Z2868,Z2868⟩⟩,⟨⟨Z586,Z3825,Z586,Z586⟩,⟨(R u91 Z1392 91),(R Z5493 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2377 u102 102),Z6764,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2981 121),Z7442,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4930,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1549,Z5854,Z1549,Z1549⟩,⟨(R Z2484 u108 108),Z6850,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3210,(R (R Z7584 u85 85) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R Z7808 u116 116),(R u65 Z118 65)⟩,⟨Z1002,(R Z5116 u14 14),Z1002,Z1002⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6348,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2781,Z7008,Z2781,Z2781⟩⟩,⟨⟨Z475,Z3615,Z475,Z475⟩,⟨(R u72 Z1239 72),Z5372,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6624,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2893,Z7311,Z2893,Z2893⟩⟩,⟨⟨Z647,Z3874,Z647,Z647⟩,⟨(R u91 Z1424 91),Z5601,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,Z6782,Z2409,Z2409⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7475 u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4960 u22 22),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1586 91),Z5970,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2573 98),Z6873,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3258,(R Z7639 u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3447,(R Z7843 u116 116),(R Z191 u100 100)⟩,⟨Z1057,(R Z5158 u14 14),Z1057,Z1057⟩,⟨(R u37 Z1972 37),(R Z6420 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2816,(R Z7032 u116 116),Z2816,Z2816⟩⟩,⟨⟨Z498,Z3696,Z498,Z498⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5419 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z6702,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2930 121),Z7372,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4095,Z707,Z707⟩,⟨Z1483,Z5734,Z1483,Z1483⟩,⟨(R u44 Z2436 44),(R Z6802 u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3155,Z7503,Z3155,Z3155⟩⟩,⟨⟨(R u1 Z842 1),Z5026,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1623,Z6006,Z1623,Z1623⟩,⟨Z2639,Z6915,Z2639,Z2639⟩,⟨Z3275,(R Z7682 u116 116),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3301,(R Z7727 u116 116),(R u65 Z19 65)⟩,⟨Z922,(R Z5062 u14 14),Z922,Z922⟩,⟨Z1658,Z6070,Z1658,Z1658⟩,⟨Z2662,Z6951,Z2662,Z2662⟩⟩,⟨⟨(R u72 (R u71 Z383 71) 72),Z3517,(R u72 (R u71 Z383 71) 72),(R u72 (R u71 Z383 71) 72)⟩,⟨Z1147,(R Z5211 u22 22),Z1147,Z1147⟩,⟨(R u44 Z2129 44),Z6571,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2856 u103 103),(R Z7224 u85 85),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z5462 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6750,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u57 Z2951 57),(R Z7422 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,(R Z4909 u14 14),Z728,Z728⟩,⟨Z1535,Z5829,Z1535,Z1535⟩,⟨Z2463,Z6826,Z2463,Z2463⟩,⟨Z3198,Z7545,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,Z7790,(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R (R Z5093 u14 14) u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6282,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u101 Z2734 101),Z6984,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3572,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1208,(R Z5323 u22 22),Z1208,Z1208⟩,⟨(R Z2219 u108 108),Z6610,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2872,Z7269,Z2872,Z2872⟩⟩,⟨⟨Z605,Z3833,Z605,Z605⟩,⟨(R u27 Z1396 27),(R Z5499 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2381 u102 102),Z6768,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7456,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4944,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1554 27),Z5869,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6854,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3232,(R (R Z7601 u85 85) u116 116),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R Z7812 u116 116),(R u65 Z129 65)⟩,⟨Z1008,(R Z5125 u14 14),Z1008,Z1008⟩,⟨(R u37 Z1881 37),Z6370,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2788,Z7013,Z2788,Z2788⟩⟩,⟨⟨(R Z482 u14 14),Z3620,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u72 Z1244 72),Z5400,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2236 44),Z6628,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2900,Z7335,Z2900,Z2900⟩⟩,⟨⟨(R Z666 u69 69),Z3880,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),Z5647,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6788,Z2415,Z2415⟩,⟨(R u57 Z3111 57),(R Z7479 u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4964 u22 22),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1596 91),(R Z5978 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,Z6877,Z2585,Z2585⟩,⟨Z3263,Z7661,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z247,Z3465,(R Z7850 u116 116),Z247⟩,⟨(R Z1067 u22 22),(R Z5172 u14 14),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2019,Z6458,Z2019,Z2019⟩,⟨Z2828,Z7180,Z2828,Z2828⟩⟩,⟨⟨Z502,Z3733,Z502,Z502⟩,⟨Z1329,(R Z5428 u22 22),Z1329,Z1329⟩,⟨(R u101 Z2304 101),Z6715,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2934 121),Z7376,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,(R Z4187 u14 14),Z711,Z711⟩,⟨(R Z1498 u85 85),Z5745,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2440 44),(R Z6806 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3173,(R Z7508 u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z872 65),Z5035,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1629,(R Z6015 u116 116),Z1629,Z1629⟩,⟨(R Z2645 u116 116),Z6923,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3279,Z7697,Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3284,Z7703,(R u1 Z4 1)⟩,⟨(R Z904 u22 22),Z5041,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1645,Z6020,Z1645,Z1645⟩,⟨Z2651,Z6934,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z285 72),Z3472,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1136,(R Z5177 u14 14),Z1136,Z1136⟩,⟨(R u57 Z2083 57),Z6482,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2834,(R Z7198 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z509,Z3747,Z509,Z509⟩,⟨Z1347,(R Z5441 u22 22),Z1347,Z1347⟩,⟨(R u101 Z2316 101),Z6720,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2939 121),Z7399,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,Z4659,Z716,Z716⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨Z2445,(R Z6813 u85 85),Z2445,Z2445⟩,⟨Z3181,Z7531,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3309,(R Z7772 u116 116),(R u65 Z31 65)⟩,⟨Z930,(R Z5075 u14 14),Z930,Z930⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6094,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u36 Z2667 36),(R (R Z6967 u85 85) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u72 (R u71 Z388 71) 72),Z3525,(R u72 (R u71 Z388 71) 72),(R u72 (R u71 Z388 71) 72)⟩,⟨Z1161,Z5297,Z1161,Z1161⟩,⟨(R u98 Z2160 98),Z6590,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2861,Z7240,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z569 44),Z3814,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u91 Z1384 91),(R Z5478 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,Z6756,Z2362,Z2362⟩,⟨(R u121 Z2974 121),(R Z7430 u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4915 u14 14),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1542,Z5847,Z1542,Z1542⟩,⟨Z2471,Z6833,Z2471,Z2471⟩,⟨Z3203,(R Z7562 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,Z7795,(R u65 Z69 65)⟩,⟨(R u91 Z980 91),(R (R Z5099 u14 14) u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1825 36),Z6319,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2764,Z6991,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z3591,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5352,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6617,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2877,(R Z7288 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R Z616 u108 108),Z3858,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),(R Z5507 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2394,(R Z6775 u116 116),Z2394,Z2394⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7462,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,(R Z4952 u22 22),Z787,Z787⟩,⟨(R u27 Z1565 27),Z5954,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),Z6860,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3239,(R (R Z7608 u85 85) u116 116),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3420,Z7817,(R u36 Z161 36)⟩,⟨Z1029,(R Z5140 u14 14),Z1029,Z1029⟩,⟨(R u101 Z1901 101),(R Z6387 u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2800 u102 102),Z7024,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z488,Z3668,Z488,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5405,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6690 u116 116),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R Z2908 u116 116),Z7364,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z700,Z3885,Z700,Z700⟩,⟨Z1455,Z5689,Z1455,Z1455⟩,⟨Z2427,(R Z6793 u85 85),Z2427,Z2427⟩,⟨(R u121 Z3137 121),(R Z7484 u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u72 Z820 72),Z4991,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1608,Z5986,Z1608,Z1608⟩,⟨Z2600,Z6882,Z2600,Z2600⟩,⟨Z3268,Z7666,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R Z7708 u116 116),(R u1 Z9 1)⟩,⟨(R Z909 u22 22),Z5047,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1651,Z6024,Z1651,Z1651⟩,⟨(R u36 Z2655 36),Z6940,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z3489,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1140,(R Z5187 u14 14),Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z6502,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2841,Z7203,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z518 27),Z3755,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1354,(R Z5450 u22 22),Z1354,Z1354⟩,⟨Z2325,Z6726,Z2325,Z2325⟩,⟨(R u121 Z2943 121),(R Z7411 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z720,Z4713,Z720,Z720⟩,⟨(R (R Z1525 u14 14) u22 22),Z5798,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2449,(R Z6817 u85 85),Z2449,Z2449⟩,⟨Z3188,Z7536,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3313,Z7782,(R u1 Z37 1)⟩,⟨Z934,(R Z5082 u14 14),Z934,Z934⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨(R u37 Z2708 37),Z6974,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z393 72),Z3547,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u71 Z1182 71),(R Z5314 u22 22),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2166 u108 108),Z6598,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2865,(R Z7261 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u44 Z580 44),Z3820,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1389 91),(R Z5490 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6761,Z2371,Z2371⟩,⟨(R u121 Z2978 121),Z7436,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4919 u14 14),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1546,Z5851,Z1546,Z1546⟩,⟨Z2481,Z6837,Z2481,Z2481⟩,⟨Z3207,(R Z7570 u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,Z7805,(R u1 Z92 1)⟩,⟨Z995,(R Z5108 u14 14),Z995,Z995⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6336 u116 116),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7005 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z459,Z3603,Z459,Z459⟩,⟨(R u72 Z1235 72),Z5369,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2229 44),Z6621,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2887,(R Z7303 u116 116),Z2887,Z2887⟩⟩,⟨⟨(R Z640 u14 14),Z3866,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1421 91),Z5578,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2405,Z6779,Z2405,Z2405⟩,⟨(R (R Z3099 u108 108) u116 116),Z7466,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z800 u14 14),(R Z4957 u22 22),(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u91 Z1580 91),Z5966,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2542,(R Z6870 u116 116),Z2542,Z2542⟩,⟨Z3247,(R (R Z7619 u85 85) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3443,(R Z7838 u116 116),(R u72 Z179 72)⟩,⟨(R Z1039 u116 116),(R Z5144 u14 14),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1961 37),(R Z6406 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u102 102),Z7028,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z495,Z3691,Z495,Z495⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5413,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z6696 u116 116),Z2276,Z2276⟩,⟨(R u57 Z2914 57),Z7368,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z704,Z3891,Z704,Z704⟩,⟨Z1470,Z5722,Z1470,Z1470⟩,⟨(R Z2433 u103 103),Z6798,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3144 121),Z7488,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z826,Z5021,Z826,Z826⟩,⟨Z1620,Z5998,Z1620,Z1620⟩,⟨Z2632,Z6908,Z2632,Z2632⟩,⟨Z3272,Z7676,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3297,(R Z7719 u116 116),(R u1 Z16 1)⟩,⟨Z914,Z5053,Z914,Z914⟩,⟨Z1655,Z6066,Z1655,Z1655⟩,⟨(R u36 Z2659 36),Z6945,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),Z3496,(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,⟨(R Z1144 u85 85),(R Z5191 u14 14),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2112 u97 97),Z6526,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2850,(R Z7218 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z3776,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1358,(R Z5459 u22 22),Z1358,Z1358⟩,⟨(R (R Z2351 u14 14) u38 38),Z6730,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z2947 57),(R Z7418 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,(R Z4905 u14 14),Z724,Z724⟩,⟨Z1532,Z5813,Z1532,Z1532⟩,⟨(R u44 Z2453 44),Z6823,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3195,(R Z7542 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R Z7787 u116 116),(R u1 Z43 1)⟩,⟨(R u27 Z944 27),(R (R Z5089 u14 14) u22 22),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1782,Z6262,Z1782,Z1782⟩,⟨(R u37 Z2720 37),Z6979,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z406,Z3564,Z406,Z406⟩,⟨(R Z1196 u85 85),(R Z5320 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2207,Z6607,Z2207,Z2207⟩,⟨Z2869,Z7266,Z2869,Z2869⟩⟩,⟨⟨Z592,Z3828,Z592,Z592⟩,⟨(R u91 Z1393 91),(R Z5494 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6765,Z2378,Z2378⟩,⟨(R u121 Z2982 121),Z7443,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4933,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1550,Z5857,Z1550,Z1550⟩,⟨Z2485,Z6851,Z2485,Z2485⟩,⟨Z3211,(R Z7597 u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,Z7809,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z5120 u14 14),Z1003,Z1003⟩,⟨(R u37 Z1878 37),Z6354,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2783,Z7010,Z2783,Z2783⟩⟩,⟨⟨Z479,Z3616,Z479,Z479⟩,⟨Z1240,Z5386,Z1240,Z1240⟩,⟨(R u44 Z2233 44),Z6625,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2894,Z7312,Z2894,Z2894⟩⟩,⟨⟨Z648,Z3875,Z648,Z648⟩,⟨(R u91 Z1425 91),Z5604,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,Z6784,Z2411,Z2411⟩,⟨(R (R Z3103 u108 108) u116 116),Z7476,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4961 u22 22),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1590 91),Z5972,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R Z6874 u116 116),Z2574,Z2574⟩,⟨Z3259,Z7652,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3449,(R Z7844 u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1063 u22 22),(R Z5165 u14 14),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2011,(R (R Z6434 u85 85) u116 116),Z2011,Z2011⟩,⟨Z2819,(R Z7033 u116 116),Z2819,Z2819⟩⟩,⟨⟨Z499,Z3703,Z499,Z499⟩,⟨Z1307,(R Z5424 u22 22),Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z6704,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2931 121),(R Z7373 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z708,(R (R Z4131 u14 14) u22 22),Z708,Z708⟩,⟨(R Z1494 u85 85),Z5735,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,Z6803,Z2437,Z2437⟩,⟨Z3158,Z7504,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z849 1),Z5029,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1625,Z6012,Z1625,Z1625⟩,⟨(R Z2641 u116 116),Z6917,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3276,(R Z7683 u116 116),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R Z7728 u116 116),(R u65 Z21 65)⟩,⟨Z924,(R Z5065 u14 14),Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6071,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2663 36),(R Z6955 u116 116),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u72 (R u71 Z384 71) 72),Z3519,(R u72 (R u71 Z384 71) 72),(R u72 (R u71 Z384 71) 72)⟩,⟨Z1148,(R Z5215 u22 22),Z1148,Z1148⟩,⟨(R u44 Z2130 44),Z6572,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2857 u103 103),Z7229,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z557 91),Z3789,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z5463 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R Z6751 u85 85),Z2356,Z2356⟩,⟨(R u57 Z2952 57),Z7425,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z734,(R Z4910 u14 14),Z734,Z734⟩,⟨Z1536,Z5832,Z1536,Z1536⟩,⟨Z2464,Z6827,Z2464,Z2464⟩,⟨Z3199,(R Z7553 u116 116),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3326,(R Z7791 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z971 91),(R (R Z5094 u14 14) u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6298 u85 85),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u101 Z2738 101),Z6986,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3574,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1210,(R Z5324 u22 22),Z1210,Z1210⟩,⟨(R Z2220 u108 108),Z6611,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2873,Z7270,Z2873,Z2873⟩⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,⟨(R u27 Z1397 27),(R Z5503 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z6770,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7457 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z773,Z4945,Z773,Z773⟩,⟨(R u27 Z1558 27),Z5870,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z6855,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,(R Z7602 u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R Z7813 u116 116),(R u65 Z130 65)⟩,⟨Z1013,(R Z5127 u14 14),Z1013,Z1013⟩,⟨(R u37 Z1882 37),Z6371,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2790,Z7014,Z2790,Z2790⟩⟩,⟨⟨Z483,Z3661,Z483,Z483⟩,⟨Z1245,Z5401,Z1245,Z1245⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6658 u116 116),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2901,(R Z7339 u116 116),Z2901,Z2901⟩⟩,⟨⟨(R Z668 u69 69),Z3881,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),Z5648,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,(R Z6789 u116 116),Z2418,Z2418⟩,⟨(R u57 Z3112 57),Z7480,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u72 Z814 72),(R Z4965 u22 22),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1597 91),Z5981,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2586 98),(R Z6878 u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3264,Z7662,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3467,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1068,(R Z5173 u14 14),Z1068,Z1068⟩,⟨(R (R Z2035 u8 8) u38 38),Z6462,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2829,Z7190,Z2829,Z2829⟩⟩,⟨⟨Z503,Z3742,Z503,Z503⟩,⟨Z1330,(R Z5431 u22 22),Z1330,Z1330⟩,⟨(R u101 Z2307 101),Z6716,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2935 121),(R Z7384 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z712,Z4299,Z712,Z712⟩,⟨(R Z1499 u85 85),Z5747,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),(R Z6807 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3174,Z7509,Z3174,Z3174⟩⟩,⟨⟨(R Z878 u85 85),Z5036,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,(R Z6016 u116 116),Z1631,Z1631⟩,⟨Z2646,Z6924,Z2646,Z2646⟩,⟨Z3280,Z7699,Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3288,Z7704,(R u1 Z5 1)⟩,⟨(R Z905 u22 22),Z5042,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1647,Z6021,Z1647,Z1647⟩,⟨Z2652,Z6935,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z287 72),Z3473,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1137,(R Z5179 u14 14),Z1137,Z1137⟩,⟨Z2086,Z6498,Z2086,Z2086⟩,⟨Z2836,Z7199,Z2836,Z2836⟩⟩,⟨⟨Z510,Z3749,Z510,Z510⟩,⟨Z1350,(R Z5442 u22 22),Z1350,Z1350⟩,⟨(R u101 Z2317 101),Z6722,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2940 121),Z7403,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z4665,Z717,Z717⟩,⟨Z1513,Z5752,Z1513,Z1513⟩,⟨(R u44 Z2446 44),(R (R Z6814 u85 85) u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3182,Z7533,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3310,Z7773,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z931,(R Z5076 u14 14),Z931,Z931⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6182 u85 85),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2700,(R Z6968 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u72 (R u71 Z389 71) 72),Z3539,(R u72 (R u71 Z389 71) 72),(R u72 (R u71 Z389 71) 72)⟩,⟨(R Z1173 u7 7),Z5307,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u98 Z2161 98),Z6592,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2862,Z7246,Z2862,Z2862⟩⟩,⟨⟨Z570,Z3816,Z570,Z570⟩,⟨(R u91 Z1385 91),(R Z5481 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,Z6758,Z2365,Z2365⟩,⟨(R u121 Z2975 121),Z7431,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,(R Z4916 u14 14),Z753,Z753⟩,⟨Z1543,Z5848,Z1543,Z1543⟩,⟨Z2475,Z6834,Z2475,Z2475⟩,⟨Z3204,(R Z7563 u116 116),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3352,Z7796,(R u98 (R u65 Z70 65) 98)⟩,⟨Z985,(R (R Z5100 u14 14) u22 22),Z985,Z985⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6320,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2774 u38 38),Z7001,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3593,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5356,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 Z2226 44),Z6618,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2878,(R Z7289 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z617 u108 108),Z3859,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1402 27),Z5538,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,⟨Z3052,Z7463,Z3052,Z3052⟩⟩,⟨⟨Z796,(R Z4953 u22 22),Z796,Z796⟩,⟨(R u27 Z1566 27),Z5956,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),Z6861,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3240,(R Z7609 u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3427,(R Z7833 u116 116),(R Z162 u8 8)⟩,⟨Z1036,(R Z5141 u14 14),Z1036,Z1036⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6388 u116 116),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R Z2802 u102 102),Z7025,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z489,Z3670,Z489,Z489⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5408,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),(R Z6692 u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2909,Z7365,Z2909,Z2909⟩⟩,⟨⟨Z701,Z3886,Z701,Z701⟩,⟨Z1461,Z5705,Z1461,Z1461⟩,⟨(R Z2429 u103 103),Z6794,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3138 121),(R Z7485 u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4995,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1614,Z5994,Z1614,Z1614⟩,⟨Z2613,Z6883,Z2613,Z2613⟩,⟨Z3269,Z7673,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3292,Z7709,(R u1 Z10 1)⟩,⟨Z910,Z5048,Z910,Z910⟩,⟨Z1652,Z6026,Z1652,Z1652⟩,⟨Z2656,Z6941,Z2656,Z2656⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z3491,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1141,(R Z5188 u14 14),Z1141,Z1141⟩,⟨(R u121 Z2102 121),Z6503,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2843,Z7206,Z2843,Z2843⟩⟩,⟨⟨(R u27 Z524 27),Z3756,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1355,(R Z5452 u22 22),Z1355,Z1355⟩,⟨Z2329,(R Z6727 u116 116),Z2329,Z2329⟩,⟨(R u121 Z2944 121),(R Z7414 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z721,Z4715,Z721,Z721⟩,⟨(R (R Z1526 u14 14) u22 22),Z5799,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2450,Z6818,Z2450,Z2450⟩,⟨Z3192,Z7538,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3314,(R Z7783 u116 116),(R u1 Z38 1)⟩,⟨Z935,(R Z5084 u14 14),Z935,Z935⟩,⟨(R u36 Z1770 36),Z6210,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u37 Z2710 37),Z6976,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u72 Z395 72),Z3550,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u71 Z1184 71),(R Z5315 u22 22),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2170,Z6600,Z2170,Z2170⟩,⟨Z2866,Z7262,Z2866,Z2866⟩⟩,⟨⟨(R u44 Z581 44),Z3823,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u91 Z1390 91),(R Z5491 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6762,Z2374,Z2374⟩,⟨(R u121 Z2979 121),Z7438,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4920 u14 14),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1547,Z5852,Z1547,Z1547⟩,⟨(R Z2482 u108 108),Z6838,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3208,(R (R Z7574 u85 85) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,Z7806,(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,(R Z5111 u14 14),Z996,Z996⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6338,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7006,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z462,Z3613,Z462,Z462⟩,⟨Z1236,Z5370,Z1236,Z1236⟩,⟨(R u44 Z2230 44),Z6622,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2888,Z7304,Z2888,Z2888⟩⟩,⟨⟨(R Z642 u14 14),Z3868,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1422 91),Z5581,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R Z6780 u85 85),Z2406,Z2406⟩,⟨(R Z3100 u116 116),Z7467,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4958 u22 22),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1584 91),Z5967,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,Z6871,Z2554,Z2554⟩,⟨Z3251,(R Z7620 u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z181,Z3445,(R Z7839 u116 116),Z181⟩,⟨(R Z1040 u116 116),(R Z5145 u14 14),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1969 37),(R Z6414 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z7029,Z2806,Z2806⟩⟩,⟨⟨Z496,Z3692,Z496,Z496⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5414,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R Z6698 u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2915 57),Z7369,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z705,(R Z4051 u14 14),Z705,Z705⟩,⟨Z1476,Z5730,Z1476,Z1476⟩,⟨(R Z2434 u103 103),Z6800,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3149 121),(R Z7493 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z830,Z5022,Z830,Z830⟩,⟨Z1621,Z5999,Z1621,Z1621⟩,⟨Z2633,Z6909,Z2633,Z2633⟩,⟨Z3273,(R Z7678 u116 116),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3299,Z7721,(R u1 Z17 1)⟩,⟨Z916,(R (R Z5058 u14 14) u22 22),Z916,Z916⟩,⟨Z1656,Z6068,Z1656,Z1656⟩,⟨Z2660,Z6947,Z2660,Z2660⟩⟩,⟨⟨(R u72 (R u71 Z381 71) 72),Z3508,(R u72 (R u71 Z381 71) 72),(R u72 (R u71 Z381 71) 72)⟩,⟨(R Z1145 u85 85),(R Z5192 u14 14),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2117,Z6569,Z2117,Z2117⟩,⟨(R Z2853 u103 103),(R Z7219 u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z546 91),Z3778,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z5460 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6748,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z7419 u85 85) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z725,(R (R Z4906 u14 14) u22 22),Z725,Z725⟩,⟨Z1533,Z5819,Z1533,Z1533⟩,⟨(R u44 Z2454 44),Z6824,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3196,Z7543,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z7788,(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R (R Z5090 u14 14) u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,Z6263,Z1811,Z1811⟩,⟨(R u101 Z2729 101),Z6980,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3566,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,(R Z5321 u22 22),Z1201,Z1201⟩,⟨Z2214,Z6608,Z2214,Z2214⟩,⟨Z2870,Z7267,Z2870,Z2870⟩⟩,⟨⟨Z593,Z3829,Z593,Z593⟩,⟨Z1394,(R Z5495 u22 22),Z1394,Z1394⟩,⟨(R Z2379 u102 102),(R Z6766 u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7453,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4937 u22 22),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1551,Z5858,Z1551,Z1551⟩,⟨(R Z2486 u108 108),(R Z6852 u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3219,(R Z7599 u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,Z7810,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1005,(R Z5123 u14 14),Z1005,Z1005⟩,⟨(R u37 Z1879 37),Z6366,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,Z7011,Z2784,Z2784⟩⟩,⟨⟨(R Z480 u14 14),Z3618,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u72 Z1241 72),Z5393,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6626,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2895,(R Z7316 u116 116),Z2895,Z2895⟩⟩,⟨⟨Z654,Z3876,Z654,Z654⟩,⟨(R u91 Z1426 91),Z5621,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2412,Z6785,Z2412,Z2412⟩,⟨Z3105,Z7477,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z808 72),(R Z4962 u22 22),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1591 91),Z5974,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2577 98),Z6875,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3260,Z7654,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3462,(R Z7845 u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1065 u22 22),(R Z5168 u14 14),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u36 Z2016 36),(R Z6438 u85 85),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2824,Z7034,Z2824,Z2824⟩⟩,⟨⟨Z500,Z3726,Z500,Z500⟩,⟨Z1324,(R Z5426 u22 22),Z1324,Z1324⟩,⟨(R u37 Z2294 37),Z6710,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2932 121),Z7374,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z709,(R Z4163 u14 14),Z709,Z709⟩,⟨(R Z1495 u85 85),Z5736,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,Z6804,Z2438,Z2438⟩,⟨Z3166,Z7506,Z3166,Z3166⟩⟩,⟨⟨(R u65 Z859 65),Z5032,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R Z6013 u116 116),Z1626,Z1626⟩,⟨(R Z2642 u116 116),(R Z6919 u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3277,(R Z7684 u116 116),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R Z7729 u116 116),(R u65 Z22 65)⟩,⟨Z925,(R Z5066 u14 14),Z925,Z925⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6072,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2664 36),(R Z6962 u85 85),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u72 (R u71 Z385 71) 72),Z3521,(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨Z1149,(R Z5218 u22 22),Z1149,Z1149⟩,⟨(R u98 Z2148 98),Z6580,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2858 u103 103),Z7230,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z558 91),Z3810,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R Z5473 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z6752,Z2358,Z2358⟩,⟨(R u57 Z2953 57),Z7426,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z748 u7 7),(R Z4912 u14 14),(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1537,Z5834,Z1537,Z1537⟩,⟨Z2465,Z6828,Z2465,Z2465⟩,⟨Z3200,Z7555,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R Z7792 u116 116),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),(R (R Z5095 u14 14) u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6314,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u101 Z2740 101),(R Z6988 u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3575,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1219,(R Z5326 u22 22),Z1219,Z1219⟩,⟨(R Z2221 u108 108),Z6612,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2874,Z7271,Z2874,Z2874⟩⟩,⟨⟨(R Z613 u108 108),Z3837,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1398 27),(R Z5504 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2387,Z6771,Z2387,Z2387⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7458,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4946,Z777,Z777⟩,⟨(R u27 Z1559 27),Z5871,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z6857,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3234,(R Z7604 u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3415,(R Z7814 u116 116),Z141⟩,⟨Z1016,(R Z5131 u14 14),Z1016,Z1016⟩,⟨(R u37 Z1883 37),Z6372,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2792,Z7015,Z2792,Z2792⟩⟩,⟨⟨(R Z484 u14 14),Z3663,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u72 Z1246 72),Z5402,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6660 u116 116),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2905,Z7344,Z2905,Z2905⟩⟩,⟨⟨(R Z669 u69 69),Z3882,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),Z5649,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,Z6790,Z2420,Z2420⟩,⟨(R u57 Z3118 57),Z7481,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u72 Z817 72),Z4980,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1598 91),Z5982,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2587 98),(R Z6879 u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3265,(R Z7663 u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3469,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1132,(R Z5174 u14 14),Z1132,Z1132⟩,⟨(R u72 Z2057 72),Z6464,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2830,Z7193,Z2830,Z2830⟩⟩,⟨⟨Z506,Z3743,Z506,Z506⟩,⟨Z1331,(R Z5432 u22 22),Z1331,Z1331⟩,⟨(R u101 Z2310 101),Z6717,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2936 121),Z7387,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z713,(R Z4343 u22 22),Z713,Z713⟩,⟨Z1500,Z5748,Z1500,Z1500⟩,⟨(R u44 Z2442 44),(R Z6809 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3175,Z7513,Z3175,Z3175⟩⟩,⟨⟨Z883,Z5038,Z883,Z883⟩,⟨Z1635,Z6017,Z1635,Z1635⟩,⟨Z2648,(R Z6928 u116 116),Z2648,Z2648⟩,⟨Z3281,Z7700,Z3281,Z3281⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3289,Z7706,(R u1 Z6 1)⟩,⟨(R Z906 u22 22),Z5043,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1648,Z6022,Z1648,Z1648⟩,⟨(R u36 Z2653 36),Z6937,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3475,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1138,(R Z5180 u14 14),Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z6500,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2837,Z7200,Z2837,Z2837⟩⟩,⟨⟨Z511,Z3750,Z511,Z511⟩,⟨Z1351,(R Z5443 u22 22),Z1351,Z1351⟩,⟨(R u101 Z2320 101),Z6723,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2941 121),Z7406,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z718,Z4667,Z718,Z718⟩,⟨(R (R Z1521 u14 14) u22 22),Z5789,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u44 Z2447 44),(R Z6815 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3184,Z7534,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3311,Z7774,Z35⟩,⟨Z932,(R Z5077 u14 14),Z932,Z932⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6198,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u37 Z2703 37),(R Z6969 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z390 72),Z3545,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1174 u7 7),Z5310,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2162,Z6594,Z2162,Z2162⟩,⟨Z2863,Z7257,Z2863,Z2863⟩⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,⟨(R u91 Z1387 91),(R Z5484 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6759,Z2367,Z2367⟩,⟨(R u121 Z2976 121),Z7432,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,(R Z4917 u14 14),Z754,Z754⟩,⟨Z1544,Z5849,Z1544,Z1544⟩,⟨Z2476,(R Z6835 u116 116),Z2476,Z2476⟩,⟨Z3205,Z7565,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3353,Z7803,(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,(R (R Z5101 u14 14) u22 22),Z989,Z989⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6326,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7003,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3598,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u72 Z1230 72),Z5359,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2227 44),Z6619,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2879,Z7298,Z2879,Z2879⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨(R u27 Z1403 27),Z5572,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z6777,Z2403,Z2403⟩,⟨(R u44 Z3069 44),(R Z7464 u116 116),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4954 u22 22),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u27 Z1571 27),Z5962,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2537 u97 97),Z6862,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3245,(R Z7610 u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3434,Z7836,(R u72 Z173 72)⟩,⟨(R Z1037 u116 116),(R Z5142 u14 14),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1959 37),Z6394,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u102 102),Z7026,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z491,Z3689,Z491,Z491⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5409,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6693 u116 116),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R Z2910 u116 116),(R Z7366 u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z702,Z3888,Z702,Z702⟩,⟨Z1467,Z5718,Z1467,Z1467⟩,⟨(R Z2430 u103 103),Z6795,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3142 121),Z7486,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z822,Z5005,Z822,Z822⟩,⟨Z1615,Z5996,Z1615,Z1615⟩,⟨Z2618,Z6902,Z2618,Z2618⟩,⟨Z3270,(R Z7674 u116 116),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3294,Z7710,(R u1 Z12 1)⟩,⟨Z911,Z5051,Z911,Z911⟩,⟨Z1653,Z6028,Z1653,Z1653⟩,⟨(R u36 Z2657 36),(R Z6942 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u71 Z343 71),Z3493,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1142 u85 85),(R Z5189 u14 14),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2106 121),Z6504,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,Z7207,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z531 27),Z3757,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,(R Z5457 u22 22),Z1356,Z1356⟩,⟨Z2332,Z6728,Z2332,Z2332⟩,⟨(R u121 Z2945 121),(R Z7415 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z722,Z4719,Z722,Z722⟩,⟨Z1529,Z5811,Z1529,Z1529⟩,⟨Z2451,Z6820,Z2451,Z2451⟩,⟨Z3193,Z7540,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3315,Z7784,(R u1 Z40 1)⟩,⟨(R u27 Z938 27),(R Z5085 u14 14),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u36 Z1771 36),(R Z6218 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u37 Z2716 37),Z6977,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u72 Z396 72),Z3551,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u71 Z1193 71),(R Z5316 u22 22),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2175 44),Z6605,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2867,Z7263,Z2867,Z2867⟩⟩,⟨⟨(R u44 Z583 44),Z3824,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),(R Z5492 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),Z6763,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2980 121),(R Z7440 u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,(R Z4922 u22 22),Z760,Z760⟩,⟨Z1548,Z5853,Z1548,Z1548⟩,⟨(R Z2483 u108 108),Z6848,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3209,(R Z7580 u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z7807,(R u65 Z116 65)⟩,⟨Z1001,(R Z5115 u14 14),Z1001,Z1001⟩,⟨(R u36 Z1837 36),Z6346,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2780,Z7007,Z2780,Z2780⟩⟩,⟨⟨Z469,Z3614,Z469,Z469⟩,⟨(R u72 Z1237 72),Z5371,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6623,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2889,Z7306,Z2889,Z2889⟩⟩,⟨⟨(R Z643 u14 14),Z3873,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1423 91),Z5583,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,Z6781,Z2407,Z2407⟩,⟨(R Z3101 u108 108),Z7474,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4959 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z5968,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2565 u34 34),Z6872,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3257,Z7635,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3446,Z7840,(R u72 Z184 72)⟩,⟨(R Z1041 u116 116),(R Z5146 u14 14),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1970 37),(R Z6418 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,(R Z7031 u116 116),Z2815,Z2815⟩⟩,⟨⟨Z497,Z3694,Z497,Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5415,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6700 u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2929 57),Z7371,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,(R Z4063 u22 22),Z706,Z706⟩,⟨Z1477,Z5732,Z1477,Z1477⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,⟨(R u121 Z3150 121),(R (R Z7497 u85 85) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z836 1),Z5025,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1622,Z6000,Z1622,Z1622⟩,⟨Z2636,(R Z6913 u116 116),Z2636,Z2636⟩,⟨Z3274,Z7680,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,(R Z7723 u116 116),(R u1 Z18 1)⟩,⟨Z921,(R Z5061 u14 14),Z921,Z921⟩,⟨Z1657,Z6069,Z1657,Z1657⟩,⟨(R u36 Z2661 36),Z6950,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u72 (R u71 Z382 71) 72),Z3509,(R u72 (R u71 Z382 71) 72),(R u72 (R u71 Z382 71) 72)⟩,⟨(R Z1146 u85 85),Z5204,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2118 44),Z6570,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2855 u103 103),(R (R Z7223 u85 85) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),Z3784,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z5461 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6749,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u57 Z2950 57),(R Z7420 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z727,(R Z4908 u14 14),Z727,Z727⟩,⟨Z1534,Z5820,Z1534,Z1534⟩,⟨Z2455,(R Z6825 u116 116),Z2455,Z2455⟩,⟨Z3197,Z7544,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3323,Z7789,(R u65 Z63 65)⟩,⟨(R u27 Z954 27),(R (R Z5091 u14 14) u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6264,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u101 Z2732 101),Z6983,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3570,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,(R Z5322 u22 22),Z1206,Z1206⟩,⟨(R Z2217 u108 108),Z6609,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2871,(R Z7268 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z603,Z3830,Z603,Z603⟩,⟨(R u27 Z1395 27),(R Z5496 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),Z6767,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7455,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4943,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1552,Z5863,Z1552,Z1552⟩,⟨(R Z2487 u108 108),Z6853,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3221,(R Z7600 u85 85),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,Z7811,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1007,(R Z5124 u14 14),Z1007,Z1007⟩,⟨(R u37 Z1880 37),Z6369,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2786,(R Z7012 u116 116),Z2786,Z2786⟩⟩,⟨⟨(R Z481 u14 14),Z3619,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u72 Z1243 72),Z5399,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u44 Z2235 44),Z6627,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2899,(R Z7324 u85 85),Z2899,Z2899⟩⟩,⟨⟨(R Z665 u69 69),Z3879,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),Z5634,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,Z6787,Z2414,Z2414⟩,⟨(R u57 Z3106 57),Z7478,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4963 u22 22),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),Z5976,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2584 98),Z6876,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3262,(R Z7656 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3463,(R Z7849 u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1066 u22 22),(R Z5170 u14 14),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u36 Z2017 36),(R Z6442 u85 85),(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨Z2827,Z7036,Z2827,Z2827⟩⟩,⟨⟨Z501,Z3727,Z501,Z501⟩,⟨Z1328,(R Z5427 u22 22),Z1328,Z1328⟩,⟨Z2299,Z6714,Z2299,Z2299⟩,⟨(R u121 Z2933 121),Z7375,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,(R Z4175 u14 14),Z710,Z710⟩,⟨Z1496,Z5737,Z1496,Z1496⟩,⟨Z2439,Z6805,Z2439,Z2439⟩,⟨Z3172,Z7507,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z866 65),Z5033,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,(R Z6014 u116 116),Z1628,Z1628⟩,⟨(R Z2644 u116 116),Z6920,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3278,Z7685,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,Z7770,(R u65 Z25 65)⟩,⟨Z926,(R (R Z5073 u14 14) u22 22),Z926,Z926⟩,⟨(R u98 Z1758 98),(R Z6086 u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2665,(R Z6963 u85 85),Z2665,Z2665⟩⟩,⟨⟨(R u72 (R u71 Z386 71) 72),Z3522,(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,⟨Z1150,(R Z5221 u22 22),Z1150,Z1150⟩,⟨Z2150,(R Z6586 u116 116),Z2150,Z2150⟩,⟨Z2859,(R Z7234 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z560,Z3811,Z560,Z560⟩,⟨(R u91 Z1382 91),(R Z5474 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2359,Z6753,Z2359,Z2359⟩,⟨(R u57 Z2956 57),Z7428,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4913 u14 14),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1540,Z5839,Z1540,Z1540⟩,⟨Z2469,Z6830,Z2469,Z2469⟩,⟨Z3201,(R Z7557 u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R Z7793 u116 116),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),(R (R Z5097 u14 14) u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6317,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2748 u85 85),Z6989,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z434 65),Z3577,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5341,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2222,(R Z6614 u116 116),Z2222,Z2222⟩,⟨Z2875,(R Z7279 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R Z614 u108 108),Z3841,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1399 27),(R Z5505 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2390,Z6773,Z2390,Z2390⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7459,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4948,Z783,Z783⟩,⟨(R u27 Z1560 27),Z5872,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),Z6858,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3236,(R Z7606 u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z149,Z3417,Z7815,Z149⟩,⟨Z1018,(R Z5136 u14 14),Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R Z6385 u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z7022,Z2794,Z2794⟩⟩,⟨⟨(R Z485 u14 14),Z3665,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u72 Z1247 72),Z5403,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u44 Z2239 44),Z6669,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2906 u116 116),Z7345,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z670 u69 69),Z3883,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1446,Z5659,Z1446,Z1446⟩,⟨Z2421,Z6791,Z2421,Z2421⟩,⟨(R u121 Z3132 121),Z7482,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4984,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1603,Z5983,Z1603,Z1603⟩,⟨(R Z2589 u116 116),(R Z6880 u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3266,Z7664,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),Z3470,(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1134,(R Z5175 u14 14),Z1134,Z1134⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),(R Z6478 u116 116),(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨Z2831,Z7194,Z2831,Z2831⟩⟩,⟨⟨Z507,Z3745,Z507,Z507⟩,⟨Z1344,(R Z5436 u22 22),Z1344,Z1344⟩,⟨(R u101 Z2311 101),(R Z6718 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2937 121),(R Z7392 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,(R Z4363 u22 22),Z714,Z714⟩,⟨Z1501,Z5749,Z1501,Z1501⟩,⟨Z2443,(R Z6810 u85 85),Z2443,Z2443⟩,⟨Z3178,Z7514,Z3178,Z3178⟩⟩,⟨⟨Z885,Z5039,Z885,Z885⟩,⟨Z1643,Z6018,Z1643,Z1643⟩,⟨Z2649,Z6930,Z2649,Z2649⟩,⟨Z3282,(R Z7701 u116 116),Z3282,Z3282⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44203 ok44203)
