import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 88521357582479) (lf 806229004821676040) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362559533) (lf 7231817308207136849932) (lf 4362559533) (lf 4362559533)) (lf 68726792478765)) (node (node (lf 9740205152083657170948) (lf 711654512695427100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125906229469349) (lf 720660606197432346) (lf 125906229469349) (lf 125906229469349)) (node (lf 1638534) (lf 8781388847497343172622) (lf 1638534) (lf 1638534)) (lf 1728691)) (node (node (lf 10403094675) (lf 139654084034686) (lf 10403094675) (lf 10403094675)) (node (lf 3020201997) (lf 974928) (lf 3020201997) (lf 3020201997)) (node (lf 15101239497) (lf 90170288537626) (lf 15101239497) (lf 15101239497)) (lf 17249067247)) (node (node (lf 50031738740763) (lf 9298113868637915480104) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827363070096) (lf 8781343808202534502408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 17248821469) (lf 8781641061171104284708) (lf 17248821469) (lf 17248821469)) (lf 3326229))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 1062947927477813256) (lf 35736342732825) (lf 35736342732825)) (node (lf 11658900732827557789724) (lf 8707601870102859120652) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 9298240007368016167116)) (node (node (lf 1206988890263601156) (lf 837756401773658142) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766215) (lf 1112496870838009888) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 8707854072781503954958) (lf 1925339) (lf 1925339)) (lf 16443416757)) (node (node (lf 83418980840616371454885892) (lf 1080987066072563736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189316623) (lf 16577822828) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832853203) (lf 8781641055673546145818) (lf 14832853203) (lf 14832853203)) (lf 70926620958785)) (node (node (lf 18143888236565) (lf 1080980470344876076) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702322458773) (lf 8781388844198808289288) (lf 134702322458773) (lf 134702322458773)) (node (lf 15772475619) (lf 990899676335702084) (lf 15772475619) (lf 15772475619)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 1062947927746248716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325151) (lf 120955675049996) (lf 17114325151) (lf 17114325151)) (lf 140203773485287)) (node (node (lf 9961448981879698046982) (lf 783720902826508332) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318121824421) (lf 11006271524) (lf 97318121824421) (lf 97318121824421)) (node (lf 184724396580942) (lf 8707583860102396117012) (lf 184724396580942) (lf 184724396580942)) (lf 8389615707)) (node (node (lf 1677910023) (lf 7084360458003596869660) (lf 1677910023) (lf 1677910023)) (node (lf 12819226767) (lf 8117197971152999383048) (lf 12819226767) (lf 12819226767)) (node (lf 12839366271999406669852) (lf 882793493264105504) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3162371)) (node (node (lf 1946329101) (lf 9298023803242437673012) (lf 1946329101) (lf 1946329101)) (node (lf 1466535) (lf 120955406614536) (lf 1466535) (lf 1466535)) (node (lf 134705543946405) (lf 1153042459476590672) (lf 134705543946405) (lf 134705543946405)) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 29140078370853) (lf 806229005626982420) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119008) (lf 8117261024846317568014) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 958515)) (node (node (lf 97316511015049) (lf 1026926277821235264) (lf 97316511015049) (lf 97316511015049)) (node (lf 12550774947) (lf 1071953475719815216) (lf 12550774947) (lf 12550774947)) (node (lf 121510330785989) (lf 990873288056635412) (lf 121510330785989) (lf 121510330785989)) (lf 8389501021)) (node (node (lf 88520954929301) (lf 9298185919634883772444) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 5903624711100845686792) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101288607) (lf 8781713116566119088160) (lf 15101288607) (lf 15101288607)) (lf 3195149)) (node (node (lf 990879889489084564) (lf 9298185950421209350228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526453) (lf 78074720927756) (lf 12953526453) (lf 12953526453)) (lf 7315742819) (lf 3260741)))) (node (node (node (node (lf 548869) (lf 3195229) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 806234502379896840) (lf 12819112095) (lf 12819112095)) (node (lf 8389091381) (lf 8707556834106585333772) (lf 8389091381) (lf 8389091381)) (lf 13429788191944845590572)) (node (node (lf 110512261177481) (lf 837755302262030364) (lf 110512261177481) (lf 110512261177481)) (node (lf 125906229436549) (lf 882803943590625306) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 8707655914397899292686) (lf 44535120437257) (lf 44535120437257)) (lf 8121131061)) (node (node (lf 7748434236364146507923) (lf 6198808653873847435288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 130853897093200) (lf 11879686309) (lf 11879686309)) (node (lf 16711950537) (lf 96767358402586) (lf 16711950537) (lf 16711950537)) (lf 17114718399)) (node (node (lf 85232590957988797898440714) (lf 6862999537914772619308) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417827) (lf 7231844327605877866504) (lf 417827) (lf 417827)) (node (lf 17248821409) (lf 882802289357127728) (lf 17248821409) (lf 17248821409)) (lf 3162395))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884652056) (lf 806229005090111500) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 96766418878476) (lf 4228341791) (lf 4228341791)) (lf 9298226494919463764140)) (node (node (lf 95117487743109) (lf 810740301567524904) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419399) (lf 990879885126164512) (lf 11745419399) (lf 11745419399)) (node (lf 13758931085) (lf 130851414065166) (lf 13758931085) (lf 13758931085)) (lf 974935)) (node (node (lf 99516339626131) (lf 6641584557038233780252) (lf 99516339626131) (lf 99516339626131)) (node (lf 61027123585039) (lf 16577839214) (lf 61027123585039) (lf 61027123585039)) (node (lf 2056411) (lf 8781713113267584204826) (lf 2056411) (lf 2056411)) (lf 141304359002337)) (node (node (lf 15944730714125) (lf 9150593961442522431532) (lf 15944730714125) (lf 15944730714125)) (node (lf 1098977826827436180) (lf 96766150443016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 59930162520133) (lf 120959433146436) (lf 59930162520133) (lf 59930162520133)) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 1112496869630050318) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362477601) (lf 130851279847436) (lf 4362477601) (lf 4362477601)) (lf 1080995317913796782)) (node (node (lf 96216999387271) (lf 1026915282704957484) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121808009) (lf 1062947929356861476) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698586323) (lf 8117306064141126238228) (lf 14698586323) (lf 14698586323)) (lf 16980599019)) (node (node (lf 10671562903) (lf 9297969746852769595420) (lf 10671562903) (lf 10671562903)) (node (lf 131404458745999) (lf 9445363544462503018504) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766813) (lf 8781532972581023940640) (lf 139103053766813) (lf 139103053766813)) (lf 3326211)) (node (node (lf 88521223397525) (lf 9298023806540972556346) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023615) (lf 129751499767816) (lf 2023615) (lf 2023615)) (node (lf 1099004218327990436) (lf 1153051255569743952) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473719))) (node (node (node (lf 10134610055) (lf 94567664214060) (lf 10134610055) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 792714901700608020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9445426598155821203470) (lf 1613893) (lf 1613893)) (lf 2007267)) (node (node (lf 97317584773261) (lf 1144019868133081152) (lf 97317584773261) (lf 97317584773261)) (node (lf 102266259734690) (lf 13153894451) (lf 102266259734690) (lf 102266259734690)) (node (lf 16443482325) (lf 120956211920916) (lf 16443482325) (lf 16443482325)) (lf 141304224719069)) (node (node (lf 10268893321) (lf 1080962877219045406) (lf 10268893321) (lf 10268893321)) (node (lf 97318390276241) (lf 8117233999950018412552) (lf 97318390276241) (lf 97318390276241)) (node (lf 15034171550) (lf 8707655926492527198244) (lf 15034171550) (lf 15034171550)) (lf 3326221)) (node (node (lf 1302559) (lf 1135039062526099552) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 5682263784414951669772) (lf 12953526441) (lf 12953526441)) (lf 16040960235) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (node (lf 10671546511) (lf 74774777298952) (lf 10671546511) (lf 10671546511)) (node (lf 8389140533) (lf 7231844329804901122060) (lf 8389140533) (lf 8389140533)) (lf 132507057823949)) (node (node (lf 7379454317793297612932) (lf 1008892088102420508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412526037914533249156) (lf 990890334647713818) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495625) (lf 8707745986390446866446) (lf 13490495625) (lf 13490495625)) (lf 16980582645)) (node (node (lf 46731190509587) (lf 6346436649659320827928) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 14765416540) (lf 15906218149) (lf 15906218149)) (node (lf 136353670561944) (lf 8707745992987516633114) (lf 136353670561944) (lf 136353670561944)) (lf 70927023841377)) (node (node (lf 120409073885339) (lf 9297969755648862617644) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 8707583853505326350344) (lf 1466531) (lf 1466531)) (node (lf 17248821409) (lf 11811815472) (lf 17248821409) (lf 17248821409)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3260781) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910173) (lf 738667312688955404) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 8707745985290935238668) (lf 12953575599) (lf 12953575599)) (lf 13503516619794991923246)) (node (node (lf 95118293049477) (lf 92368641114152) (lf 95118293049477) (lf 95118293049477)) (node (lf 1384489) (lf 16577200160) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 693635711844433940) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 13872528070710259515448)) (node (node (lf 6641530511650192507012) (lf 8412471988117571960860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 1071986465699643500) (lf 12819243183) (lf 12819243183)) (node (lf 1810525) (lf 8117306070738196004896) (lf 1810525) (lf 1810525)) (lf 141304224686305)) (node (node (lf 51129237069837) (lf 8265006131814288850990) (lf 51129237069837) (lf 51129237069837)) (node (lf 417815) (lf 107761266884616) (lf 417815) (lf 417815)) (node (lf 13134604257418382426148) (lf 129755526299716) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440943))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 1112510063769780238) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 6493920524759159963662) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 132507192107185)) (node (node (lf 86871083442310) (lf 954858788178526254) (lf 86871083442310) (lf 86871083442310)) (node (lf 828759099802173604) (lf 990888681219186736) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 51132995625029) (lf 792714903646765076) (lf 51132995625029) (lf 51132995625029)) (lf 17114816731)) (node (node (lf 711652314142883974) (lf 1080969474154692636) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622121) (lf 6051171642093026263048) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053717661) (lf 1071944679627030560) (lf 139103053717661) (lf 139103053717661)) (lf 3424519)) (node (node (lf 121506572230805) (lf 1080980471687053376) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 9445795890026731372552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1612353545167495266) (lf 140752253354076) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3277117))) (node (node (node (lf 1368199) (lf 1134992876326379548) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 990873288056397844) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910645915652) (lf 8707583856803861233678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651)) (node (node (lf 792721505079378060) (lf 1135023663994601556) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 128655344124066) (lf 1062957276212330564) (lf 128655344124066) (lf 128655344124066)) (node (lf 16443416725) (lf 8781713109969049321492) (lf 16443416725) (lf 16443416725)) (lf 1153060609606975708)) (node (node (lf 101715094446217) (lf 7084324435803647606824) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751733905) (lf 9445399573259522048008) (lf 106114751733905) (lf 106114751733905)) (node (lf 1843297) (lf 107763145932836) (lf 1843297) (lf 1843297)) (lf 3260687)) (node (node (lf 17044242358287) (lf 630578718045208584) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622809) (lf 8117234002149041668108) (lf 16711622809) (lf 16711622809)) (lf 16040943843) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 9127223304) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389042221) (lf 8707583855704349605900) (lf 8389042221) (lf 8389042221)) (lf 132507057627309)) (node (node (lf 122891) (lf 1134992877669023772) (lf 122891) (lf 122891)) (node (lf 3154452519) (lf 1062947928685772826) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 9530114062) (lf 876635) (lf 876635)) (lf 16980549845)) (node (node (lf 46732801155093) (lf 1080958478769815576) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304007577741) (lf 1071977669606621276) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869851) (lf 1062934181703188506) (lf 6241869851) (lf 6241869851)) (lf 70927023611969)) (node (node (lf 981886983952629915) (lf 1080969475228434476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3557072917) (lf 738665111048454152) (lf 3557072917) (lf 3557072917)) (node (lf 6778806307) (lf 8707854091473201627184) (lf 6778806307) (lf 6778806307)) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 9395658764) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 9395896332) (lf 12819325087) (lf 12819325087)) (lf 140203907735787)) (node (node (lf 918828892453732493) (lf 131952670801960) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31338833158153) (lf 98417297195044) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 6051252713483388846100) (lf 53331750412361) (lf 53331750412361)) (lf 17249018041)) (node (node (lf 7822230220957683957892) (lf 6862963500321660567580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131404458762415) (lf 5682227753418909384712) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725987057749) (lf 792721500716531744) (lf 68725987057749) (lf 68725987057749)) (lf 9482770506747171569856)) (node (node (lf 51129505521685) (lf 864790090273521716) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515687) (lf 9127460872) (lf 1515687) (lf 1515687)) (node (lf 125909316706469) (lf 9445804930211334963268) (lf 125909316706469) (lf 125909316706469)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 24741763391523) (lf 1062927584633184270) (lf 24741763391523) (lf 24741763391523)) (node (lf 141300197695649) (lf 8781316789903305113614) (lf 141300197695649) (lf 141300197695649)) (lf 132507124990128)) (node (node (lf 79724190736521) (lf 1135006071808557108) (lf 79724190736521) (lf 79724190736521)) (node (lf 828759099802157192) (lf 16577331248) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12544308438262509879316) (lf 8781442893991406600212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2072701)) (node (node (lf 31337759285257) (lf 8265096193911231774748) (lf 31337759285257) (lf 31337759285257)) (node (lf 1369129474381430824) (lf 8707502788712033533960) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9298167940976811344028) (lf 8781641058972081029152) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3227913)) (node (node (lf 121506840682637) (lf 9150593972437638709312) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 6051171644292049518604) (lf 4362543145) (lf 4362543145)) (node (lf 16040911015) (lf 140753461313646) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 774702708455473176) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229436579) (lf 9933086740) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404100) (lf 7231862345302922264590) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2056403)) (node (node (lf 1812111379) (lf 131956697333860) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416805) (lf 120958292295760) (lf 59926672416805) (lf 59926672416805)) (node (lf 188024407908434) (lf 8707583863400931000346) (lf 188024407908434) (lf 188024407908434)) (lf 2089087)) (node (node (lf 12416458905) (lf 7084360464600666636328) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497320616) (lf 693629114774667272) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 70925010214945) (lf 1062939679261327396) (lf 70925010214945) (lf 70925010214945)) (lf 3178773)) (node (node (lf 10551816850382935736334) (lf 666607515064238088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819325083) (lf 9445399575458545303564) (lf 12819325083) (lf 12819325083)) (lf 2056427) (lf 3342673))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 720650710592782344) (lf 10805829783) (lf 10805829783)) (node (lf 8389140539) (lf 693631313797922828) (lf 8389140539) (lf 8389140539)) (lf 1639378441399517284)) (node (node (lf 92918464454791) (lf 756690508969213980) (lf 92918464454791) (lf 92918464454791)) (node (lf 125905424130181) (lf 738675004706947098) (lf 125905424130181) (lf 125905424130181)) (node (lf 15436677254) (lf 7231916388498450808846) (lf 15436677254) (lf 15436677254)) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 1135043455203901560) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 2023504) (lf 7315234853) (lf 7315234853)) (node (lf 16711852233) (lf 8707601877799440515098) (lf 16711852233) (lf 16711852233)) (lf 141304358887615)) (node (node (lf 85231410240267290920763402) (lf 9298167911833444024360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466419) (lf 9445426594857286320136) (lf 1466419) (lf 1466419)) (node (lf 15101304993) (lf 129753378816036) (lf 15101304993) (lf 15101304993)) (lf 3375385))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 53330676293661) (lf 1112518859460280328) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658900736126092673052) (lf 8781388846397831544844) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 9298240007368016167084)) (node (node (lf 1206988891270258698) (lf 900806796556959774) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 87966299349024) (lf 15503532199) (lf 15503532199)) (node (lf 15705260236) (lf 8781641049076476379150) (lf 15705260236) (lf 15705260236)) (lf 991351)) (node (node (lf 83418980840616371656237060) (lf 9150593950447406153752) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34637904994319) (lf 15972810803) (lf 34637904994319) (lf 34637904994319)) (node (lf 16846135515) (lf 9445723842328297963546) (lf 16846135515) (lf 16846135515)) (lf 14167680482238421270592)) (node (node (lf 18143888236557) (lf 131952938762284) (lf 18143888236557) (lf 18143888236557)) (node (lf 828761849185206420) (lf 9445471630853560107016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15504007331) (lf 13153992772) (lf 15504007331) (lf 15504007331)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 1071955127001006092) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 8781641047976964751372) (lf 1581121) (lf 1581121)) (lf 131407411994799)) (node (node (lf 9961593097067773902854) (lf 810742500590780460) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 92919941079177) (lf 12013830180) (lf 92919941079177) (lf 92919941079177)) (node (lf 184724396580936) (lf 6493992585651732906004) (lf 184724396580936) (lf 184724396580936)) (lf 8523833435)) (node (node (lf 5838675991) (lf 8264952078723155656732) (lf 5838675991) (lf 5838675991)) (node (lf 16040583343) (lf 76974940848136) (lf 16040583343) (lf 16040583343)) (node (lf 12839492374438441861148) (lf 8117450185926272122912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3195139)) (node (node (lf 51129237020685) (lf 1008905279020646452) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466519) (lf 8707854069482969071624) (lf 1466519) (lf 1466519)) (node (lf 1099008066820260036) (lf 15838576720) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 55528357437477) (lf 720657307662549012) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231053472) (lf 84671925010446) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 679987)) (node (node (lf 97317584773263) (lf 131954281414720) (lf 97317584773263) (lf 97317584773263)) (node (lf 15772115117) (lf 1071953476324278320) (lf 15772115117) (lf 15772115117)) (node (lf 121510330785941) (lf 9932767252) (lf 121510330785941) (lf 121510330785941)) (lf 141304224768237)) (node (node (lf 84122774184073) (lf 1135039057962696732) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783057) (lf 6051198663690790535176) (lf 106114751783057) (lf 106114751783057)) (node (lf 17114603679) (lf 792723699739787300) (lf 17114603679) (lf 17114603679)) (lf 3244301)) (node (node (lf 990879889489084556) (lf 1117015860944044118) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622761) (lf 8707502790911056789516) (lf 12416622761) (lf 12416622761)) (lf 8255283307) (lf 3293509)))) (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 10671579287) (lf 882803942382665736) (lf 10671579287) (lf 10671579287)) (node (lf 3959791645) (lf 9445426597056309575692) (lf 3959791645) (lf 3959791645)) (lf 1639378441399468076)) (node (node (lf 6198790635083801870468) (lf 864776900026302492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 98416626106394) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 8781442890692871716878) (lf 1646789) (lf 1646789)) (lf 8389566517)) (node (node (lf 1220629) (lf 6641530511643681980440) (lf 1220629) (lf 1220629)) (node (lf 11879686285) (lf 140749501890640) (lf 11879686285) (lf 11879686285)) (node (lf 136354475966664) (lf 8707655920994969059354) (lf 136354475966664) (lf 136354475966664)) (lf 9445881521099734106302)) (node (node (lf 102815008792731) (lf 7084360466799689891884) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 720650712538939400) (lf 417811) (lf 417811)) (node (lf 17248821469) (lf 107763951239216) (lf 17248821469) (lf 17248821469)) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (node (lf 10625756967207516225564) (lf 806232303625043980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 8707655913298387664908) (lf 4228243487) (lf 4228243487)) (lf 9298240007367613317292)) (node (node (lf 95118293082253) (lf 837761899331797032) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 10737836064) (lf 15503581351) (lf 15503581351)) (node (lf 15906611405) (lf 140747018862606) (lf 15906611405) (lf 15906611405)) (lf 2040055)) (node (node (lf 86321931657349) (lf 7084306414808068325404) (lf 86321931657349) (lf 86321931657349)) (node (lf 11142328850567662002214) (lf 17180917811) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794203) (lf 6493992592248802672672) (lf 1794203) (lf 1794203)) (lf 141304359002305)) (node (node (lf 1946378261) (lf 9298185928430976794668) (lf 1946378261) (lf 1946378261)) (node (lf 466995) (lf 8781442887394336833544) (lf 466995) (lf 466995)) (node (lf 55531981545509) (lf 8707854102468317904964) (lf 55531981545509) (lf 55531981545509)) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 98415820800014) (lf 1335331) (lf 1335331)) (node (lf 8657575985) (lf 140746884644876) (lf 8657575985) (lf 8657575985)) (lf 1144046262788374702)) (node (node (lf 96217938927759) (lf 131952939237420) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716168319113) (lf 1071955128611618852) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698569875) (lf 90169885884436) (lf 14698569875) (lf 14698569875)) (lf 16980599003)) (node (node (lf 10268893319) (lf 7084387479601361141788) (lf 10268893319) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 5460875831733246869512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103322218709) (lf 9445615759235775758368) (lf 139103322218709) (lf 139103322218709)) (lf 3514795)) (node (node (lf 88521223397517) (lf 1080989267377553466) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 130851011411976) (lf 1368215) (lf 1368215)) (node (lf 9003074083391570215076) (lf 1153052355081388112) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 98965710725172) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 882803943187972116) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 7231844330904412749838) (lf 55531042054213) (lf 55531042054213)) (lf 2007251)) (node (node (lf 97317584773257) (lf 131954818285640) (lf 97317584773257) (lf 97317584773257)) (node (lf 128654538801314) (lf 13154803780) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832803989) (lf 9445723839029763080212) (lf 14832803989) (lf 14832803989)) (lf 141304224653533)) (node (node (lf 88520954912905) (lf 1080969474288910366) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 81372987424776) (lf 132503030833321) (lf 132503030833321)) (node (lf 139653010899102) (lf 8781442902787499622436) (lf 139653010899102) (lf 139653010899102)) (lf 3162383)) (node (node (lf 18144022454287) (lf 1135039062794535012) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 5903624713299868942348) (lf 12953526425) (lf 12953526425)) (lf 15906726115) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 12819095695) (lf 135798813491208) (lf 12819095695) (lf 12819095695)) (node (lf 4362444829) (lf 720652911562194956) (lf 4362444829) (lf 4362444829)) (lf 132507057823917)) (node (node (lf 7379454317793767399558) (lf 1026906486611935260) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8412526040113556504708) (lf 10335182874) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 8781532962685419290638) (lf 745551) (lf 745551)) (lf 16712114405)) (node (node (lf 46732801122323) (lf 8264898033328603856920) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218125) (lf 14764925020) (lf 15906218125) (lf 15906218125)) (node (lf 136354475868312) (lf 9445615755937240875034) (lf 136354475868312) (lf 136354475868312)) (lf 70927023841345)) (node (node (lf 120409073901723) (lf 7084387488397454164012) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466515) (lf 8781370829800298774536) (lf 1466515) (lf 1466515)) (node (lf 1859683) (lf 1062946276331094064) (lf 1859683) (lf 1859683)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 88521357598865) (lf 882803942651101196) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575583) (lf 8781532961585907662860) (lf 12953575583) (lf 12953575583)) (lf 13503584176538449985582)) (node (node (lf 774704907479523460) (lf 1008898685172187176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 22542605918217) (lf 1062947929088426016) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 8117261028144852451348) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583224)) (node (node (lf 7822122132367603810436) (lf 1080956280014962716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702671) (lf 1153051258992459884) (lf 11879702671) (lf 11879702671)) (node (lf 68725987057755) (lf 90170691190816) (lf 68725987057755) (lf 68725987057755)) (lf 141304224555201)) (node (node (lf 6241361947) (lf 7084387492795500675124) (lf 6241361947) (lf 6241361947)) (node (lf 93696104730989123072213014) (lf 8707745983091911983112) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 13134604253569890156580) (lf 130855037943876) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506479))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 9529876494) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 8117234003248553295886) (lf 106115691323553) (lf 106115691323553)) (lf 141303419363505)) (node (node (lf 95667176464518) (lf 1135002773273673774) (lf 95667176464518) (lf 95667176464518)) (node (lf 792726454291169416) (lf 11811577904) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734814781461) (lf 8117360107336654782484) (lf 46734814781461) (lf 46734814781461)) (lf 17114816699)) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681343016) (lf 7231763262812585050120) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103053652125) (lf 1153009474127659040) (lf 139103053652125) (lf 139103053652125)) (lf 3490055)) (node (node (lf 121506572230797) (lf 131954280939584) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 9445804897225986129928) (lf 1515577) (lf 1515577)) (node (lf 1612353544697692198) (lf 9445804943405474496604) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3309885))) (node (node (node (lf 1122313) (lf 131954280783936) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 990890334245060628) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276964864197) (lf 8781370833098833657870) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2023635)) (node (node (lf 792721505079378056) (lf 16107307094) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1417261) (lf 1071964475467087940) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 7231844337501482516506) (lf 134705007206597) (lf 134705007206597)) (lf 1153060609606910172)) (node (node (lf 10268876937) (lf 8264916056523206393896) (lf 10268876937) (lf 10268876937)) (node (lf 132503030800529) (lf 6051225685288554807304) (lf 132503030800529) (lf 132503030800529)) (node (lf 70925010313297) (lf 8707745998485074772004) (lf 70925010313297) (lf 70925010313297)) (lf 3293455)) (node (node (lf 34636696870927) (lf 806221308240166920) (lf 34636696870927) (lf 34636696870927)) (node (lf 9150449853405299277976) (lf 81373255860236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16846282987) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 12013600776) (lf 35736342749209) (lf 35736342749209)) (node (lf 8388976669) (lf 8781370831999322030092) (lf 8388976669) (lf 8388976669)) (lf 139104127590605)) (node (node (lf 221195) (lf 1144000076923781148) (lf 221195) (lf 221195)) (node (lf 6912548903) (lf 1071955127940530202) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 1062927584633421838) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980549813)) (node (node (lf 83417800140907063963435012) (lf 8264925054926368129048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 15838576691) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586587) (lf 1153006175592775706) (lf 6107586587) (lf 6107586587)) (lf 70926889590881)) (node (node (lf 981886983818403986) (lf 9150449846254446313516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568007182266614972436) (lf 8117306057544056471560) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15504023779) (lf 129754184122416) (lf 15504023779) (lf 15504023779)) (lf 3244321))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 12013633548) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325179) (lf 1062926485121794060) (lf 17114325179) (lf 17114325179)) (lf 140203907735783)) (node (node (lf 918828892453707908) (lf 1116985076229275688) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339370061833) (lf 135800692539428) (lf 31339370061833) (lf 31339370061833)) (node (lf 1513262256791076936) (lf 7231844334202947633172) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153058410315284664)) (node (node (lf 7822230220957885309060) (lf 8264916049926136627228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221903) (lf 5903588682303826657288) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332555767837) (lf 8117360113933724549152) (lf 53332555767837) (lf 53332555767837)) (lf 9482770506746634698944)) (node (node (lf 2214830093) (lf 8265006135112823734324) (lf 2214830093) (lf 2214830093)) (node (lf 1515671) (lf 1062924286098538504) (lf 1515671) (lf 1515671)) (node (lf 134706081079493) (lf 14764703824) (lf 134706081079493) (lf 134706081079493)) (lf 3309873))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 29139809902627) (lf 1062927585371848718) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197630113) (lf 6051225688587089690638) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011731837104)) (node (node (lf 88520417992845) (lf 864793392700719162) (lf 88520417992845) (lf 88520417992845)) (node (lf 11745468579) (lf 1062946276330856496) (lf 11745468579) (lf 11745468579)) (node (lf 14832804051) (lf 107762072190996) (lf 14832804051) (lf 14832804051)) (lf 70926889492573)) (node (node (lf 10330428900450345598996) (lf 8412724189696705167388) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369129474381414440) (lf 8781289765007005958152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9298167940976811278492) (lf 129753110380576) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260681)) (node (node (lf 121506572181645) (lf 9298185939426093072448) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543129) (lf 6493893502061884063756) (lf 4362543129) (lf 4362543129)) (lf 1108016365720846502) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 810731505474502680) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517413531813) (lf 1062947928283119636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 8117306060842591354894) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056371)) (node (node (lf 1812127763) (lf 1135032460087623780) (lf 1812127763) (lf 1812127763)) (node (lf 3288702989) (lf 135804450734160) (lf 3288702989) (lf 3288702989)) (node (lf 1540295949585891350) (lf 6493992588950267789338) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 14093889002893577470062)) (node (node (lf 6789122479188201341064) (lf 7084387486198430908456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 8117261021547782684680) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1585337444088905760) (lf 1071946878650286116) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3195157)) (node (node (lf 88521357615255) (lf 806225706286743560) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 5903651734897633214476) (lf 16845856923) (lf 16845856923)) (lf 1941613) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 105014166282383) (lf 806232303356608520) (lf 105014166282383) (lf 105014166282383)) (node (lf 3959857197) (lf 8117261023746805940236) (lf 3959857197) (lf 3959857197)) (lf 1639370194860933164)) (node (node (lf 92919001391241) (lf 774704907478728732) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517413499013) (lf 806234503587856410) (lf 99517413499013) (lf 99517413499013)) (node (lf 1884294) (lf 8117360104038119899150) (lf 1884294) (lf 1884294)) (lf 2007157)) (node (node (lf 10403111059) (lf 1144050654458658936) (lf 10403111059) (lf 10403111059)) (node (lf 59926403915789) (lf 129754385449040) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295834777) (lf 792718202181648410) (lf 14295834777) (lf 14295834777)) (lf 17249067199)) (node (node (lf 85232590831888008332066826) (lf 1080989266169593896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434227) (lf 6051252706886319079432) (lf 434227) (lf 434227)) (node (lf 2105569) (lf 130852890460196) (lf 2105569) (lf 2105569)) (lf 3408153))) (node (node (node (lf 89070240841860) (lf 3408231) (lf 89070240841860) (lf 89070240841860)) (node (lf 53330676293657) (lf 1071955126732570632) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 792710505600253964) (lf 4362592303) (lf 4362592303)) (lf 8855504637150434525356)) (node (node (lf 9887652997285959254020) (lf 1134993977180651550) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419427) (lf 98417028759584) (lf 11745419427) (lf 11745419427)) (node (lf 14832738501) (lf 9445723835731228196878) (lf 14832738501) (lf 14832738501)) (lf 1040503)) (node (node (lf 86321931657363) (lf 8412426952121298173980) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026184060943) (lf 15973376110) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832853147) (lf 129752707727386) (lf 14832853147) (lf 14832853147)) (lf 14167680481138641207360)) (node (node (lf 2214830107) (lf 8412724198492798189612) (lf 2214830107) (lf 2214830107)) (node (lf 1098979476296319140) (lf 792708306576998408) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1053968771944571042) (lf 1062957271447371844) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 806229005224329230) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 9445723834631716569100) (lf 35738356162593) (lf 35738356162593)) (lf 140203773452463)) (node (node (lf 9961593105863866925062) (lf 864785696119324716) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318121824393) (lf 11006828580) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 7231862348601457147924) (lf 5839167571) (lf 5839167571)) (lf 8255135803)) (node (node (lf 5838659591) (lf 8412526031313100505116) (lf 5838659591) (lf 5838659591)) (node (lf 16040452239) (lf 8707493781512778776584) (lf 16040452239) (lf 16040452239)) (node (lf 12839492372788973043740) (lf 107762877497376) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3227907)) (node (node (lf 6241361941) (lf 131953475633204) (lf 6241361941) (lf 6241361941)) (node (lf 1564839) (lf 8781641045777941495816) (lf 1564839) (lf 1564839)) (node (lf 1099008066820260004) (lf 15972810832) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3309953) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 738671706172063764) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027619828400288) (lf 8707556835206096961550) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 111830139851395718072385586)) (node (node (lf 88520417976457) (lf 1116998270368809024) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550791331) (lf 1153018270220443696) (lf 12550791331) (lf 12550791331)) (node (lf 117112149942421) (lf 1062930883168305172) (lf 117112149942421) (lf 117112149942421)) (lf 139105067180253)) (node (node (lf 10268893333) (lf 6641602572536254922782) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607919) (lf 6493920521460625080328) (lf 132504104607919) (lf 132504104607919)) (node (lf 17114554527) (lf 8117360116132747804708) (lf 17114554527) (lf 17114554527)) (lf 3260685)) (node (node (lf 990878240020267148) (lf 1080989269927690336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416622745) (lf 8781289767206029213708) (lf 12416622745) (lf 12416622745)) (lf 7449960547) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 10671579279) (lf 74772159815688) (lf 10671579279) (lf 10671579279)) (node (lf 8389091373) (lf 6051252709085342334988) (lf 8389091373) (lf 8389091373)) (lf 139104396091627)) (node (node (lf 7379382255801213173892) (lf 954848892573876252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113757855906) (lf 135800021450778) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 8117450176030667472910) (lf 13490495625) (lf 13490495625)) (lf 7852564565)) (node (node (lf 15944596496403) (lf 9297861658262689251352) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906250925) (lf 140754065293392) (lf 15906250925) (lf 15906250925)) (node (lf 123159531028632) (lf 882790194729222170) (lf 123159531028632) (lf 123159531028632)) (lf 2105473)) (node (node (lf 120407194837147) (lf 8264952087519248678956) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482931) (lf 8117288043145546956808) (lf 1482931) (lf 1482931)) (node (lf 15101304993) (lf 8707746005082144538672) (lf 15101304993) (lf 15101304993)) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207516209176) (lf 738667308125552652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 8781442889593360089100) (lf 8523341855) (lf 8523341855)) (lf 1957999)) (node (node (lf 112710479126669) (lf 864783497096069160) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503515783) (lf 12013797408) (lf 15503515783) (lf 15503515783)) (node (lf 14832738445) (lf 9445804900524521013262) (lf 14832738445) (lf 14832738445)) (lf 2089207)) (node (node (lf 99516339658901) (lf 7822176177757792567324) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328850567594819598) (lf 17180917879) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569883) (lf 7231862355198526914592) (lf 14698569883) (lf 14698569883)) (lf 141304358969585)) (node (node (lf 51129237069845) (lf 7084360467899201519662) (lf 51129237069845) (lf 51129237069845)) (node (lf 516147) (lf 882780299124572168) (lf 516147) (lf 516147)) (node (lf 64328745918533) (lf 8781641078763290329156) (lf 64328745918533) (lf 64328745918533)) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 990869989521514510) (lf 11208532131) (lf 11208532131)) (node (lf 8657575969) (lf 8781713105571002810380) (lf 8657575969) (lf 8657575969)) (lf 1144045712696983726)) (node (node (lf 96217938911367) (lf 1135001673762045996) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716705222793) (lf 96762392371248) (lf 101716705222793) (lf 101716705222793)) (node (lf 119860996235410) (lf 8707601874500905631764) (lf 119860996235410) (lf 119860996235410)) (lf 16980598971)) (node (node (lf 10671546515) (lf 9297996768450533867548) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 5682236760618164142088) (lf 1450033) (lf 1450033)) (node (lf 123709890863261) (lf 10738073632) (lf 123709890863261) (lf 123709890863261)) (lf 3358983)) (node (node (lf 121506840682651) (lf 9298185936127558189114) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 140746616209416) (lf 2023591) (lf 2023591)) (node (lf 1099008066820014244) (lf 129757136912476) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522871))) (node (node (node (lf 1171591) (lf 116557896908867) (lf 1171591) (lf 1171591)) (node (lf 88255274378863047984037892) (lf 1112496870032703508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 8117288046444081840142) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007219)) (node (node (lf 720655664502898824) (lf 1008922874427998292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 128655344124076) (lf 13154312260) (lf 128655344124076) (lf 128655344124076)) (node (lf 16443416773) (lf 129752305074196) (lf 16443416773) (lf 16443416773)) (lf 139104664527069)) (node (node (lf 101715631349909) (lf 9298185920734395400222) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766673) (lf 8707529810309797806088) (lf 106114751766673) (lf 106114751766673)) (node (lf 17047486622) (lf 882795692287361060) (lf 17047486622) (lf 17047486622)) (lf 3211535)) (node (node (lf 18144022421519) (lf 1135043461646352504) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 7231790286609372577804) (lf 12416524441) (lf 12416524441)) (lf 16846266603) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 7010483411371519295630) (lf 990866690986631176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389140525) (lf 8117288045344570212364) (lf 8389140525) (lf 8389140525)) (lf 139104396091597)) (node (node (lf 7379454317793767399556) (lf 131951865495580) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8412526040113757855876) (lf 12013748250) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 9445615749340171108366) (lf 876623) (lf 876623)) (lf 16712114357)) (node (node (lf 29139004497941) (lf 1080956279746527256) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 16577691740) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867118911640) (lf 990876586591518746) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808609)) (node (node (lf 837756402579759250) (lf 9297996777246626889772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 9445453616455050592264) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 1071953475720052784) (lf 6913040483) (lf 6913040483)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 88521223381137) (lf 98415686582284) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114341567) (lf 9445615748240659480588) (lf 17114341567) (lf 17114341567)) (lf 13503584176538181550126)) (node (node (lf 918820095555379332) (lf 1026913083681701928) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26940786663433) (lf 1071955128343183392) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465167) (lf 84672327663636) (lf 5436465167) (lf 5436465167)) (lf 17249018101)) (node (node (lf 7822230220957885309074) (lf 9297915703657241051164) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040468655) (lf 5239505895649074839560) (lf 16040468655) (lf 16040468655)) (node (lf 68725718605909) (lf 8707601881097975398432) (lf 68725718605909) (lf 68725718605909)) (lf 9482770506747171700960)) (node (node (lf 18143888187405) (lf 8412553066105004310580) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515699) (lf 9445615746041636225032) (lf 1515699) (lf 1515699)) (node (lf 130307497681093) (lf 140750642741316) (lf 130307497681093) (lf 130307497681093)) (lf 3178801))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 1859747) (lf 12013649934) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 81373390077966) (lf 141300197744801) (lf 141300197744801)) (lf 141303419347121)) (node (node (lf 95668115996815) (lf 864790094165835828) (lf 95668115996815) (lf 95668115996815)) (node (lf 828755251310133384) (lf 12013928496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327672045637) (lf 96766955749396) (lf 64327672045637) (lf 64327672045637)) (lf 16846119099)) (node (node (lf 18143619768329) (lf 8265042150715703230492) (lf 18143619768329) (lf 18143619768329)) (node (lf 1369121227842879528) (lf 8117206978352254140424) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9298167940976811344076) (lf 120957017227296) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178761)) (node (node (lf 88521223348365) (lf 8412724209487914467392) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639449) (lf 5460875833932270125068) (lf 3825639449) (lf 3825639449)) (node (lf 16040911075) (lf 130857722298476) (lf 16040911075) (lf 16040911075)) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 702645114417414168) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905424130211) (lf 9932529684) (lf 125905424130211) (lf 125905424130211)) (node (lf 954875284611965060) (lf 9445453619753585475598) (lf 954875284611965060) (lf 954875284611965060)) (lf 2023603)) (node (node (lf 792721505079361672) (lf 131956428898400) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288703013) (lf 1153029268759904324) (lf 3288703013) (lf 3288703013)) (node (lf 121510330671253) (lf 8117288053041151606810) (lf 121510330671253) (lf 121510330671253)) (lf 1139548161054703836)) (node (node (lf 12416393365) (lf 1080958479843557416) (lf 12416393365) (lf 12416393365)) (node (lf 132504104607889) (lf 6493947543058389352456) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332555735073) (lf 990882084149657636) (lf 53332555735073) (lf 53332555735073)) (lf 3326223)) (node (node (lf 86440483642843358226989070) (lf 1112466082901360648) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1531963) (lf 8707529812508821061644) (lf 1531963) (lf 1531963)) (lf 1958123) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 9127780360) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658630516849915559964) (lf 8117306059743079727116) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 139104127590573)) (node (node (lf 1155085) (lf 774706006990356510) (lf 1155085) (lf 1155085)) (node (lf 11342766243) (lf 792721498770374688) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 1071934784022380558) (lf 1794253) (lf 1794253)) (lf 16443547861)) (node (node (lf 83418980732527781374738436) (lf 8264952076524132401176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062946280693858444) (lf 15839158380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8255135771) (lf 120956614574106) (lf 8255135771) (lf 8255135771)) (lf 70926889590849)) (node (node (lf 981886983952621714) (lf 9298023798844391161900) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 90169080578056) (lf 101716973625493) (lf 101716973625493)) (node (lf 15772459235) (lf 130853695766576) (lf 15772459235) (lf 15772459235)) (lf 3277089))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 9396215820) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 1071933684510752780) (lf 12819226783) (lf 12819226783)) (lf 132507192058031)) (node (node (lf 1171471) (lf 1134999474738790440) (lf 1171471) (lf 1171471)) (node (lf 10920724719606218145828) (lf 990882084149420068) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1513262256791076936) (lf 720657309608706068) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523849851)) (node (node (lf 1677910035) (lf 9297933718055750565916) (lf 1677910035) (lf 1677910035)) (node (lf 11745419407) (lf 6051162634893771505672) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057693) (lf 96767761055776) (lf 68725987057693) (lf 68725987057693)) (lf 9482770504547611443392)) (node (node (lf 51129505521677) (lf 8412580087702768582708) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023609) (lf 1071931485487497224) (lf 2023609) (lf 2023609)) (node (lf 134706081079461) (lf 1062970465587003472) (lf 134706081079461) (lf 134706081079461)) (lf 3326257))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 55528088969251) (lf 1071955127135223822) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194036617376) (lf 6493947546356924235790) (lf 869299194036617376) (lf 869299194036617376)) (lf 140753663541424)) (node (node (lf 97316511015053) (lf 131953878761530) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550791341) (lf 1062947930162167856) (lf 12550791341) (lf 12550791341)) (node (lf 14295916741) (lf 8707745989688981749780) (lf 14295916741) (lf 14295916741)) (lf 8658067565)) (node (node (lf 10330428896601853558792) (lf 9150593952646429409308) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526737) (lf 9445372551661757775880) (lf 97318524526737) (lf 97318524526737)) (node (lf 9298154428528259072156) (lf 130852622024736) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326217)) (node (node (lf 720662262378037388) (lf 1117024661869101120) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3825541145) (lf 7231763265011608305676) (lf 3825541145) (lf 3825541145)) (lf 1925227) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 131951597060120) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125905692598437) (lf 1112518860265586708) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794311) (lf 90169483231246) (lf 15503794311) (lf 15503794311)) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 136355549151352) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 655411) (lf 7315267629) (lf 7315267629)) (node (lf 1540295949585891350) (lf 7231862351899992031258) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 14093889002893577470014)) (node (node (lf 1269787) (lf 8265006128515753967656) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 84671522357256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1585337444088807456) (lf 1153011673150914596) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3227925)) (node (node (lf 88521357615247) (lf 1112470480947937288) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 6051225687487578062860) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68726792478821) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 10805829775) (lf 1112477078017802248) (lf 10805829775) (lf 10805829775)) (node (lf 3959857181) (lf 84671790792716) (lf 3959857181) (lf 3959857181)) (lf 1639378441399517228)) (node (node (lf 110511187435657) (lf 810733704497758236) (lf 110511187435657) (lf 110511187435657)) (node (lf 125906229502117) (lf 792718200235491354) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 96766553096206) (lf 1646665) (lf 1646665)) (lf 8121131093)) (node (node (lf 14161240211) (lf 1144052853481914492) (lf 14161240211) (lf 14161240211)) (node (lf 7315234829) (lf 135805524607056) (lf 7315234829) (lf 7315234829)) (node (lf 16711852185) (lf 8117360110635189665818) (lf 16711852185) (lf 16711852185)) (lf 17114816751)) (node (node (lf 85232590957989897477251082) (lf 8264925065921484406828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 483379) (lf 6493974564656153624584) (lf 483379) (lf 483379)) (node (lf 1843361) (lf 140748495257636) (lf 1843361) (lf 1843361)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808796184) (lf 806222408020246540) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 8117360102938608271372) (lf 8523358271) (lf 8523358271)) (lf 9298240007368015970476)) (node (node (lf 86321394720901) (lf 774711504548495400) (lf 86321394720901) (lf 86321394720901)) (node (lf 15503515811) (lf 135800424103968) (lf 15503515811) (lf 15503515811)) (node (lf 15906480325) (lf 129751902421006) (lf 15906480325) (lf 15906480325)) (lf 974951)) (node (node (lf 99516071190675) (lf 6346436651858344083484) (lf 99516071190675) (lf 99516071190675)) (node (lf 61026049777679) (lf 15972884590) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794259) (lf 130852219371546) (lf 1794259) (lf 1794259)) (lf 141304359002361)) (node (node (lf 51129505521691) (lf 1080987067414741036) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098979476296319124) (lf 8117360100739585015816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876069) (lf 1071964470836330564) (lf 1876069) (lf 1876069)) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 806234502782550030) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362543153) (lf 129751768203276) (lf 4362543153) (lf 4362543153)) (lf 1144046262788374758)) (node (node (lf 9961593105864873598986) (lf 954857688666898476) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101716705222821) (lf 16577232932) (lf 101716705222821) (lf 101716705222821)) (node (lf 6107603027) (lf 738671708118220820) (lf 6107603027) (lf 6107603027)) (lf 17114833147)) (node (node (lf 10268893331) (lf 1080962877084827676) (lf 10268893331) (lf 10268893331)) (node (lf 131403384938639) (lf 8781280757807751200776) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441811996) (lf 8707745996286051516448) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3252619)) (node (node (lf 6241361933) (lf 1080989266974900276) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 9445723832432693313544) (lf 1564823) (lf 1564823)) (node (lf 1062975421309026468) (lf 17180917840) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424567))) (node (node (node (lf 1122439) (lf 85771571191836) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 806234503185203220) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 8781343811501069385742) (lf 565315) (lf 565315)) (lf 2056437)) (node (node (lf 97316510998665) (lf 1135012668878323776) (lf 97316510998665) (lf 97316510998665)) (node (lf 15772115119) (lf 990899682174271556) (lf 15772115119) (lf 15772115119)) (node (lf 14832804037) (lf 1071938082557263892) (lf 14832804037) (lf 14832804037)) (lf 141304224719085)) (node (node (lf 10805780631) (lf 1080958479172468766) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849681) (lf 666607517010395144) (lf 132503030849681) (lf 132503030849681)) (node (lf 17047486682) (lf 96768029491236) (lf 17047486682) (lf 17047486682)) (lf 3293453)) (node (node (lf 990879889489035404) (lf 1117024664016584800) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622837) (lf 9445372553860781031436) (lf 16711622837) (lf 16711622837)) (lf 8255299691) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3293533) (lf 286727) (lf 286727)) (node (lf 12819095707) (lf 98415418146824) (lf 12819095707) (lf 12819095707)) (node (lf 4362510381) (lf 6493974566855176880140) (lf 4362510381) (lf 4362510381)) (lf 139104396091621)) (node (node (lf 7379454313395251101828) (lf 85771571347484) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412490009117514285188) (lf 990876586591281178) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646729) (lf 107761669537806) (lf 1646729) (lf 1646729)) (lf 7852433461)) (node (node (lf 46730922074131) (lf 6346391613663047041048) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611185293) (lf 14764703795) (lf 11611185293) (lf 11611185293)) (node (lf 136354475966616) (lf 107762474844186) (lf 136354475966616) (lf 136354475966616)) (lf 70927023841401)) (node (node (lf 102814874558611) (lf 8412526040109193527340) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532083) (lf 87970057289736) (lf 1532083) (lf 1532083)) (node (lf 141302345474209) (lf 990888681219424304) (lf 141302345474209) (lf 141302345474209)) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631633) (lf 806234502648332300) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 107761535320076) (lf 12953575611) (lf 12953575611)) (lf 13503584176538450182222)) (node (node (lf 112711552868493) (lf 900812294115098664) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 10738393120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 7231817312605183361044) (lf 15906480269) (lf 15906480269)) (lf 2023655)) (node (node (lf 117110136348821) (lf 8264898035527627112476) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 17181892736) (lf 11879702695) (lf 11879702695)) (node (lf 16846119067) (lf 738678305187987488) (lf 16846119067) (lf 16846119067)) (lf 141304358969537)) (node (node (lf 1946378253) (lf 9297969756748374245422) (lf 1946378253) (lf 1946378253)) (node (lf 417831) (lf 8117450172732132589576) (lf 417831) (lf 417831)) (node (lf 59930162274341) (lf 9445723865418042146884) (lf 59930162274341) (lf 59930162274341)) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 990890333842407438) (lf 1351843) (lf 1351843)) (node (lf 70922862469153) (lf 6051198666989325418510) (lf 70922862469153) (lf 70922862469153)) (lf 141303419363565)) (node (node (lf 783713206245908614) (lf 864786795630952494) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6789194545579406164104) (lf 135801497845808) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1744981) (lf 8781388850795878055956) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 10671546503) (lf 8265006121918684200988) (lf 10671546503) (lf 10671546503)) (node (lf 26941189365801) (lf 5903597689503081414664) (lf 26941189365801) (lf 26941189365801)) (node (lf 139103322218653) (lf 1062937480238071840) (lf 139103322218653) (lf 139103322218653)) (lf 3383707)) (node (node (lf 86322065875085) (lf 8265096213702441074752) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023575) (lf 8781713103371979554824) (lf 2023575) (lf 2023575)) (node (lf 1892455) (lf 130856648556636) (lf 1892455) (lf 1892455)) (lf 3195197))) (node (node (node (lf 1237127) (lf 138548129792067) (lf 1237127) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 98416223453204) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 87970459942926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056439)) (node (node (lf 792713258540826760) (lf 131955623592020) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 128655344107682) (lf 16577495108) (lf 128655344107682) (lf 128655344107682)) (node (lf 14295802005) (lf 130851816718356) (lf 14295802005) (lf 14295802005)) (lf 1153060609606975724)) (node (node (lf 10805780629) (lf 6641602578033813061672) (lf 10805780629) (lf 10805780629)) (node (lf 132503030833297) (lf 8781316786604770230280) (lf 132503030833297) (lf 132503030833297)) (node (lf 17047437470) (lf 8117450188125295378468) (lf 17047437470) (lf 17047437470)) (lf 3244303)) (node (node (lf 34636831121423) (lf 1466487) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622825) (lf 666609716033650700) (lf 16711622825) (lf 16711622825)) (lf 1941739) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 990890333439754248) (lf 1318945) (lf 1318945)) (node (lf 3557138461) (lf 87970325725196) (lf 3557138461) (lf 3557138461)) (lf 139104396091565)) (node (node (lf 106507) (lf 1116978479159509020) (lf 106507) (lf 106507)) (node (lf 2751782947) (lf 16577151002) (lf 2751782947) (lf 2751782947)) (node (lf 647179) (lf 990869989521752078) (lf 647179) (lf 647179)) (lf 16980549861)) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577765) (lf 1062970470351863900) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 10335420442) (lf 1794139) (lf 1794139)) (lf 70927023808577)) (node (node (lf 981871590655615122) (lf 8265006130714777223212) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639445) (lf 6493992579054663139336) (lf 3825639445) (lf 3825639445)) (node (lf 7181475939) (lf 120958090969136) (lf 7181475939) (lf 7181475939)) (lf 3178785))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893785) (lf 990868890009886732) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 990868890010124300) (lf 12819325103) (lf 12819325103)) (lf 110621361574202983892762670)) (node (node (lf 918828891648401540) (lf 1035920282936459304) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26940786647049) (lf 882803944261713956) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731087) (lf 8707556838504631844884) (lf 7449731087) (lf 7449731087)) (lf 16712114361)) (node (node (lf 7822230218758660702340) (lf 6641602571436743295004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015240155279) (lf 5460866824533992112136) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133398294557) (lf 8781388857392947822624) (lf 51133398294557) (lf 51133398294557)) (lf 9482770506747171700928)) (node (node (lf 2214830101) (lf 9297996781644673400884) (lf 2214830101) (lf 2214830101)) (node (lf 1564857) (lf 990866690986868744) (lf 1564857) (lf 1564857)) (node (lf 130307497681061) (lf 8781713136357328388164) (lf 130307497681061) (lf 130307497681061)) (lf 3211569))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 16577052686) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 8707529813608332689422) (lf 106115288670369) (lf 106115288670369)) (lf 140753663541484)) (node (node (lf 95668115988614) (lf 131953476108340) (lf 95668115988614) (lf 95668115988614)) (node (lf 828759099802173576) (lf 11812134960) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 51132995510293) (lf 8707655917696434176020) (lf 51132995510293) (lf 51132995510293)) (lf 9372081034554964132026)) (node (node (lf 18143619751945) (lf 1080973872201269276) (lf 18143619751945) (lf 18143619751945)) (node (lf 1369129474381430828) (lf 78074452492296) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8265136760400524181660) (lf 8707854082677108604960) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211529)) (node (node (lf 121506840682645) (lf 1080987068756918336) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639541) (lf 5903597691702104670220) (lf 8120639541) (lf 8120639541)) (node (lf 15504007335) (lf 140753327095916) (lf 15504007335) (lf 15504007335)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 756688309945958424) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499043) (lf 12013699092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878649892996) (lf 6493992582353198022670) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2056419)) (node (node (lf 1204243) (lf 1135030261064368224) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 1153057307447263300) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 87971265249306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153060609204256988)) (node (node (lf 10805780617) (lf 9297933724652820332584) (lf 10805780617) (lf 10805780617)) (node (lf 7084346957107568115856) (lf 7231817306008113594376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 70925010313249) (lf 11006509092) (lf 70925010313249) (lf 70925010313249)) (lf 3391763)) (node (node (lf 10551816850933027127318) (lf 806222407751811080) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228341787) (lf 8781316788803793485836) (lf 4228341787) (lf 4228341787)) (lf 1925347) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 16577003528) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900736126495326236) (lf 90169349013516) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 139104127393965)) (node (node (lf 1206980094170578948) (lf 810734804009386014) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745435815) (lf 882803943993278496) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 120955809267726) (lf 1925325) (lf 1925325)) (lf 16443547829)) (node (node (lf 83418980840616371656237074) (lf 8265006119719660945432) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1433647) (lf 15838666860) (lf 1433647) (lf 1433647)) (node (lf 1810651) (lf 8707854079378573721626) (lf 1810651) (lf 1810651)) (lf 70926889394241)) (node (node (lf 1286173) (lf 9371810775139363586092) (lf 1286173) (lf 1286173)) (node (lf 134702591025301) (lf 8707601867903835865096) (lf 134702591025301) (lf 134702591025301)) (node (lf 15369789603) (lf 140749300564016) (lf 15369789603) (lf 15369789603)) (lf 3326241))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 7084274890716363292816) (lf 16577036300) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 1152998479011381260) (lf 17114325167) (lf 17114325167)) (lf 140203907735727)) (node (node (lf 25840603750407) (lf 1144006673993547816) (lf 25840603750407) (lf 25840603750407)) (node (lf 10920724715757726105608) (lf 990890335318802468) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 184723389923400) (lf 87970862596116) (lf 184723389923400) (lf 184723389923400)) (lf 8389615723)) (node (node (lf 2080579607) (lf 6862999529118679597084) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 630578719991365640) (lf 16040452263) (lf 16040452263)) (node (lf 68725718556701) (lf 8707655924293503942688) (lf 68725718556701) (lf 68725718556701)) (lf 9482761497348356702400)) (node (node (lf 6241394717) (lf 1080969475765305396) (lf 6241394717) (lf 6241394717)) (node (lf 1564851) (lf 1152996279988125704) (lf 1564851) (lf 1564851)) (node (lf 130307497435301) (lf 1071977664975962192) (lf 130307497435301) (lf 130307497435301)) (lf 3391797))) (node (node (node (lf 9666265043505212620807) (lf 3383707) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 55528894275619) (lf 693635709898276884) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231119024) (lf 7231817309306648477710) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140753663525040)) (node (node (lf 88520417992841) (lf 1135009370343440442) (lf 88520417992841) (lf 88520417992841)) (node (lf 15772016813) (lf 1062946277069520944) (lf 15772016813) (lf 15772016813)) (node (lf 14295916693) (lf 9445615752638705991700) (lf 14295916693) (lf 14295916693)) (lf 8658067549)) (node (node (lf 10330428900450345598984) (lf 9298167905236374257692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524493969) (lf 5682263782215928414216) (lf 97318524493969) (lf 97318524493969)) (node (lf 9298167940976408625308) (lf 140748226822176) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 1135039060378615872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8120639513) (lf 8117206980551277395980) (lf 8120639513) (lf 8120639513)) (lf 7449976939) (lf 3227973))) (node (node (node (lf 9740205152083657170950) (lf 1134990678645768216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 99517145063557) (lf 1071955127537877012) (lf 99517145063557) (lf 99517145063557)) (node (lf 1884360) (lf 8707601871202370748430) (lf 1884360) (lf 1884360)) (lf 1859763)) (node (node (lf 10134659219) (lf 138554572406908) (lf 10134659219) (lf 10134659219)) (node (lf 59926672416781) (lf 1466448) (lf 59926672416781) (lf 59926672416781)) (node (lf 188024407908374) (lf 738675006653104154) (lf 188024407908374) (lf 188024407908374)) (lf 17249067259)) (node (node (lf 50029859676187) (lf 8265096200508301541416) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497287824) (lf 8707556831907562078216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1843421) (lf 120957285662756) (lf 1843421) (lf 1843421)) (lf 3277077)) (node (node (lf 10805829787) (lf 693629112828510216) (lf 10805829787) (lf 10805829787)) (node (lf 4362559541) (lf 6493947545257412608012) (lf 4362559541) (lf 4362559541)) (lf 59930565189677) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p31056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c0684d138052320a679c5f505e1337e0808cbb8a56065a652c4ad01b6324e0ec80b4991b00a40504c83892a3ad261ac6ad0add2f9e24e8b538d5a159a57bc213087e035a52ec24f004929461e0867f0bb5293e35686b90f85255e04f875f0ec2215c42c87890eae0614006807c897312d452e8be715ee129425c85791d82329225ccaf7094a12a45f384b9096612d42b8849d16a6324c5278c6d17be29442458c690ad2159c23f807100de0824762863b07a223ac0bc822f0a1a255c27781a918a52d4e7608af797ce3a8c25984b5092e12542498af70af22d4a5eec0e317130cec0694b538ae2127c5ee8b890042019c0368b5319263244014883305e60bfc175833519052f7624e856917ba081c6a184ad18212f7664684ad17b92e262b8809d09622e2424e8569040e323a5dac4e90d6e143a5c4c49d18d635245508a9f090215a42b38485091e07a41088213041a1c1c2ea85d917120f446798029176a1a0c27486b70a1e05d465d81a91cd52ed624e84db099a03dc0818cbb035239a257bcbe714ba12cc25a8497092615c424e8daf192a2bd457b8db9095a01b461a8cad1a9612042b48567090a123c0f482110426083438385d50bb22ed41e88d130052068c763809f19be1d7c275817510ae143c3c486b7030a1a0c07b84cc995b01b463ac2071d552f9e52e84b9096612d42b985751d4a15c47608be698d3122c2404be7895212745f38cad18ea122c2b4856708fe07fc31d8c6911d606c41178956906702843b3881310661b743034ec9805201f2763c1a3040a03e4733478f90761e3a619c24f0639297652e8c329d8b3b14636820d19e93b1610381ff18c136b6329864a986712cc2b8849d1b5a12942568c331d871c042b34dad896612d42b8849d0ad2159c3808dad09522f94760c48b1d7f01b42404dad896612d46d64ebd840e15aa75dc7010ad5297675184b3096a15c452e849d0ace1c04649806d0902122c6d94c93992612946514a5d813a12cc25a8571093a14c42ba84b10916159c23f84810d5a1c0438282ad00da01bc6398a5d07a205e475cc6b90a253ade127828e9d6b3abc0504eb38dc20c1c0e386071bca028a22ac45508b20f42758c39307220092757cde50c0d3ab615b82689d570d1406b4ea98db2181a753c34501a53a8e75184ab094e12d42b8849d1d4a36bc64685791d42350a752c4b50ae212742b98575192a3a846a547bb90261eea751c4ab094e12cc25a8571093a15a42b387011b5b36b46498575040e3522750c2070ad13a7e3fc8811097a124c2a04e63806a398a74ec01b1d3712bc05d4e99809a129427a84749c0312ac7004205812e00c40da809e8403080410283d09d2f15d42614e95902620ca749c4a901753a4602784789d1f12842b446398c72128a746c043092211e2745c3ef05ad3a261c6812d07ca0e9a69dc07b0ed71dac42b8754981f303c0d88d3a9d0f160c2ad47ed8fda126a742c7dd0fe13a0e01a8e81814239fe25e8e7d8ed21f543fc4e7b80aa39e6050876300fa1d6642487589cef1db473ac859105939ce0de8d069ce30eec1db821490bb217c42e46bb8d560fbc35d42398472118a737c0f9030939b673080a08fbb21643ee4e6b81f239a604f8e67830a39966f4875e9cc7027c2368e618ed21f543f24e5f87c60b5a72ec3c702f5396e65d8bed034632ba71cc6ab1c71396626d8682909705bc09847ff887e192227dc6a30d0e13ec359884b0ffd395e15e8df1876637c43d34e55838a30123a5c74b02b9394e1c683e10d360e9a425c85f10951eae41f87aa9ca30f8422f4e4f9ace0bec60f48538d2e1bc23a5c74b10a50ea61c683a890a31eac41f88509c9b0e341f083a69c971efc4264e4988820852723c4eb0271391642c87989c871a6c37847878d361e1a720c59b0b8520a641f88289c7f1aac34a83e70d7538f63df87848f870ee41db870b0cee176a3dfc85b0f7d1d3e3a787c3076538ee0ad83b31be21e0a71cc6910d751e1e36386f08e971d2c3c343a5871a0e9271bc263057938d642f87fe9c671b1c3854e318bde25ea717c58d02de38b60eb824892f7093c175477f90761dfa37bc525032d0e8e1c683a28de71bdc33386f28faf24ac4bc840712f5173634b86f50cee1712228c6990de910962128451076637c43eb45c78d5e0a9c2d185da88cb171c33485cc88c711941db84629c5707fc714c101032d389e0ec8e25809202d2711c69d0b8538861f682d69c3f075470ec0450169386e18d84af008e02da417c82f0fbf21243ef4e1987d20b5c1e2845e89ff1aa427f4e17895a01140ed80b49bbf01246ef4e15809212a405b4e13862a02da16cc4a10acd0b4e16983b905b13846155859b0bb5383e01982f7014238361aa8e0b8ec221643db474781421d8c3a387df08dd38263b28e0790762032702c4670b5e00ec2374e03854e0a943244e018bde128a6ffc5e9094537f618986249bf71f8c3d2c8130f4937e629386829bef0c940624df58a56128a050c0970141031604c80c49be70ccc06942d187da0b426f8c85f0f8537be0ab82289bdb1d7c6f5c8570ed537a642b87889bcf1e2c42c876c9bcb20cc40987669bc71d8c3d1c8490f4513ee26284fa824b049409580249bc31abc15183d0850710ec36983fc84eb09d414180249bbf12a423b4ddd8546176a6edc0ab0639) (ReplayFast.packedGroup 6 0xc3c0594fb3861602ca712c4a91c493ec61858e149f5f01546fb4fad8362028a7d5c3350c95209640988249f5307247144fa78b0e15a27d2c06d063e035a126c24d00493e8e18f8f829f4314640c34f9f838600c40524f9d809a11ea7cdc6071f3312642a14f978392215a7cac01d05d53e4e2dc85c10d053e462958eba9f1f135c23846938d26166c2e24f8d8e021cea7c0c04b1f013e266f485191f1206127c5cde90a3206247c4c0150f893dd628c80f903113cde0208f369ecb173c7adc6f90c5d3cde164808a9d8f00a404f4c1582d63052755c06d1d55399e252804d09ea11ea731c055018505b617f8c8c82c305840b683d090cb038c19d80d490bf0154062485b80da3a9a42cc06d01ad215e0808132909f028400080c49093003406148478bbe0c9431942cd83d215a2162c2c5059a0f42422c06d01a1210e02a875f1bd60312420c0671ee920fe28f8568906f00a47ad4821812e398a40fc09b1d8d1d1e01a8746903300c473347d988ce3d923e1c1bf1e6d1ac635687c28ba71a9c2e945d18d4e1742236c46708d911c6233847088df119c23744f98d5213e2351c6a30d611ace35186b289fb1aa427e46fd8d4a1bf237dc6a50df5060e04d81828313026c0c441878136061a0c2c09b0309031e04c80c687370e141cd40c181320302061c0990185027e04b809e8147025c05140a5812e02923d7c7d90f5d1d4e42787528ea3213c3a847d5909e207a3a4c7d50e911e463ea87908f031f543c047758faa1dd23e3c8590f8d005e42c80168f4321643d0474390321d0a402c81910091ff640c87fc903b20fc410481390b6210207ec85b01f91fae42d881c80bf217c02f47e9902621923e9c8130fa51d1642487448f8b215c3e2474190ae1d023f3c857106d199642386648f97211433247c99086199224dc7eb09351f1e3f4849a8f8b1f9c24d43b38f960eca3bbc7c907651d4e3e383b28e9b1f141d940fd8eee03f202fc74d00bd1d463a8805e8e871d4c02f40178e86005a3a4c749002d1d163a280168e831d0400b4e33808611da708c6ad1c6537763578e108e171ab43854109872604221d3c38d074d29463578ddc8bb71abc2ed46758cea2942718c3111c613e1e0718f8580da37ca733c097035203e473380a49f070c244bd4f8187a205b41ce81309eff1f743ab4f7d86120a3a7bdc5c108f53de62c68ed48a43148c2904f7789163a627bac04114b93b562528ed49ee71b642ac483d902620f27b8c30905193dbe25284e708f53a8628f85831d41096e12d811a9edb0cec3244f6b808612942738f69892211d27b3c04b051d3d9601a83050b5e1d1a7b1c6cd05dd3d8604c87570eda01ec061815303d209027aec0631eb93d7e07484ad03b20c2c05c4f5381ca3d4a7aec06507a13d6e764807b07ba395a7acc5a70c15389e25280e91c4d3d5e1d987c7109e1ec41954f55905e18127a9c4ad03b200f405a475d8faa1d727a8c4a51c4d02560e686f68127024c00c80949e9f1294273804f08e93d362fa833505d53d2e24982958dc2150a146c295003a0a321a3c06b068e034a7a4c45d07c20fac09845218a421a0a78ec1e311091f361d987d90f991e2e42c878a8f3b3c743ce4f47861e36e27a2c023026d3bce2fb8ef29c8b0f44035833d01ad202672288089e7f14ac1068f3e9e871d5c3b0c8590ec109f613e82d29e83013c23b483b85e20a0e1c78282901b203441d87e09e7f065c79ec01f01a13cee370860692af00a44ab4f3999da135c6d84cf586820f4260ac03f011513ce1f584f302f50ff61c7843907f9301660a81bb034a06fc6024c15982a071c0d98bfa982b30540d78cf49d8b125424986e11d893cde24986df1e6b15dc2a14f33871e0ff2798c44906ad3cbe2fc86829e5b0c3c70a4f2b861e3ca612782ee9e4f17d417647bd8faa1ef278fc0191e3d3b2e2bf8eca9e4b15fc2ad4ec59d8a181a420c8410cc93c8e02281cf020204e2790c021051d3c7e010828a9e030d142fa8f008f2b20643ca4f1d90761d6a784cecf0fe1337e1068cde905b20b442c87f09dbf1cec76f864a8ef70c7c1ab44e1894a1382040c8590ef501fe040800100fd13ce1e3845c89c3155427984e11e113c6e090877d90921df23c4c78910ae1f6a401c84f10053c6612782909e2f17dc2514f158bf217dc3414f1380420ba21f8c3f107a13c461a28ecc9cd71c047354e878a3e3a1a787c4c31e1b08b4785c7f90f3f1f543cf4f0989463c1e2f985f10d053c161038eba9e0711241154f0185e2008406b4eff8086124423b4efd83fe32ea77dc5291df317cc2514ef782a604ca77ac52b03313bce12a82f09d77162475d4ef18e1215aa777c6690cee1bd2776c7010c953b4e0238ed29dd717d47734ee98a3e3a92773c30f12f53b9612782e89dc7093c14547cf90b21f3a737c3eb08b9125e24b84931cdd3b860b5808c9dbf0c7c22183569dbb00846794edb89420bc276cc0471d47093c7514ed78a5606723e8c83b0fa11da63ea87689dab139c2ab4ed3861e02ea768c83b0f3930ce2fa82f118660bb2767c85910113b362fa864a9d9713ac2ab4827904e213c4304ca581b6329400c80d09d8b20c470385429d4b17d42514ea3861e0a2a735c5850ad539a628f87010b0215aa6dcc3450bea25ea377c6990ddd36be0df85429a97040437b4d4380c2)) (q (ReplayFast.packedGroup 6 0x3ccc1db84371c620e928b6c11902b545ae0c583fca2d312543f984bea2cf12d425f8775018945962f48626a2c703a405c51618a3e128a8afc03322bb0c1405045238612093c25085250a4625ec17783311e65456e0de911f224d45662b984baa243162c8904e13808e384a3e0ce8f0ace110438547ab8f561f0286bd0d71c511ea615e87a90b61455e0718207048d455625086248fd714942ab47a98fd61ea28a9c4a10aad45462c08ec2a29f01140ed80baa0f300ac83c514d8a56452e0e78e28a293451c73e9126a28f00a48a2c1bd013d450e89284bca2830764834513f82f2059c1e8513d9fc21d5289dc1c91c55414e31586250d92414a3a2c7450ec544e610380d0a26f07fc122513588b60922899c45b070144c67f087eea25f15d40f584b5225612f23bac7750ff144b60748e1ea2571fbc6f58e62a25307ac06151278aea12f2892c75d0ff103f607e874ca2471c042b6502580524092890c6eb0aa9447e73e809ea23b00a488dc6052233379405051179cfa028288ac5190f8d21961038864a22700c405051119bd61ed2048c01f01210a1e1438134a21f1f74236510d8bd2192a822c5f5208943666f590d8a21703fc1e8510982ea04ca883c00f00f9441636c8628a2071b347995101895e40826fdcdfb04d943fe0128129052543e606e90f8a1fb0ac41bd50f9861643e287dc21101a143e619980b701a6127c01082eaa1ef166c34150cf8a52433a2dac5290a4e16d287ac03b0b5e11c277bc02f08da01ec2678ef69d97147c0ed8ecaa1e713bc85f50f1864a031a877c067090143b6033848f090142ee01e90ba9bef12dc6fb50eb895a074c05a46a387ae1a8a874c51f21ca128c873c5a1090943962ed8484a1c71f843f2877f0eba437e86f811ca1c3156c2ab86990d921a0a86fc00d00f5437628f857f090a19042b3443b8da610ec38550db890e120286cc1e91cc53dfe02a803920f23dfc80c50d78872066a80cc0392031435607390d3863202da3cec79d045143462fc8ffc8b7714bc29685b58b6a16ec34150cf8bf2128a866c1e9018d432e31890c9907a1dca863c05521094316015805520f21d5c3aa878b1bd64212861c1eb1cc5430627390bf891611d285ec30b0175044e089826ea177039c85cc30b016d42de2d79080a16b15fc2aa4e3389561892070c06101c137ce02184a71c6611d42da90471be63ff2859c7610409426628f84ab0afe155c27484db213142c634b85c4a15f147c70050ad87ca0e9a81cc24f207142ae28f90a98afe155a67ac33d19e9429e108821307a137ce29784a281c303846f950a583a2428e080819aa1431d5c3b08ec6a13f09e4012509d8b16155212dc25b0e8140960da902520f1426e034806b07a1146e28d851d09b21ff43e55099a0aa128a84bc4a71fdd42560268fc9894e3f22849c51903d63f7c0c2509180420a42847cf071be942360ba816507a1422e0f480c290af074442b50898082023404882c901e1421e03883d0a10b07ac24bc4970185420e0618ded013d42062ef86049efb093c7be507f9ca60a2a83ec5e91be941ee02a807aa0af415c04f507982ae01ea83bc5f51be941d617582ef053e41ce21b834aa0d712bc835507180920c4c749506f807a039405a506d895e0c6c02380baa0d70c4c05d5069895e03a418c80b8a0cf39847c750658efe1d92831c2f70141418619782eaa0bf040409882730049417609886a10265350e1038d42a0b713ac09a50598142415e730846ea0ab17b4829c5eb0d0541062559040a0a304c409986a10749413e31384a30db2145c2a2504d8d3e0ea2825c28b051e16f41d3504983d21bda09dc13b04d1411e2f685eb1ff941161a282f0a087129c25150418c4a18a4375865ca07f14bc1fd819aa07b0ac403e503b861a18927a0c4a70b7e3d027b3cf67074d04ee1ca81358276006c09a503986220a3a81bc5230a4a3cca81ac2f7056e32347a18ec8a0670c7c818c5ef061a0baa817c6e50d0540b62968682a0570d1471850298dda1484251502783fa3ea27eec1a91fb940967a1809ea047070c26b88209edf013c2df8f6ea0430c4c05b501788ee11d480b84a2a03f135c08e4fe780863f9a162c2c5011540763738682a037129c24685bf1c65406626b846ca02f14a42da8ffca02b0f8c1d3501381d2404618c8e14a01f07a42218246a01b1b64310500b809e16fc23d481d8b36176a3e4c5b1103a1f22804c7270de11dde4148776a00f034403483d0a00b13bc23d50038bd219443124faf896e3eba800c48b1bbd3ffe1998e309ffb137427686829ff714640c44ff98b9218a27fbc769013d3fd6131846e9fe710dc7994ff1894e16ec314869908f53fbe02184ef1ed13fb634c86f09fa73f4c7f24feb808a04e27f4c047062a02ca7dbc0391f6d3f9e246806701193f9607c81ad03093f8e36a83fc829f0f440a6c14d029e00927f0cdeb01853f7e3c7877101853f7607c81849fb71a7427b4fd98db6182a7ebc0e906163f4400e80b29fab17f42a24fd38f123e3a7e8c30b1e993f3e1258cf29f9b3ccc7794fcb890e3f2627784749f8f175423b84751f8b1a742e24fc3806e09c409085a7099e11ea7e0c06700493efe36d86069bcf3cac4bd831f07ea03146f381889f7b054c08e4fbb82ee024a7dac0471f693ee60748fb09f6f18144178f8e9f6b) (ReplayFast.packedGroup 6 0x38a67608c7c897315346b884a51afe12a460f8f05199646346bb91c309721d7c8dd849d1c5215a28e1d1c30a9a35c42528d7f0952307c7828ccb231a1d843f88d77092613028e1ce2b0a9a35c42528d7f0952307c7828ccb231a1d9470384a7052a360a8e0c5df09661f12782cf050a9a35c42528d7f2382340428c8e2b0952307c04b84a71b0635dc24e83070dc2028c3b28e070a8615cc6c38ebb1b0a177c7594f058a9a35c42528d7f2382340428c8e2b0952307c04b84a71b0635dc24e81e923860c1c37080a30ebe1d946f58de91f12381c0c285df0a8600346c285730186361c7828c7ca38712d41038c7ca383127489d4e2b8a9a35c42548c1f094a35fc24e8e2a9fc301547f0875ea37715346b884a9183e12946bf849d237638ae0cf81c3037e06c47158ccaa37f130c30284870b4e11e26d6c7011b5946ee2a68d71094e360c2548c1f23761fc48dec761060e028a8ddc5711aee130426184b5090e3afc63e454d8a9a35da8dcc2ff0c0d46de42481849c5337a46f581e903fe030c680800d134f06c428c81848c0307a4123454d8a9a34cc71489a71afe46ac30051b1838646347b9ce090a81269e7b9819f095a307c71491830ec21fc44d34e298a9a34cc25a84b318fa178e6568d848a9b178c665849d0a9a15c42ba85791afe361c2568c1f040a1d843f889a709663b0c6c249a7a35612fa315c7f10fba40622a6c5e3199615346bf81bf0c5601b40338c7d173a12247bf462b8bc6332c26b862b183e12bc6c186e1236e151a315c46721b6408a2a6c54d0bc6332c2568c1f232608122a6ce291a0212d42598c7d1b0a083403680d70676359c3158d7f095612b47b9854d1cd2360c18e82fd0cbe269a315c4b518fa01b47148d01041a034424985e3199600e426b81bf0a82202c40887df0ed240643158489173938a62f18ccb034238a424984b518fa01b48d88d7f09ae15048dbc80b0fbe436c80c51b1893a12b47b9854d183e0b3440f4e298bc6332c71485191afe12b460f82050ec21fc48d584bc9c53178c66581a108ce38a46bf84d70a82381c8d4c7f5098138a607c81a1013612ac2568d83183e081440f875f03d207ac6f487c518fa06242ef83f51e0236122f1d1ab0bc638a47b98d7f23521fc48d851a9a36e361c24e85e31c523dcc6bf91a9096a31f466f8d01092a124c3b08ecf1cea461460f84af008a360c36d85430c0e069c1798d3301b602ca8dbc5e3096636148dac49d235d38a62f184b31b0a127471487f1236235fc0eb854d1a66130c8d9c5791d86361a8d8c49d2352130a8d7c5851d8546a62598d85096a31f42ba85731a663c146c34e29833e1d8476791832352307c69984af095a360c6bf85751e95178e714819f097e1fc43b08ecf2306307c25784ad039e360c6bf8d010bc61b8428c8542a353067c0ea9183183d38a68d58f731afe46a43f887dd2032332c76787610bc611a423391af183e12bc6c184650c0234cc7148d01013614640d387c70a861b6c2fe8d870b0a256a714cf731afe46a43f887dd2032332c3f78deb093a337c7148c7d03d246c2300d1a90fde37ac2f1860103d2081c63e91b1818601548d651af9ee635fc24e9183230a06f4715cd011c5634ca8d6d0ed17393dce2528d711aee3dcc8d5c487091243bc5ce4f73894a35c42568c1f0956360c6bb83071ee5157e25a8e628ab3156424e855ea353178c25e50c5834243128d3c1a305fe028a8c4c7611bd6462404f42d1806a4512046c08d011e0a7c16850d5807a43528d2c01b01693abe75780a4a34714ac0ff8568a3431234877519f81f214648cecf75024210242a24fe58a323f928cdc313233317bc1775197901a15128cac79110214146236880d0a810b160b5803f08a6115c8288f5d01fe0b128c9ce7d09814646014805510be030c764807b085604fc1a78299106d463e0dd8d32858b03ac16251898002030a7b9c03501421d843f887630fbe127423684c3097e133c2b88f731905180624f849d0c0235fc8bf84ad095635c46bb8c1f1b0612f401a87f10ec23ea618380a08c0312748c48d71094e12a46c18d77183e12f404b87f10fde1d84767918d19963ea468085190362027c0518543001218043e2518d8062070c04f5189893a46246808fa9199640643ef87f3231946268c487f1231b12f46bb518b8bfa150a8c4c5190136119c24e87611d9e1f1c8c28c1f095e360c2ef8d851d76361c36d874d8366150a2f1c467093a15d42b98d331b0e12fc3f887ef0ec21e2c3ee8deb2032332c3a68fa91d7634046c2809b0a3246143e28c1f0bbe178a3a6c1e9040e07fc63e8d0101861464000800d08da14ec0c245e3895e360a0f9c02f08ce146404d87f10fde1fcc3ee87c71bd61d6423685e10bc6030c03d807d09aa134440981f103e60f7414c874ca30f3a1423651858362460e01a809e9fab119c01a84d70386027c3af87630eca1f143ef8e071faa11c2863c157034203e408e87791bd637a486342e38032007c29281d30946066c17180baa1ab12bc86a462b98fa036404f8c1e8c47188c24f862a8d970aac2ed42a5804a3ac415283d08d931b2436584a29f9301342458fc8a30300640108292a2ff1294251517d895a07642ab517b88ce12243a351798bea3e0a8bbc6890d6545d62178f32a2e708f4230517180da034a8b7c69b0d9a))) (q (q (ReplayFast.packedGroup 6 0x1a440a284fd21da1ebc24984b509662d645e780dd01c60cec0368b451722035c0f4820d103e2dfa3d7c03923be47fc5a280e9172215e422681b7097a1fe43cf8917045913f627e8bbb010e142a27ecbbb091e14520a2c0a70072119c428869b0dda1a5c27e814501c61efc64d8097038247fc410905700aa1d7c3b1875900f63b2408782b10e8209747b88d78828b1a4434c86ed0afe029c42884fd1a9e47dc039810b0d361a5c374850f1cba11343d7850f036e26fc4e88951072e0e642a489dd13a601cc0858d7910aa0a3405584fb18760514812485587da05ec0a485688f5f0dbc1b9828d1af20e644de898b0eb7098c4bc44fd814e21441a6857f23ee1bb434886d91226356c01c844d036e055c2bc822d1da21e643f0875b01021f3c237846d20f201fc269800d00ae016490a811b072e0af43d387af1c6a215427e917713c5244e053803910a215fc37686990d2203a4071891317c612d402a84bf0fe61d6403d891782a6143a489c0a700721bb48ff87610fe2471465348518d221a642bf84870a151efe0748c3a86d3147c2b340a78d361bb434c8369014d1eae2448055096a1d7c3b18deb0eb20314061807d23de04fc215829907ba38ea1b4cced03ae0da23cdc04908f50da60b7813486bb015425a914300f5099e02c874e814f1bb48fb80a71ab615e46e140a78d221ba434b86990dda1a6c8fb857f0f36154c05386850f56487c1ae8463137627641ea87bf0736095c1338ddb132d0d7634886970d321bb434d91f70afe1e6c3748553014e487c34287ab069a244c904836906ba26ec4ec89d512fa26c41ea885092271a4434b86990dda1a6c8fb857f0f361ba42a48553014e487c34287ab0db2199c489891719da067c73381db03a2247448d891f04ce0d8c8ba82e884cf26ec13389d4923f008c00e8136923b012c7a28292923730846818d7323061d94768822b03d207ac63f83330ad6035c1418f12922f0d344cb898d135226941b1837107aa261c4b988518532099415e88510d65244e0cf8cc11cce076c6a38c1923061d9c3e98913132e108c4d28371051a25cc1328d3492270c0469a804b129d1eae491891d0f56247c49d840f12420dbc48b47ab87ae08e4904836306e20d3448b891b1226098414c87aa814f067c0a980a703a607446608bf5089a08b43cc876123063374723847b199a009c8fd40a79286029a4a7c24f052504ae78c831c814f054c0cf80a703ba399c0958d471862113411687990ec2253c2318d8d05f6265c052831d00523c640428bb2929f067c6a3844d045a1e643b080a3013e0bcc18080291ae62ecc164828c814f029c0ed920d19b9250e0a9819f243e356c11687991da21d843fa9183129e250c23189cf13aa11ac26149439286121c244895521de2d124aac1db01ce2db24a7cce503b630ea4a1c4bd096a250c62b81db17c5250e06e8c468f3715fc34c879b109b147c2ab47bf8f7e213249dc44d2441213642691768f371ba434b86990dda1a6c8fb857f244612944aa879b1a8e369490b844d0af2250c4a7846324120dc4146893b125e09846b9479b8dd21a5c34c86ed0d3647dc2bf86912446255425681530d0a05cc07a834d12b2356c90d87990f361d843ac9183168a30ec8f78579091201644ad895d00fd486e2268153044e07a441f495d92ba250c1eb82650f570af43d5839a92b303b44ac8c19035e337c67c4959834a06ec66f8c0892ab12942568cc1243633945fa8cdd010e15e40dd895512b611ac4ac521b998211342568ce501ea2fd42bc81bb1286253c904837112760a3490d892ea44704d46765221889634fa90fc44d1ab539fe73f809ea43b1fc4261521b84c2333290cc055096a398c3b591eea42f06ec0d28c311e463442230c3eb08c1485613182650845484e2458472a423122425e509180324242907c4b3097d39761f58e5d08c1392e725839aa41b129423d520b8b1a45f2904c36d08c5481e0f58182a40b012c09b80230521480e021847aa40312d425e51ff8382027a8fec30f016d47ee18080a4a3f3129423951f78dda1ba46eb51f5895a076405c51f398fa323c2d78ca6a3a33e4c723c04f08f5267618b9164932b015489e807c93270e341c98e46932303e401891d1031126264c4899d13220ffc4ca49899312264c204898a9313100c208898882970a0c32541478296051c01251f19eba00928f7c489005e01ea8f6c035014147ae25a80c49a77015469d80c4a3d3286c2448aeaa3cf291c02a8a089fd70e341c98feaa3cb0cfc1a183d0a3c7170c18885c8a3c31fbc25f51df8ec21fc425f51dd8c9e45928edd16b22ea091a8ecc39904dd475e355850ea0af00d482b51d58fbe11ba8e9c5d5090947463c787650149473e35786ad0c99473617d83011ad1472e60f85af188d206640c8c548183015406051c9887a10e4679485d89d2148240ac85d1029471e25a80c6a38b12d425f51c39d0a12fa8dec4bf0072461a8ddcb6b19b6122467146a38942127432786208d131a243514e6d806a39b4236510b894238ae35786ad0c8d38a601689eb80aa01f24e5c04b02611d1e2338746938f27ac4e58409138d1536025813502660e3488544b98a9a35c42528d771afe12e469985751c561fc426084b51c513c1626791be9c5715346b88e2b094e360c25491bd183d12e62a68d710972) (ReplayFast.packedGroup 6 0xb561f482d486e3038c55585ef06660bac12a802105da3ffc1c2846906e20de448585c90cce1a7c06b81bb22d6251a485c3850c461b3491180d7037645ac4a289371252098c560437181c617bc19982eb04a6095400e802100460bb47ff926f070a11a404e837105aa0f8c1f6890b0b921a5c34e8627026e12ac0f381bb126e250420a894892170e1401a86250c4612ac36680d7037645ac0f4809f1282242c0988765044a3b4450c8b0f1bde29d2937c9f901c2294a936c9f914a549ae73e8f0e9bf700ec6fd499b860e266a842c1a12109424e0d390929fa700e47e9505f8096417a7c5c09b1f153e2604d8f88909f12d442749bf836226fa171c4ad05c526460d489909d67025c75952538056494a756c02d1d5927560d389d4a3ff00e48ff50c78056431a8b9c3e122e5453e0378150a047119c8114f8f80723e3a879c52709993b2e2568ecaa0c701348794f9183fe3e427bac1ad1ee93d567aa846e9d1312b48a7495b8bde256a053c049014d1e6e254879a920f1a6c7444905806a418a474c90511d21c74483525ba4b612fa7b3cf67051949a629284a2a4b73a1423749f9a4b627e454985251c0127e60d7846701321d1402a89f9215e43b450a525b93f22c3a831d06305ee1d9c3d2925aa49b0bec92652678d3e170a931c2f31e9927e6931806713f21202931c4670132071c93387449ccb06c48c28e6524c527e60e389f8a4cf015450c49f9890e119c04c848f0e8a460c78d80550ebe1d8450689f91bd21fc425a912724c6280c89d89fea4cb00fc0b58f96a4c70e2c1c38ffa8e8b0e2c1c480350e8a460a3ffc7ff0c8d486e020921a94a3166c52852618b06155a78dc03507160e148c684d71e35419e01a90672319497e2b984c0a4bb1b64305525b87120e14019826e9e37070c78d8762a4b3119c4105257896a119c04c838b07120154244802f097e1d243fc52558952384a749c0491d25494e1c5838524a3055c08d4d4b83a2352a927c04f21813ab61c483851d5949361c383850376112420e462b8c56449a925c2f9216d3e7e28f90b49dc300fc7704f3782d63cda730ce611f3d49267878e7d2285491e0299130a48b00f418580e70165490e7a1807e9ec301547b0524180f648fe2158299027e20da719c5ef1c653bde0e88ef6a47b472410a523b8a3e15fc2518e8f0ace155486e82131c2148e60e781011ded44162a190df8bba441274fc31b0c512e2606e8b888f0315d4244802f09ae055c0dc8e9f0eba1e0486f5237839e337a136c00f04d948d623f8f650ad943462518f1721a143f618f90fca467169c2395005809a401289dc52b227548c61898e14a45f17bc175512b82ae2422805c4a720153da60218f68a18312948604fe3896a44ac89347eb895a1faa0c9c1931fc537ee6fd846ea45b40640ad522b8092139c0535229896a449a913c5171d490936038824ca44b03a470d5179866a45e2911c3e124431a6c1d2521f8292085290dc2c9051d485e35e86fca41b12d47f0cfe11d8d457601a915d1cc243d26f1cde304dd47e637289ba937f14644df8e65014547de85987f0a14300a402a90a100f92676328899ca2ef169c82b475380b601743a9414187ce0e9a07dc14101f545d61f38695074945b6052842122b31f443b240fb827e03ec24980c2a2ab0d6c70580a2a223031c8888356a28706f4051512186aa0f641ab50f983a602ea843c03320c53fde1798db89f2b29442414f73850615b207dc0fb027e0612133c05704cd3dc60e78e1c9e8b0bd44a14f29863e3baa790cfaf064a3c4e88883549e1f15d42604f0d82ae3c326f7c1b91bdd397e89284c2994b081c65243a387ca0e8a723c3f905d1379e24f82ee9bb70fd47954d69896615cc36f91591a6b3c242a14955861625520f6c05b03da030a681d13d00f533060a98242993700647904c318042171c2414c2180823df25d9c0670905278e1cc88d893b312d402a84bf224a01f24eac51903d6061a4e9c761231907ee08281fb032d27461878de6939f06fc78149bf836206124dece0901450e0616480eb070126ee2de85b70d0526c68c9918c9353081c06b84850ada0c7c2e789a58df218d24cfc49d22a9266e37085df1d5d265e25990191d0a45624c6c38708521f324c3c29b12fb16542e9497983de398a4b9c06d0baa120a4aec4b30981256e1888f2892b3177c2f387c890c3218437e495581ba0ccc4aa80b70032034a4aac333093e3e5487c494388920d6a49dc519034e0612491c02f091211b2490c03508d9246e02a919104c63b22306c4ab094218342ae491785fe0282489c2ff1905215689f824690a31f8c74a86028cd319a427b484d837a1efe2a18ff710211d6e06d8715840e2112151c28f05260a8c72f46fb9ee6028a32dc51f0c7312ac89044fd87aa45b20b4c6bd0df505160379086814f12a423a4087828a47dc376893b0dd2051442886910d2e1a64376869b23ee15fc053846302d2142c04380f5095a213425685490156265c4cd89990e2a196c31c899e82d31d6c179815302160bd40b484fd051a34d40db87bf1af11fae0e987ea82d30eec1e5816905ae0a346c147bf8af23c3a3adc10b0eb602141f684fd0f5f0f2c16b475b85e60a346b483990eb626f227ec08507da05ea0a2c6ed0d321a5c0a28db1091647e20a2c851014e15fc8fb86ed0d32)) (q (ReplayFast.packedGroup 6 0x8861108932a4e7133c90249cfa4e6273a945c6e90aa9000e0018b8e9747026c945400380062f248b48ba30fe24a747678e7516c63b2c5cd857525212e8e90784c31d2e2e842b885791736147c7618ba2a53b00e48b487f11cea1f742369019099e2e6c25692931742177c17e90b50c0d4a4e2568ee88007000c7a39293241e2f2a528c06d14a2121294dc2fd25331b8494bc5df0c0d4a4e3fb87bb0fe239d417e89431e620ac418f92930c0a169c75b529585623ade023830f1d6d4a4e2ee8ee6a16b147c36c90b4a5230bf43708f9b837e3e6a947c4ad03b61572001c04708ce3d1c5e784b3241e1fc43c592910006001401c8b6d061e093c7448bc3251e12642ee8f2b07ea01b4012810116fe069c0c45291a41e1fdc3dd87f10fba12cc023846708de169c224830f049e0a3c158835925220c7c5b68ee71d12177424f8bc31da64a3c0e7809b16fd4a4680c90fb1785437686e9160821f043c3a0528f8f8e145c28c8b7f041a452a851c1cf21454a366148c1707624a34623928f063e312490787f70f763cc2947c345251b43b493bc0f522e105c60b89276a51714648e052898fc64a1e74a860aa50b16bc69952758b5e49d2941c10500494a061c68391052149fe2d78d66a4fb001449d527b871a0e44336867f0b860a42161c2cb05860f4215fc74f0f4e0afa93cc14907a149de1ce89ca9e630bf47984163804a03fc67a415182c603fc0a851699c0a00ec2d782f90fbe45a47aa52758bbe3d52813c0410596409a939c3571f4b07a47d2526d80460a2a781c1a51e054936109924b8692216280fc1a7005e055c07c901ea3ef0bf479d4f3d841a3cf40ce516d88d615128b5cd77249637128acc22d1012151a7e7c3f51f9d445e00981208def052408286f6a1f312b487c50fb895a15fc023830f1da602dc41f830f049e032c77382e90bf245aa852c09b0a323c3c84fd1c10fdd40f67878f890fdd40ee0e9902d8a4a1572813c39d05153fce74a86089e370d6c73a87b69d5b04040e781329d0b14ac8fb4e658b5e0be43024a51861e011c1278db90546166c5288e618b861a7c1454e338866117242ec55b10ba1562704c525214930562bb8ae5889a08aa569c06100823ac2566c289213d2aa61c6839105252a8e163839d05192a76029903d19352a4e03691711bba1212543c1e723ee078a540c035036229c470480a494eb01a487d4a718a3206c42a14a69893a12843134a658d5e297e036848494a706bc0e38d208c1b12ac311860d0c5127e60d781c116bd243e80c87891fc91fee6bf84d719951ec673090188f5b00d43c9d117097d1d465ca857317191d162f7903a8423158c287416580d2084407f816502a1198e6aa81c3197d198635784848843195419d85e91dd90ec62438ebe875f055c83c800d02350eb62f7833305d90eae2a18547092611ac25e438587260e3c0cd4371896633ba06fc9f914a642bc06f41f58bba1f1206fc1f506e22c3c02f8311070a037c52f438580be0c445878f1b05e600d405087670f4a350c50c8ead227629921b8c1f500be0bcc01a842083eb2b4c186805f80be49b20afc0a522b210720aec24f0659017e57e87ad042e05742d3837113f2198c1d883ab07160ebc1d6866107120e1401a8467012e2b4c3a2848905f602843af87630e821df43ef875100be11c43c987830ff6057c0fa87b1152614c40d7811b09b107d610b817d03fa07d44b2890f0d3e05bc85649058a5e40b23d8ca931cca2c3a3d6c371006a2b4c17d842181421d9c3e984208e8b00d423787e50ed21d0e17d80a088434934555415da15e0572196c2ef1fe60baa0fcc29322de18a20aec15d06e207e45878e6515263c6c53a9027093a128431486d914e107e6543913b14d105761b881f902ba2b3455182d122b249320aec37103f2399421089f902ba2a7455487670fa60cb49268a80865b108455487610fe200d4233809707120e2c3af874100a61d9470387670f760dc454e874513f2337c0cf832d0a72436c410432d87620eac1d783ad0982130c24984b3091215043a8874308d61ec43d68905065a0afc17d835495a315d44e74aa9806a028420d809e953b2a7436f82d115ca1d8432787f115c212cc7874a8f9d0a130a52fce651e36297a541c023032929a65348f1b15a1037e06f8e6515060bdc84387670f4a3ab46a189fe81bf0e2c1c48385006a119c04b8abd05ee421c3b3875f0f4a1d04756826900a6285415880df18292a1e5438e6515a1298e24e84a10c511d1678d8467012e298c16881bd0ec21d143f8805321b63a5a210c37113f2267c31186d91c6610840fc815d14e22b32210c4211cca3c6c5478a71870e0e1401a8a70951f2a1c8138a6882bb0e1c1c2803503f2057454e8a7185f6071c8b64421870e0e1401a8ad105f602843b387d3084207040d78a71204e2a3a0fcc03515a22aa417d924d22b202820aec2d1037a15d40ae87650912452470384930a85057678d8e6507620eac1d783ad08ce025c16881bd0aea1d943a28ed10ea2017c3c9878303f20574114437186e249b2938d193013d49be10380d4a3ef04040ce5007a3ee130a1d2c69f0749251633386770b910806100900686e33e141b8865124de00d40718aab0376027c3b087f116462bf425984bf091228621b8c5ef06660bac1298fff24de0dc4485c37b06fa) (ReplayFast.packedGroup 6 0xd405087630fbe11a432988c1090e12248f48a1f173a43d42c884cf066a17d4324864b0bb21c0c89f850c918300d442ac0a1084b1d843f891c486e70c1c1b943db806a12d48e292570fe21fdc3f787f30fba20f46f5875908de46442ff902d164d0dce961917904ae00d425a845b042e0d3404b846908ce02843b3875f0ec23a5441e8deb0fe22c8c243848923d22f2c50c8a1d0bbe420494b91c112ba16442d3846b0db214cc5e0830907b610941b98c9b090110961848a1f118e38bc46284e9084a0c7c1bb82c7074e141e20888c2884b2304063832f066207a442a43db8e1a1cfc39d89991342141c37c8919134618cc1ed8143064e1092591c0a10ec61d643af8deb096a4ac45918bcb164e015442f80c3248201f2961d2c525864b1e3ec8c7ca58b45e418392c0a58712245ab52c1806a2d5c65492bf89124ac28c3c9050339209636188249c5b461c25f416b82d638b24cdc1c713354af6179803525760c7c1bc82b113b14aee02a9166a21f133c8874fa38bba3e8c42f52b783d20c7c0604837827e10ac1938836a56b0c7c18483789cb313a472c5273837a3cd636d8f34a05b1a94353862e9e5f07448164ef385e23bcc797511b8bbe446a490c03508de24842d39272a56712cc8e152b189661e4a09dc00f0275490e2678583255d473615b9243210d45ae18f8e0ea0bf12cc6c24f1983a2337a750c12720bd293e15883950519146e28c851a8007293c6c88003006a473448b87671d2a4adc2ef91b90db20bfc84085a70c5a3a843dd92b300da293c8b58ce300964ad418f8355056247dc1278f191b76009409492b09d43000c8e682ff149e3a8495952b98b221cea750c3b11d421ec46dd52b7949e371465692b2a56b01b493f52b3a1da293c0018035013a03d48b8831f1b86245c3b387bb1e623532958c58d09d61562957c1d70ab14aa60b7858d03ae15641219223026933ee0b784eb19f5043e087807aa54f0e3409b529f8b5e35da891c585224547365278dc2902b14940ce46fd841a0ff22bdc6fd102a15ea706ce0d122d293e1d88a4e9b7312cc91b4a51a1da2f22527c003149e29446cd8db9060e2d943d64db98fb236e49544ff789661eb2528c00321da293c04e80f510b62d940018a4f1b360c1c3d64a4f80063fdc01a89170ec21fc426182ff1cda12fc48985390ae2483c5278a51040e20fc6e74a518ae201b45284a4f80063fdc01a89170ec21fc426182ff1cda12fc48985390db215c490787670f7643b404e80f510b645c418f835708861c7c8b88845087a29940368a751b9e12141b48659164a3764155873f149e0f427fbc003254e3fdc94f91cd25513fde95380031fee4a7e17d929ea55b33b40d48d24a55717e4175529f806a4a7a695c5911a553fde7fb92a980da00d405087610fe2130c2b88a51840e294493f52a7800600d495382fb253f02843b087f1253d4a9e8768003013a03d442d4db985e636e46b34743a41e1fc43b08742a52b15e42614fd3871e0e446794ef18a323f4a63ac5830a3e3bc2001c00318ea036c422820700054a360ea8130a4ff081c06b4c7598ea30e28cacf55232a3f9291bc5df0c61441e2678922a1d30754059480da03220347aa50e380da3ac27aac51909ae06b42a04f3b873a04d263ac0030eb631d26fdc46511f13676356856c9ad70bf4370860a9acb036c7534c75876231d26a9c573098533ee0eb813298eb01b40018cfb096631d46244d2b840e448a67dccfb00051d36370874c99f712fc3fb883d18ea31242c389a892b317944ac4a51890a19142b642a38862117a001c3b121da000c1518a511b21330e2258d529757040452e4ba7836e0472528cbb91b8629446bb802f1c0a16bc17c82b70fca37ec3ae9106972f00bc0ab901909ae06e48714b8789be48ea151cc39000743b41d8928d000649fc1518b6589663672151c003252a49fc1518b651a56470c7024b6596ca119c5c384bf0fe21f7470289231ad6359426b90a5198648dc67d4b87897e2d943f887dd1246133c87442a380064a5493f90fb16ca12fc01780470fe239d43ee846f0b4e36742ef806d05460bcc79d8d9696eb10243034b65970e2eac5b28ba70bbe2dd487d8b9696eb00ec2d783031ea92d9625984670aea12ec3f887ef0fba2e8c80c8b75246e2d92952c7f11d2d49fe952929500063d1c69e806d005e4a9c93f846f0fbe1fcc74b8d96a54b000c5d450e9895a3b2c87452958006366a666c5d90909000e5288ccd22d2000c699523b820643ca666c0031ab51f362d392948007000c5288ccd247645a43e68e971afd1f363f887cd0aea4a3e7678e7525211f368b48d7e8ccb1f342638664a47748ec74b8dcca4771fdc3dd8d831e8b0adc7a24ccd94a2333491d920f22d201b425692a89d533a2494782f31d5148ee5288ccd0fe239d43ee80031246133c8b4806d095a4a9495486d90c5a177c30382f31d1243a628f806d0afe48ec8748369107e15541e583b90e4e05ec10852a9a1ba3612952c4ad1f3d33365288003199a12b49078ee91ba9333601787f10fe61e843ee87591246133c9528ccd056e01fc03e8153001e33b474481db05e604ea666cecb19994a963f9875902ae4a9403f52a7895a4372952c2b71b0529462348a50a547127c77352a184a21692151c4850b8e0a8a94fd20f1ba94a760ab929500fd)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0e387dd1a4a37346a585f903d244f294fc6df0a8d45de8bb8b2a9a3f068c68f528788de169c3a2526f9aae06c467c523583d624ea212c425013d2a3e547846ea437415c04f90a10ec2098c8c851f18af22f1a8bdc6e30d05455e3ed87e51bd61d747fb49219bd6248288dc4ab0e8944662908e00a1fb19449078ca89fef27ac87e885e9e2337ac42f4f078b4e2caa338c3090592010473e8b2b049e0a2c813869f0b8619c433b859d065a0bac080833123e13bde87683ae9d9310d43254ea187264a9a73ec38d07220a2a6dfc20d01a1248618f80c68e8f48a473e82d08bf3040477b4439866a33ca1d7cff717723fdc04980351a9a1f646bb83070e8e02842d387630eb21df44908c990612093c1998a9d1f060ba478885f908722bf467181b502ae0eba57ec24f0612012c87f8f7d052600947508f329243024c6a6803501421d8c3ef87590ece1f4c73684cf0e8e169c3ec8d7715fa2c0c5808aff069a027402a89b51f7640947648dc502a6338c1589205170e24841ca83a11e0e06ec6df8dc70ca61c042c286470c963b0c1b482ab067214ac0f1854c9fef3fdc88c8307006a4ac48bc8bcaa2333fdc3ec8b9c9fef446c1839119006a02843b1875922f6169c7fb809322f20c241278f831aba0ba42fc821d24361bf4788511b860e44647fb831f257645e4199921aa23300d405087610fe23fdc8bd87d9012636149429295216f361c7d1c6531d9b1c04527421d81421d843f8875f1bd612d47dd8e63043a4802527c3351d990ebe03f8a4f075d3c461848333153a035a770c33310b124861ce81751241372e25a87f10fde1fcc3b08deb0eb23b1c731821920f536fe36e8c9d889a108a591c52b0b0a15a2369c33b19e63c4436983fc91f30e3c1c882f0866f038c8b8420181c649bc19b8587040e367489c806b227e080422b9156906736e441e87f7241d024e7c380928a6f16bc30241819646182a049c83322f2024c94f83070302371c591911881270c1c01a80a10ece3a542fd846908ca14dc2448487030246b42d78c9d01d605dc464809306d623e264ed119179920ce64e8dc5106614dc2438373193a2ee42ef8c9d10660c1c29b8181006a32646e38fa3216e1b6c2c68dba993b20cc29b8487091232741b98bca993b0c1c01a911b0b4e14dc2448833060e060401a8b2b179a02843b38e9517a71b7494b4833830214dc18388330bf600d42348c9d1b0a16bc5e980eb0cae37ea5e9cbd301421b749438766993b0c1c01a8c9d0b5e446a64ec5df0a6e060418380351b0e3b8491a8cca9067121c01a8467091220cc6e58d7b193a1b742d78b2300aa323430487670ebe1d8c3b2849509321e946f5877d0fbe381c06190f503d2133c95a816f255236fc0e385430ae2143295ac09719ce4ad41cc827104de01dc009825a9067122401a85df106616bc59186049067177c4198d7ca4bb1a7c85650599c0e1512770c4871aee12245ce806701d63b82610cba310552cae1648c208a6f0c1c5958537030200d48bc92c120b221546e3925d1b894b066558c5524ba32a290dd2c11939416642a8ce29cf701ec04f4cfb943e286c1e84b2d828a1212595c53703020c1c67d91790e8e095c1a680350b4e39ec6ec8b2b165a26d45e682c920b23cda73dc5a70dba39ea79bc0eb1e6d39ee025824f061200d4147921b05624b0c73d8bcaa58700d442a9297106a1da46468bb899f70c1c29b8181195633ec95ed179195133ee02580350bbe266c4638c9f19f6318a95ac1c119cd4abe0e38ce89a070704671491980aa340a29bd2c70a6e24622ffc1c7178114de01a809708ce12d43ec84b910aa47143f887ef0ec21f7404f846f08da067c2ff84cf0f8a145c29b92611afd427e84f920e92371f743f787f308de37ac3ac891aa3231d5c3b69190a51315c49004ceb8382071c675525d8bbe48d2920c5af2512381291ac6dd03823aba67dc10119f546ee1ce8144a23b16bc88cc6dd0c1541661848c9a9f7732347a1907a9f47323464187670ebe3a546f58fa30c0d26d603d8c8c918f1b740d78eae906f169c82c4181a1da06021b9c0eb05923eea0e6c6ab0d5a1cf20c0c373118e20dc0c0865317724a7c6bb8dc5060a177c88e41819232116c5dc8591253e121c01a846900aa35dc1828c8d0ece1d7c3b18e950fbe11c426781811b763e3c8dd816f0a1906062678deb1aee0c142c8929f0bf611a4232809708ce44646e285df096e18243e280c30db21cfc39d8559255e45d40e68ce31a2e0a0c1cc81811369446657f8b030b224a7c92e8a1c92331f646bb4837918e0dcc48c8bb9106e16443298dc50bbe0c1c85bcdc5096e01542438c8d0ece1d7c41e8deb164f030c0f49234906f194c12b834d006a2bf45dc8b011b8a3ea403dc4b700aa1d7c3b18deb0eb2030c062883700f52466463837312312c8e01a9118943b1cfc39d86b90e0626820a4c149049126860a2848092330c1c22d8919090e2ee4646875f1bd645e46e284b710be0c7c1848f8306f217dc16085db08fd266642f84b71b89246622d80351772323402a875f0ec637ac3ac807d056245e46e284b7256a03120a4c1490489231e1b98c9887b709341e8437388b64b0c1b988c7060a2e7424483db0ca64af2463c373006a4b0c1a680a10ece3a54463891909122f2c85b8b9c923300d43ec8b22918f) (ReplayFast.packedGroup 6 0xea25fdc0431d610eb618683ac962b00cc8fd4b018caa1d1257ec579098129f601b81b70732046a53cc1c10732378c05249b5905a42024d1c6f90acd267e53e8a7b07a126669598e0492f300ec93a491b866640c2460c0411cf921260d28c16906f2fec0db8be88f6306f468f47a988b6163c124475d835e071c6594749834606d465b4263806a1d843ee809f08de11b40cf82628ce312ac855460d8fee20f431745ff89d618e22fcc5c90d3e1a7448f4599803a40c2271c1bd19c1104e8c980a08703071c0dd8c6c86cb138c0818132866306bc0dd8cf88553015483c42a5889a107a0fdc33102b1058626d84cc82b30b1c16083d0822f0cc4723411183d6212449d410d8376071c6ab405f80be04440ac810d022e1ec44608dba822f2304671410d82b20584088810d00be045c0fd90231b7507ee67181179dee0d340fd9023022e2f048118301038245dc6bf41178382045a0fdc0df19d21d1c65f81fb05524abc82b83010b4e2cac25c41fb94f212d45b592af03f50566088805f02b1058602f8111021a194432a82a502c247143f8876123fe00d43b092af013d0a9662a8c9f193232a44cb8caa82c336ec8118ce282b331548118c9e82230564088810d00be05841c0911b0b4e415c12cc1c1037632fa0b0c381095619540b082a51a9a371c0da820520ae1d9c2d387d306ca17bc1868b2b0c5235dc36c825886cb0c041b2438182c203ac25580350702028473687630fbe11bc0bb85a70bde0c34595862910f21bb408c83a911850e060b082a51a06415c18085a706cb2cac6bb42a5a38a0a943f842a985e60c0466585ef059201041c0824f20fe189a0b0c03519c621548e287f10fba11bc2d383011656332a0acc05f021a044477b834d02c22ee467181591a06045a0b0c4b501be00d442a91c50fe20584152c76123fd05865b58a7902c1098e2d384cf0c19044664c805f18aa043425591ff03821662086c05f1dee329c77b8dc31dee33b41a6810d1792230477b81c10602415c7838d82821b33b48118dcd096a2c7c58d80351182058408b82f324224ab408685710a4a044212cc3991939087615282a907a1056601a8467014239b43b191d50d1a02843b187590ebe025c0ac4117806a119c08b41fb806a486a0b0c03512361fc20accfbb00aa27ac1ee810f02ab09740fd4117a0ae208404f87630eb21d7c346809700aa428483d810f04c60552088c11108d9043602a803508ce025c3f287dd0eba464483d89eb04b204343a4411180aa067c01a8467012e133c08b81110aae41ec69d849f0eae0c7c00b824b05d505560ac81fa80bf43b402f40fb9ec60cb202fc05f006a20dc1b2805f01f623045dc40fb8216017c10e83650826055401a80a10ec61d643af8deb013a23046dd80fb01da27ac158830d1fee0dec25b83351b8903ee460803501421d8c3ac875f1bd63eec4f583dd0fbe37a410b913b1a2e06c407d922d0f0638d427f85f882ab00d405087630fbe11bc3ac875f1bd639b406f8467012e0d3432888551b8a2ee45808dbb096e26d47dd805513d613440b082b9056609740aa80fd0e81104e209821d09560d9402f8745006a02843b187df08de1d643af8deb0ece1f4c25580df069a194442a8dc50bde0c345dc8b011a9a12dc4da86291f7627ac73186d90436086490a441389d6104c10e416187ba015442f80c3053205822fcc30d1345166682b87610b4e1fc487e8744884b0c34313436580be00d464c80a10ec21fc41b28c6f084a3a5c64f442580be00d405087610fe2087487e87630fbe11bc2d3911a86cb087464c805f006a02843b087f121fa1d8c3ef846f0b4e1d947038a5714aa109464f8b872276318c0d8836519560c3431186e30dce1a0c12a854b8bde0cb2212ce6d099e104e255851f03ae49821b2c5730dbe0eaa14bc5870a19087602f8ef7043a23046e1421d9dee329a0fdc2970b321ea20b5cc8d006a08743d540fda18625e407e4161827e10ac71d405f8bf205ac02f917705e606ec0e3804b059239f459585bd0b6e058455891191aa905860338f3680bf05840b585f90602017c0dd81fa80bf012c179805f20ae169c5518aa906ca188c025895b1c623df4366833105622bf48508a1f02890d9601a809f0ec21fc41a68651238a2ee45808e7b1b8907ee0b0816b0bf20bcc01a809d0836104c0e3836503f603b46a68b8f1aaa12d42559157250d07ee0cf803512b638c48bc838f063e07ec2d385bd0b6e11bc3ed8deb084a26645dc4425896a217c50f91190bfd07ee7188331065e256c1c7824f00960a4c3a2899f0c4645bc255810103f62c547c04365809638c41b0836706ca3df430788e682c32d5c64c816b22f232a42fc8e31049e012c17984b302c231bc0dd914920ae327c2d384ab051e0d843a241618bf205ac7188331065e093c4ad8a5714aa012c179846702c210944109057099e169c48e8f97051e45bc1b08622884b295c52a819f035e071c6318c9f020214940fd8f8082d717e41808c7d0ce22e740b582c51aed05ae18081bb02d634ca162c035084905ae075830115862b1c0cf841b082606bc0e382c51a0235fc0b588e70a964992338c3011aee0c0456282f300be12d48c887611d8e06ec0d78d33227634022fcc3011dee00d4234834d16362c7c6538d8322f2012c3388dd5179212dc02a8e7b2322)) (q (ReplayFast.packedGroup 6 0x1f5c45188cf944a0adc56548a3830a112417983b507820d3416787d7114603cc467832513ee0adc52348a380da228a8c4c8a307220e3c70a910785d203240794971915a0614556834d077e0ed422e8391071e0bc418f82ef05e63cac4518053069a0f041da8449124a0b3c3eb897115923cc43da8deb00da47ac523497188920e441c782f1063e014c15b8a211e621edc3da8e751bd625c48f589f692e30e3c1c882ef05e60bc41c683450192289487e9080915b0e441c7919a8faf0e3c1c689710fae02ac45650fd915a099446a4f2d8b8a377a74cc0f31e592bd6024831b250d264e24c8544924319fc3368391071a0c5402392550b860a4a0c2cad521fa2ab495a8184914701247584185830a29521b6c4ef014d061625a836d132607ac0d1920d030a228c243892115ea08148c1809f13f6282c00080051d32424c50b492185e60e441c788c100ce24841748bfb063e2adc0638ded230524861798391071e00cc04f875f12420ba2451c36d132607ac0d1920d077e0f0c0be8215013a017c87680ed1416122c4514edb8fe246243f74185877e0f0c4c9817d042a0db40d181eb096a028c3af87611bd637a43f880c3001a061428b8edb097a15c42b44edb86da264c0d180a3096a07ac3af8deb01863b5e02990da95eb264c0f5836d03461d7c6f484b51bd6030c00681850a2e014c3b087f1077e0f0c0be8215013a03b486d84b5097a017c451848b15e9291625a92a7033e028c3af87611bd61fc406181e9102a3c3c93a4993952a43b41b692a7033e434c1c78393241a07a476b4815871e0e4c40a48a1871e0e4c76b8a9886db28ec492836c8eab0c54460436d932637ac4508755096a0db450b91071cc50db63aa8a3b11420db44c984b507220e4c52281cf1db6014c02a89fb1442009402480470162282c4c78a089db737ac1c8838f0726030c06281e9063e3b6c0ce4a458eaa28ec450836d1402291454491d9090e029c27781e0a3b312a4500805524521fcc3ac907920c629821b6d2a7152228041b68a89148b1e042448a4486db2a4454c867b0cda0e3c1c68e251d260db437a86e1037e25344a483ff12a5264e45087ef255a2c4249dc03723b1228651d83bf0786429410a889d8a3e15fc2b44755913a28ec1df83c302fa08540f584b5114203e43aa893b0f1e1fd47874755896a1d546f590c3142e249601e8fc08eab068408581eb02fa1d544928a1701ce0784440492580aa055c86290c723de121c26780a715cd22860f5867b0cda0e3c1c6899301ce228444f86f512494ab625a8f0e9327264c539896b13f5264e0f584b5008a264c50b8575034e14649568797100e08a42a08153099e3a824c9cb1112d712d40f58e6312d337ac3f78f0e924b1024452489d877e0f0c0be8215113a24924b3c045132522760f5889d07220e3c1c6830b05d20d8c1b3896712d6103c4b4489d871e0e34450889f080a0c2c44e4925877e0f0c0be8215034a29040f5817d096a19fc33683930872290c95d90c3018627cc0298841007e2fec51785cb03ba28cc2d78924a57737ac95d87ef12b910e61c8838f08714aee2b8883ea56b49ac56a52ad9bd637a408852a983d20e3c1c98ed714514a9e2958384a50f0e441c685bf0525441e0f49274948b15d40178a4514c248a41ae80450fe2054c3ee91071d4149d61c783931dae2a424c7c5fb0cfe19b41c6825707320c0c2d785cb131d264e0ed899293c71b844f1526b87220e3c1869198a4cb0c7c67952618912017a460c2c9118137966f28608a43713bc75052158db2150a8c8cef7147543f687e8ad495eb19fc1e085710af22bd476190e4a1fb0e3c1c890fd232147562558dfea32301b433f83c121c945de208822ca2df0cec2f486510c9143f619d8cf2a1a70f041df83b5078633ea73fc0311cfd3f061c883931f8142960e9860c807f0e441c9803f1f813cf62958f3ca07b01845fd494b92a610244a54fa580ce2fea5d7c05300492dde18788c490e70e3c1c68889110e0ffc445460d8a4a0e121d7cb77075e183489e806d090a173c603887318812dde03683af18d23e94306913d00da03842408487090a3bdc2e78b77175e21ce2ba88729f4b12cc87e8de31b52183603685df096612042bf8487090a0da425f85cf0df21832439c1a70966177c81e90a51f4a07a410d884510b2434c1b18872a07b069c81e5157801600448e04de389123bda3cec79d00fd0b060368a6505820b1c6f14e3b8b4e133c23c43af875e30e2659c1bf1965378e8538de28b03147c2c085550dd238ea89ec20d1dc1446e1838608a1a7434c42243af80da038463483af0901231e18388c6875f121c1d78da2a1fb49ac8a350d386ce21627d2c95d0fee1fe43cf883d04523e946dc45a18b42176a130c26504c24202855c5bf200941fe3af868d09a225643e2500780524ac27fbcba30fdd3e062ef8eb29ec70c1495845f984aa17e20b0c4cf014d041e08381609e6f3ff423a4f07841a035a757c52b041a15a271ac6551c6939ee2ba89b09c8f0c1c9584e3b8d921a0a71ac6eb0c45378e06b835f01a1355e2f790429a77139c0198097094a177c1828eaf014a1b643b3875f1d2a470484085170b4e15542398571171e2dac24390069a3f0fd40ce4d03895e434a67cc519034e3cd2152c6dd054932de0f38f3e99671b842a34c9d8d36) (ReplayFast.packedGroup 6 0x3eba119c5e9095645820cac46b024105f607080028153101c05e84b510ee05f456e8233015229ec4398a2100aa03143b68761032a12a483141959482180464640a990ee02a40ca8fc11441065643b8385162e101c0be8add046612d40548055005603143b687611d9e02043c5918d148212a42458475099e071401f838f072618348cf8a9903fe0652306c1cb233e2a62300c2f3231108ce18f8325106d05f605490c1046621dc0be8a99015200fc1e083bf076a0f0c58b85190c1a267c44f8a41231a1d7c6f48fdd03d21804267848b0b0e11d424e85688c0321dc58b83c107860efc1da860d133e02a40be8a990466227c520918d0ec61df401881ad01f23ef4300489f895242e2300c40710ee08cc7f38a2100aa0f041e183bf076a18344cf817d15322c5c28c84b5007e46348d8875f0ae215cc6f58b330186116c300460d815200fc0b7921a846721dc1c28233162d0e1605490c0846721dc0be8a99080e00fc0748a41036203ac5108ec70ebe12d402a8deb018607a4062831f07220e3c2c38e8f05e105f643b8407096a02a401f83c1077e0ed41c883c3071e0e341c9802500a605f40ca860d070a07a41198b1701d2030c0988a410eda274c4cf417d90ee02a47e08a2107220e4c012805302fa101c25a803f033e072c5208ec70ebe37ac06181e911410e1643b80a907220e4c0128053080e12d41c78e25032a0e143068a4103d2127458b80c30eda1d848c6906314f521ee18080a090ef101c43990d300aa12d41c7895b115a187413082f3063e03143b68761158600b40508a3a90e702a47e0440794aa02a487142cf87820ed41c8838d23b104969358b1c815302a40248a3a81530494054804d009e101c5648a4714ce12d40e082cf1d8d101e054840714a9213e0ff819c880f009c18080a10ebe37ac09284b510be0c7c1308b1c859f1d7c6f5885f063e09862f788f8830b0c7c7e941258086434a066c2b722d502a600c848b0906210433a403f87820efc1da83c3030a0d34054803f080e000c0668ab315e240f407a8a21024a3ac4027804d15920b3c4cf817b056e055c43b412580da101a066c185069a00fc2038003019a049481e8ad3156d04960c2884f05fe0d3401f840700060e341c981250fe21d840519113191a02840cf89fb1416009c111c4ef027104960548185069a03d4427803f080e000c111920f05fe01b48b88eb1063e009c05087670f760d5c1aa8125090a0e3c1c6863d11ba0ffc46b4223815206141a680f5109e0bfc01f84070006121c036917109063ac418f85cf004e02843b387bb107a0d546dc8841024b233c0278af2819b061420380a9069a033493b8185069a00fc2038003024903360c2834d007e101c00180cd024b40f457540cd830a213c18f8e0f056e421c3b382ff0f760d5c3b087f11d2a095c1a6803f080e000c0548391071a03d45028a0b068a233c259895d04c23c3c1118225043e227c43d888710d6285c69d80cd0249213e0548a3a90830e441c79044880f02a40c28391071e101c18f8841144e0c946798a4290832954203831f007e06141c8838f064a20dc17f8cf311f22ad42ee849f0942210405091a70002291454d4841896a0e4c3b387611d2a1fc43028607238a3c3c26086d9163215c42aa84e715e612242d78a2510822b2a41bc391071e33cc59848158fe21fbc3b08deb109d101e5568185069a4624179840714aa12d440a884f018e1d9c3b087bb0fe20d5c10f84c0902b1db43b98deb0ec21eec3f780a306ae088c2604407830a0d348c482f3015228ac51384b5080e11762249110880f289c0f592a8831b3c2c115403f830a2ab4224861d072217bc1c782f1069a0efc1da845d0152228c0c680f5019600fc203883710e6077440a81e690e70e3c1c6894b128120de1c78393033e06ec0d281951451101e0548185069a0efc1da845d0bde187455684491146063407a803f07220e3c17880cb0726185c30f84a3080e06544a881bb034a20da203c54903cd06361c7838d12e2235446d88450c3e101c25188730a9206340f148a38c3a0e442f7838f05e20efc1da845d07820e34078834b12e2235446d861f080e3a9443985491bea078a3ebc2f30c3918ae2ba80390c56135c24990508c3b0e441c7919882d712240b540a9924a02a40c2834d12224622054c18511462ddc054861d069a0efc1da845d07820b3c17987d7056e2b0a3ebc38f071a22a445583ff0fad238624491688c3b0d341df83b508ba0f04167867f0cda0e345028a0905ea112446290fd12e2238430e85ca81532a24189818511462ddc1a680f3151202ac054838d0726000c5358feb0262141475f4a89830a0d340798911915a2442535c3c3076a05ec1e0834d059e2a7c55b8a0b14d60adc895815715ce242485281a1151124461da83c1030a0d345bb82cf11460e441e1839300062a7c5788ab714160be415b806d004a01140bd8a6b02ae24425bbc0471d622ddc187910696ef06141a683bf076a11744518e1b23de2a7c578844905fa2dda8f7ce1b030a0d34001830f2311476616b828aa33702dc24f8f2aa20f06141a68391071e441a895c1b9225546261e083bf07220e3c17482ef0bea0d2a4b8c38f071a235446d840911cd228e0c28aad069a0efc1da845d12e224940c284490bea0d341e083b523120bcc18782df059e))) (q (q (ReplayFast.packedGroup 6 0x25c469984b905b61d7c05188a9231a0bfc0138ccb1b0611ec2f48a2b20850b6e4f78d7f0a32002443380bf0162307c04b89711a66032c25c8ac7158637a43e285dd09460b6c2d385b51b060bfc05187671d2a3f646c38589112214e430542db899e11a41a684b915822b14449847b24063e74346859700322e741698ccb0b6644e44418f751fca206c63e82bb056a10a40f8874e817f27bc6bf80b1183e025c00489711a66032c6b88467006a02fc89d8d010a3206c48c2875f0ec61d943b087c50fbe381c3f882db099e161c0b78891049204d429c922311310b6e2ee84b908e215142d386d90bfa360c5108620817f35c46bf8ccb0ff646343b187df21da02345ce40b1801227bc6bf89711a66032c25c8e1f016a41bc7128ccb003200745ce8d7122721fec63e8055011a1f6c6f58de9018a0c7c83b8cf31a020fd47ba408d924635da004c9d3094214a42958009183e25c46998a6b1a0212e470f8ccb01f2149c28b819f13de35fc52080b10626360c37080bf011a35c43fd80390a8a203c403880b0f7637a43be8f7502420fd41ff877b19e502361a6808d1056201c2a284cf1eb21e6a046c0cb1bd637a47ba8fe507ea07a47808cf318fa0c7c062805300aa2e74246808c817f35fc1898d830dc202c425c8e1f1996026c0cf80cb158e2b14561824b00420b8416d825522721a0c63e8685017e35c4468886f11be234c1908a71099e1a74350854511f6236440383971bd21f147f285e103e2263441185b294e31e6c478869f11b20ffc08c88e7046e21fa468c5cd08a211ea05fcd7f1b061b8466580f90136119c3fd80390a8a201c6f487411fca02fc469845111a129ae25c82f3148302dc00e832c80130d3404e8e4f13de35fc4e98517033e032c05187670eca1d8474a8e070fe200246c18a410db215143058a6b097e35da535c5a7099e12e4243846b08e635c2520c00913de35fc04e834d148129162c48f8c9483360c18e86e1119900260cf89ef1afe028c3b087f10ec61f7c04e89d30a5634042938529094225c469984b9158e2b0c51081e51456188436c80091aee15cc6c387010dce191c2ea868294572b1c56185a70b6a35c401a905708e2121c2678a2982de0a5a510c0cb0c9e35dc92f8d86940b149c29484a10e02193c8ee86250c8e1b9c87b49fba0ee34024b8c9711afe27be28f89d389723a924cfc51f1aee032c2608571236525ce7b58b9c92e325c460f8d770aea0d340658e4f2326450a4b8cd770a62085c06584b91296360c18980b9016e011483b81e0929715d47878941a51e1fc242dc2ff22861d9c3b28e951c0e3efc24c92728197032c63e84b51aed05f67748d7e819701b40658d77096636140be8b9d10b6307c5c4891082fb12e40be8d710bc612344b9485b9aee01b46c1885b1223000c3fa485b80da378c3facc691ae1178e77f8fc51ed1032e2f187f510b6032c6bb84b31b0a194487680f48197032c6c284b31aed032e42d84b90bd2032c6ff485b80da35dc2598ea71b091fd66bb84b9096636142f48dff10b603746b380cb097212cc6c283831afe178c69985e91bea34040d3857500da193c6c3844f14be18f406b81e904563afc76884870fea130a065ceab0196159432545e39aee12cc2f147c39ae2332c35fcfef17391a8e28c809b0fba3b3c3b08ac1158a01b475f8c69090e35c46bb846712464614017846f09a2135460f85a70eb634cc2ba81a70a861b6435f87c71e96360c82f84b91bfe1a8c3e18d868d7f165c2fe86bf0f9120460d88ec6801306c428c809b14e2201c4088e071bd21da43fa88a90146000400280090312269c1fa81e91aee244463e8f0112ba3612488c3f505e637ac25a80c50f8a0c7c2ee82ec91bb42546b848db926a02ac45e48d581461d9c3b28e951c0e18267cc860882c7093c0b148218362025c2339185104241fc82b439b87aa04641cd470f8e1e239a2d2c5eb0b49233e25291608cc7233c3318c16919f233c62081b519d1233e0dc81bd17e52306020828f07c60b0c7ae92829157075407948a98362027a43bc1af05f6029236bc49f093a10d421786d686e721cc52a8373096a0f041df83b5078633ec02a88770ebe37ac45080c49147133c748487780523ea40544373890e0dcc01f487394aa00fc054809310e60e441c78393096a47143f887ef0ec237ac43b8ab71146459c061831f03d223e417484a105e6067405181af1509228e0298bfb23cd21de8e287ef1bd612d401f80a9012621dc184889f11820c7c42f8a0a90ef21dc450c31f113f0e441c7830905d121de02791c50fde37ac25a839107262ebc0624873806602a4182885514a9213e0368482906f075c0b7905a84cf01140ea8836815302a41338aea90970f041da82d7080d20de1c683931095183625a885e84cf2c74935826687ef14ac1c78393109d099e1c78b1d015243b44ad8266870717a48b04267a1a621cc56a8ac3007e05bc41b8a3b056e00fc0b7802f0912085c1c1838d0fae18348e68e6d1cf21d9c3af84cf001e003402b87a51bd204d413484fd033e075c0e483d50f0627bc5888a9504ce0fdc7fd4873a1a600bc2448ad515860adc45680511476438c3eb8e7900aa295241bc38d07260114946460d8fae0282148c391071a012c1484601895e036c70f440787220e34023831b05150e16244920f0eea) (ReplayFast.packedGroup 6 0x92c010801708ce1fd216fc52b03fe072c0cb801b20d501861898061037e35dc2ba82170a62002406584b905be332c0f090ed173a1e040ab8d7120fa060c25e835d0ff231f43cf80dd045a0b862248d6680c312e403080bb007a2e7216fcd77001212e402280bb039e34040468d6701ba435463e8b9d225e121c24488dc811b35dc2ba80090196023463e80d9173a1a8c3f884bd2422121c46e408d83d63c0c3cc879700f71e2c6f5811080c312e405d8e93003201146b88ccb21b62e5a028c0a3228602fa004c061183e01ec6b880511a0200240d79182801335dc03d8d71235600246c287610fe2483a028c08d1afe35dc03d8d712356018460f805100123614065913b1e32352c6998c7d03d206ec76d920e811b35dc03d8d712356018460f803500a200246c280cb15822b140468d012276456c69942dd806a119c04b851905b9023628c882080f712e402886bf00c2307c014808d00a2013425c84ef08f6169c03d84a30bba17bc0588d830cd61a7c34b82df1a0244ec7978d331afe451c18386e11bc90b7e25c84a30bde360c2ee8f1700c2307c0658ac715860b7c6bf8581118e361a16fc09703621464454875f0f8a3e2c435840910dd01ee0308c1f005200246c28ac1158a147c2958d7f1a0222a403d8a9318f90b763e2875f11510236028804d09723f2a028c009199601446bf8d77011a35c40c18ccb00a235fc6bb8061183e12348c641838972121c634847f003201c440e8476811b018460f91ab2045014602882f300c2307c6658031001236146bb85b31ae243b495f8b9c80a3332c0288d7f0b6635c48768b9d05c235c428f8061183e00c46bb808d1dee38046c1408d983e032c727879280a3332c0308c1f001212e4298918d0ec61f7c02882dd1ae2408c3fd8487011a060c5ce851700ce3c5c7ca808e85bb332c0308c1f231a1d843f882dd05be35da03dc75f1bd63ebc03d42df819612fa16ec05109722b1c561848708ea11dc34e80b105b616d425142db8d3a0afe2e2859b08fd02c62f785f70b8901466658061183e46343af8deb0196006400e80b118fa01446b88043173a217c18f922f05d6360c2ee8eb280a3018423490ed00a1060e83385a708ce46343b28e070ed2070c04b80cb09723f543f6854521be360a058c061183e46343af8de91b7e034468081e901f2269a030c0091b0a12e40308e1f008a38740e78d33016e34040588c7d03d60b7a058c06d0972018402280b71c3a073c680819f1c3e34cc70b8d7f0012361406880d303d20c7c17980cb12aa0c4c6b38d830892177c7c487b506ad018666580611afe060c63e82bf0032012401e80b11b7e44e46b88b9d0fc23404699877f203d0afe25c80b5016e01840c18c7d057e1c540f042bf841a3cf416e80d4830735fc0048d850972060c73a87dd016202dc18583131ace4a6c6c14183801236143b6818310721edc06584b915822b1416d80c500ba015402d8b9d007a42ec05b8d6705e60c4c6c1884722420d5421682be85b700246c28d7f199612e418f83251ace0c2c85d80b91c2a02dc5ce8d71003a02c417487db07ea37a47ba8d01039634cc3c08d768307032c25c80c701860c9402a8d6721762e72058c049007a35c45ce87fb0119018666580091b0a12e428f80b105b634cc03090eb03a63cfc00d80b918fa065c0f482de80c3332c05882db1a6600246c284b91a0222740f4806118fa0b7c05b801903050b7e17980cb0616359c192845c830700f45ce90db2189018605882db1a6612e45638ac314ea018405b8019007a034c5ce815712aa42bc67a8d671b06112417e88c507d621e2030c0b105b6147c03080d30a3e255418982df22fe000c6b8406185e607a468080f91a6612e403084a3173a1774015815712aa0c4c6b38d830892089c3cc8e7501021e2c9288b7503050b862448d7685b7147c25c858303b232947a98f51192645f463e8b9d1ae2006c01384cf05c2340407c82db03d209040a9811d0efe1f8404642db80aa032c061876d0fba0232058c4b9033e06ac0db80b51a0234cc00d82e0801312e4004819f016235fc16d8c1f016a387400d8ccb035606dc6808d3305c307fc04a42db8012463c004817d838206bc21440b1801202c460f81bd017f11c469940b1833e12e470e81c5199500266bb80bf183e00246b384b9158e2b0c0be8d830bd20c643289003016245920bec0091ace42dc25c817d019612e436d857309821fc476792270a8502fe0048d67019602fc6c182db1ae235dc2cb87610fe227bc6bf925f0012359c05f8d8305b635c46bb85970ec21fc417080cb0ca6361c26085731afe16ce63480192181165e25c80a31d8e0bcc5ce85e31dfe167c7a6448d8196477a170cecd1b0d0b6e0048d671aee378c8d640bf8012359c2f484b90ca210940048d67061a00246b385e909722b1c561900301631a5c25183830d9228143784009958e2b0c4b88d3313de35fc00480b1183e02fc23882db111a0b846808519091a17a482185b50b2e46342778cca8b2f17a425c87650ec2381c3f8854514424032246c9ef1afe00244b88d330162307c238834d1b060bfc1cbc31d11090b8625c907685b725c469989ef1afe02c460f847105c21f6c3f282db0ed234048c6839688e306c40e184299a020e5e89d8cca85c312e44fd84cf017e27bc6bf80b1183e)) (q (ReplayFast.packedGroup 6 0x19f4711441985320d3c71b4417871a0f8c1e8440d8e5a10fa205c40b080a106420b894c8817102c49f841b136d102e206840b1291267e20c840d136526360ab8ba692e70fec77949718802105420789b68bfb12bc2fe495780da45c493f80f492a30adc00449218b5e0022423c4b7108d21ae2c1886a8b4b16dc2d249198202435a347ce1b12410e6e347839a820f14b40834151841231d2031c06302a1244601f8aa491bf02a4582425b806e096a46ec09b12ad236602590fe91a7128487046cf8d9e128a0fec1fd01c62112468c48b02de13bc14b48c780924302449c52b041a39aa437c04d02de13bc7cb486b8a3e45f2433c1eb104520e608081cf0a5607a40cb4823896a01548989210904303a40ea80451f65206e10783f91d09203e37d87670ec2133c74a87f1237d1fee22d92b880f71fc403d87ee8feb00b415b807c8fcb12bc85547c3862618a22d2c2510baa16923bdc1d91da51c8e15b8e288e2b12fc892907a8d7f07547f446a383aa0114059466ba0660312326c02f0eb21f7c7fa89ea8c1712244bc45fd862617bc05b84a3003a064c17745e381f618a22f0c5df2371167e26e84748b2f121c811455787ea256a27acea70bea0d1401084a301aa064c67944b9849e03ea246c4b721e111c601980a0887f18fc21f870a885310dc17742bf9e2603120c1c0710b41043e859876c81d7190c15585a08197169c3cd40bf8916029a028c02b021d00260658d7700121d843f88183097d002605f8d67001203ac63e8d7701c634cc0708b9d00a2360c06e8c1f1bc635c425c91471d8e35fc0cf81f38a3e139c85440eb9aee060c0f98d7f017e359c00480cb01d62e7402a82bf01d234cc4b58fe3224e34040f487f30a56452c3ac848c857f2e7402a81f31afe02f405f800901962b045628c1f01da00a4238809f21421d7c3b18deb0eb2217c061923f20f503ae0c181f31afe02f405f8d670012032c25c80eb01ce34cc60f81bd0aea017c73f8d711fde332a0c1c2bf1ae2121c02884b918d211fc00c8fc703050e0e2ea8fc4857f46ac6bb41f39aee07cc05e8383235635c428f82bf00110e0e0f98c1f0a3e02f405f8d670012017c6b882bf9ed615fc76a80ed045e15a20f9cd771d96332c0f98487235648ac6b841f3817e359c00480e7173a00ac0748d3302ae35dc065907b06ba24643ac857903d21fcc6c3920f1cd2361205fd1ad00a20d3405f805300aa244463e40bf80a2360c0f98d7f0a3e02fc60f834d001212e415f80db000634cc6b8838322fe1fc43f98ea50bba39d43ac818320f2332c27a8ea8857f01cc6bb81f31afe147c05f8c1f069a002406584b918fa03cc0ec8583057e155c25f9167099e1fc419287dd1b0a248c2fa917f1ae107ce05f8c1f001212e42148d3301ca036c6bb8b9d18fa015415f81f322ce340419290771b0907ce0288d83001202fc60f84291a6635dc06582bf097e03945ce80db18fa01541a684b9158e2b045628ac30b2e3ebc0628d85063e17d40f98d711d4a433c293859f0baa1a0c800804909721a7485f459f8c9a1924380865e857f35dc0288487235635c40538ddf09da0afa2cbc0bf183e35dc06584b9158e2b0c6f587ef097e121c8d58d710b0311fc0538ddf0a87433c25ec59b1ff910a62148d76891b41e4665442980a2360c065894a87070d3402880cb1aee000c6b884bf133e060a05fd1ad00a202741a6800900e602fc6b882df800603ba05fc073013a0d340048ec101dd01462f780511ae2122c5618ac7097231a4046c019202d01466bb80bf021612e42518467011a340404d80510ec21fc43b187df0ed2032c5608ac50a2e147c3f68d7f21da2e740179211124612242ba857309aa13442378d330f56361c4ac8c7d1a56361205fcd7700a21d8c3ef84b90946147c3fd8923235902ee5438ef4811b12e4030c5ef1be9014625c8061017e35fc0288c1f231a00d401487c280a301440308027001212e405d808d1a6603940ea82de811b018405f8d7f000a000400480cb070634048498c7d01ba03646b38b9d00560234665438380c2009c25c80510176073c665802b2359014605f8d7f05e601441c142df973a00ac66540bf80c202fc2148d7106260b7a214c03507070c4c60f40bf80c202fc6b880350072307c7448cca817f018405f82df983e00a44b940bf9d12332c015897280c3002425c8d7700c235fc28f80bf183e0b7c06d80e903b23d4c2c18e8718fa359c5ce85570dd6133c6c38383089636141928faf0eda1dcc3ee87bb12460d5c6b882f31d250b7e6bb8d3305be002421480ab03a6076c6808ccb091a12f46c3865b09722b1c56184e909ce136c82a8629128a17242cf832c897b032c2bc844d097a3b448d444bd845608b40f5815718fa03645ce448d8a3e032c36c854f0dd6361c2bc844d15fa1fdc3fc87e90f3e1c8c11586f903d215aa214cd331aee032c25c848d0dd6361c2148579089a3a2405d8ccb007a2bf47868b9c891b147c25c8f24885334cc6c3844d001212e418c9209070619744a842df833e06dc665817d808a41aa05fc09f02fa463a030c061183e451405f809e80c3018469982df001203945ce80db18fa03a46b384291996117602281d520d510a66808055019617bc18984290eda1fc47d780c51b0a0c7c510814b1e4d10a607c805501321e2c7ba83f505de) (q (ReplayFast.packedGroup 6 0x26648b388a1145d088e01f85fb0352058456a867f0cf619b41c8838f01d21a3c18585cb05d247d418f86f50446122451084891331088e0ce838f071a28242d789c683532b541c8838f03520c2c42141a995aa49ac0d488df1476024c40a41a995d605867d28ad5035205841998337007d05860b0809d24d610e446f8b091f0e1d520d4c81507ee2b5440a816115fe0dcc2d9819f071a0e4c23881b10352088c5394471833e0e341c98a9103862984111c04d04450dce56a816106e611c4439809f0ebe37ac24380a90bf619fc33683c1077e0ed41e18a5519f6171425a8055018607a42c384810ad200644dac49d08ed259e2c2856691f3068c0f5888088e300a40198a0882c323e451a80490cf619b41c8838f071a249487189b524d60c2c7d888df05d2283c525891106c60d7c7518ab913c22a2c0b08a6f12ce11c24f0c8df0cf619b41c7838d214a11c637a847082c343140b090c6936b12a433d866d071a03a48098e270d1e44b446f86f515f229bc4f18ab891f329dc01f47d78872290a3d3c333113d1a3e074868e8caf0f041da82d724f511c6181898886d70be4004419d88e206741b582f315e61962238c7d703390dae935836b033a23e457f866d0cfe171446f82f30cf61a0401f80e90f4e47d432b847104ce13dc37a830314ce2afc37084d713c123e61b58009033a237c1828a3a9087379c85d4675860e19d23d3c0e91c2919d61818a2e88e30c0c55b436ba4d60674179867f0cda0e441c7838d08e2170c1b5828c88e306741798391071e11c20ceca1b0cea06741c8891b11bd19d650d819d01c2291c33a8aff12aa47a48c88a33200e282a3aac3af122119d60ce87a70cea122c4274471809e11c232bcb33001106760ce8afe88e7210c64644719cfa0dae1b082e8833b291c50d803f01521d540ce836b01d21a3c8f48aeb12f200221b5c19d0eaa286c58c8a3a833b067452380a9143611c4239836b0b4e26d21b5d001145e013c582836b155111ce05485fb007e19fc3368487147603a43478f2c88e30dcc004419d8eaa291c05485fb096600fc50d87a707820efc1da839107860e3c1c98ae7013a21cc24384710ece1d7c3b08e951bd61fc4840895d0b4e15c432b8a5519f6116c02a885f01860c7c0f488f905d2127c250836f08ee11cc0ce8245009a139c0f24ae7807e286c53bcfb914751d567d2875514362bac054803f012628ea3aaca1b148e1d5401f8f530152177c2fd867f0cda1714578826700122c445758a7716663eda523c7a71649218619284b7057d1d4e24489d8884f12cc2ef882b0fce40b441a87bd1bd60c944238df706ae448421391570ea61b0c4304a1b8f4e2bfc05485fb0cb11e9e3d388ad163a10e459887a707820ed41c8838f05ae2b5450d8aff007e2dd406d8a5500aa12d45bb8ae7148d2dde1c68ed896eb0e3c478867f0cda2b9c2e28009116a16bc8008aea966716bc5754b31924a1e9a420c5fb162d205601f8afe8f4f210452a8aff0f4e28ec1c8838f102a47142438cf30c7a2eca40ac391071e499440a47a794761e9c58bc0a915fd1e9e57f8841162e0e441c78a1b14aa05b402a87a70ebd2c668f48872962f10e456a4b05809e4a02579c84123112bc62488dde95cf25448694a47a4ca0afa510d1e722ce291a4c1c4b5057d1e9e6f587a693030c7c8f547a7a4ca47aa20cc489005e015425a84bf22ce14fc4ec87ef05320f746f5841901861e9c3a7c42b027e1d3a497c4890a7d24b602380b291db36ac5108d6e8f631ec493747ad80621eb238ac5af1b3514fe25a87148a7b000c6c6453b8a7614fc29e8539125914ee4c089830a7624d229fc53f125d00f601e8e9a89c7138c65e488d91da223223dc4a708f51eb60e1918d20ca048a35ec4890f5915ee35e842d0af52a26292855491e3011c54448ed833e23b44784add838a06cc6584ad396f606bc5a0497f838e06cc5ff453f92fe14fc4c1456b893a15aa564c07119992b0660381b318810cc61988ac0958f06bc0e38d1c958b2d0c2448c3890932b144248c06958b06bc0dd8cf68e6b1aac356873495872b0c67b81b31aa92b0e0df81a51a392b0660481a518311d763ae8ac117d206cc5f84ac1835639523aec1c10eb92ad677b8bc8956700a47dd48ed8a7e14f4476488d91e2224429c888c91e32264478853b11ed0a86018899a853b0a8414e4161890e0582556c0291b95269e25789a6954b12d43f88f0e936b26d4907452f88fe12042cd82ad0d0620742978ef8953f147c0ec8f788f8b02646f587c50186145c1664a9b8bde0c444ad824f0c4a189c2de85b701f61b34341852d09452a6600e8fd0952b12d40f580c31bd61fbc95640d9807a036405b4a93866a3c9a14ec29d00492a26187919a811b31a4245808d00e2168423f4a8789ae46c2542c29f069529ee027824f1f060c24955849f0bee3e4c8e8868314eb1a841494a718afe147c240856906d201bc7244a6b893e454a138c5ef05d909ae0168078800f09c4003826a94571b541964a218b5e36a2304cecf1cea18224fdd059106127be9428d5a93a745cc09b49b7839e3b4a4d9c4b500f648a24d3c045204125362f49042906f17d446743e183ae05bc41b858d1c5e09041f0843308bd25262c391a2927f13a47cf472d8bde0572089c013022510fe2b4856d0a5210fa20dc69d09ee) (ReplayFast.packedGroup 6 0x1df408f47898bde1e22608c2831525014601687f10fde1fcc3ee875908de11b403e825d00a11e0e3c1922c94c3429c5304c0f894239aa604c51f22a130067a38e98852b071c14a4bff8db615cc68984c08a7f015425a802d0a7d2fee371901c97e3171c48d438b81da22121c4c38907161d02519c77d222d240e17d91ec8e27146440f43a58e261c5c48141238bbe28ca08fc123000a047a156d11f16110a061f1828107490a9e15382ad00492fb63938e1097132e247be45e1812e17848e04be997d2068c7394be9981e33da541ca8305e12ebe09c8505026124be017892e931f12fc4c78e2c974f0a7c3244b9d96fe2f0c5c889b316b1117e1de83c908bd08e61ba8238905f43d44178e6497130d7c7c14b778d8e1a448044b75860e34fa299c5330f8d1ebe0018c8a8d130eec3d743d787ae392c3444b19886e256a4c6c02b131929e601b8a788f8312843e043c387862c6215ec3d90579099e3298266966712bc74f499f882a267a598c03508dd1d5621a875483f30c440fc4b25808a3ab258ec01d220103f61c580fc91830e344604a1d839a28723d5c02f0f5526a603689a8940b12745024a79860229e258cc3bb1659234e24f88d28c5706e43154b0989662bf2582c0331ec52bce0df8c1495e3000c0794ac5840615a23d9c42f1ca11e563ca87b283572b140e081ab18012b1665781af17d929fe730828e886310c4764477f88823842366c95b0d9a390a31fc63f1c6101ee2ba807a8e23004c134467189ae46f2142c1ab00721dfa13bc277050a00922adc1c11629155e25284e72425152e29291d48a5b07fc77a436583ae2fcc2df8c2f0b4e156c620854b180e0d941fd895a86cb169c2df8c2f03ae2fcc2ad8c410a96301c51f8a3b137614b41b2454b8aae1c421b2c5a703ae2fcc2df8c2f0ab631047c787e11c0e0d942a581ff038a30bc26b8c390ce2312c2c485688ce315cc94f455b947e16dc2de8a3b2231152e2db85bd0b7e093c8f1854a86cb075c5f98a3f0b7e28ec2db8c1706ca2bc462086e50ab6077472c86708ab728fc51d8a7e86cb075c5f98c170b7e16dc2de8ac506ca2bc46204365947e28ec2bf852109560d942ad4ac5987216fc61781d717e600e42d38be1096a496c617848721de2b12578cc39185e1e04573d0ed16850d9675781dc83af28fc2df8c2f1476169c8768b43005e075c60b8365187211bc3ef87f315ce3a5c6204365a1da0d92575c579151d0d962df8ac5185d075e2df8c2f0b7a16dc51f804b03ae31048768ac515d5075e0b784eb03ae0d92575c5bf185e2bac62590ed168600bc2d38c390ae62a3a575c5910b7e30bc8768b43005e28fc51d85a7170e26ec29486ff18722b1475e846f0f4e2f82573c4eb09562e1c8fc8f9e95ab2b540e08ce895ab070c9574acba32e3e3a55fc52713752ae672c90f2956f18742904aa98d56142a548c2fb1b3d2a2e643805f191d29fe08389ba876f1c9c71c83b71c2116d62da84a708ed29de19c8dac90c30bfc430832500023832539c4911be51d2e59e8ef7173d0e6e1f6839a8d0f1b3437a43df87be1d2c34346b3886610c406a46878d0e1aca538c55108a129be0a1839294cf164471f480589ce15621d9c6a90766201427f4a61a136035a525ce5b038230440d08c00948f39c47194a458c8e0aac3254a43894e16fc312487b806621ea51ac4a708e901ee25a807b0981275e36d857313ad28ce7d78325096e432a517c4490376455249bc409126d289e8bc902b0005288675f8a7087370a7c1cd49e9806a245a4f3c2070485104e25a841293af244c50d471d93ce27a438e89d69437464c48b46af8d5e11fa4a6c9171bda37da2aec3ed07de144a1b2cea10a4212ac1b2902f0ab916d62da894c8d1f0c3c127868f1d6d283e24c86029417094c19e922e94130c4c2f78345245e0bb401080d703261daa1a0c313095e17bc314804720da38c44ad824f1d6e0d048818293039e0f8c4f1c69b074d1dfe07c851909ae40643ed87e11bd21dfc703919c8ddf12bc02281cf1ee2271c07943c58d921bba1a8c3c5076e0b5a15ec29906a20af23bac4b501861dd491449e18fbe1fcc8e249c786323a6a4c7c00122611afe07486be9143133c919487385fe420441588351bd61da46fb8001122d210e3b092a4902b0bdc74147ed85f20adc79047d7868a255a3d3c4b50912470a3c4c0fb0c4d05f60e7817c8ed717bc25784a28eab1cbc385467b853e19ec16b47198bea2742388cf750f123e3a347d015052507e62f784a712b6093c2df804f03f119ee1db834a8ceb01c42ec84828c170c4c91745e18a66178206cc4af062603622bdc05513d61dac6fb4427864a20ac41a8e95084e1f9c3de87f7108e0d5c38c895c8a7f27648b384bf0a7e0acc15c87ef1bd6030c215813f1ead13f61828c8c88e30a0c67944398c9e3bb20b1c04b02c50fde388857a8443088448a414f887a053a1cdc43d24f10e4e1cd8e3d09f90e46294856682831a540a0438f8966497a065c4cf01950dce0f18132866f12d42598be484cf116c52241a982c22bac092c1a9024a2b52111c5df096e1fb20d4caff15aa00fc04981a90fae00fc0b08ad50d1e099c21c830b1596263c53f41a995aa088c4aa8ad5007e024c0d489f3066e28bc33a860a866f2b543d3822395aa00fc04981a90446289c4f980550912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323c6c58e65056e10846da414381be122481181431a7a31bc55782f702d510862c288b285ab086402882d50ae215d42b9842124c219442fd80a90a1217a471585b48a1319442f48db50e02099c761864709f71b9c24e85d51aed10863288ecd1abd0b5610c805105aa108419a84871a561202210c2170bd21944715834d0bf602a4316805f07a607de01984b500aa0d7490087f10fde1fcc3b08deb0eb222a406180c513d604fc21582b303ed0b5619a8051043243b40768421090e19d4328830d05aa3c02210c033066a017c32890ed0bd219242ec84211d020bcc48544218bd238ac2fd80a9096a0f4e2da8c8e8433014410c8347a1da1f5a10cc06d17ba08642ba85730842357a10cc33b10b201b45ee8033041a3bec75f8761090e48720a1c489108501f60d8851911b901466208051076201f46568575182d01f602885fb01522b9c0168219195a43b40a18abf05a601f20a1c02d02860adc6144143a1da03d442281e9068e299403682d3182e30bc6df8ebf214e22cc6038c0507a622c4284851920a21e740a184fb11750866532806d0bf602a42f48651067645bc5ee864b10b217642ea8c170e0e07a42b290a7041a15d48218ebf180e301461784870a32243c8288bf3099e075e5c3817504221adc341407d81ea122c457405180a22b9c5f0805500fa075c6148c2f189612242b98de683af01f425a802d185e122455f89950e021614722407d8bf602a451f85b480a32b9c2dd8c2f17c201440eb8055091200b46258c170ae6219c3c092291fc60d746038bf30fe21fcc0f4821904361f3c3ee87590c9a3a14237807d07ea099420e41d7982e15d44338dab180d014632887450bd200b402a84b5013212242338c4b0b0e15cc908882306ba1fc402881e902a61f745f9856d0ad2075c24e86c70c411d162f486511c5617ec05485910e02099c3fd86470dce3b0c2ea8df88b7717ec05484a70bd219447158a4f061a2a4c3a285bb050516d6634848b003216d2792c7ab10213c7615880789087210c1684f17895e41f23cbc7990f2e1e2c6f591b69e2700348414f0d896a49c2565c4d715953c2e101914e9e070c7c0f491c698ef0c0417d8c76943b1abc33a864f0b2211545fd8a1c9e03194419a830d06f91c461cc81c10e2128162f48a05094528ce1cc855b14f228cc3b14eff850a2d2a758c6c91c85331e26b83990e231c44090484b98ba32141428c50880f00cc0188cc68107011c70d84071096020c7584efd849e0c4407d8622873f13c41cf8136889f0074835422b889e15dc1154efb9152451467b4ef98396340277ad06d1156386a779cdc70c9e22e276dc3950845359e34483511db51b1e3638b771fda143a0ebc5a703ae359c23747298d8e1ca43784e3d820200926f9c0810f4238f22ddc5bb0945330e7798bb8899737cc6618d388213009426581089de725446c84abf92a230a21bdcdff1df62afa16ac2d506f53b6e20b8292972f338c5cb8d4c9d9307a418f8c0e9d7b0c1c8894eaf96fa06c456945ed8bda3962756c2fb19193aae6078dd09d53362c753c003190d3a8e25290769d43071c6d4465b89de05cc09a44db89b6196a74fd0cf0d053a662c291d70a1e1ae48534e919ffa1c1c1c8406380820c440314e83899e14323a6c5190e9939fe1a58a8507723d9a713c5ed1c4d17ae2f592a08f2b129c77f432b894e37d20fbc32b0f2a07da73ec59122691fee37f86e30ff539e61cc81c1023d39160f4856c82cf05e40b38e449ce715d4735c1bd24e1264e37089931d6539a62bc8412887317a421c4e6585ee00cc730c5730825397e17f879295332a6485e4d8d83a641c2650cd8d1941396e1278e3112b6063c1fc8e55804a0196032834a9ca31c243254e4f9bd64782644c5f11cb114f629e8c889a03340c00e83190bde34045204e4b82a6403a461c3030dc20e644618c9d119939260f0906a9c7b00dc0e282f507321c4417a83991f8538e61d484ed0d3e1e6a305c3130c160bb400e8b1d20d608ec7b94e37849e1e22338c67116bd178e18985ef163a178a719c1cb1df935c6187824f1456128a533c04520d607546b8454d9e761532288ca670a2138be0ea8fd69c5312747694e278a52128a70ece1d0ed9387e9518ed29927324c9074e1d9cea4a6a708c4a920ed383e79491669b5714ac8d74d8d800636aa065ca0f019632ca6abc52b1aad283e3708a0f1b1930d61e783c9042a30d2706c57911e937f60018ca69be711242268d9e9be30f3c1e482151b39379e72f87f4927f1bb449f460986061b840df86089bcb1b842ba8f0f0fe23b3c73a8f9a9b971fc43fc8ecf01021e7c2a39177023d35de8678d76905b004c49d43d9905a36ba15ec3d91be20af26d7c303253136363708dae9b0f1bcc36f88f69b0b442c5a94091803602426c1c4af0bde37f26bfc6df179935de7158df9094535c607991009adf2c9479183e52441359e01d80089a7f026c88a480f901e028a607cc0f1b5934ee2b992709a6b079c44a4d339cb24272695c0212061344e6028f1c9a0303ec33386771ff133367fb920e9997135c7164ca5864a459a649c82d25350cfe24385b480c738c41279027067e47940a78062884f4a6c17e842698fb0e3c36f85731a6928ae51582ee98eb3f7c7d04c1f808e38c44ad824f068203243b580250daa132c4dd4c159016) (ReplayFast.packedGroup 6 0x1cac22c8a4505ad1cce36380890b22092236bc6c70d12018c02886d70b221ca403181e5011201441dac3b5048d1b5e36386890112018c02886d704921ca6729870f86220a3236bc5910d8f0224031866303ce193c44a46898c9e188a1f8c73b0e7e1c0c1f8466b8322256a325cad517e6071462040898c96022403180510a420104326c2cb13c60a4a1d2c6170c2a3ac414640898c461484028864b01120e945d9464b8a420144324c0412071191e02880410525188e028860b8622188a290c051022240ac07743d79b6a12245e6411982320f5a21ac485074b18f4718438d91d20e9438788e4853f18ec2b741278c761212031c051024e067414f80670cc2018a14fc0510a420e74088838d05ae0a7c718438d80a20a460259038824f049c02885e91c5614841c68062824f049c2f4811100a2169414884350a420e840948efd0b7710f471583f9230d10d60288111052217a47158521073a051477e804b17550ed60c5895a85230f041484293849e0c441494291876a0b5c14841278bd238ac0288521071a018c09342a3958e2b02093c5bb0bd210f492580510a420e741d0838d1c5604442d2860b01de10d408181270d0608fc15186d70c4110d602885a50a420e342f48e2b0b7610f41d084350bd23bf402842a3848208fc39987290545182e08885bb0bd210f40288521074238ac2d280f50c16040460288948c170e3421a8efc8b770144290839d071a17a471585bb01fe2b241e845bb8a420e34028839d0bd238ac0a2804b004a093c02845098d12142416b454180962972151c2a30c9510f6220843d0c951486028804b09f6253a284cde1174d10162848405188914260e381af1a4513ee1888050886b24140cb440b881624f449b8938883f1c042c4873c880b06cc60543398ca20ce488687030f0d0f566758bf9038a31121a3c3471312267c4e0840513910de66258bcd24c236d2163c2c7028a09d2119c651067208ca1a3c44312e22622119d10d086a0de20fbd1bb159904468bc80518466014408888ad03ee13ec87684af1bfe17a41a3831314560f5400e8b1d20d608bc11d90cf083d0d1e0288111068d13ee78b8050822301441a681a9022102fe26780be888b15d43a8443f89ae335221cc1bf038a2d8220fcd9d140a0cac21f860a87ab03cc0f080b887a70824384856c868f07dc8768a66867f01142578e9b115602da195c62510a629a216ace151d26072c0794219808a073c74d41f7941201420ebcda9038a336a088c5e90ca238ac25783191bfe29a436486250d2e2814378405180a20022066c9051bfd01667a180a480a308cc0288c39019a0164876811105a6014466181d701de2ee401981f715f22bec64b8d8f1a2a21dc0d7876311061d640f289eb009a0cfa0fbc1c711063f240f240cd819a01620ebc05914ca014457f85b480b3014402c8da28223014402c8da30bd21944715834d035216d2066c4a720f901661198051187201448768bb900a243b40668cc305a60164077803b1b76364464c82f7210e1d9c3b187650fa61d647688e0713d6121c240801f03ae3bca02cd0ed019a0b4c0288cc301be0ec46c882f7191a1d8c3ac87670f4a1eec01d91cd0fea003c02b805904d20f544ab8cad063e03d46a688b106a611141d940cd80a203346dd805f090e1204010926300a20d340d4805f090e04446e38481003e32343b387650fa63b4470381d7838e1b7c0eb8d170a322a042a285710aee133c26b8d4d0a1a05bc67141d78a56050c4a48d4c82871b7c579844d03d2347c20f4111890201bc23f85d50bd216147618a771b56448c2938a1d04290336328833b221a01b406b916f0baa17645ee85e91c5636ec86d8d4d037a0d340d48b9724b2133c38381d7214d01f629091d480a308cc00490ed00fa2f04028807d019a17ec0548111090e122435781428223015481a8d9700aa40d408885e90ca238ac2fd80a9028716d46d44111817a49846cb40cd80a201f40668347193d033632880cd1b52129c64f833b1bfe21642b2910c819b1944930806d06762f7442c910d1aaa07a41068701180a374476385790eca3b44572407d80fa086402890ed019a2d5c5d490871cca1d7c5e68deb08723c0c89140cda1da086403e85e90ca238ac02880330bf602a406681110ae6050c2da8bb0828715c42fd80a900be121c32885e9179a11fc13384fb1d8504460198111028606c428c87bf0db2099c6bf411180be121c2c391a316fa06c428c88a9150e1d945b58e0702de3a0c2a040cda1da2d5c25a80cd171e45143af8deb1bd204440a1c5e917620cac5be40cd80be121c25a8b8f0902451401080530ebe37ac335407d80a2086487682d501de050c2b985750ae200cc2fd80a9019a01f41e984b500aa07dc15b908705ee1d9c3af87630f7637ac3ac835b1cc6392c03c41f795b216d46c5407d88d21224811807d00aa40d406f8ad7060205aa03eca8b18aa32ac15b913b2246318c0f4807c819b357c69e80cd0871050e10c90ed05aa03bc028814305a618b42dd8509042e17ec05483d303ee121c35785b483ef12d401981f705ee3a022ddc21708d212242dd8489096a20540fb45bb95160adc2c388b28287086487682d501de01442fd80a905a6050c28485bb156216d22ddc05104320b540a181bd00a200cc2fd80a91e1a0f4e52b83d28a13)) (q (ReplayFast.packedGroup 6 0x1bd42288f7a853b12dc8614289805e0a220c6c57903d60634584428b806a0ab2144c48924b509fe292876a824f461c011812684f701446d940cd8dbe033213cce3104eb2c64542427386923942124c531088908fe04e8eae847b19543fd4233862238da118c4ab0f11088e04e8be883ef22b460f41418d020502093c679024d07262508a2a833312ac49f41778b6e17aa0aec04b06e502362da808c8293161c4d441418ce62ae2096c2fb145d049e3378972822301448204109808e1a3a081c099044503c644f8a7a81cb27bc6a240cd838e1efa047c02f0ea501f607888f480c7081c7d3405180a201f4188805100c6152c2f4808f095616943128629033a40a2047c3c9011d01f6028831100a216f403185a5019a0f241df807c819b01442de80630a9616940478ab723aa018a047c66f1e66256a045c02f007200d459b40898d5e2682042c5010901020e71f86bb0519019e1eb8dc680c701442d285e900c612bc70d906d063637fc0418067124a0394330907d140a149c86781e1065626ec3418b3307421a641d280851239020e02885e900c60c6c2578dff20da020c0e581411e55020e028808900c6386c045808301e612bc0288a6506f5022e02880890b7a018c83684af0b4a17a41a68651133a06a471586c9019a1a0c42981e10206022c1ce8acd06720512045c051008e16f4257899d0d920d340d485a50bd219447158683020609346ff84c9063604dc045827504664232045c5e90ca238ac023831b1c360084037828b02b20d7c381910c8113018c2578051008e0c6c2f48b330c4a1b243278e430525018e876805100c616f408885a50bd202240ce86130c22183c0458109019a07943ae808f1c9a37fc0a0840a82130ef41e68661074e0b5c78f408f8116018c044860f0c22184c02885bd0222049c1d38279051249741dd810901de023c124823f0ac237fa084c06d021237fa093c0630112183c308861300a217a46ff8141068d022e044864f0222022c22f81268117018c04486110c2601442f4808b024e19bc127895b1d4a0644196412780a2169403185bd011218440ce80cd0c2617a409380510b4a018c2de80890c220674066812c82831b540ae412d80c6022430886130bd237fc0968021145504b62a080508117018c044860f0c9e148404586ab0d5a0e34597408b80c602243088613033a01442de85a50bd203340458127804628ac6ff408b80a2169403185bd011218440ce80cd0a42183c309864f0222022c71f83b50c7e0e34202408f980a0ed2045c04b175e272c33a8e2105160084240408980a2018c2de85a50bd238ac044808b011e21040f381e5046208f44828568811f014404484fb0bd20444045804b059e023c093811982520462093c4fb0222014402582cf011617a42188e2b00c607dc02881110bd2022c27d804b059e023c771408b811602240f2894903cd022e29084fb01120144088804b059e022c0978129025a01441ce85e91c56018c2de85a5159a05143ff843d0b7611f40f18511048d022e27d811100a2012c16785e91c56018c04584fb0222014402582cf0a42022403185e9068e141c09381c9050638c477184370a120fbc39b829d15220d92093c4fb068e0444028804b059e02242f48e2b00c616f42d281e3020216ec1fd8ee3137614241f684df026d046600d926c811314841f8806300a213ec088804b059e022429082a31129023e1a883e90a11022e30d8a9a811317a47158101207e2e1c4dd40638232019c028804102920224031811104fe049c047808b03ca05dc1398025031e256a045c06701160e9c33385e90c9209cc196827300ce022c4f18a6302821984460863f05961ecc2198198811f0144033804104f6123c04742cb871a104213fc11900ce01440448063024e022c4f1860a8117010416583e50115049e323811980a209fc03181190c2a37fc093866b03c9049e08c811102ee018c044827f0c2a052430b80510d92390c8c081270c3e38641ea83e30eba222c44b871711350f8e13f81190c2a41f21eac3d51116221c2078884823305dc2f4811100a221041a8850907c6052430f8e1901120c44718918108b2046414ec29d11c50466088817706a209fc2f4805100c621042848089086a05240f283e312b60fec37886851fda0fb430f825711fa21f446b811911dd11663228484886b018c04483f18c96225214ec8fd0e2e240213fc623022205240bb861f1c32018c04480510bd211640f28435032218fc0c784a3071a18641f883e304fe0a7416b43f187e2141e4628507119911663118111029205dc30f8e1900c6022402884110c7e0e32208c3d508b2222c44c827b0822221a30fcac91d1511661ea83b4886b256c02843f19522312a0bbc4fb00a2326c21a8176876b222c44c8415110905de311814900a20c44366828c829305241da80630112193c0bb845882930ed432781110bd2052471083ed06a20f04284414980a2018c0a487290d11052602880630c9e0ed42f48e2b0b4a05240f2884107e21b9c4838905051a187c25143f18c9e182a0a4c05100c60ed40a486e7215a1c3a0a4c5fb00c6022432783b508b217a47158b170b22052456483f088b3198c69a43b58112018c0288689076a0104033864d01150ed634485e90c9e0224031811100a21b1c36b84590e6607942c883b488b3) (ReplayFast.packedGroup 6 0x18243f8429f8056015425a829f0386463426f90831a761d7c0f48deb10be0c7c6078d5e86ff2c8c6af429f8b72305c01584b50aea055c0dc835d090e0a7c57e85b4853f015425a87ef0fe61fe46f587590f3e398c8f58079045a07a418f82b108860dfc603852b053e11fa2dcc96b182d16d66038dab1895150e65480bf0a862f8418388110ec21fc45ff85408a8732a4631853117c20e0476383070ec21fc45ff8dab195502fe7dc80be897b122c3578532817f02fc0d48543097916662458c691bbe160623f80711039150e4b58ab10a6515067d18caa8a67122c0538ddf0952150c23f44bd835212a452b848b0b010b1e6ef84bd014d02fe0d480bf058e349c0288d24858f14cc0c782c70a5f14bc6ae42c7805612a42ba815706ba121c16384fa8a6714cc6ea86ef19dd14ce254805120c633b2297c0511ab513ee6ea8b2901190b1e6ef80a70d3a12a435784dd211d09ee638805118e5063e6548051194d02fe0d480bf031e12a48318cb4831f33dc0c78157005615d42fd8c6306ba121c6ef827b014d02fe05f80490952064485e81cf19dd06462548190817f12a405f8d5d03230c2c2fa8a931532064425140bf82ae15d41638009073202fc0dc8c1519650f6629586af21a10b1e0ab81b90aea00ac95e84b506ba121c05384cf1b963c3a13dcd271f8a175423f418f89522a5c2458ddf014e17042dc84dd1d3d0426254848b1bbe029c35785c109ba14ba012cbb10a8209ec0128955021203a416384b3031e36c4167c4af1a01063e0748315244a1afc709892d1922344466e849f033e015427d4109858e03a4084819f1fd20c2c059804507b206cc1674109858e03a40c7810906161a8c07480090b320b3e4618cae8213015404c85df01d212cc2988047062a1afc709849f049e3e0c196831f0cf2199c8f582cf02121db46f585a71cea1fbc301895d0a6614e4436418f81d2317c28c830b18fa32540c78c790b330c0c6d788691841063e0748e1311e212740c743d999fa06b466242c7839603a40cbc30b22c602cc24e801b03fe065a012c27b12aa009215ec319095e340c05c804503c100960128d44831f0a0c4b34025835209ec2a08025191e01ec68741478632166474d4025804a36c4030c4af00c100964aa8024820b12cc7878d44804b12cc0128d4507b23c3a012c4b3020a051c2da831f0bf60c2c15e8d2d1542093c7738ee5004a045c2fb818f058e170c34f8ed8857b073c0cf8329064e0c7c2ef84b30aea3c3c3f887f70fde1fcc3fc8ecf1cea020441e8deb0eb21e7c81681ed057a29b450785a7198a00961858047049e3b9408b818f004a01bc0ac8eb6857b0154015815724a601e415e822c8b6b01542dd4147896616d418f8e1f0011041663c8a4918d6011c18a85751e1e1fc47678e75141e093c2d381171efa05641058105028e453a2ddd16723d6121c3b9883d1b72173c23f45b580aa47ac4b48d448a8315045d845a5895e3be483445419b6609ec4aa8c8f0a8209ec5748aed0a7e158686d80211fa115066d98501a2f2002227dc51901f2274227bcbf114bd09ee6178bb109ee09ec28084fb001221ec3af8deb0a81152e18682708a8318b4647860d063e40c4290c0210a23094c284c25521c9140613d85011f0e12cc6a29149090e18b4618891a8a0309ec25980291f0e266c2a08d4684f713dc284827b001236cc6d880290a620c1c8af875f0ec237ac3f8850117fe0de47508c8f00aa183476490828a133e1c6a2827b1b66451c3b087f10eca381c0de8db10aea3d2c57e85208a0312d464744f7985e2ec427b850909f6071c763875f1bd61402284c5090a2212cc2a0c3b1229114462848fff22f21442290c5750e9a343c4498db48a23451c3b28e07037a15d41d88db71e964522284c5091ffe13ea284d1791f0e3522280cc8f0c1a093c81944fb8052266c6d844f7a2f236ca26fd18d0ec22a92264d29b064a20d43de8f3089431b842d790f508661f8c24c8ff28867465c87a442f885e10cc74240bb8a5602ea08cc31b20da0104718824f1cb609d458c81e10232395223ec1c705f6028c3b387651d2a381c23e42959d66126414a447d838e35ac71d899286e700c41b9445f90aa1e4c22cc4b31915111625a898e887b0e640e0811a886b0bfc1eb80a088631b8449089aa885b197c028865c87af1d9c1eb875e882300cc182915f1906464a207c03513ad102e4288f8e880b319c1428c5887e306c44df80051e250fbe25a908285bb177c16e414b8bea052c619427984f240e21f6c0a51c160d4a1f4cc41180e243c5f943e589123d821f1cc851f022f6a1ebc7bb107a37ac02d43d585f61af21e4c5df105d0efe017828909121f344ec43439dd60d0c04442879d260a1c3cd43bb856e250a1dcc3b906950ed60dd8b8c874f0b4c45c43a5991a27e405143a189520c3c1278ea505aa072211dc4a9061e3b4c11d8e1486bf05b43b28e070ece3a5424581c706bd0a560e389bd05290e3607584848277054c09d437b805221321b9c1c114650d7e6b589930b4e228a1a8c2fd061e232a1a4c48b1bbe029c42783478b363f1219cc48b11d50cae4908dfa85af00a442a42cf9fb629d427b42cb864a36e214dc7670ec2124c24a8e950fe23c1437d405b85fe177c19284b710e621846fb8847091a4484318829b130e016c2168776855b))) (q (q (ReplayFast.packedGroup 6 0x439c46945239ebe0f2e256851f186a22740d584a31ce2110459682150796168216cc5df0ee637ac41e87ef0c5e18c44ae86f9063e15c416c82ea86db011407490e8816b29f4004401b803602d429181a9004a0db419d885910ca01b4532924d041a436c56490a723a62b246d481ab18121c1c6a285b914963b1c3b087f1252a36d22dcc57f170e42345da86828a473b041b6c0b5003600941b680511b62323c6d48523096a32343af859f9bd6104c731436d816a006c01281a90b6611dc64f805106da3734291c3050a010db625a8c8d0ebe37ac73181e90c1a0c7c3b087f11aaa2bf475540b5804a02d4617401b804a06a41b6801b1b5236cc5328f8709b6148a1d6cee1075a064c70044db8956147c0cc889d0356389c25190550426136c38545239a8a0ebc6d8401b86da0094617801b191e35146d4841303764832209c1e9113906ae2bf836880370db46d981a9004a0db46d48c2f215e006c2438c8f1b622bbc2ef84130012093c18480290a460c1c6468eb50ebe1b6436e8deb00ce183418f8f832556127c2fb8d32803712cc01485b90f26006c1838c908037483c3f887611d8e1fbc6f58029096601544ec82b10c1a030c18f81e909661e4c179859f1f0617dc2dd801b009602540d545bb9efa499c77145b9960a36c22dac4431981167e7238d7286db3b041b6450b896649c21b6c0250b660db40d484df1b9913ee55691c486db0db42d98c9e86db16cc0d484fb009e122c634847f0d5e01c4037836d0b4207ee7be81fb1f0513ee02a84b5016a06a427d8d8109fa1d7c3b08deb0fe2030c0f484591ab2430c57e8d211646374a27dc47709f6121c00484138bbe015425a802909fa0c143b3875f082620f46f58571164d13ee9078b05155a34c205ac5b31881009601280b517511396106852b10b215bc18f89a4816b02d40128d8a816b3b0405a4109837e06cc67b40b5804a02d4643845901e6139470a82f3096a01446cd8de51a7902d601284e508b203cc2548049016a042425485310a15042627d84e501e619646cd84a9009202d429881a90dc223fc08482cc89f71394079923089cb11646148c87096a00a47398d3c88b306a423b40b1896a1162046c04f1c6216fc188824f0cf60a3a012c02501623b0404642c78ec21e2c93e9144819701b419d8f06817f2d141d78b3a811b06a404680bf16ae12d47dc82c7179601440658191179502fe0d4808d017d10965c7807b16f902fe212847709f616d405f8307052a3e8c12440bf96b22e4425a80bf09ca167a2dacb5b179e2e4c25a83071bc913ee5a38b35168a2cec25a8de5060645e459e4477882211da212c05117950f660298c68811b023425981a909be0f647dc82c70197032c21242c78aea16d4503848b08fe14a416340cb89821fc47678e75019613ea1ecc3d9011916d62b8824916a6259c245847f0dfe0b1a1ecc4a90352122c1ec80a689f71d3467b408d8352023223cc75f021b014c3e2408d821a14c423c875d03ca13ec076808c8b2307ac389408d8b2212cc0468f810b3f2e4473d8b6c811b225432a8249136227f40464591821a14c433180ed03ce2cec2ba8891112a27d4298808d168a1b8444c87310de50236253808c88f32d0c7c08d57179110965ac8b9100f62dfa086c04d0c5a122c277810d08f102fe2ba8a23038e130493887ef000200cc6f580be81e317bc21240bf973e03c406240b1804a02fc76080b08b0319dc7e6450ba0c607821c7c95d1e1232ca1b6c48b021b160463440b1835202c408640f1863e03c2058c48b014e13b46ef84a900920db47dc8531217a078408480b11be90e2e2598d5b224e1fcc3ac82a919d90e066ad89b31a4904360d4850b0b2200a44cd850b03521644086848b0a620e046538f41212a00240f38301061a0e2a086c1a90a161644014899b0352142c2c88531071e198c7e4810c871f015401484b31d8e420c3b081e90fe20e3c26f8d5b1bae07ac5918d248b2303b42c885fb0c5a14c4370848b18d211fc00c8071103a176c23c8eef09de198c0f388988b23137c623454384aa0baa272c4e524750d8618685ef009e16fc7188361148514be245859e86c30d847be450b835213ee3168477891631a42c3847f0d5e0064038881d0bb611dc33b849d0ad2159c104870b134244fc75c44df894e122c29740dd81ba404205fc0251d8202fa067c3331236008406742cd89521b24538818f8b9a1e6a05fc025017e063c28584fb1892137c027802900aa12d4245858711a231a423f8cef00e220740e184772106127416644df89be00a402a84b5091600248af83050ebe39846f58dd9018616440f48c6908fe15a400c8071103a26d2297c6af0119137e0d484de89f713ec0c7450b804a063c65484fb8352104624586af053f122c33a858708fe0f4c2ea913f1d220a5a0c7c0bf03520a7c0c7852f0822137e6ea84a709f510462ba84b5082200a4735441180a2311a14fc0bf0a860a7c6ae896b00aa12d46248029037a420c69d81e907e3349c5918dd886ff1614285429f817e03b42a1829f096a137c2da9179082200246af915f060a0dfc3af8cf71bd60fc4764885e882315cc36d841100110dfe0148055096a00248af83050ebe39846f580c303d20dfa2dac029096a39ca26fcc1722f225ac25a848b17e6002402684ef08f2169c2da857515fa) (ReplayFast.packedGroup 6 0x99403f421387b6311a0fac2c114ca03f478c8201042e006c24481a906663e14770821307960dbc2c083db0662311c92c905723061d7c0fa86d3149e094c38385b914c107d66ea868d012e3c6408584670966297c0048d2516362c7c2e381ab0b560a0c28d81f505e10f6e01784891bc60ebc6248fa323962bac62543cb858203f478c82c101fa0f2c1998a5f0b8e06ac14182e887972a4c14181aa878b0ccc1278ee11dca4aac37e42018582006c0d48201078a08046ad43c59bc6305a119ce3106ce08ca1dbc62d05c50b0607e82c10352147c2568ea50a450e2e25681d91d0e21ac28f91af07890e060f48e4f1cc50b0600d848900be0b021bcc77f1f3d0b0616080fd215e311a194c05118910c9e0a8889d04222b2489f42c180360b046f18be085830b0400d8de3064e45e4624432780360b046f18489147a28e429f80088583006c6f18be1027b177c2598489241e1fdc41e902d0fde37ac4cc8055011e24bc92b91671cc604fc1ee8329064e395a07ec0fd12aa0b041bc813d22f2006c244802f08d201448f9846f0fbe1fcc6a9854085830de409e80fd00360b041c08051005e122423489e11e7211b21c0c05110420e02160c01b058204f21bcc13d0036327c0288dcd05830b042804315896a00bc244914d03d2486473181530eda443c5924155896a00bc24487df0fba1fcc94483e4827b055407e801b035204f418a8ca8866f072c89b431586f20c5462a878118dd0c5618a8319095e0de402286ef138e067c259802f0912119c6378575224e1fc43ee846f0b4e318c7678519220a34fa18ac33708d20e2c2d391f3062a2a8c65380450912119c6668a5718c64534080820b041e0f6a1c5c4b305110de64108337896600bc2448ccb18a90ae60229238827b006c07e8155066e12241bc813d05720e2c6ae862b19dd0e2e24486ef1aba26cc69342b98912358431589b31fc633c441c8d28827b006c07e8155066e0de409e831505720e2c2578e27049e17bc6fa832c871712246ad862b19d90ae6023802f09124acc23785a705720e062448380827b006c07e8155066e0de40048489027a0e2c2578319076e3dfc4cb84d72032357c3f085ef0caa381c6fa8ac3209d0ede65f89b30bde37d465a413d805e1224959846d08de133c2d38381095e0c64377813d0aea0d740a985ef1602433c314832d1c86247a09ec4b5155e2aac09e43818702356c8a681e91fc50de624482b31aba18ac4b58fe319de20e46934337866e12241bc92250d7e278480c8cec86f3002419b80e908d2169410b84b516362c7c09e433789120acc16080090d7e278418bd01919dd0b0624489e11c090ace25a8099005e122423385df241e427c716828924ae1fc43fb85351cea20f494b902d08310a3683c84d882ab006c07e828d03fa05546e682b3193d0ae670d85ef17110ace1df8319095e12242348d550bde1dac6fa8d1d10ce43140f5857919d248646e88153160217e40e4428d81d211a40aa8dcd04bb48942d2415583fa055464f83bf001107f625a84b31945055624489991c0a278465140fd803603f40aa81fd0912014402f8f870676378c2348859041a1ec482b884322f203920fecde300a237320aac01b01fa06a40aa8051188e3104432833b14ca493442c8a5f0bb2298410681e9005e122460b83e9180e30142ba81750a3241442678e991896354c7848f3482ab03f400d8c4100a200bc244846922f23e8c8e5846f0fbe1fcc6a9837881fb03f40fe801b02aa13dc12e40cf840e033a12ecdd504ba122425991491f0e356a12ec4f71b99055607e81fd003606a462084f7005e122462684b31f0e3064315912717ea1fc43ee846f0b4e472c02582c11ef903f600d848900be03f4624413d80aa0264017848908ce12fc92d808f125e1fc43f782b9056609743ee8deb002e398c8f5813d066d03f600d848900be2f8400d81fd18820a3402a84b3005e122423384bf24b638b4047892f0fe21fbc26a84d709a20f746f58e6323d604fc19380550132305c51e815501fa005a146c3b717c2161c2598c47062e00bc244925b1c5a023c49785a7099e0ac40a9828d1936143c34a848501061ae42e38f66876f2f8425980550b0e00bc2448467097e496c716892f0fde169c8e584cf02a637ac3e2850f1cc617740f485690ada127436883b70eaa1884531836f048d0cde3a7878283fb006c0fe83371bc6312219bcde3075e3e1c60b41fd8036378c624801b1bc60cdc0fe848908ce483c3f9875907963334244802f1c5a135c92d85a7049e0c2454e8c0717e6012c71e43cb8bbe122490787f7107a40b43f78deb0fe239d4017925b0b5216b47168467146e2f7c04c8055011e24bc20c8e6323d6427c1ee8607085604fc19386c10cc907f600d83cb1bc61224624846713320ebc60e8c0d199a07f45fe43cb8036378c19b8c49005e122423389990bbe483c60e8bd9145a28c492d8e2d0fe2026420c8e750f8e14d430341f783ee386a012d09903b20b8a00dc01b004a362a1a4c5fb069100962d9801b004a365a171c2e30795006e00d8bb1003600942ddc5b3178102fe59a80bf168d16862569161219e15fc2f88e590fd5006e012801b0b4216ec9498da88b7706a425e45a18036255400d802503521684291c2e30a4516862cc8da885c7074c2928107095a15fc6fa82e316a6)) (q (ReplayFast.packedGroup 6 0xd9c3c4424596b62e044d98b9284132e345bd8bc516aa2f1c0c6c44d031904f65ca8b5d13662e0a066c0cf016201f400d80cd076204f20d7d1830ec21fc40cb8b8d05162f1a0cbc24912b904f65e0842516ad03360cb80cd16822d1459d80e3167a04f41d79179168d033601a8ef717862dfc5c885190aea456c06684b317a23e8c5e74197832e06bc02f8b41166a26cc59d4197861a014448d8a0b02ab008428440e3860625e47028b470fc63e8c74a911d1691033e06780b11ebe02c403e801b01c642bc067c0b102aa03a406781cb032d05467d19179178e2e6c36e8150819f01f4067801b016205545e089551792082437080e906160db4122823d16d62df426b830b0a3210cc2a288071bd23dd41fa8a9311e22e8211ecb7d0bbe119c28c8ba31056201c8b6860284130824185836d047a12d412e857309761fc476787dd0e9a40645af425d84ba0a145c08fa3170509765b78fa316e10826185836d041109160d981c516bd08f677f8b4c841312cc2338ccd0ce1080e235860282ab006c03e80b1019e038a09ec05f168a2ce4370813d168e45e43a581518606490209ec05f168a119c66640e39792024c5a140cf8162033c074801b08d20972067c94900fa2d0c03e8bc100fa01445e5807d047e006c01a81a90162038c0678469061a161c09e81e502a2116c32a91331cfa07341be839b048904f60b7813d02a3019c2b9850a827b161c1868655047a39f446591db0602256c00440cf929201440678b41168e2ce40aa81b30a3204f46b48b48827b2e1c0b7858713ea116c32a823d1cfa091c8ed820904060c342f7854b065a44cc1978255082e1a0c278891e819f033c02f40e3929201f45be807d02a2006c058813d1686006c24380b101c6014403e91830ebe37ac2408b57058330c40298981206106be02f8b3882ab2d041428b3682a306cc569413d81c603f602f8b4281632ea403ec0fd003606bc0aa851f016201f42568ea500060bc203ec1550afe006c07e81af00060b046cf80b1085a01f42bc8d3c8163055428f81a90b0602c45a9813d095a21ac8678c89094504f60aa85830a3e03f400d81af000600bc244813d099e248c3ed8de909d638b44a48569092612d40f48bdb18a23f7462e413d803606bc07e82df02aa147c2c180b116a6054410b82c108d206a46cd81ab085a0cac56488f3064e23bc12b913f1c7e21f453788d6816305542c1851f01fa0b0400d81af000600bc24480b11c5a12fc26787f110d61d8409e9183033e15642b4877f03550b060aa8c090036055407e81af00060b0416282f183520b8a162c1551812006c07e81af027a000c160802f091211a4162845f09f62dd2162c2f105890b0607e801b035e055418a8003005e122443584cf07160b0218ac1551812006c07e8155035e147c2c78003005e122423480b1027a12fc22f87ef0ad24364178413d800630b4615813d17b50bc65ed83070a790b165ed900719150b060588e2c8567147c25581ab113a17fc2758378835f42bc0aac1af02aa03f400d82b31b2e12241608d3d0c563352160c4691a7a0b0418a8ea8858311a416084b51d510b06017848908d2119c89387f10fba11bc6848ecf0aea14644d981a71a7e462c29e42b382aa01840aa81af01fa0994155c0f3095e389c14cc4af062617bc5204265895e088c1068df5048701b41c68858844712bc71383130bde282c196802104aa014487241af835e03f46cb420181b617f442241af82aa03f400d81af0402161c10b802f0912119c0d48ac907a63a9c04c84b500aa088c6cf842d0ae63614908835d10461fc43f787f3027e1f746f583890eb211b423791eb13d6133c38a829908560f741c983b3227e143c71f89c2844712d424483812245080600180b1005e12244a48223048638b426b820119ad090e00180b10b0e00bc24481d502de12fc71687ef099e37ac09a850f1cc638fc0f4856d0e5e090a111c00308d2119c29e87af199a31720d7c0fd003612240aa875b129206bc684828519a906be07e8a6682ab03f40aa801b185206bc6cb42138446460a0d7c1af0006122469e8747190d06be02884891a7a2d948a4415581fa30a407e8d9701fa05546cf801b0ae606bc16f85871b0e367a0d7c573003603f402881af016248443f88761038e460a0d7c01b005e161c1038573019a145c2b44163809638c4149839d02c5055607e8c291b2e03f42c481af040e0554028801b091206a481181c724b2415c26785a704ca0dc40b789570ad23a3c2b6850f0a52103410942658036071c8c187610fe2122425f42138b12081c6ce806d12ae15a42b68485093a1c141558621227e2ddc28741af81fa006c2448469035e2a2c5ed41af929212240d7897f058a30a20d7cc271a0e06bc162420199a631441598cd882ab006c07e82df0006080401784891292212c0f2815508da10fc6cb420181fa006c10b8469021644ec1008d99185614f456f8adb1e4a342a100d13b0216006c07e82170006080401782132246321c0f484b500aa30a4151908284271ebc5708ae3185a1eac18391ec840304f41f140fd8582255407e41f58caa1bac71a858b0c4e29a439a85550b3a17b207ec2c101fa0eb416081f506120f120fac01b03ea080416083db04263b84106874923061d8c3be87590912415c0178ced001234940ab80f90236) (ReplayFast.packedGroup 6 0x2c60058a65019e01f405881f70912014407e820105ea34dc3158cce816301b4532806300fa17ec054805105ea308c71880b102c62fdc0718781183502c60288ddd14bd002e25982890b4e04241a0807d019e032c08482010912483c3f987590fee20f43f8802f096638b414482f304460864346834d0bf6119c17a8abd1a62332483c84d301be002c18f80b08213032c0318c40819712cc14485a701960d0403e80cf0912483c0658201005e12cc71684d70fe23b3c14485a7021212bc17982f5197215d40df85ef0ed618a428b92148213033c06580fd85e6086411140cb891201f401784b31c5a135c90787f90f3e0a242d38063069a17ec05480cb01ea21140f480fd02122b445f5410980da29940b140fd80fa0d3406580f522e20c7c244920f0fee1eec067806312a20d6417a84491819033e067806300fa014407e8109194607f46218051011e0adc1df8d808213018c03e834d0912014408480f31892052425a89a70219052603e834d021203cc02880631892386c0178489097e38b43fb87f309ae1eec3ac81490e46269c667414980a217ec13d83bb1901043602885fb04f618ac62c410982121224028845d021a04f63d38316821b2524202410980c60ca207ec0cf00fa0e1464f807d09660a24244802f1c5a483c3fb87bb0b4e0e140678063069a135c07e810906260cfc62a410997ae2f547a2894317b20ac414840fd891201f401784b31c5a135c1c280cf00c603f422e8c5481fb0e145f040cf819e03f4083c0511b9d03f603e80fd019e12240288d5d1d2e15d43fb87f90f761e7c22489ce81fb033c071c06304020ca206fd17110b203d4189876b032609c2067c48900fa483c3fb883d0f7612cc03680cb090a173c272834d0446255c07a831f1a260d5418889508197122490787f7107a12cc0a440bf8622256c71890390526282c21b841680c701f403180cb05f612240178855017e0d34017848900a212cc907838525620a243f882f30b4e098c3768c770bde25ec1278b191cfd032e03185fb0152299402884da80c701f4031808505f6032a066c489096a471404787ef069e3c42065c489005e215405fc051195102c604589590f8e18cc31886c30b2a1f22045c6a50d4e18d2031c09d00fa0d3403180f5108a07a48b8806d01be12240288dbf180a078c763905724b21d8434687f1241e121444785c701d61b2c35484c50b2619dc27c832d07fa200418888891026254436288dd1a4d021601784890e85018e036809d00fa0d34017848900a2255c103831f1292161c12180630ada121428b852905062bdc38585c70e1a256c19682f32562294c1f8800905f63b1c3af8de90ece1e9415b903507da003c006826907fe062203dc07b011612b4058808503a62a640d480b1019e01ec05f808b8116021406780b100fa006c19a85f501962e3c5a181bb23061d845ab87f1096a2bf46d68bcc8117021403d80cf016201f400d81a9019a44f45ab80fd0116038c44e81e91686017c76b83ee81fb0744080881b207e06ac2bf810709d61ab438585590dd21c9c341850f02ea42342eb8b2c81c706ec0db8b36819b119c59d8b93006a12cc89e8b4f215e2e4402f85df060e121c050857f08f21202042c0cd00f64a4c04240cd835202c4067807b010a02fe4aa82e2810b006c03e80b1019e01ec05f8b43010a017a05fc0b100fa006c05f806d21b60144513874b156a038c5a240bf80f642bc058807d017a033c05f807b00362f2477b8085890e288203dc07d1782006c03e80b1019e01ec06680fd03522e3c29580511f463a947e886f30042021421c810922f2014437084691242119447d80ad12c104260288b6d21b618aa042c30b066a3c9c1fc8fd104a6007401185f5239e01447d186f3171e25548a681cf04160f4488481cf1fa200842ba81bf02121b84042895e821306fc8a681e91fa200840288b59096a436c08440fd80fa2f2c07e801b00fa02c4067807b019a2e3c0868bc916d6135c2ba838e821b2e3c4aa81bf229a07a4259810916ae436c9238f0e821315d489387f10ff23b3c3ee879f0452054c59284cf196611b45ac80010ee903f603d8061019b01f45e0807b019e02c403e801b08d2033402885f5096237d2066d13d019a042407e81bf0aea2d1c5e782d1060e1b843b2876111aa381c3f883aa81fb04242ba8469096237d42ee810d168a1b844ae87f11d9e39d4659860308d603f2086c4b3037e119c168805f1f0206bc3af848716b21614086848082132cec5c98f81172103365c78b43227a0b4402f875f090e37ac5ab82c121b501ee03e80cf0162006c066828b027a15844aa8151021208240c6819717022d6c03d8b92832f09240cb85df0fe23b3c73a86e10406151a0c6cb7f17222f3c5ac818d17a1054609e8487061625540848fa3179205445c68b7b178a2d540fe81eb090211fc01080530b9e0b640614151890e05445c08b5b172612040298a9482a31b8411e413d92aa2e741858469034a1bcc09e917908ca05444908249151e10c4181800116a22e1454a8b72827b04241048249027a1b6c6a987f10fee1fbc3fc8ecf0fba1fa46f5879f0a8e3d2c3a6901919ee2d3422681ed045a0f7c39241a592aa3e8c122410982122e340d28b7a848b2f041228467199a2df2145c0b1019a0c2c0678051095e0af4290825da062)))) (q (q (q (ReplayFast.packedGroup 6 0x2c02b8af10076122402a84b5069a495c047892f097e0ad415d87ef1bd647ac731832303d204fc1d98097224610b44794057807612d42448057097e167c3f74057842e01f401d87a71246133c017848908de015425a800b069a000402b88e11cbe459c92b808f125e12fc190832305761fbc6f58e63027e0e4c1d984b5091212fc3f78deb1cc607a4497815300aa459c18f85870a1e3a3c490808b224610b471f89c481173b9c624405791be161c3d38923099e11a402b8dd507a62b246e68b21227e3ce428781d5008a04cc09a80ff07ce0f4202bc7a71246373458d8b1f188e135c066816a807700ec03e834d0016015c5788003000215fc28f834d195231bc761808b195500ee03e803b0016015c1a680030912327c6378e970aea2502045c42d1c19015e000807d001600ec02b834d000600bc2448ca92526252444e8be103d2397c17f808b18c6124c40c408b9cbe0bfc4898e6d0db2490a02bc07d00160d340018057193e0004005807d069a000c01d808b0b0e12244a48ac907a6295c6318a55227e026c62a880d121e15cc0f491231955026e470800914ae0f4c017848903aa153426789231c5a1f8c24a8e9523ed022e1a680031951015e01d800b00fa0d340018c9f17c200bc244816d1cbe0bfc3b089131cda1fc429c84c28077002c03e834d1bf9000601d807b069a002c00080570006026a02bc07b0002022c07e8149000203f4045807b064a015c41986a7143202c207ec07b069a002c001808b00ae12cc5a7894b16a9000603d8109007603f443584cf0002121c088808a821301ec04585df007603f443584cf105e0764256800b069a000c02b8ed316a103f64a4807b01fa022c0848149890e0446240847f00a6173c6fb90c90595042603d83250132022c02b8467241e329484f88330fe21fbc00686a70f1637ac058848d070e28544ff817f1ff503f6005807b069a000c02b8b56800312cc65280011c59032e00f8053211632ea045c00b1792015e01d807d069a002c02b8af10006032c045809b807e0eda045c8e1091200bc2598e2d099e483c3f987590fe21f7473a82890b4e0e14045929b18da31ec04d929d18a5026e02381cf0572040479180b300a609da045c489241e1fdc41e84b30bbe40b414485a911c200bc716868d0fe61d642d3838508ce022c6368a4d18f6318404d909f098e14743e587fd051a014c7da830f049e23640f040cb869a000c1c28ca6812f19644794057891200bc2598e2d099e483c3f987590fee1eec3f8834d00060a241c2805711c2025c0ec84ad2416145c2928467213e026c7698c5a812f0e1464f808b8912324a02bc4cf069a000c234805710d6328202bca5b14b2085c34684cf0f16119c26884d718ae05bc02281d5164a04cc63280f71a7e17742f285e710261e1402b81b318fe376c7fd403b8116002c03d834d000600ec5a28b35012e104c2468773107a211c37c81aa81630c9404c84b308ce483c652909f10661fdc000805d107a496c71688470b5a16a44be84c71049025e045803b001601ec1a6800301622cd201dc00b00f60d34001808b007612cc2338097006a032c17f85df1cbe245c50d84870ece1d7c3dd883d1bd64704816851701fa0c941eb848d06ae087c50140fd89662d3c2bc8b5d12ce3d9423f40cb80162f24045c4b3001601f41c2834d00060f545f0405b8a4a0744080804b1232093488488570dee0f4201dc00b00f600ec02d8b430a62085c2598035011603f417f85df122e286c75a87670ebe20f46f5884707ee1232045c00b010b0d340018b5680b70e141a68003010a2f8201dc94900f6002c259834d000600ec0658b43064a12cc233803501fa245c50d87670ebe3a543dd883d1bd617840458a1500b503f60058bc881972cd45ac8b5505ba2d32058cb4513e2109c5a0403b8912483c3f88e75070a0d3400184b307aa2f7c94d8be280170144084807b069a044425980fd0016014418980cb01623804744827f0b4e0724618848724b600ec01c8b62822301ec088814901fa018407e834d0555052675f8487096603f4907806d090a173c3fb883d09ca088a088c07b069a03f4028875b022204f62438481020f0c4c0834111929203f43ad84af1c4e01ec0058051022205245aa8ca500a612142f7813c829312cc25f87f10fba03f42578e2700160144233901916962d7c6528d3f00a61774242813d862604ee2e3832c8223117407e410d8ea209248f8410980162f2a07ec051001603f45e541078bde008403882ef20e648ba07ec0fd00162d0a07ec0fd00f6041c17d91ed0ebe37ac243800b0902014c6fb8b56820f0ec407ec00b00f62d0c01a874281c712bc2f14057856e0bd43fa835b00fe015c223815a819f17bc3e140cb92b638c47008437206d02c62f783130221018e15b87f5027601fa005d0af0016033c058810700a201f417a82f300c60d3424480cb067e038c70d906d01e6072c09e840481c712246408ccf0f4e4062065c2f3069a12240288be505ea1e9c611901906ca093c2f78bf720ea0a42058c2f300c601f41a6802f091201442598385051238b42d380b109ae2f7c17a80cb18f502c6179834d00a202c419f82f5189e032e1278eb70bde41d2058c2f3069a2f5417a85ef17b225ec02582752071002e53280cf00c601f4028800b0162310c17a81f71b01) (ReplayFast.packedGroup 6 0x1d401f84bc80eb122c23f84771bbe175433685c480c704444fb403b8002006c003807b02da1d7c6f5803b00ea323c2af81e90c1a0c946d9802905fe215444e91231b52275c033403b807601b40038001003601ec0b687610fe21d9c3dd802905fe01d4031834d12ae297c04690db0c7a190c3228da90f26130c4eb8c830ae236d436c8ede8077000403a8db300f600a401d407b80ea018c03d408d80c6000400d834d12ae297c32281aa80eb018c000801b000e0d342fd8ec101de01d4252924f069a023403e407580ea025c5888476812f026c000801b000e0d7c04b409b800e000400d8063069a3b0407780750bf601f40ce84110cb1025e03a8063147611da03ac097009e430403180070002006c03a809b0142305c63782ff05ad028603180010036001c05487f10ec205b462080b117c1026e03a80630002006c1a680f5000e17ec8b883450cb20ce203ac097009e018c000801b000e121c1d88075013602840318001003602c40968c408137018c5f08029013501d604b804f0002006c0038063090e01d4050cc1708fa355203ac097009e000400d800700c60ec403a809b049e02c46208b0f16260bfc0508e6907ae31a46e88dcf224601bc6d5923c816312d4000801b1296001a04dc0630002006c0038c9f17c231bc17f80a1037a39cc2ba829a812f018c000801b069a03d400385fb05a6254400482f9063a229a031c097095a3ba40314097819a025c05884b500aa026c03180011b52039466d81d71292343c28c80f90e31039600380010036026c03180b100aa025c07282fd090e0d3402385fb0cae3bac1a1831f073a260c1588ed881cb01547078062819b02c404d84b50002006c0038da91296351204bc097013602c40668001003625441a682d3096a015403180071b52002417c802d057e276418f85f50dc203940eb90db1292161c01083d305d633cc88188da81cb000404d8da9012e033407281b31292343a072c097013602c40668001003636a4004816f03aa001c1a682d312a20be401689d9090e1b842fd8883124e24d405786c908a20a5a066c0070bf61194000801b12a20d3416980f300fa22d421680e511da15d421040b18136025c0008c8e81370124860809700c6000400d834d074202c404d809700c6000400d8951001200b44ec8a5714aa0a7c63740b1812e018c000801b069a0e8424380a71bbe001c2fd82da8137018c000801b069a085c600809a815312fc74b84b5193d026e000801b069a025c10b80f31c4a018c00385fb05a6254403e82cd085a22f4245862d1bbe029c7e285930b3622dc2e8882910c61c3431681690e0222fa04bc0010136025c6d4806d095a4374031409780da018c6b2809b000e000400d8d450aea0bf404b409b80c63d1c1a4800680c7001c2fd800100360d3432c80a9095a018c058809b019a0d443bd80f2819b001c000801b069a17ec169895108ca26148f9836b1e41026e04d80b1918e02a2031c0a921f63b0405480070bf6000400d834d0cb20b4c03e8db301b60ec490787f10fee1fcc3d087bb0eb2254403f8153001202c417c802d03b613ac03140b192a2245400482f9005a1fd44ba835b001e02ac11082691266045465f40a98152166404d80010036001c6478055064a05248b340a980023b0404d8da900021d6c08287f11cea001c000929b0035026e0008db2812f252c0df8ec4811f12a4045c24f061e3a9483b81c88017036c89c40078016001c5e4400b8152001c26f800a80af12d45ad400b80022ec2003c00100360d34003808b00ae12a4005824f061e3b4c16a8e1501e608ec11781c90ad1023677486588017001c02b80490952002c245847f1bbe0d1c23a408b9d82015e0008db10017001c0058056810b0ee482540578002006c028834d0626041c25785ef219e37d409d848480170994003c007188e002c2d9800700ae00a400580a91b9a329c23b84b51ce6356a03ec34d12a20e9a02bcec10017001c0008db0800f000400d834d00a2015c05e807d011a001c02889511892002c004400792a2129c02a80510052002484382f7206a1d9c3af8763090e1e946f5877d1f5e3f2467783990e222284003407d800230bc000801b00a201546d98df70eda1d8475640578152137c02b807b800230ba02bc051000236cc0148001191e00ee000801b00da436c3a1400b85ea3c82000c08b001612b401d80010a3e3a945e5400b80fa01ec005834d05be022c01d8c09085a015c23188e308922e3a02bc07b010a015c005834d05be11a4045807d181210b4195824f03561c1c44e81e90bea12d401d8949065a052c179831f2222112c5e6408b80762f04045808500ae12d401d807b12962e3a045c03b1782161c047848700fa021403d834d0116002c23486750d5e11fc1e991e90baa44fc4d082970a2615741f38e230d723b64033842d124215cc4f2408f80fa015c25a84bf0fe21f7480c803b16d6161c1e98ac9010a01ec8b4808b03aa05bc02b803b143e00242a684cf088a07a471485688117022c01d8bc100762d0c02b84b5007600d47398b8e811700ec5e0807d010a01ec01d84690116121c35786750b0e12048f48b4307a601bc2078cfb227e3ae4033408b80f6015c25a803b097e1fc43b089e916850216005803b179101f601d80011795015e005803b010a01ea01dc07d069a)) (q (ReplayFast.packedGroup 6 0x89c2c381c120462b241e981448383024c017805502a2088c48b8949113a1d7c0e0818d03d237ac6f48496844f00bc02a8149044e40940ab820509ae419c24387ad0ec6169c4908481072a1d6478e9090844f027405e807301da015411181490a3e15fc8128157036a08142b484870eca30240d581e908fe2884768813f0452190431d8df5044e1c7c47f855311290c8e135832315920ca42c3894907a6051480c87e11c0e135c0c68519035a243c2a281e90db6448c09f41459292161c29884870d5e120415d818d227e051428c81ad0a1a144c2ae841b0d720f9c09f90910db62484565432989ae05240ab81b9218e06346d5813f0db615dc226915886470c8c111838b01350c8e11180bd013615fc28f8b5306b20ca4191435d8b4e102a0d0c0f90342481a17bc46500020b4c45a410985fa0c0c084426ba1da052a02cc2f700b209aa027c0bd009d0d66256916084431b74370822085e32484100426784ce194c22d841f0d223e4401482a30dea0bc42f985290ebe36b475d8deb256d0d5e01880f913223f3c3a0435585f6064a191c51f16a60da42b487090c820c8c10a4351808a040421781cf1e910d3e2288d6e869317d483b916103c6301444541a7834e33e4404822a868f0c3c25c88cc855b073c7da41ef8d920ab20aec4a903c22a6207bc0f702b901762ef8325096e112417e8f3122221edc3da81ef1cea37ac3f3860717a642046fb9237108e16a402e9217104e174a088c291006a0442032c2eb065a10a40328e3c868b03cc70b813484f3069c0de828a809f013c2df827885d30c9417d8472858b06d4162425984b247ea075c2ef01d60ba216ccf8306120b6205dc1e907ea02ea1a1c04b0612093c7718e3d022e46ea1a0cd3f0eda44a2042c5ef0622256c718824f20ea10dc042433992a237cc00443339c3a3eba198d29b0dc227ea195c5ef219e37d419342bf84fe002402b8270838b071415f407d80e601f212ec30d04b90b3e70d82ce855b013c1564329a14a1682013c58b004d0c9e188872c828319e40a0425384a64182067c4af019d0c8e1e383c2828706fc0a142bf8072331a130c26114e5044608a8111057e10d4134432182123ebc07e431d8c962c5218bc3010ab61d9c3b187a50efa00ce73c88a1105a00ca18ac9510af500ce019843c812b03dc07c809503190be6100809304e10bc618380a485bb112417a835285b712b41d4869b0d4240ea16cc5f7049e29fa16bc2b701c90436769810c8003000466142d18002101a165c00109950b1600084e28583000456e42bf8002283215ec0011b890aee0008afe8573000450942b580022a32155c001160d0a7e0008afa8537000461e4297800230ea14ac0011aa10a4e0008b0a8523000459f428d8002304a145c00118050a260008c3e84ff0004671427b80022c3213bc001154d09d6000857c84e300046e1426980022eea132c0011af1098e0008dc8849b00046a7424980023392122c0011b25090e0008d88847f00046ca423d8002363a11dc001159d08de0008c36846b00046de422f80022be2111c0011b7508860008dc0843f00045d6420980023692101c0011b4108060008da283fb00046a041f78002339a0fac00119c107b60008b6683af00045f741af800232f20d2c00119a106760008da6832f00045de4193800234e20c6c0011a2d06260008d0c830b0004658417f800234620bac00119fd05b60008d1482d7000468d416980022de20adc0011a0905460008d90829700045dc41498002353209fc0011b8d04ee0008b02826b00045db412d80022efa08fc001171504560008ba482230004508410d800235b2084c0011ac504160008d7c81fb00045cc40e5800234ba066c0011ae902c60008d7a8153000455d40a18002309204dc0011871025e0008c98811b12ac0fa407b8382004a03ac4af0bde41ac6fa81e080c707ac8414013873200d408f811b08d6004c53c40578606135c0e284a0807f2074242403b81ce12b4709402789d24a2a00dcf0b07a1001e164804116560c2492e8ee2800343b4000800700762ec2003c007094a3ba402b4007807e001c760807a800f009c25a807500763b046348b55169e00640de8027092a124c000801b00ea001c17f880e804f015c000801b00ea001c17f809d069a17ec2458063094a430427385571eee3d3c00c80270906286c2ea86930ae242c42e28515100a2a2434f81dd046e08d418e850680c7018c01fcec1007e01ee02b8001003601d400382ff007611dc634894913ee285c0c28a0100a647ac6f68fac807f15c402b848b0d5e00ec01f810d0e0231a423f896700320e442ea849d1e6d018e000801b00ea00ec0038a1b098201ec018808d10de2da400380010036018c03a408d8002006c003807505fe1fc43b080a3007608fa03dc0750076000400d800705fe13043f8876101460ed4000801b000e018e17f829480af00ec76080630966015a031cec100f60234245803b0002006c003806308ed023603d848b1d8201d42d980010036001c17f803b02222d3c9248b5480f700ec512807b08ee2e4a03dc0010036001c03a82ff007649242d98bc480eb16cc760803b00ea2cd425a89f30002006c0038b4100f613043f88ecf1cea11dc9488b3a80f700ec760807513e615d423b8b3a80eb1664000801b069a0e842cc80070bf6) (ReplayFast.packedGroup 6 0xcd4379887106ae09fa02dc01f009a006c00290ed060e0e943b28e07006a02740f282a30b0e014405e805b04461b8428c8545099e45e4077888d0de646d40f7408ba1da434c23b408381de0e5a033c0fd03da0e6407c8fe50846046c0f485b480b7007c0c6404d80a2001400d804d21da161c04d84a9153e016c277816f03aa3e741438e9304fa0004111818f0a75016e00d800501362a7c02684a9219e43b400f80510446016c00082d302120b0437080670126236a033ce93059a25da02dc09b011e006a026c00500363ee404d401f929200160a48067003e0134028801b000a05fc12281eb034616cc11a8713058e09243cc9063045612748d78262800b019c02680bd00360014041885b027e31a400c802100b5020e026800500ce43b400d80bb015a16ec0f591a70052020c3af84931bd637a408280c0800b0134033801f0036056c0f581a30b6603dc11e81a5000a418c8da8d9e80cf05240288271003e0134033819b02a101360a48051003643b402680a3091611fc05383831bbd013604880bd003e43b4028804d0a62006c14b80a1051609e463481eb00de069c0458289236a418a051c01b003e3002048c09b1c22006a026c0350445007e0a4804d013a006c028834d02c202f400f8849014614c40f190ed01da0244155817f11f2122c6348e71134200848e44091813a14c40f1884901da014437080908147006c02880ff00360c1c051875f1bd637a487680bb03d616ec7f080c10926041618f818707ea3b7463440058a3206f42bb86db24e61efc40380051bd248d207fc5b3046903de018881f0926020a05dc5b302d902b60cf81a302da12940f9401f809a006c028852b00ce43b40568269228e31a43b38765003e00846d587d31da2098c9318142815b013403381bd0a62027418391430ece1d943e98ed102be0a9405d8af281070f64841406784463a8c00d404d80360d340b0804d04ee14cc146404d8036019c298804d010612a4831815c812711440c74083809a019c2988051017a0a5c145827903c61b8404180ed0123041444c40838036010c248808303ae13bc0b9865b1d1a0244099408b81da0a440eb81df02ae21d44408e7102f5020e0f58051052e3f946f488071f4633e4144404d809a064400d404da1da019c028801b017a03b4041804d09de3e8c14b86e1037e040429882890de615dc22688f71132239c217846113a5020e87680bd01da014414b80670a62075c0dc81e70dc222646d586f280cf006c1a68161006a08dc14f8532806b20dc00dc20100a209c40458145006a0144135858707a62b24876913b02de027404982df02e2012c32b8067044605444f4818d0ec604ec0d887df0106121c59892592142169c26782b1240a1534094839d0035020e876804b0cae161c0b78a2908fe144c4d084f11c823a2c35c83e70256020a033cc0907c1016e0a69122806b0804098808b21da02f40a2805b006a121c02f814f0096019c08a82230ebe05446f482ff029606345598153029202740de9259099e03dc91a406789d615fc60481ab113a1c2490f82150a1e03fc71f8136806b016c87680bd011602740768051028a1abc09c84b1170e11fc24085d50032433c01a81710cae1a0c27881b3015900d65c38035069a3bdc11181251df61a0c3b284f11c0e06cc033818d19f205220d9c6b506fd04e6510805b811643b405e814500b604e4243805f044605440a4819b90b6057e6d5813e82730144045809d017a0514876805b09621abc33a852b1bea11fc2408dab0c820064037856f041e04e41498125045e216c4884139970e040484783d1211a0e7a02dc101013a03b4028803509d6074470492a707ea066c243805f02e2012c02d8139060e09dc11d8395037611240af419b83a2149448c92a71a9613ac3578675134242340d5821107ce416a0a7c7d9001102461408090822b00d448b8212815b118c1658348811702b40288115013609c404581451d960754876913b00a2119410082d300022484111814f1261022e0a28587227617d40458f2b093a0a0c2b3414f83660632098c05104e104560a280ad1c5e026a056c20100a202b404d8271026204540398af102e104c608a807315e20514765814f048a08d412681bf0892066c0bf81eb044e27543c787710261066e0e783511115053e08a807315e2051476582ad02a20bf40a7822282633ca40604115822a43b40cd41158262051405e90ed022a2bc4134834505fa053e37085f5068d04c60a2814f08ca04c40cdcaf104d205c649082f6826314ac08081cf03360114765817320ba04c41a8868722ea0884138892102e108862c287010e7105c6165822113b5053e0a281cf254e053c4db849f229a082c1078101039e01140b882291b5610b2114ce2b05860f447ae821d054e380c157422787ea23c20a7caf11f6905368e4814d042902be738814e815b026c1388149028a02bc765822315861b848bc8465124206340f58229044e194c37988fb12da02b40558239219e26ac4ed83fd08022732113c0af044d08a64b081059f461bca057c271029205148a6820b041e04040e780451d960d340928ac91b56088c83b86f3037e1b8424f8899015e24f4181896306ce0dd48e78953211a0f442268131073a0412113ca4f061630420e0c6971dde172a0a2c051040209c413f826b0646))) (q (q (ReplayFast.packedGroup 6 0x9d440b88030ad213fc24e89b91c260e8a013c03109ae00e40d680f90a32023c25b8467042e02640f491951fca3bc43c6878f1bd21e443be849b100e040c09085e50a8a1a2c1cc86df04ea205c3ea85b0802703a40ff81cb004e14b4009843b0ad5005e00282bd04d60d3400280bd002e121c23f85cf024604f41384017802e09ac01890ed000a010200bc26b1f5e1dcc41e876d0fba020419284b7006200bc02a8949069a119c2c38005013202f426b90191f1e121c23f84810b9e048c02187c70bba041c0bf80f9035a005c09089d104be0992021c4990a2e268c31b4041805e119c15e834d017a12dc7d783150eda09fc89d8ef5031a09c42ef8d3e80630804003803101363ee4020808f06660542020c005057a43b40198271009212a405e901302a23ebc3b6831305aa0cfc13f81f9067100ce003809a8063022c100402781d2116c19b4013839646947194007804e004c003808f0c5a0acc111401384d6004c0148007011e12dc31685ef061a094c0e3809f0ebe37ac42f831f02aa40c2009c03302a1001e13890ed0296023c00380310bbe009c01482010afe13ac28f84a51cce3b547cf85a7033e1b6404f80130ecd001e01880070352009c020857f09d62aa428f84810ad206ac286807108824232020c4871dee0542003c08f096e43b4003832500820bfc23981ed0082023c25b832505fe11cc43985a7069a43b4018809d1cce044410f4041a1da09a4019c077011d00c6111826b04e200a44cd808e804f001c13f40139d2a446a003c013000e00cc013876d0ec200c448181fc8063043c013c08f000e12340f48df700a6009c01990ed113a010410f4007800a0af400380130291001e25b8007008608143af8deb004e004c085809d21da42bc0f38041026a032c01385910061010687684810b2e04d2018d0ed02d1003e876821e800f00cc10080270026027405e82050ece3a54020800f009e054402f80090296121c029810b017a001a007c041001a014c00782050ec61df43b387a5036a009c00980310216027405e824504d2017c247800704ca0c0449d83990329001e00390888083009c52884b7040a1d7c6f580c50ece3a540138033009e0c7c0a581510012010416482d8809f177c1828536804f009c0a88055009e1d7c6f580050125013e0138013191a08141aa4027804e010e0198200804f004c0a48027017a017c0028157040a1d7c3b18deb0efa01ec15e84b710be0c7c0048e3104e1009e2338055002600c404c8027060a13f48ae85af0ece1d7c3b187a50eb21df40a481b502ae01e4089825a804f004c0a48005057a055c02a8031040a1d8c3ac807905621d7c6f587671d2a1da40da80bd08ce004c04e807301da042c25b85df0206217c28b831f00120c1c184824f1f06221443c8377093e079c72e83eb004e18142d38f668067013c01980432036052a021c3d9008612dc0278033002600c402c80e501fa02a40318f6b02ea03348a2875f1bd6031418f826080b3004c0a48043096e013c01984a7002600c408581b500c601647b584e702d2149412c863906020e643b3812d0fa6113485a842280b3010c02780590922052a031c1b50062018a02cc0330bde06d425b84a7002600c4085809d03ce09641808399062e1d9c3af87d31bd637a48428df7018603140f4821b063e10741fa854b1506056a021c04f006600140cb87952036124402185a70162020c51a404f800a004c018805500ce013c04881b502ae0254058823f056e016204ac06702a2004c033809102ae013c02a80311bee1dbc3ac895100f102460028295032601de25b82e8809f019c0198005009d019e0098149021e001415e8013013a02f403980ed006612dc42f8e63063e07a403b84b71cc60d340d480730bde0c341b0903104a6007412a890b1fe2052414e81e901220a7c033816c8123129c2738f9f0c1e11ea03bc34d0352004c04e80bd00e603b40198031038646343af87630eca37a43ac8ed106c217bc18690310a96094c00e825507ea242c7f88f750caa01dc13b806719ed01de8188255003a0c341a681a900aa055c1548079090e0ac451a8377088608b42b885771b3a05ac0488ffc806709c400282bd054209c4009822302923dac2528ebd0ec61df43ac87670f4a0c1c03b814b0012055c1548487006501de7b58f4f090e0aa40a54013800a0af400980bb064a1162033c4a7012214bc3414013840202ec05f808f064a12dc18f826b00aa00c404c80bd08ce02b40a8875f0ec6017c8188e311bd61df412580091cc61d040f480950446070c0338077002502fe13580550062001413882f9057a25340a840bb84d6023c25b885f0eda1d8405d8ebd04e102ee02882bd04d612dc42f876d0ec202b605691ff040102b68c6822309ce402c2ad8008814711fc240818322c1024e6fb82bc8123199c33b83fb024d023e00282bc8107133c1b940678216027418e83010ece1d8c11187a50efa071202dc28d052e0ebc14d404d8dc610b2025c31303c2113c0e4402d856e00b43ac87a304da1fd201ad29b0dc2112400f883105621f4476d8ed8803f4a6c2248f1a8037012c0b18069017d00160288271000a006c468804d060e007c04e803505460014876858700a2026405e81e5074a1d9c3af87630fa637a43be805b05a2088c0c686e10a32019c02a808304ce) (ReplayFast.packedGroup 6 0xc7c00d82f3089225441a9401b837a01b46df806d01a207a40ba84851f42171c1fa80ea802701b4069833d14ca0c4430e803f00350046007827f00060044189809a8023000c06f801105ca026c0be81c90ed5004606f833d00da01442f7850905dd003e007806d026209c4288891a801f004400787652306255404d401192aa071c0df828c801f381c23489550bf612c40078ea51f46145c09f8f350291003e2fd805b07623bda003c17903ca0902002c0110066001c00e80050b32003a003c013000e023c1928faf0ee61eec79881490026023c003801d0fda12b40ec8a9f0219007604784ad0026001c0128f5303b221ac74384cf0db20f2417e8013069a0072012c08f0292004c02e800680270544008851f0afe00cc2568005017a06ac8b080130f8206a417180e9014607643d4850522f900767698007000a02c41908e77252d005e02b896e800f00cc0038271002212bc00280bd005e009418985ef20d602e401e801d01e60bac214834b079a49a42c685ef062641ac00e88ad095e005c07d885c804b00c40e981db005e001401281f7034a061425b832505ea11240f59110804b22b40e98005017a00dc15a8024806f0e6412b81db006e0c4c01881d303b200bc05e81eb007608ec4568005017a009201dc2f508922594523898a806f413464e80ce8063076400280bd122209dc012402f805e45040a4402f800a0af401783191d1209fa017c319005e00c474982008063095c4638030805f095c234802f006e00c60e984af059e097401182550062033c0cc85c8806f12dc18c84af138e02e474e801d20620c7c1b380c7209208c2017c76d0f1600bc18f814703a6152c1fa81a1031900be3d08469006e02f41cc802f03a60c641a681a9011a3a242578257059e0974011824b04aa00c406780f10b4e413411c836704de26bc20a89ac80630c64744834d0352450486a86ed0dca15242a78551099a1a0c1e783bd02f6475a017c1b707320c647449141095e095c4e380b9003a00c416d903106ce251a003c00904e2001c04d802f00230044111402f8636011c7448005017a00bc01d8084805f0c6c02390f920da076470d84af017a08cc079402782ee09442db85d71ace0a3a00bc6770bee0cb200ac2b705b9004e29486ce8023001c04d80130292023c02a818d000a16640088149004e09fc37085fb00b214c400a8201057e491407382c9009d00560a58201011e3dfc2438040802300440df81488023052404780270022063400b8015004e010c047804500b212dc08090bd197607a473187711da22bcc0178be70b0a09ea017c059021600bc04740438dc20164298805f248a0ae4080834d03520c2c81f8053069e010c07e405f811e00440c64015839e005c0228059069a06a429880bd002a017c15a817f06163ec437080b7093e094c032824f1f0602bc0314065831205fc0ba83030b5e23340e088c880c7011418580b7093a23c4141856e80bf023c02ac011004d00560e7801700b2023c073805502d209a4008c05f0022005202ac027039e023c02a818d002b12dc00a805f8a32177c25b8341020600343c8923480b3005c009815121da023c02c882b1bd63ebc13484c9023d0166047929b004d015e64e904d0c51005600a909280a7093c1878117229a082c0ac8342809f23c475b8ed903161a7c92e8e4d0d0e21fc473821b11490106357802f00660c2c01384c90352177c25b852b000a120423f80710042014c037811707a2013c0f480410185013e2958b230d6215ba020c7711da21dcc41e847f0b9e07a45798f5b21da259c2b3812d0ae237ba017c0330616009c26481a9037e1b8425b852b0bf614c413f8045229a428c08081cf1232010410583fb01660c7c1978363043a00bc84691090eda133c2288ecf12a624341128cb280870c0c49e4041861614ac5c38045214604040e7891907f642f4020849f20ba094c84640419e2a150c341402fa19a4532013c271002f00cc257808f0bde009c6fa8055002e00cc2f78313096e14c4561802f05da0fd40c68c7503d60522017c033062602f40398531002e00c40f0833f095e0114880825d04aa2e1c02a88ad096e0c7c1b18367018a360c07887710d2e3b440a48041031a00bc09f40418b0a07348bd402f83d62bca013c0170066023c01385ef062612dc0028531017a00bc01881e1170e011402090d5212e010c03280fb0cce19dc2e480ce8087005c01984b70a6202f401881e1170e01040218531017a00c40f08173212e17e486a842d1b05010e12a8173212e2e1c45685851be217e45fd80ce808314c405e803103c201148808ac3062622b425782b9023e05a419f851903d609743cb8af304aa04b432a8b0101e21a5c8bd4031862612bc74d803d01720074018403985ea0542017c0610065009e019831b1c3612bc00b80050a6202f40178219049e009c018c25d01e500be01980170a62011c03a4027a1aa046200bc0070136004e00b81511042009c0028587002603a40188469005e0b3c0bf402f8b0e03a40028013004e00c400b8125011e061402b81751c261274562849f008e1b842ef82b506ba07ea013c82104fe00c400b8125050a121c013845708a60222013c0310b0e135c01c81ad01f2042c28c80e9042e009c1238153023a1de43be8de910163dd47f28f550a8a07c420184090dbe)) (q (ReplayFast.packedGroup 5 0x45e42fa8009119e0c1410082f10301005e00280170ca60144008801901c2052c138818d029204fc11185190db615dc1bd40178bea00a4002833b02760d340d48273004e29847d587071eda3bb400e80510022027401180210b46035c6348ebf004a158c100848709623bdc0a082630d061adc5da808707d6005a014c00506763eac00c8470804f00142ec8f6c804b128c2b28faa803b3e1400240118022026a00cd13d0009005e38e80170e3e1c6c4ee401793be1c844f640159d820012009c005000e32da005c531000e067c13c8cdf0029001e002800b000e32b4103806d15ee1c2c2948fa68017161c103856c800f0aec1038589195a3a3c2b4856d1f0e12742948705001601b442c8ec1090a377400382010a1e000c5f6840d0c41001e7c38cad040e162442c883f00da121436585d7000e350c1698ec10902002c6ce8503003a059467a845507e604bc4f3400b840e16242b687051b3a059a003c2070b1236742b4849d0a52149c7c3800700164744100832b0005002e036867f078232b48724007802632b41038589107e3e1c0038d43001615a429485172346133c1518017053608dc1988327052d005e267814b0546088c01482fb014a1d9470385450dc20c9c1384013840e162441f8f87000e350c0a5800b099e15a428b849d2346028411e815b005206c404f87651c0e1514370832b0489001e2c482070ad212742b687050026008429485171d1e20fc8d18d9d195a20ec034806b004203241968311099e000c1518007033a082412183310405001e277800705760f42009c01901b647f2000c0610026000410b85ef095e42bc02584a2802717bc2578d708003001403080010026036c07189450531004e0028955062617bc06c84af032606bc08f80e500260e6417a82d3002d004e16b819280232554002400184d6001406e8151095e001400090050b4e1f9484a84870c020042000c049220209ac00280db234200946c6802d0156000400981f4800300148d0804901ba12bc09d800115ea16fc805802709ba13b48238ffd20a601343144001800a03748d08e3905a600040048399007225ba016c005234203748368e3905a600040a4827f02ae06dc484892909e60e64170892a804b00148d080dd004a3dbc915814900020634243827f02ae03e403f8757010202d2012c0491c91007e01a8951003d007633e86688037121c75f8004802b0b140dc81d6800b001404b4013801e08047e4827e802325440a4844900120bd401687b906b5003e007814b002209fc0a88003013a03d403680d3063e240c3b3875f0f7637a400980150291004e028801301ca0144009806d01a6) (q (ReplayFast.packedGroup 4 0x254400640158006008400c802505fa006c1358015002e06fc00f40218032009417e80010016006c135802312a200340104025800209c200ec01b003a09aa009c01304d500760ab8020801300940ef80088027000c003809d001e007400981df05460024010815702910026004801b08920062012c0030025006e00381488023088c001c007029200441358003042e0804463801c801b055c00640118006085c10084e7094a003c00d91610afe0044535401b895a42bc012826b04023854187801b004d000e8578002802300440ee400d805611241ad87b70f7202043ac807f00f2121c00680a7099e2632014c01d04d5002600388750012222a00ec0730039009e03e80188043003c13f4017801e07da00ac00f03e9000600780008023004401082e7002d00260138008801f003c00180150401003e0038fc9040200a4085826b044601cc00740299eee080400180510565002e0018200800b002c002400f801e0012013c6b3000900260048e6e804b13d40024003800a002400140239e8e0012010cf3d0009007600480f48037002432c40198012054200bc0d5000900461068004801300147c38015000a00441008ebf14be121c77b8271000a2fc400b857f0a3e2d4c1a681a900a2004413880090db21384100801b1ded0026008805104e2) (ReplayFast.packedGroup 1 0xc00780070026006c00e8001046e00a400280088003006c00c802505fa008400a81b70022000401a82bc8003005400c802505fa0004005801b04d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31056 : (runProg 6 (evenMask 217) (s31056,get4 s31056 0) p31056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h47 h52 h56 h85 h94 h99 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u99 Z1995 99) 101) 111)
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z755,Z5966,Z755,Z755⟩,⟨(R u30 Z1502 30),Z6922,(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2762⟩,⟨⟨(R Z167 u8 8),(R Z4751 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z924,Z6233,Z924,Z924⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u103 103) u107 107),Z7093,(R (R (R u99 (R Z1813 u97 97) 99) u103 103) u107 107),(R (R (R u99 (R Z1813 u97 97) 99) u103 103) u107 107)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4900 u8 8) u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1112 30),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u108 Z2260 108),(R (R Z7316 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u111 Z3245 111)⟩,⟨⟨Z634,Z5388,Z634,Z634⟩,⟨Z1253,Z6777,Z1253,Z1253⟩,⟨(R u111 Z2464 111),Z7555,(R u111 Z2464 111),(R u111 Z2464 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z789,Z6018,Z789,Z789⟩,⟨(R u30 Z1525 30),Z6956,(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2800⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4772 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z6312,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),Z7160,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z484,(R Z5038 u56 56),Z484,Z484⟩,⟨Z1154,(R (R Z6692 u52 52) u116 116),Z1154,Z1154⟩,⟨(R u101 Z2307 101),Z7386,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3283⟩,⟨⟨Z672,(R Z5477 u56 56),Z672,Z672⟩,⟨Z1353,Z6804,Z1353,Z1353⟩,⟨(R u121 Z2525 121),(R Z7742 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z825,Z6090,Z825,Z825⟩,⟨(R u91 Z1598 91),(R (R Z7023 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2843⟩,⟨⟨(R Z321 u8 8),(R Z4799 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1016,(R (R Z6385 u52 52) u116 116),Z1016,Z1016⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7199,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u27 Z520 27),Z5116,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1188 85),Z6725,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2351 u38 38),(R Z7445 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3317⟩,⟨⟨(R u30 Z688 30),Z5606,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1384 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2587,(R Z7807 u104 104),Z2587,Z2587⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z894,Z6170,Z894,Z894⟩,⟨(R Z1655 u94 94),Z7062,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2918 57)⟩,⟨⟨Z385,(R Z4853 u8 8),Z385,Z385⟩,⟨(R u85 Z1073 85),Z6485,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2148,(R Z7266 u104 104),Z2148,Z2148⟩,(R u30 Z3178 30)⟩,⟨⟨Z592,Z5181,Z592,Z592⟩,⟨Z1234,Z6749,Z1234,Z1234⟩,⟨(R u111 Z2412 111),Z7486,(R u111 Z2412 111),(R u111 Z2412 111)⟩,Z3373⟩,⟨⟨(R Z720 u94 94),Z5805,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1421 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 Z2706 37),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u111 Z760 111),Z5974,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u30 Z1507 30),Z6929,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R Z2778 u38 38)⟩,⟨⟨Z186,(R Z4756 u8 8),Z186,Z186⟩,⟨Z929,Z6254,Z929,Z929⟩,⟨Z1831,Z7115,Z1831,Z1831⟩,(R u57 Z2950 57)⟩,⟨⟨Z455,Z4905,Z455,Z455⟩,⟨(R u85 Z1122 85),(R Z6622 u104 104),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2266 108),(R (R Z7339 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u111 Z3257 111)⟩,⟨⟨Z643,Z5431,Z643,Z643⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6783,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u111 Z2471 111),(R Z7644 u104 104),(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z799 u8 8),Z6038,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),(R (R Z6978 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2804⟩,⟨⟨Z285,(R Z4786 u8 8),Z285,Z285⟩,⟨(R u91 Z979 91),Z6325,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1938 101),(R (R Z7168 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z491,Z5075,Z491,Z491⟩,⟨Z1168,(R (R Z6696 u52 52) u116 116),Z1168,Z1168⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7395,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3293⟩,⟨⟨Z676,Z5491,Z676,Z676⟩,⟨(R Z1358 u94 94),(R (R Z6825 u52 52) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2547,(R (R Z7755 u52 52) u116 116),Z2547,Z2547⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z829,Z6132,Z829,Z829⟩,⟨(R u30 Z1620 30),(R (R Z7032 u52 52) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R Z2855 u103 103)⟩,⟨⟨Z332,(R Z4807 u8 8),Z332,Z332⟩,⟨Z1027,Z6390,Z1027,Z1027⟩,⟨(R u121 Z2096 121),Z7209,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z544 91),Z5125,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1194,Z6730,Z1194,Z1194⟩,⟨Z2365,Z7451,Z2365,Z2365⟩,Z3327⟩,⟨⟨Z698,Z5661,Z698,Z698⟩,⟨(R u91 Z1389 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2591 u116 116),(R Z7816 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3991 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z904,Z6185,Z904,Z904⟩,⟨Z1712,Z7067,Z1712,Z1712⟩,(R u121 Z2932 121)⟩,⟨⟨Z393,(R Z4858 u8 8),Z393,Z393⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6553 u52 52) u116 116),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2155 108),(R (R Z7279 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3196⟩,⟨⟨(R u108 Z600 108),(R Z5243 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1239,Z6758,Z1239,Z1239⟩,⟨(R u111 (R (R Z2430 u103 103) u107 107) 111),Z7509,(R u111 (R (R Z2430 u103 103) u107 107) 111),(R u111 (R (R Z2430 u103 103) u107 107) 111)⟩,Z3380⟩,⟨⟨Z724,(R Z5848 u56 56),Z724,Z724⟩,⟨(R u91 Z1425 91),Z6901,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2729 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u111 Z768 111),(R Z5999 u104 104),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u30 Z1513 30),Z6936,(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2791⟩,⟨⟨Z191,(R Z4761 u8 8),Z191,Z191⟩,⟨Z933,Z6270,Z933,Z933⟩,⟨(R u108 Z1859 108),Z7134,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z466,Z4937,Z466,Z466⟩,⟨(R u85 Z1128 85),(R (R Z6658 u52 52) u116 116),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 (R Z2273 u107 107) 108),Z7359,(R u108 (R Z2273 u107 107) 108),(R u108 (R Z2273 u107 107) 108)⟩,Z3267⟩,⟨⟨Z654,Z5441,Z654,Z654⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6790,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2480 108),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z806,Z6047,Z806,Z806⟩,⟨(R u91 Z1584 91),Z6998,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2829 u56 56)⟩,⟨⟨Z290,(R (R Z4791 u8 8) u107 107),Z290,Z290⟩,⟨Z989,(R (R Z6336 u52 52) u116 116),Z989,Z989⟩,⟨(R Z1957 u104 104),(R Z7180 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R Z3074 u52 52)⟩,⟨⟨Z506,Z5082,Z506,Z506⟩,⟨(R u85 Z1176 85),Z6702,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2329,Z7405,Z2329,Z2329⟩,Z3304⟩,⟨⟨Z680,Z5535,Z680,Z680⟩,⟨(R u27 Z1369 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2563 u52 52),(R (R Z7763 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3539⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,⟨(R u65 Z866 65),Z6148,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z7041,Z1631,Z1631⟩,Z2889⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4817 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R Z1037 u116 116),Z6469,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2122,(R Z7230 u104 104),Z2122,Z2122⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z560 u107 107),(R Z5144 u56 56),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1206,Z6734,Z1206,Z1206⟩,⟨Z2374,(R Z7466 u104 104),Z2374,Z2374⟩,Z3343⟩,⟨⟨Z704,(R Z5721 u56 56),Z704,Z704⟩,⟨(R u91 Z1393 91),Z6882,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2615 u35 35) u52 52),(R (R Z7839 u52 52) u116 116),(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩,Z3602⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4183,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z909,Z6209,Z909,Z909⟩,⟨(R Z1737 u38 38),Z7079,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z403 u104 104),(R Z4874 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6558,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2159 108),Z7290,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z3207 u94 94)⟩,⟨⟨Z605,Z5316,Z605,Z605⟩,⟨Z1244,Z6763,Z1244,Z1244⟩,⟨Z2435,(R (R Z7527 u52 52) u116 116),Z2435,Z2435⟩,Z3386⟩,⟨⟨Z735,Z5953,Z735,Z735⟩,⟨(R u91 Z1430 91),Z6911,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z2738 101),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R (R Z6013 u52 52) u116 116),Z778,Z778⟩,⟨(R u30 Z1518 30),Z6943,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2795⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4766 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z941 27),Z6282,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z475,(R Z4962 u56 56),Z475,Z475⟩,⟨Z1137,Z6666,Z1137,Z1137⟩,⟨(R u37 Z2285 37),(R Z7374 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3274⟩,⟨⟨(R Z668 u69 69),(R Z5460 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1324 30),(R Z6798 u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u57 Z2497 57),Z7675,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z817,(R (R Z6085 u52 52) u116 116),Z817,Z817⟩,⟨(R u91 Z1591 91),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2834⟩,⟨⟨(R Z297 u69 69),(R (R Z4795 u8 8) u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1003,(R Z6370 u104 104),Z1003,Z1003⟩,⟨Z2016,Z7188,Z2016,Z2016⟩,(R u108 Z3097 108)⟩,⟨⟨Z510,Z5090,Z510,Z510⟩,⟨Z1183,Z6715,Z1183,Z1183⟩,⟨Z2341,(R Z7426 u104 104),Z2341,Z2341⟩,Z3313⟩,⟨⟨Z684,(R Z5600 u107 107),Z684,Z684⟩,⟨(R u91 Z1380 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2577,Z7768,Z2577,Z2577⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z884,Z6157,Z884,Z884⟩,⟨Z1651,Z7051,Z1651,Z1651⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z380,(R Z4836 u8 8),Z380,Z380⟩,⟨(R Z1041 u116 116),(R (R Z6480 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2140 u44 44),Z7236,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3158⟩,⟨⟨Z579,Z5158,Z579,Z579⟩,⟨(R (R Z1226 u8 8) u56 56),Z6745,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2378,Z7477,Z2378,Z2378⟩,Z3353⟩,⟨⟨Z712,Z5735,Z712,Z712⟩,⟨(R u27 Z1399 27),Z6887,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u99 Z2639 99),(R (R Z7851 u52 52) u116 116),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4736 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z918,(R (R Z6219 u52 52) u116 116),Z918,Z918⟩,⟨(R Z1762 u97 97),Z7085,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4890 u8 8) u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1108,(R Z6606 u104 104),Z1108,Z1108⟩,⟨(R (R (R Z2191 u35 35) u44 44) u47 47),Z7304,(R (R (R Z2191 u35 35) u44 44) u47 47),(R (R (R Z2191 u35 35) u44 44) u47 47)⟩,Z3211⟩,⟨⟨(R u108 Z610 108),Z5341,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1249,(R Z6771 u104 104),Z1249,Z1249⟩,⟨Z2455,(R Z7543 u104 104),Z2455,Z2455⟩,Z3412⟩,⟨⟨(R Z750 u47 47),Z5961,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u85 Z1487 85),Z6916,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u101 (R u85 Z2746 85) 101),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u111 Z757 111),Z5969,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u30 Z1504 30),(R Z6924 u104 104),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨Z173,(R Z4752 u8 8),Z173,Z173⟩,⟨Z925,Z6237,Z925,Z925⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z7108,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z441 65),(R Z4901 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1113 30),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2263 108),Z7317,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3246⟩,⟨⟨Z639,Z5401,Z639,Z639⟩,⟨Z1254,Z6778,Z1254,Z1254⟩,⟨(R u111 Z2465 111),(R (R Z7561 u52 52) u116 116),(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z793,Z6020,Z793,Z793⟩,⟨(R u30 Z1526 30),Z6957,(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2801⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4774 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R Z6317 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z7161,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z485,Z5039,Z485,Z485⟩,⟨Z1156,(R (R Z6693 u52 52) u116 116),Z1156,Z1156⟩,⟨(R u101 Z2310 101),Z7387,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z673,(R (R Z5484 u56 56) u107 107),Z673,Z673⟩,⟨(R Z1354 u94 94),Z6805,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u121 Z2529 121),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z826,Z6094,Z826,Z826⟩,⟨Z1606,Z7025,Z1606,Z1606⟩,Z2845⟩,⟨⟨(R Z322 u8 8),(R Z4800 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1018,(R (R Z6386 u52 52) u116 116),Z1018,Z1018⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7203,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z522 27),Z5120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1189 85),(R (R Z6727 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2353 u38 38),Z7447,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3319⟩,⟨⟨Z689,(R Z5625 u107 107),Z689,Z689⟩,⟨(R u91 Z1385 91),Z6871,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2588 u116 116),(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z896,Z6173,Z896,Z896⟩,⟨(R Z1656 u94 94),(R (R Z7064 u52 52) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2928 57)⟩,⟨⟨Z387,(R (R Z4855 u8 8) u56 56),Z387,Z387⟩,⟨(R u85 Z1077 85),Z6487,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2150,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2150,Z2150⟩,Z3186⟩,⟨⟨Z593,(R Z5188 u56 56),Z593,Z593⟩,⟨Z1235,Z6750,Z1235,Z1235⟩,⟨(R u111 Z2418 111),(R Z7504 u104 104),(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3375⟩,⟨⟨(R Z721 u94 94),(R Z5820 u107 107),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1422 91),Z6898,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 Z2708 37),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u111 Z763 111),Z5990,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u30 Z1508 30),Z6931,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨Z188,(R Z4757 u8 8),Z188,Z188⟩,⟨Z930,(R Z6262 u104 104),Z930,Z930⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7116,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z459,Z4908,Z459,Z459⟩,⟨(R u85 Z1124 85),(R Z6626 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 (R Z2270 u107 107) 108),Z7340,(R u108 (R Z2270 u107 107) 108),(R u108 (R Z2270 u107 107) 108)⟩,Z3259⟩,⟨⟨Z647,Z5432,Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6785 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2473 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z801 u8 8),Z6042,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z6979,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2805⟩,⟨⟨Z287,(R Z4787 u8 8),Z287,Z287⟩,⟨(R u91 Z980 91),(R (R Z6333 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1939 101),(R (R Z7169 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z496,Z5077,Z496,Z496⟩,⟨(R Z1170 u21 21),(R (R Z6697 u52 52) u116 116),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7399,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3294⟩,⟨⟨(R u30 Z677 30),Z5497,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1362 27),Z6827,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2551,Z7756,Z2551,Z2551⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,(R Z6138 u104 104),Z830,Z830⟩,⟨(R u30 Z1621 30),(R (R Z7033 u52 52) u116 116),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R Z2856 u103 103)⟩,⟨⟨Z334,(R (R Z4809 u8 8) u56 56),Z334,Z334⟩,⟨Z1029,Z6394,Z1029,Z1029⟩,⟨(R u121 Z2109 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z546 91),Z5127,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1199,Z6731,Z1199,Z1199⟩,⟨Z2367,Z7452,Z2367,Z2367⟩,Z3337⟩,⟨⟨Z699,(R Z5694 u56 56),Z699,Z699⟩,⟨(R u91 Z1390 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2592,(R Z7817 u104 104),Z2592,Z2592⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3999 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z905,Z6194,Z905,Z905⟩,⟨Z1726,Z7072,Z1726,Z1726⟩,(R u121 Z2933 121)⟩,⟨⟨Z396,(R (R Z4864 u8 8) u56 56),Z396,Z396⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6554 u52 52) u116 116),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2156 108),Z7282,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3198⟩,⟨⟨Z602,(R Z5264 u56 56),Z602,Z602⟩,⟨Z1240,(R (R Z6760 u52 52) u116 116),Z1240,Z1240⟩,⟨(R u111 (R Z2432 u103 103) 111),Z7510,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,Z3382⟩,⟨⟨Z726,(R Z5858 u56 56),Z726,Z726⟩,⟨(R u91 Z1426 91),Z6902,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2732 101),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z770 111),(R Z6000 u104 104),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u30 Z1514 30),(R Z6938 u104 104),(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2792⟩,⟨⟨Z192,(R Z4762 u8 8),Z192,Z192⟩,⟨Z934,(R (R Z6277 u52 52) u116 116),Z934,Z934⟩,⟨(R u37 Z1879 37),Z7135,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z469,Z4945,Z469,Z469⟩,⟨(R u85 Z1131 85),(R (R Z6659 u52 52) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 (R Z2274 u107 107) 108),Z7361,(R u108 (R Z2274 u107 107) 108),(R u108 (R Z2274 u107 107) 108)⟩,Z3268⟩,⟨⟨Z660,Z5443,Z660,Z660⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6791,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2488,(R Z7664 u104 104),Z2488,Z2488⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z6062,Z808,Z808⟩,⟨(R u91 Z1585 91),Z6999,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z294 u69 69),(R Z4792 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z992,Z6338,Z992,Z992⟩,⟨(R u37 Z1961 37),Z7182,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z507,(R Z5084 u56 56),Z507,Z507⟩,⟨(R u85 Z1177 85),Z6706,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2332,(R (R Z7407 u52 52) u116 116),Z2332,Z2332⟩,Z3306⟩,⟨⟨(R u30 Z681 30),Z5587,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1377 27),Z6845,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2565 u52 52),(R (R Z7764 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3542⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z6153 u52 52) u116 116),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1640,Z7047,Z1640,Z1640⟩,Z2894⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4824 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R Z1038 u116 116),(R (R Z6477 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2126,Z7232,Z2126,Z2126⟩,(R u121 Z3144 121)⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R Z1222 u8 8),Z6738,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2375,(R Z7467 u104 104),Z2375,Z2375⟩,Z3347⟩,⟨⟨Z706,(R (R Z5728 u56 56) u107 107),Z706,Z706⟩,⟨Z1394,Z6883,Z1394,Z1394⟩,⟨(R (R Z2618 u35 35) u52 52),Z7842,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3603⟩⟩,⟨⟨⟨Z141,(R Z4539 u56 56),Z141,Z141⟩,⟨Z911,Z6210,Z911,Z911⟩,⟨(R Z1759 u97 97),Z7080,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z404 u104 104),(R (R (R Z4879 u8 8) u56 56) u107 107),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1095,Z6562,Z1095,Z1095⟩,⟨Z2160,Z7297,Z2160,Z2160⟩,(R Z3208 u94 94)⟩,⟨⟨(R u108 Z606 108),Z5320,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1246,Z6765,Z1246,Z1246⟩,⟨Z2449,Z7528,Z2449,Z2449⟩,Z3388⟩,⟨⟨Z738,Z5954,Z738,Z738⟩,⟨Z1446,(R (R Z6913 u52 52) u116 116),Z1446,Z1446⟩,(R u101 Z2740 101),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,(R (R Z6014 u52 52) u116 116),Z783,Z783⟩,⟨(R u30 Z1520 30),Z6944,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2796⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4767 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z945 27),Z6286,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7149 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨Z480,Z4972,Z480,Z480⟩,⟨Z1140,(R (R Z6689 u52 52) u116 116),Z1140,Z1140⟩,⟨(R u37 Z2294 37),(R Z7376 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3276⟩,⟨⟨(R Z669 u69 69),Z5461,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1331,Z6800,Z1331,Z1331⟩,⟨(R u121 Z2516 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z818,(R (R Z6086 u52 52) u116 116),Z818,Z818⟩,⟨(R u91 Z1592 91),(R Z7013 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2837⟩,⟨⟨(R Z298 u69 69),(R Z4796 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1006,(R Z6372 u104 104),Z1006,Z1006⟩,⟨(R (R Z2032 u38 38) u56 56),Z7192,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R Z3100 u116 116)⟩,⟨⟨Z511,Z5095,Z511,Z511⟩,⟨Z1184,Z6716,Z1184,Z1184⟩,⟨Z2342,Z7428,Z2342,Z2342⟩,Z3314⟩,⟨⟨(R u30 Z685 30),Z5601,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1381 91),(R Z6860 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2584,(R (R (R Z7804 u52 52) u104 104) u116 116),Z2584,Z2584⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z885,Z6159,Z885,Z885⟩,⟨Z1652,Z7054,Z1652,Z1652⟩,(R Z2909 u104 104)⟩,⟨⟨Z381,(R Z4838 u8 8),Z381,Z381⟩,⟨(R u85 Z1069 85),Z6481,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 Z2144 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3172⟩,⟨⟨(R Z588 u44 44),Z5172,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6746,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2379,(R (R Z7483 u52 52) u116 116),Z2379,Z2379⟩,Z3355⟩,⟨⟨Z715,Z5741,Z715,Z715⟩,⟨(R u27 Z1400 27),Z6889,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2642 u116 116),Z3632⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4738 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z920,Z6222,Z920,Z920⟩,⟨(R Z1763 u97 97),Z7089,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z417 1),(R Z4892 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u30 Z1109 30),(R Z6608 u104 104),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7308,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R Z3232 u47 47)⟩,⟨⟨Z612,Z5352,Z612,Z612⟩,⟨Z1250,Z6773,Z1250,Z1250⟩,⟨(R (R Z2458 u44 44) u47 47),(R Z7544 u104 104),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,Z3413⟩,⟨⟨Z751,Z5962,Z751,Z751⟩,⟨(R u85 Z1493 85),Z6917,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2753,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5970,Z758,Z758⟩,⟨(R u30 Z1505 30),Z6926,(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z184,(R Z4753 u8 8),Z184,Z184⟩,⟨Z926,Z6238,Z926,Z926⟩,⟨(R (R (R u99 (R Z1817 u97 97) 99) u103 103) u107 107),Z7112,(R (R (R u99 (R Z1817 u97 97) 99) u103 103) u107 107),(R (R (R u99 (R Z1817 u97 97) 99) u103 103) u107 107)⟩,Z2946⟩,⟨⟨(R u65 Z443 65),(R Z4902 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1114,(R Z6618 u104 104),Z1114,Z1114⟩,⟨(R u108 Z2264 108),(R Z7335 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u111 Z3247 111)⟩,⟨⟨Z640,(R Z5404 u56 56),Z640,Z640⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6779,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u108 Z2467 108) 111),(R (R Z7562 u52 52) u116 116),(R u111 (R u108 Z2467 108) 111),(R u111 (R u108 Z2467 108) 111)⟩,Z3433⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3786,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z796,Z6022,Z796,Z796⟩,⟨(R u27 Z1558 27),(R Z6974 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2802⟩,⟨⟨(R Z272 u38 38),(R Z4782 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z973 91),(R Z6318 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1936 101),Z7162,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z486,Z5067,Z486,Z486⟩,⟨Z1158,(R (R Z6694 u52 52) u116 116),Z1158,Z1158⟩,⟨(R u101 Z2311 101),(R (R Z7392 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u30 Z674 30),Z5488,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R Z1355 u94 94),(R Z6821 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2537 u97 97),(R Z7745 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z827,Z6106,Z827,Z827⟩,⟨Z1614,Z7026,Z1614,Z1614⟩,Z2850⟩,⟨⟨(R Z323 u8 8),(R Z4802 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1021,(R (R Z6387 u52 52) u116 116),Z1021,Z1021⟩,⟨(R u57 Z2067 57),Z7205,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u27 Z532 27),Z5121,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u85 Z1190 85),Z6728,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2354 u38 38),(R (R Z7449 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3321⟩,⟨⟨(R u30 Z690 30),(R (R Z5628 u56 56) u107 107),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1387 91),Z6872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2589 u116 116),(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3891,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,Z6177,Z898,Z898⟩,⟨(R Z1658 u94 94),Z7065,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 Z2929 57)⟩,⟨⟨Z390,(R Z4856 u8 8),Z390,Z390⟩,⟨(R u85 Z1079 85),Z6489,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2152,(R Z7269 u104 104),Z2152,Z2152⟩,Z3192⟩,⟨⟨(R u108 Z595 108),Z5209,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1236,Z6752,Z1236,Z1236⟩,⟨(R u111 Z2424 111),Z7506,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3376⟩,⟨⟨(R Z722 u94 94),(R Z5839 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1423 91),Z6899,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2712 37),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z765 111),(R Z5997 u104 104),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u30 Z1509 30),Z6932,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2781⟩,⟨⟨Z189,(R Z4759 u8 8),Z189,Z189⟩,⟨Z931,(R Z6264 u104 104),Z931,Z931⟩,⟨(R u99 Z1848 99),Z7131,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z2954 57)⟩,⟨⟨Z460,Z4919,Z460,Z460⟩,⟨(R u85 Z1125 85),(R Z6628 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 (R Z2271 u107 107) 108),(R Z7354 u104 104),(R u108 (R Z2271 u107 107) 108),(R u108 (R Z2271 u107 107) 108)⟩,Z3264⟩,⟨⟨Z648,Z5436,Z648,Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6787,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2474 108),Z7649,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z803 u8 8),Z6045,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),Z6980,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2806⟩,⟨⟨Z288,(R Z4788 u8 8),Z288,Z288⟩,⟨(R u91 Z982 91),(R (R Z6334 u52 52) u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1940 101),Z7172,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z497,Z5079,Z497,Z497⟩,⟨(R Z1174 u21 21),(R (R Z6699 u52 52) u116 116),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2320 101),Z7401,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3295⟩,⟨⟨Z678,Z5510,Z678,Z678⟩,⟨(R u27 Z1367 27),(R Z6840 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2558,Z7757,Z2558,Z2558⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z859 65),Z6145,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1622 30),Z7034,(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R Z2858 u103 103)⟩,⟨⟨Z343,(R Z4811 u8 8),Z343,Z343⟩,⟨Z1032,(R Z6461 u104 104),Z1032,Z1032⟩,⟨(R (R Z2112 u97 97) u107 107),Z7212,(R (R Z2112 u97 97) u107 107),(R (R Z2112 u97 97) u107 107)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),Z5136,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,Z6732,Z1201,Z1201⟩,⟨Z2370,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2370,Z2370⟩,Z3340⟩,⟨⟨Z701,Z5696,Z701,Z701⟩,⟨(R u91 Z1391 91),(R (R Z6880 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2593 u116 116),(R (R Z7837 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4015 u8 8),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z906,Z6196,Z906,Z906⟩,⟨(R Z1734 u38 38),Z7076,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z401 u104 104),(R Z4869 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6555 u52 52) u116 116),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2157 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3201⟩,⟨⟨Z603,Z5301,Z603,Z603⟩,⟨Z1241,Z6761,Z1241,Z1241⟩,⟨(R u111 (R (R Z2433 u103 103) u107 107) 111),(R Z7523 u104 104),(R u111 (R (R Z2433 u103 103) u107 107) 111),(R u111 (R (R Z2433 u103 103) u107 107) 111)⟩,Z3384⟩,⟨⟨Z729,(R Z5869 u56 56),Z729,Z729⟩,⟨(R u91 Z1428 91),Z6907,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2734 101),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,Z6005,Z771,Z771⟩,⟨(R u30 Z1515 30),Z6940,(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2793⟩,⟨⟨Z193,(R (R Z4764 u8 8) u56 56),Z193,Z193⟩,⟨Z935,(R (R Z6278 u52 52) u116 116),Z935,Z935⟩,⟨(R u37 Z1880 37),Z7136,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z471,(R Z4948 u56 56),Z471,Z471⟩,⟨Z1133,(R (R Z6660 u52 52) u116 116),Z1133,Z1133⟩,⟨(R u108 Z2275 108),(R Z7371 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3270⟩,⟨⟨(R Z665 u69 69),Z5452,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z6792,Z1307,Z1307⟩,⟨(R u57 Z2490 57),(R Z7665 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z814,(R Z6070 u104 104),Z814,Z814⟩,⟨(R u91 Z1586 91),Z7000,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2831 u56 56)⟩,⟨⟨(R Z295 u69 69),(R Z4793 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z995,Z6342,Z995,Z995⟩,⟨(R u37 Z1962 37),(R (R Z7184 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u108 Z3090 108)⟩,⟨⟨Z508,Z5086,Z508,Z508⟩,⟨(R u85 Z1178 85),Z6713,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2335,Z7408,Z2335,Z2335⟩,Z3311⟩,⟨⟨Z682,Z5592,Z682,Z682⟩,⟨(R u91 Z1378 91),Z6847,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2573,(R (R Z7765 u52 52) u116 116),Z2573,Z2573⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z6154 u52 52) u116 116),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,(R (R Z7049 u52 52) u116 116),Z1642,Z1642⟩,Z2900⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4827 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R Z1039 u116 116),(R (R Z6478 u52 52) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2134,(R (R Z7234 u52 52) u116 116),Z2134,Z2134⟩,(R u121 Z3150 121)⟩,⟨⟨Z570,Z5150,Z570,Z570⟩,⟨(R (R Z1224 u8 8) u56 56),Z6742,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2376,(R (R Z7475 u52 52) u116 116),Z2376,Z2376⟩,Z3351⟩,⟨⟨Z708,Z5732,Z708,Z708⟩,⟨(R u27 Z1397 27),Z6884,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u99 Z2632 99),(R (R Z7849 u52 52) u116 116),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3613⟩⟩,⟨⟨⟨Z157,(R Z4733 u8 8),Z157,Z157⟩,⟨Z913,(R (R Z6217 u52 52) u116 116),Z913,Z913⟩,⟨(R Z1760 u97 97),Z7081,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z405 u104 104),(R (R Z4885 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u30 Z1106 30),Z6566,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2161,Z7301,Z2161,Z2161⟩,(R Z3209 u94 94)⟩,⟨⟨(R u108 Z607 108),(R Z5323 u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1247,Z6767,Z1247,Z1247⟩,⟨Z2450,(R Z7540 u104 104),Z2450,Z2450⟩,Z3390⟩,⟨⟨Z745,Z5956,Z745,Z745⟩,⟨Z1447,Z6914,Z1447,Z1447⟩,(R u101 (R u85 Z2742 85) 101),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z784,(R (R Z6015 u52 52) u116 116),Z784,Z784⟩,⟨(R u30 Z1521 30),Z6953,(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2797⟩,⟨⟨Z247,(R Z4769 u8 8),Z247,Z247⟩,⟨(R u91 Z964 91),Z6301,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R Z7150 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z481,Z4984,Z481,Z481⟩,⟨(R Z1147 u94 94),(R (R Z6690 u52 52) u116 116),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z2296 37),(R (R Z7384 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3277⟩,⟨⟨(R Z670 u69 69),Z5462,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1347,(R (R Z6802 u52 52) u116 116),Z1347,Z1347⟩,⟨(R u121 Z2519 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z819,(R (R Z6087 u52 52) u116 116),Z819,Z819⟩,⟨(R u91 Z1596 91),(R Z7014 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2839⟩,⟨⟨Z300,(R Z4797 u8 8),Z300,Z300⟩,⟨(R Z1011 u52 52),Z6377,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7194 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z515 27),Z5100,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1186 85),Z6717,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2345,(R (R Z7430 u52 52) u116 116),Z2345,Z2345⟩,Z3315⟩,⟨⟨Z686,Z5602,Z686,Z686⟩,⟨(R u91 Z1382 91),(R Z6861 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2585,(R Z7805 u104 104),Z2585,Z2585⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z887,Z6162,Z887,Z887⟩,⟨(R Z1653 u94 94),Z7056,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z382,(R (R Z4845 u8 8) u56 56),Z382,Z382⟩,⟨(R u85 Z1070 85),Z6482,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z2145 108),Z7254,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u30 Z3173 30)⟩,⟨⟨(R Z589 u44 44),Z5175,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1230,Z6747,Z1230,Z1230⟩,⟨Z2380,(R (R Z7484 u52 52) u116 116),Z2380,Z2380⟩,Z3359⟩,⟨⟨(R Z718 u94 94),(R Z5747 u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1402 27),Z6891,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2700,Z3633⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4747 u8 8) u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z922,Z6224,Z922,Z922⟩,⟨(R u99 Z1801 99),(R (R Z7091 u52 52) u116 116),(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u121 Z2942 121)⟩,⟨⟨Z429,(R (R Z4898 u8 8) u56 56),Z429,Z429⟩,⟨(R u30 Z1110 30),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7310,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R Z3234 u47 47)⟩,⟨⟨Z618,Z5366,Z618,Z618⟩,⟨Z1251,(R (R Z6775 u52 52) u116 116),Z1251,Z1251⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z7545 u104 104),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3415⟩,⟨⟨Z752,Z5964,Z752,Z752⟩,⟨(R Z1496 u94 94),Z6918,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2758,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u111 Z759 111),Z5972,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u30 Z1506 30),(R (R Z6928 u52 52) u116 116),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z185,(R Z4755 u8 8),Z185,Z185⟩,⟨Z927,Z6245,Z927,Z927⟩,⟨Z1818,(R (R Z7114 u52 52) u116 116),Z1818,Z1818⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z450 65),(R Z4903 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1115 30),(R Z6620 u104 104),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2265 108),Z7337,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u111 Z3251 111)⟩,⟨⟨Z642,Z5424,Z642,Z642⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6781,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R u108 Z2468 108) 111),(R (R Z7563 u52 52) u116 116),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨(R Z798 u8 8),Z6030,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z6976,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2803⟩,⟨⟨Z284,(R Z4784 u8 8),Z284,Z284⟩,⟨(R u91 Z977 91),(R Z6320 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1937 101),(R (R Z7167 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z488,Z5073,Z488,Z488⟩,⟨Z1167,(R (R Z6695 u52 52) u116 116),Z1167,Z1167⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z7393 u52 52) u116 116),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3291⟩,⟨⟨Z675,(R Z5490 u56 56),Z675,Z675⟩,⟨(R Z1356 u94 94),Z6823,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2541,(R Z7746 u104 104),Z2541,Z2541⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z828,Z6114,Z828,Z828⟩,⟨(R u30 Z1617 30),(R (R Z7031 u52 52) u116 116),(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R Z2853 u103 103)⟩,⟨⟨(R Z324 u8 8),(R Z4804 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1026,(R (R Z6388 u52 52) u116 116),Z1026,Z1026⟩,⟨(R u57 Z2070 57),(R Z7207 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z541 91),(R Z5123 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1193,Z6729,Z1193,Z1193⟩,⟨(R Z2355 u38 38),Z7450,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3322⟩,⟨⟨(R u30 Z691 30),(R Z5639 u56 56),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1388 91),Z6873,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2590 u116 116),(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z3979 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z901,Z6178,Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7066,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z391,(R Z4857 u8 8),Z391,Z391⟩,⟨(R u85 Z1083 85),Z6546,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 Z2154 108),(R Z7270 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3195⟩,⟨⟨(R u108 Z598 108),(R Z5218 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1237,(R Z6756 u104 104),Z1237,Z1237⟩,⟨(R u111 (R (R Z2429 u103 103) u107 107) 111),(R (R Z7508 u52 52) u116 116),(R u111 (R (R Z2429 u103 103) u107 107) 111),(R u111 (R (R Z2429 u103 103) u107 107) 111)⟩,Z3378⟩,⟨⟨(R Z723 u94 94),(R Z5847 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1424 91),Z6900,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u37 Z2714 37),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u111 Z766 111),(R Z5998 u104 104),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u30 Z1511 30),Z6934,(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2790⟩,⟨⟨Z190,(R (R Z4760 u8 8) u107 107),Z190,Z190⟩,⟨Z932,Z6269,Z932,Z932⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z7133 u52 52) u116 116),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z463,Z4922,Z463,Z463⟩,⟨(R u85 Z1127 85),(R (R Z6657 u52 52) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 (R Z2272 u107 107) 108),(R (R Z7358 u52 52) u116 116),(R u108 (R Z2272 u107 107) 108),(R u108 (R Z2272 u107 107) 108)⟩,Z3265⟩,⟨⟨Z650,Z5437,Z650,Z650⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6789 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2477,(R Z7661 u104 104),Z2477,Z2477⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,Z6046,Z805,Z805⟩,⟨(R u91 Z1580 91),(R (R Z6997 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2827 u56 56)⟩,⟨⟨Z289,(R Z4789 u8 8),Z289,Z289⟩,⟨Z985,(R (R Z6335 u52 52) u116 116),Z985,Z985⟩,⟨(R u101 Z1941 101),Z7178,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z504,Z5081,Z504,Z504⟩,⟨(R u85 Z1175 85),(R (R Z6700 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2322 101),(R Z7403 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3297⟩,⟨⟨(R u30 Z679 30),Z5519,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1368 27),Z6842,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2560,Z7758,Z2560,Z2560⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z6146,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1626,Z7039,Z1626,Z1626⟩,Z2887⟩,⟨⟨(R Z347 u69 69),(R Z4815 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1036,(R Z6464 u104 104),Z1036,Z1036⟩,⟨Z2117,Z7213,Z2117,Z2117⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z555 91),Z5141,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1202,Z6733,Z1202,Z1202⟩,⟨Z2371,(R Z7465 u104 104),Z2371,Z2371⟩,Z3341⟩,⟨⟨Z702,Z5718,Z702,Z702⟩,⟨(R u91 Z1392 91),Z6881,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2594,(R (R Z7838 u52 52) u116 116),Z2594,Z2594⟩,Z3599⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4043 u8 8),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z908,(R Z6202 u104 104),Z908,Z908⟩,⟨(R Z1735 u38 38),(R (R Z7078 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z402 u104 104),(R (R Z4872 u8 8) u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6556 u52 52) u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2158 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u108 Z604 108),Z5314,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1243,Z6762,Z1243,Z1243⟩,⟨(R u111 (R (R Z2434 u103 103) u107 107) 111),Z7525,(R u111 (R (R Z2434 u103 103) u107 107) 111),(R u111 (R (R Z2434 u103 103) u107 107) 111)⟩,Z3385⟩,⟨⟨Z732,(R (R Z5939 u52 52) u116 116),Z732,Z732⟩,⟨(R u91 Z1429 91),(R Z6909 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,Z6006,Z777,Z777⟩,⟨(R u30 Z1517 30),(R (R Z6942 u52 52) u116 116),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2794⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4765 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z938 27),(R (R Z6280 u52 52) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1881 37),(R Z7146 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨Z1134,Z6662,Z1134,Z1134⟩,⟨Z2276,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2276,Z2276⟩,Z3271⟩,⟨⟨(R Z666 u69 69),Z5457,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1319 30),Z6794,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u57 Z2493 57),(R (R Z7674 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z815,Z6077,Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z7010 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2832⟩,⟨⟨(R Z296 u69 69),(R Z4794 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1001,Z6362,Z1001,Z1001⟩,⟨(R u37 Z1974 37),Z7185,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u108 Z3094 108)⟩,⟨⟨Z509,Z5089,Z509,Z509⟩,⟨Z1182,Z6714,Z1182,Z1182⟩,⟨Z2336,Z7409,Z2336,Z2336⟩,Z3312⟩,⟨⟨(R u30 Z683 30),Z5596,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1379 91),(R Z6857 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2574,Z7766,Z2574,Z2574⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,(R (R Z6156 u52 52) u116 116),Z883,Z883⟩,⟨Z1649,Z7050,Z1649,Z1649⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4834 u8 8) u56 56),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1040 u116 116),(R (R Z6479 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2135,Z7235,Z2135,Z2135⟩,Z3155⟩,⟨⟨Z576,(R Z5153 u56 56),Z576,Z576⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6744 u52 52) u116 116),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2377,Z7476,Z2377,Z2377⟩,Z3352⟩,⟨⟨Z710,(R Z5734 u56 56),Z710,Z710⟩,⟨(R u27 Z1398 27),Z6886,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u99 Z2636 99),(R (R Z7850 u52 52) u116 116),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3614⟩⟩,⟨⟨⟨Z161,(R Z4735 u8 8),Z161,Z161⟩,⟨Z914,(R (R Z6218 u52 52) u116 116),Z914,Z914⟩,⟨(R Z1761 u97 97),Z7083,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u121 Z2939 121)⟩,⟨⟨Z406,(R Z4887 u8 8),Z406,Z406⟩,⟨Z1107,Z6568,Z1107,Z1107⟩,⟨Z2168,(R (R Z7303 u52 52) u116 116),Z2168,Z2168⟩,(R Z3210 u94 94)⟩,⟨⟨(R u108 Z609 108),Z5325,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1248,Z6769,Z1248,Z1248⟩,⟨Z2451,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2451,Z2451⟩,Z3403⟩,⟨⟨(R Z747 u47 47),Z5958,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u30 Z1450 30),Z6915,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u101 (R u85 Z2745 85) 101),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,(R (R Z6016 u52 52) u116 116),Z787,Z787⟩,⟨(R u30 Z1524 30),(R (R Z6955 u52 52) u116 116),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2799⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4771 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z6310,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R (R Z7159 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z482,Z5005,Z482,Z482⟩,⟨Z1148,(R (R Z6691 u52 52) u116 116),Z1148,Z1148⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7385,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3280⟩,⟨⟨Z671,Z5463,Z671,Z671⟩,⟨Z1349,Z6803,Z1349,Z1349⟩,⟨(R u121 Z2523 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z824,(R (R Z6088 u52 52) u116 116),Z824,Z824⟩,⟨(R u91 Z1597 91),(R Z7015 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2841⟩,⟨⟨Z317,(R Z4798 u8 8),Z317,Z317⟩,⟨(R Z1013 u52 52),Z6378,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7198 u52 52) u116 116),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u27 Z518 27),Z5115,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1187 85),(R Z6723 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2348,Z7431,Z2348,Z2348⟩,Z3316⟩,⟨⟨(R u30 Z687 30),(R Z5604 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1383 91),(R Z6862 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2586,(R Z7806 u104 104),Z2586,Z2586⟩,Z3564⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3881,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z892,Z6169,Z892,Z892⟩,⟨(R Z1654 u94 94),Z7058,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z384,(R Z4847 u8 8),Z384,Z384⟩,⟨(R u85 Z1072 85),Z6483,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u108 Z2147 108),Z7256,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z590 u44 44),Z5176,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1233,Z6748,Z1233,Z1233⟩,⟨Z2381,(R (R Z7485 u52 52) u116 116),Z2381,Z2381⟩,Z3372⟩,⟨⟨Z719,(R Z5748 u56 56),Z719,Z719⟩,⟨(R u27 Z1404 27),Z6895,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 Z2703 37),Z3635⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4749 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z923,Z6226,Z923,Z923⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u103 103) u107 107),Z7092,(R (R (R u99 (R Z1812 u97 97) 99) u103 103) u107 107),(R (R (R u99 (R Z1812 u97 97) 99) u103 103) u107 107)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4899 u8 8) u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1111,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1111,Z1111⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),(R Z7312 u104 104),(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,(R u111 Z3240 111)⟩,⟨⟨Z622,Z5383,Z622,Z622⟩,⟨Z1252,Z6776,Z1252,Z1252⟩,⟨(R u111 (R u108 Z2462 108) 111),(R (R Z7553 u52 52) u116 116),(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,Z3417⟩,⟨⟨(R u111 Z754 111),Z5965,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u30 Z1501 30),Z6920,(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2760,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31056 ok31056)
