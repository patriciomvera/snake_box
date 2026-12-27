import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 864793394579767354) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 8707529812508821061644) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 1071965570347958342) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152083657170950) (lf 3506533) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915728511117) (lf 1062926485860220940) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 792711605111881742) (lf 1679555) (lf 1679555)) (lf 2023651)) (node (node (lf 7822230220957885309074) (lf 1116999921649516590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 13154312260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 129752305074196) (lf 14967038103) (lf 14967038103)) (lf 17249050875)) (node (node (lf 103914654638221) (lf 109962840309806) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 5903624711100845686792) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915261587614) (lf 8781650068370359042084) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3162371))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 7379562419573154644020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 96766418878476) (lf 581699) (lf 581699)) (node (lf 130307497500845) (lf 15838576720) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 3473779) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 792714901700608020) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 1071934784022380558) (lf 5436465167) (lf 5436465167)) (lf 7852564533)) (node (node (lf 13745439023113) (lf 1144024269602144328) (lf 13745439023113) (lf 13745439023113)) (node (lf 516135) (lf 655411) (lf 516135) (lf 516135)) (node (lf 15101239449) (lf 8781442900588476366880) (lf 15101239449) (lf 15101239449)) (lf 115457138711704186634747966)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021037) (lf 7231862342004387381256) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821409) (lf 108863462883376) (lf 17248821409) (lf 17248821409)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 806241099449761800) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 1062926485121794060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407411994799)) (node (node (lf 113261375897743) (lf 3539325) (lf 113261375897743) (lf 113261375897743)) (node (lf 1071961176731410598) (lf 87966299349024) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1513262256791076936) (lf 8191093040436098662420) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2089207)) (node (node (lf 10268876937) (lf 11543969816) (lf 10268876937) (lf 10268876937)) (node (lf 2023575) (lf 15838576691) (lf 2023575) (lf 2023575)) (node (lf 15101239501) (lf 122056528871456) (lf 15101239501) (lf 15101239501)) (lf 2105473)) (node (node (lf 53330676293657) (lf 7084261378811794538524) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 8707745983091911983112) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 8781532987974186729532) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195157))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101716168319113) (lf 1153057303420731400) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 81373390077966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8657936433)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544936) (lf 12013928496) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916741) (lf 882786896194338836) (lf 14295916741) (lf 14295916741)) (lf 8255135803)) (node (node (lf 18143888187405) (lf 11544100904) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 6936606350433440595976) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 882795692287361060) (lf 69825498701915) (lf 69825498701915)) (lf 8657838145)) (node (node (lf 1008911880453079192) (lf 9298059818845317169180) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356260897) (lf 130851011411976) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808136231) (lf 13153992772) (lf 61029808136231) (lf 61029808136231)) (lf 3260709)))) (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 1135012670757371968) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 720652911562194956) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846282987) (lf 8781650087062056714310) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 882803942785318926) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925315) (lf 8781442890692871716878) (lf 1925315) (lf 1925315)) (lf 2056371)) (node (node (lf 1677910035) (lf 1116999922052169780) (lf 1677910035) (lf 1677910035)) (node (lf 103915996881045) (lf 1112519962998456388) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 9445795896623801139220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085)) (node (node (lf 10537312397) (lf 123157382692916) (lf 10537312397) (lf 10537312397)) (node (lf 68723839311925) (lf 8191020976244990836744) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329633) (lf 8781713118765142343716) (lf 70925010329633) (lf 70925010329633)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 2751782947) (lf 8412616116499787612212) (lf 2751782947) (lf 2751782947)) (node (lf 1728707) (lf 882782498147827724) (lf 1728707) (lf 1728707)) (node (lf 1067481769849749676) (lf 1153051255569743952) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112161730035853) (lf 3375481) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449600047) (lf 81371847065620) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8781650056275731136526) (lf 7449862223) (lf 7449862223)) (lf 16712114357)) (node (node (lf 31337759285257) (lf 1135024766928781398) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564857) (lf 129749620490291) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 107762877497376) (lf 16711950537) (lf 16711950537)) (lf 141304358985951)) (node (node (lf 122606352326799) (lf 138551887888456) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 8707601867903835865096) (lf 139101174472861) (lf 139101174472861)) (node (lf 106993846205060452603936802) (lf 999895880608383024) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3260685))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 1112497968739041288) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768226848834) (lf 8707863078881247084556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1144045712696983758)) (node (node (lf 5570207763) (lf 13087473688) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176664227982) (lf 10738393120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107619411) (lf 7231916391796985692180) (lf 6107619411) (lf 6107619411)) (lf 1693423836756623476)) (node (node (lf 12416458905) (lf 92369446043676) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 15972810803) (lf 3825639465) (lf 3825639465)) (node (lf 15101173917) (lf 140748226822176) (lf 15101173917) (lf 15101173917)) (lf 8658083961)) (node (node (lf 10625756967207516225560) (lf 1116987276057837596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 108860778528776) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 12617121852) (lf 134706081079493) (lf 134706081079493)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 891811141905858572) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 6051252710184853962766) (lf 44535120453641) (lf 44535120453641)) (lf 958515)) (node (node (lf 83417800140907063963435012) (lf 16913031292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995944616) (lf 891816092325429308) (lf 105564995944616) (lf 105564995944616)) (node (lf 1745045) (lf 9445615752638705991700) (lf 1745045) (lf 1745045)) (lf 17114816747)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (node (lf 12416524441) (lf 8190984947447971807240) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 9445615761434799013924) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969569)) (node (node (lf 6644080675) (lf 900814494748966952) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567473) (lf 9445804897225986129928) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720846534) (lf 122058944790596) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1035937877001551944) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 7231862344203410636812) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68726792478821) (lf 140750776959046) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877965025444) (lf 999877190588547086) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758931085) (lf 107761669537806) (lf 13758931085) (lf 13758931085)) (lf 9224480056518695862450)) (node (node (lf 5838725143) (lf 1144021520219095098) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 1112511167039520838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255881) (lf 738678305187987488) (lf 15101255881) (lf 15101255881)) (lf 17249050813)) (node (node (lf 18144022421519) (lf 109963645616186) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126696767516) (lf 9445399573259522048008) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 17248821471) (lf 7305793455477668479024) (lf 17248821471) (lf 17248821471)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 11342766243) (lf 9372081002112122585152) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910847266882) (lf 9445615748240659480588) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1957999) (lf 140752387571806) (lf 1957999) (lf 1957999))) (node (node (lf 1216014782356905990) (lf 3473785) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 16577101844) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 140747018862606) (lf 16040714439) (lf 16040714439)) (lf 16443547861)) (node (node (lf 84122774184073) (lf 1135030264486920288) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 135805658841168) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227720) (lf 108862389141536) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358756543)) (node (node (lf 122606218043535) (lf 125359358771296) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 96766150443016) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 122057602613296) (lf 15772475619) (lf 15772475619)) (lf 3211535))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 999897532694511624) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768159698950) (lf 130851279847436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1144045712428351662)) (node (node (lf 14161191059) (lf 1597612) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 11006271524) (lf 4362477615) (lf 4362477615)) (node (lf 963886882651390098) (lf 96766955749396) (lf 963886882651390098) (lf 963886882651390098)) (lf 17249018101)) (node (node (lf 12550660253) (lf 105563585773596) (lf 12550660253) (lf 12550660253)) (node (lf 4362543129) (lf 17180917811) (lf 4362543129) (lf 4362543129)) (node (lf 16980222109) (lf 7305703376888051138596) (lf 16980222109) (lf 16980222109)) (lf 70927023611969)) (node (node (lf 123708011454623) (lf 7379508363183486566428) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 9127460872) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 140750105870396) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178785))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 163831125229602) (lf 999897532962947084) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512069) (lf 87970459942926) (lf 13490512069) (lf 13490512069)) (lf 811091)) (node (node (lf 83418980840616371454885892) (lf 1144021517937393688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417811) (lf 16577429564) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 8781541973183208931348) (lf 14295802005) (lf 14295802005)) (lf 2072701)) (node (node (lf 10537312397) (lf 12886310976) (lf 10537312397) (lf 10537312397)) (node (lf 4228358203) (lf 9445363544462503018504) (lf 4228358203) (lf 4228358203)) (node (lf 140202833862871) (lf 8707755005684329529380) (lf 140202833862871) (lf 140202833862871)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 9150485872852442087464) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 639588118269378572) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870067985174806694) (lf 130855037943876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 1135043457082949752) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 8707601870102859120652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307900350637) (lf 14898937936) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 147336437276676) (lf 3441009) (lf 147336437276676) (lf 147336437276676)) (node (lf 8707709976289488437388) (lf 16577052686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 108861181181966) (lf 1695823) (lf 1695823)) (lf 8121131061)) (node (node (lf 10671546503) (lf 1135014321366990912) (lf 10671546503) (lf 10671546503)) (node (lf 466983) (lf 1062958375723958342) (lf 466983) (lf 466983)) (node (lf 14430052505) (lf 7305703374689027883040) (lf 14430052505) (lf 14430052505)) (lf 16980484285)) (node (node (lf 52231030431759) (lf 125357211287616) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 87970057289736) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490593) (lf 8707746005082144538672) (lf 141302345490593) (lf 141302345490593)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 1112466082901360648) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 8707754992490189996044) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735087) (lf 140753461313646) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 1153002877057654804) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 8707583860102396117012) (lf 16040714383) (lf 16040714383)) (lf 1040503)) (node (node (lf 10268893321) (lf 1135033563021803622) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 14899142750) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 10738073632) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099734106302)) (node (node (lf 18144022470681) (lf 139654620758136) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 103363220307976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 55531981545509) (lf 130853695766576) (lf 55531981545509) (lf 55531981545509)) (lf 3326223))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 1112518859460280328) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489772093634) (lf 6051198666989325418510) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8657952849)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 846773490995847216) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287650685304852) (lf 7305757411287486660628) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2056315)) (node (node (lf 12483543196) (lf 136349911810076) (lf 12483543196) (lf 12483543196)) (node (lf 8120639513) (lf 5239505895649074839560) (lf 8120639513) (lf 8120639513)) (node (lf 138553499156636) (lf 8781442902787499622436) (lf 138553499156636) (lf 138553499156636)) (lf 8658067521)) (node (node (lf 864779649745649816) (lf 8265006121918684200988) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 122054918258696) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 8707755023276515573828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326241))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966965370914) (lf 9396215820) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 110514207752328) (lf 7231862345302922264590) (lf 110514207752328) (lf 110514207752328)) (lf 2056437)) (node (node (lf 99516071190661) (lf 1144021519011135528) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466515) (lf 999906881429028932) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 1071938082557263892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14020102025499227619436)) (node (node (lf 1286285) (lf 15302230116) (lf 1286285) (lf 1286285)) (node (lf 16845873339) (lf 639585919246123016) (lf 16845873339) (lf 16845873339)) (node (lf 1144037465621446862) (lf 1071946878650286116) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 9482770506747171569856)) (node (node (lf 55528894308389) (lf 1008905284121002036) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 8781289767206029213708) (lf 106115691323553) (lf 106115691323553)) (node (lf 893035) (lf 9445804930211334963268) (lf 893035) (lf 893035)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 10773348927599102173188) (lf 1135009372222488634) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557105825) (lf 8781316788803793485836) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906726115) (lf 1153030364848586822) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152083657170948) (lf 3539301) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812916909) (lf 1071955127001006092) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 8191147080333092323342) (lf 1925325) (lf 1925325)) (lf 2023603)) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 16577495108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 130851816718356) (lf 14430036119) (lf 14430036119)) (lf 16980599021)) (node (node (lf 10805813389) (lf 102266661453876) (lf 10805813389) (lf 10805813389)) (node (lf 33539064504349) (lf 6936642379230459625480) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297)) (lf 3195139))) (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 9150449850652492824628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 811075) (lf 8781442889593360089100) (lf 811075) (lf 811075)) (node (lf 139104127393965) (lf 15972810832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 94568470126724) (lf 3506547) (lf 94568470126724) (lf 94568470126724)) (node (lf 3154436111) (lf 882803943187972116) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 1152999578523009038) (lf 6375989319) (lf 6375989319)) (lf 16980582645)) (node (node (lf 18143619768329) (lf 1008922877850550356) (lf 18143619768329) (lf 18143619768329)) (node (lf 974871) (lf 1466448) (lf 974871) (lf 974871)) (node (lf 16711852233) (lf 103364830920736) (lf 16711852233) (lf 16711852233)) (lf 115457138711704186634616894)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138605) (lf 7305649318299359805448) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 8707755012281399296048) (lf 6913040483) (lf 6913040483)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 1112492471180820488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 1071933684510752780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773485231)) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1071953480082833550) (lf 135800424103968) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 90169885884436) (lf 5839167571) (lf 5839167571)) (lf 2023655)) (node (node (lf 12416393365) (lf 95667712540696) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 15839158380) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980386005) (lf 8781650066171335786528) (lf 16980386005) (lf 16980386005)) (lf 70927023841401)) (node (node (lf 10625612834976808796184) (lf 7379454319987958022172) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 9445615746041636225032) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 108864268189756) (lf 130307497681093) (lf 130307497681093)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 806222408020246540) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 8707529813608332689422) (lf 1646665) (lf 1646665)) (lf 7315529777)) (node (node (lf 29139004497941) (lf 15302418532) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409704) (lf 11812134960) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916693) (lf 107762072190996) (lf 14295916693) (lf 14295916693)) (lf 17114833147)) (node (node (lf 33537319477269) (lf 95668786282536) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526441) (lf 7231754255613330292744) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 107763145932836) (lf 53332690034719) (lf 53332690034719)) (lf 141304359002361)) (node (node (lf 1008911880453062808) (lf 8265096193911231774748) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862583869) (lf 140746616209416) (lf 70922862583869) (lf 70922862583869)) (node (lf 13208400242012121219110) (lf 1062957271447371844) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 1144019870012129344) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695665) (lf 87970325725196) (lf 141300197695665) (lf 141300197695665)) (node (lf 1126030764565946594) (lf 9445732873716808532038) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 756688309476966532) (lf 3457383) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 891811142040076302) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656686547138) (lf 103363622961166) (lf 128656686547138) (lf 128656686547138)) (lf 1859795)) (node (node (lf 2080579607) (lf 1135014320561684532) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 108863664291910) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 9445804903823055896596) (lf 15101255893) (lf 15101255893)) (lf 17249050869)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 81372987424776) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010214945) (lf 9445795905419894161444) (lf 70925010214945) (lf 70925010214945)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 3154452519) (lf 8412616123096857378880) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 107761535320076) (lf 1859779) (lf 1859779)) (node (lf 1135037413930401964) (lf 1153052355081388112) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468943) (lf 135799618797588) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 9445732842930482954254) (lf 6375989263) (lf 6375989263)) (lf 16980549861)) (node (node (lf 31338296188937) (lf 1144031966183538774) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515687) (lf 129754385449040) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 8781532972581023940640) (lf 15101141145) (lf 15101141145)) (lf 141304358985919)) (node (node (lf 10671546511) (lf 139651399532616) (lf 10671546511) (lf 10671546511)) (node (lf 103915996946589) (lf 8781388844198808289288) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 11811815472) (lf 15504023779) (lf 15504023779)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 74772159815688) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 8781650055176219508748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1144045712696983726)) (node (node (lf 10109185075051545919507) (lf 13087506460) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1450033) (lf 16577200160) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 7305703368091958116372) (lf 5839151123) (lf 5839151123)) (lf 13872528070710259515448)) (node (node (lf 12416393353) (lf 11544002588) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 15973376110) (lf 3825639449) (lf 3825639449)) (node (lf 16980385949) (lf 9445795903220870905888) (lf 16980385949) (lf 16980385949)) (lf 70927023808609)) (node (node (lf 10625756967207516209176) (lf 1144008873822109724) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 8707754990291166740488) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 122058407919676) (lf 134706081079461) (lf 134706081079461)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173576) (lf 1112497969007476748) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535120437257) (lf 6493974567954688507918) (lf 44535120437257) (lf 44535120437257)) (lf 974931)) (node (node (lf 83418980732527781374738436) (lf 17047249022) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434227) (lf 12616958003) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 891794095449096212) (lf 16443416773) (lf 16443416773)) (lf 17114816699)) (node (node (lf 10805813389) (lf 11678351406) (lf 10805813389) (lf 10805813389)) (node (lf 16711622825) (lf 76974940848136) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 891802891542118436) (lf 52232909938719) (lf 52232909938719)) (lf 141304358969537)) (node (node (lf 319523) (lf 7379508369780556333096) (lf 319523) (lf 319523)) (node (lf 70922862567457) (lf 5903597691702104670220) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108016365720846502) (lf 8707863109667572662340) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 1117002670294368328) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545776) (lf 738667310071709708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8389501029) (lf 8781713137456840015942) (lf 8389501029) (lf 8389501029))) (node (node (lf 900812294652502150) (lf 3309933) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062946280693858444) (lf 9529876494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1941709) (lf 8707745986390446866446) (lf 1941709) (lf 1941709)) (lf 8389599349)) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 13288128563) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 90170691190816) (lf 16711950551) (lf 16711950551)) (lf 16980549869)) (node (node (lf 34636831121423) (lf 138550948364346) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900734477227950108) (lf 6051252706886319079432) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15101321377) (lf 882802289357127728) (lf 15101321377) (lf 15101321377)) (lf 3424519))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 11745435815) (lf 9150611991234194735176) (lf 11745435815) (lf 11745435815)) (node (lf 11953868501719538221060) (lf 891789697402585100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449960551) (lf 9445804944504986124382) (lf 7449960551) (lf 7449960551))) (node (node (lf 1216014783430647814) (lf 3506553) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 1112518860265586708) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 9445804900524521013262) (lf 13893165199) (lf 13893165199)) (lf 16443547829)) (node (node (lf 10268893333) (lf 1144037463741677664) (lf 10268893333) (lf 10268893333)) (node (lf 1466535) (lf 140754065293392) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 8707755003485306273824) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824415)) (node (node (lf 122608365592719) (lf 126458870415456) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 8707655911099364409352) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 8707863098672456384560) (lf 15504007331) (lf 15504007331)) (lf 3244303))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 10920688686960707141640) (lf 12013600776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 118211393167559) (lf 140746884644876) (lf 118211393167559) (lf 118211393167559)) (lf 8657952877)) (node (node (lf 1237139) (lf 13087653934) (lf 1237139) (lf 1237139)) (node (lf 4362477609) (lf 12013830180) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 8707655917696434176020) (lf 1744981) (lf 1744981)) (lf 16712114361)) (node (node (lf 12550660243) (lf 109961632350236) (lf 12550660243) (lf 12550660243)) (node (lf 8120705081) (lf 17181335680) (lf 8120705081) (lf 8120705081)) (node (lf 138553499222220) (lf 792723699739787300) (lf 138553499222220) (lf 138553499222220)) (lf 8658067577)) (node (node (lf 106113677893785) (lf 8264952078723155656732) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 1062924286098538504) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 891820483728162884) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211553))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 163834346455074) (lf 1112511163147206668) (lf 163834346455074) (lf 163834346455074)) (node (lf 110514274869385) (lf 8707583856803861233678) (lf 110514274869385) (lf 110514274869385)) (lf 811059)) (node (node (lf 83418980840616371656237060) (lf 1144021518340046878) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 891820490371940420) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 999880487445594132) (lf 16443416725) (lf 16443416725)) (lf 68727732019261)) (node (node (lf 12684861589) (lf 13423181896) (lf 12684861589) (lf 12684861589)) (node (lf 8254890043) (lf 5903597689503081414664) (lf 8254890043) (lf 8254890043)) (node (lf 140202833862815) (lf 999889283538616356) (lf 140202833862815) (lf 140202833862815)) (lf 141304224555201)) (node (node (lf 1017911383462019235) (lf 837768498280611892) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691421873) (lf 8190993956846249820172) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925227) (lf 140750642741316) (lf 1925227) (lf 1925227)) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 1144050656337707128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602263833815416992) (lf 7305703363693911605260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127639725) (lf 1062971565098647632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17985282052) (lf 3482023) (lf 17985282052) (lf 17985282052)) (node (lf 1433647) (lf 1071955127135223822) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 999877188910710798) (lf 5436465223) (lf 5436465223)) (lf 8389566565)) (node (node (lf 14429708439) (lf 1008916280780783688) (lf 14429708439) (lf 14429708439)) (node (lf 516147) (lf 1071965574978715718) (lf 516147) (lf 516147)) (node (lf 16711868569) (lf 792721500716531744) (lf 16711868569) (lf 16711868569)) (lf 9445872513900345131196)) (node (node (lf 10551960982613844549654) (lf 136352327729216) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103916399665325) (lf 8707583853505326350344) (lf 103916399665325) (lf 103916399665325)) (node (lf 2105569) (lf 8781532981377116962864) (lf 2105569) (lf 2105569)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 806222407751811080) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 8781541968785162420236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076833839)) (node (node (lf 95668115988614) (lf 3391869) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384938639) (lf 846764694902824992) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998018190) (lf 8781370836397368541204) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 974951)) (node (node (lf 88520954912905) (lf 1144040762276560998) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 16577708126) (lf 2023615) (lf 2023615)) (node (lf 6376087635) (lf 1062937480238071840) (lf 6376087635) (lf 6376087635)) (lf 9445881521099733975230)) (node (node (lf 35736342749209) (lf 900814493675225112) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 8781496930589865377800) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 140749300564016) (lf 64328745918533) (lf 64328745918533)) (lf 3391763))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824393) (lf 1071955126732570632) (lf 97318121824393) (lf 97318121824393)) (node (lf 7896134315035445444742) (lf 6493920524759159963662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8657952817)) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783081) (lf 96762392371248) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745107) (lf 103364025614356) (lf 1745107) (lf 1745107)) (lf 8523849851)) (node (node (lf 12483526802) (lf 138548935098396) (lf 12483526802) (lf 12483526802)) (node (lf 12953526453) (lf 5460866824533992112136) (lf 12953526453) (lf 12953526453)) (node (lf 138552693850268) (lf 103365099356196) (lf 138552693850268) (lf 138552693850268)) (lf 8658034785)) (node (node (lf 1008894837821505688) (lf 9150449837458353291292) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 8707863076682223829000) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820014244) (lf 8781541999571487998020) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178789))) (node (node (node (lf 9740061028098481635332) (lf 3375461) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511141) (lf 16577036300) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 8191093037137563779086) (lf 876623) (lf 876623)) (lf 2007267)) (node (node (lf 117110136316053) (lf 125357413204068) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 1112511166905303108) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 1153002877057892372) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658419772)) (node (node (lf 1548445) (lf 16912842876) (lf 1548445) (lf 1548445)) (node (lf 1126004373065261234) (lf 78074452492296) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926440472734) (lf 1153011673150914596) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 1157564759124213952)) (node (node (lf 10773132748219717271556) (lf 1026919682630516788) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197744817) (lf 9445372553860781031436) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255299691) (lf 999907975236288582) (lf 8255299691) (lf 8255299691)) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 1144016571477246010) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728433) (lf 6493974566855176880140) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846266603) (lf 122059079008326) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187370119) (lf 3359079) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577741) (lf 1153019920293822476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695939) (lf 96766553096206) (lf 1695939) (lf 1695939)) (lf 2056419)) (node (node (lf 7822230220957683957892) (lf 878304193998700596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 1112518863486812228) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 140747421515796) (lf 122609976631495) (lf 122609976631495)) (lf 139105067180221)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860085) (lf 7305577260705321746440) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 130852890460196) (lf 70925010329681) (lf 70925010329681)) (lf 3227907))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 9298023803242437673012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 103363488743436) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598604) (lf 17180917840) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112160656171140) (lf 3539315) (lf 112160656171140) (lf 112160656171140)) (node (lf 7449468967) (lf 891811142442729492) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 122055320911886) (lf 7449731143) (lf 7449731143)) (lf 16712114405)) (node (node (lf 18143619751945) (lf 1135023667417153620) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123072213014) (lf 974928) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 8781496943784004911136) (lf 14295834777) (lf 14295834777)) (lf 115457138711701987074490430)) (node (node (lf 88521357582479) (lf 126457259802696) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 738665111048454152) (lf 106115557138589) (lf 106115557138589)) (node (lf 7181475939) (lf 8781541988576371720240) (lf 7181475939) (lf 7181475939)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 882803942382665736) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1152998479011381260) (lf 1630279) (lf 1630279)) (lf 140203773452463)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 10737836064) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107603027) (lf 8707601874500905631764) (lf 6107603027) (lf 6107603027)) (lf 2023639)) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 15838666860) (lf 1515577) (lf 1515577)) (node (lf 15101239453) (lf 129753110380576) (lf 15101239453) (lf 15101239453)) (lf 8658083965)) (node (node (lf 10625756950164884652056) (lf 900814493943660572) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 891787498379329544) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 8707755018878469062716) (lf 130307497681061) (lf 130307497681061)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 828759099802173604) (lf 806225706555179020) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453701) (lf 8781316789903305113614) (lf 44535120453701) (lf 44535120453701)) (lf 8657707057)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995961004) (lf 16577331248) (lf 105564995961004) (lf 105564995961004)) (node (lf 1745093) (lf 8707745989688981749780) (lf 1745093) (lf 1745093)) (lf 16980599019)) (node (node (lf 33537319477261) (lf 105564391079976) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 7305541231908302716936) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 8707745998485074772004) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002337)) (node (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 35738222010401) (lf 8781713103371979554824) (lf 35738222010401) (lf 35738222010401)) (node (lf 131407143526599) (lf 1071964470836330564) (lf 131407143526599) (lf 131407143526599)) (lf 3326245)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 954873083708735560) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695649) (lf 8781370831999322030092) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941613) (lf 129755660517446) (lf 1941613) (lf 1941613))) (node (node (lf 900803497552822404) (lf 3506535) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884109) (lf 1112497969141694478) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679557) (lf 8781496933888400261134) (lf 1679557) (lf 1679557)) (lf 1859763)) (node (node (lf 5838675991) (lf 1144021519816441908) (lf 5838675991) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 135802974240838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868629) (lf 6493992592248802672672) (lf 16711868629) (lf 16711868629)) (lf 17249050861)) (node (node (lf 12684861581) (lf 138550545711156) (lf 12684861581) (lf 12684861581)) (node (lf 11658630518499585720348) (lf 8707529810309797806088) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1585337444088922192) (lf 9445804912619148918820) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 6912548903) (lf 9298059838636526469184) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 8707745985290935238668) (lf 1613893) (lf 1613893)) (node (lf 9298226494919463764140) (lf 129757271130206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 999897533499818004) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 129751902421006) (lf 7449731087) (lf 7449731087)) (lf 16980549845)) (node (node (lf 10330428900450345598996) (lf 1026943873429831776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 129750358917200) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 9445615759235775758368) (lf 16711950489) (lf 16711950489)) (lf 141304358887647)) (node (node (lf 12819095695) (lf 123159530176596) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971885) (lf 7231916385199915925512) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 1062946276331094064) (lf 15772459235) (lf 15772459235)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 74774777298952) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217785703672605851654) (lf 9445732841830971326476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 1153009474127421472) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 792714903646765076) (lf 14430150867) (lf 14430150867)) (lf 1693419988264583224)) (node (node (lf 6789122479188201341064) (lf 95667980976156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 15972884590) (lf 8120639541) (lf 8120639541)) (node (lf 16980287693) (lf 9445804910420125663264) (lf 16980287693) (lf 16980287693)) (lf 8658083937)) (node (node (lf 106113677910173) (lf 7084333436405832597532) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 8781541966586139164680) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 129754989428796) (lf 130307497435301) (lf 130307497435301)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3162463) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802157192) (lf 98415686582284) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1477220814650114056) (lf 6936696425724523053070) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1007715)) (node (node (lf 83418980840616371656237074) (lf 878307490654584856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 483379) (lf 12617932860) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 108861583835156) (lf 14295802005) (lf 14295802005)) (lf 16846250171)) (node (node (lf 12684894365) (lf 12081004596) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 8707493781512778776584) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 8191246171619522560036) (lf 69825364418591) (lf 69825364418591)) (lf 141304358772929)) (node (node (lf 811043) (lf 7379535391378320605224) (lf 811043) (lf 811043)) (node (lf 70922862469153) (lf 6051171644292049518604) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108012517094375590) (lf 8781650085962545086532) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 1144024268058640456) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545760) (lf 8191093036038052151308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 9445795924111591833670) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 900812294652502148) (lf 3342701) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025420) (lf 12013649934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679501) (lf 8781532962685419290638) (lf 1679501) (lf 1679501)) (lf 8121131109)) (node (node (lf 14429659287) (lf 963877535526600768) (lf 14429659287) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 13289021510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 8781388857392947822624) (lf 15101255833) (lf 15101255833)) (lf 139104664527037)) (node (node (lf 52229017165839) (lf 109964048269376) (lf 52229017165839) (lf 52229017165839)) (node (lf 11658900736126696718364) (lf 6936696422425988169736) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 17248821471) (lf 8191237171017337569328) (lf 17248821471) (lf 17248821471)) (lf 3490055))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 11342766215) (lf 9372081032898448162936) (lf 11342766215) (lf 11342766215)) (node (lf 11953940559313576148996) (lf 8191246158425383026700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735143) (lf 130857722298476) (lf 8523735143) (lf 8523735143))) (node (node (lf 1216014783430770703) (lf 3187075) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 1071938082557026324) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 720657309608706068) (lf 16040845519) (lf 16040845519)) (lf 16443416757)) (node (node (lf 88520954929289) (lf 1135032463510175844) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 14898937907) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 9445624766435030515744) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140203773386943)) (node (node (lf 8191210140627843072142) (lf 136354475212896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697948) (lf 7231970428395444469768) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 8781650074967428808752) (lf 1876069) (lf 1876069)) (lf 3260687))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218145800) (lf 16577003528) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023060679) (lf 9445795892225754628108) (lf 127008023060679) (lf 127008023060679)) (lf 7449976913)) (node (node (lf 14161207443) (lf 13087703092) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430824) (lf 11006828580) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 46734814781461) (lf 8781442893991406600212) (lf 46734814781461) (lf 46734814781461)) (lf 17249018041)) (node (node (lf 102265185861778) (lf 116558702215196) (lf 102265185861778) (lf 102265185861778)) (node (lf 3825541145) (lf 17180917879) (lf 3825541145) (lf 3825541145)) (node (lf 123159531061404) (lf 8191147092427720228900) (lf 123159531061404) (lf 123159531061404)) (lf 70926889590881)) (node (node (lf 123708011454621) (lf 9371756723147742019612) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 1071931485487497224) (lf 17114325179) (lf 17114325179)) (node (lf 1062975421309026468) (lf 8191246189211708604484) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 163834346553390) (lf 9395658764) (lf 163834346553390) (lf 163834346553390)) (node (lf 13490512009) (lf 8781370833098833657870) (lf 13490512009) (lf 13490512009)) (lf 111830139851395718072385586)) (node (node (lf 99516071190675) (lf 810740296400142376) (lf 99516071190675) (lf 99516071190675)) (node (lf 1532083) (lf 1112497972765573188) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 9932767252) (lf 1761367) (lf 1761367)) (lf 70926889492541)) (node (node (lf 1286293) (lf 14228488276) (lf 1286293) (lf 1286293)) (node (lf 11585104751533025091634) (lf 6493893499862860808200) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122609976598687) (lf 11006509092) (lf 122609976598687) (lf 122609976598687)) (lf 1157564759124410592)) (node (node (lf 1351717) (lf 864790096044884020) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 78074720927756) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449976939) (lf 8781713136357328388164) (lf 7449976939) (lf 7449976939)) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 1144052855360962684) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 792710505600253964) (lf 1597507) (lf 1597507)) (node (lf 139104127590605) (lf 1071978764487606352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17985404941) (lf 3359091) (lf 17985404941) (lf 17985404941)) (node (lf 3288719375) (lf 1153019920428040206) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 9530114062) (lf 6376005711) (lf 6376005711)) (lf 8389566517)) (node (node (lf 7895918115861830975622) (lf 1026930679290298440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417831) (lf 1153030368271532102) (lf 417831) (lf 417831)) (node (lf 15101239497) (lf 96767761055776) (lf 15101239497) (lf 15101239497)) (lf 2089087)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021045) (lf 8781370829800298774536) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843361) (lf 891809488611885104) (lf 1843361) (lf 1843361)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 806225706286743560) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 999876089399083020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826438291503)) (node (node (lf 113260302033030) (lf 3416479) (lf 113260302033030) (lf 113260302033030)) (node (lf 131404458745999) (lf 1112496870838009888) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223439) (lf 7231862348601457147924) (lf 6510223439) (lf 6510223439)) (lf 974935)) (node (node (lf 10805780629) (lf 1135043458626453624) (lf 10805780629) (lf 10805780629)) (node (lf 1368215) (lf 1062971569863491678) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 1071944679627030560) (lf 8255168603) (lf 8255168603)) (lf 9445881518900173848766)) (node (node (lf 53328528793625) (lf 9298023787849274884120) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 882780299124572168) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 7305793462074738245692) (lf 59930162274341) (lf 59930162274341)) (lf 3490067))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222821) (lf 1112519958971924488) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 666610815545278478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449747505)) (node (node (lf 29138736029715) (lf 14228676692) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766697) (lf 96765009854512) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916741) (lf 8781496937186935144468) (lf 14295916741) (lf 14295916741)) (lf 8389615675)) (node (node (lf 12483543186) (lf 11544018974) (lf 12483543186) (lf 12483543186)) (node (lf 12416622761) (lf 5903588682303826657288) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 8781496945983028166692) (lf 1826911) (lf 1826911)) (lf 8658034753)) (node (node (lf 8265006124671624773784) (lf 9298023790048298139676) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 8781650052977196253192) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 9445624786226239815748) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3391845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 1062926485121556492) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246157188972610) (lf 90169483231246) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 138551552737404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538930286613) (lf 13153894451) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134471) (lf 122055723565076) (lf 14430134471) (lf 14430134471)) (lf 14020102025499227619388)) (node (node (lf 88521223348365) (lf 17047060606) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 8707502788712033533960) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 122056797306916) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1157564758855778496)) (node (node (lf 10773348927599102173218) (lf 1135006073687605300) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197744801) (lf 666609716033650700) (lf 141300197744801) (lf 141300197744801)) (node (lf 909419) (lf 13288210502) (lf 909419) (lf 909419)) (lf 3408175))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 900825490133680192) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197728417) (lf 7231844329804901122060) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040943843) (lf 8707863110767084290118) (lf 16040943843) (lf 16040943843))) (node (node (lf 110512261111941) (lf 3408231) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460010125) (lf 806225706689396750) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 8707655914397899292686) (lf 1925327) (lf 1925327)) (lf 2056403)) (node (node (lf 7822230220957885309060) (lf 878307492533633076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 1071964475467087940) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 8781713109969049321492) (lf 122609976631447) (lf 122609976631447)) (lf 16980598973)) (node (node (lf 103914386137229) (lf 109963242962996) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 666607517010395144) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332689952801) (lf 140748495257636) (lf 53332689952801) (lf 53332689952801)) (lf 3252619))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9371810779537410097204) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 8781496932788888633356) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598572) (lf 1071986461069115472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112161729912964) (lf 3252619) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243471) (lf 98416223453204) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 8707863079980758712334) (lf 5302181903) (lf 5302181903)) (lf 16712114389)) (node (node (lf 31338296188949) (lf 1144030866671910996) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515699) (lf 2023504) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 882793493264105504) (lf 16711852185) (lf 16711852185)) (lf 141304358985967)) (node (node (lf 105014166282383) (lf 136352864600136) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472885) (lf 90169080578056) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806307) (lf 9445624775231123537968) (lf 6778806307) (lf 6778806307)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 891811141637423112) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 122055186694156) (lf 56630687899719) (lf 56630687899719)) (lf 140203773255855)) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 12013797408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933395) (lf 9445471637450629873684) (lf 5704933395) (lf 5704933395)) (lf 2039929)) (node (node (lf 10805780617) (lf 125354526933016) (lf 10805780617) (lf 10805780617)) (node (lf 4362543157) (lf 16577822828) (lf 4362543157) (lf 4362543157)) (node (lf 16980385997) (lf 130852622024736) (lf 16980385997) (lf 16980385997)) (lf 70927023841345)) (node (node (lf 10625756967207516225564) (lf 1026915283510263836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 8191246156226359771144) (lf 8523341871) (lf 8523341871)) (node (lf 125909316706469) (lf 8781541995173441486908) (lf 125909316706469) (lf 125909316706469)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 792726454291169416) (lf 882803942651101196) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 40136939708425) (lf 9445399576558056931342) (lf 40136939708425) (lf 40136939708425)) (lf 1657395038999380016)) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961000) (lf 1112519961656279088) (lf 105564995961000) (lf 105564995961000)) (node (lf 2007253) (lf 8781532965983954173972) (lf 2007253) (lf 2007253)) (lf 16980598971)) (node (node (lf 33537050976269) (lf 109962437656616) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 630578719991365640) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 8781532974780047196196) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002305)) (node (node (lf 303139) (lf 9298167905236374257692) (lf 303139) (lf 303139)) (node (lf 35738221944865) (lf 9445795890026731372552) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143297191) (lf 1153029265336959044) (lf 131407143297191) (lf 131407143297191)) (lf 3375401)))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 1008916279237279816) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197630113) (lf 9445453618654073847820) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315742821) (lf 130855172161606) (lf 7315742821) (lf 7315742821))) (node (node (lf 900812293645844612) (lf 3539303) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 846773498580074636) (lf 999877188910473230) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480325) (lf 7305793436785970806798) (lf 15906480325) (lf 15906480325)) (lf 1728691)) (node (node (lf 5838659603) (lf 878307492936286266) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 999907980940656710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 7231862355198526914592) (lf 14430150809) (lf 14430150809)) (lf 141304224653501)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767540) (lf 8781316786604770230280) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1843423) (lf 103365904662576) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 6912598055) (lf 8412724209487914467392) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 8781532961585907662860) (lf 55531042054213) (lf 55531042054213)) (node (lf 1135037413527748780) (lf 130856782774366) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1215997190170861574) (lf 3449251) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 91277957943850287122137102) (lf 12013699092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972615) (lf 130851414065166) (lf 14966972615) (lf 14966972615)) (lf 16980549813)) (node (node (lf 10330428896601853558792) (lf 1117015865977405536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023609) (lf 130853897093200) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 891800692518862880) (lf 16711753881) (lf 16711753881)) (lf 141304358887615)) (node (node (lf 14966579343) (lf 123159664394326) (lf 14966579343) (lf 14966579343)) (node (lf 139100905971869) (lf 792708306576998408) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 1071953475720052784) (lf 15369789603) (lf 15369789603)) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061833) (lf 135798813491208) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 129751768203276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1144045712696787118)) (node (node (lf 1220755) (lf 13087604776) (lf 1220755) (lf 1220755)) (node (lf 3288719401) (lf 891811143516471332) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 8191147083631627206676) (lf 14295916691) (lf 14295916691)) (lf 1693423836756623416)) (node (node (lf 10671595667) (lf 98966515908636) (lf 10671595667) (lf 10671595667)) (node (lf 4362543145) (lf 16577839214) (lf 4362543145) (lf 4362543145)) (node (lf 16980287645) (lf 7231916400593078714404) (lf 16980287645) (lf 16980287645)) (lf 8658083905)) (node (node (lf 106113677910169) (lf 7084360458003596869660) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 999873890375827464) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 130854501072956) (lf 134705543946405) (lf 134705543946405)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 3959808035) (lf 135799081926668) (lf 3959808035) (lf 3959808035)) (node (lf 1477224663142154248) (lf 720654011073822734) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1007667)) (node (node (lf 83418980840614172431630340) (lf 1135014318682636312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417827) (lf 12617441340) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 8707754996888236507156) (lf 16443416773) (lf 16443416773)) (lf 1144052860663447738)) (node (node (lf 1319069) (lf 12483657786) (lf 1319069) (lf 1319069)) (node (lf 1531963) (lf 8781280757807751200776) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 108862657576996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224751841)) (node (node (lf 11208532131) (lf 7379562412976084877352) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241712) (lf 6493893502061884063756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720617126) (lf 129755526299716) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1026943871886327904) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595480224) (lf 90169349013516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127639781) (lf 9445804931310846591046) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 9530433550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 8191246159524894654478) (lf 15906480269) (lf 15906480269)) (lf 8121131093)) (node (node (lf 10671546515) (lf 1116999922857476160) (lf 10671546515) (lf 10671546515)) (node (lf 466995) (lf 16577511494) (lf 466995) (lf 466995)) (node (lf 16711868617) (lf 7231916398394055458848) (lf 16711868617) (lf 16711868617)) (lf 16980549821)) (node (node (lf 52228882882575) (lf 123158187999296) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187765) (lf 720650712538939400) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 107763951239216) (lf 15101321377) (lf 15101321377)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 15503532199) (lf 806221308240166920) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 108861046964236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927727) (lf 140753327095916) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 1071955127537877012) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 87970862596116) (lf 14966972559) (lf 14966972559)) (lf 991351)) (node (node (lf 10805780631) (lf 1144039662764933220) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 14899634270) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 999887084515360800) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106334)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 7305757404690416893960) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 129754184122416) (lf 59930162520133) (lf 59930162520133)) (lf 3293455))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 1062947927477813256) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023109831) (lf 5903624714399380570126) (lf 127008023109831) (lf 127008023109831)) (lf 7449976881)) (node (node (lf 1728659) (lf 13087752250) (lf 1728659) (lf 1728659)) (node (lf 97318524526761) (lf 16577232932) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 9445525680646158417940) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284664)) (node (node (lf 10604478610) (lf 123155772080156) (lf 10604478610) (lf 10604478610)) (node (lf 8120639529) (lf 17181892736) (lf 8120639529) (lf 8120639529)) (node (lf 138553499222172) (lf 96768029491236) (lf 138553499222172) (lf 138553499222172)) (lf 8658067553)) (node (node (lf 123708011454617) (lf 7379562406379015110684) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 1152996279988125704) (lf 12819226783) (lf 12819226783)) (node (lf 1099004218327990436) (lf 108864805060676) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277089))) (node (node (node (lf 22541666164743) (lf 3309923) (lf 22541666164743) (lf 22541666164743)) (node (lf 163834346553378) (lf 12013633548) (lf 163834346553378) (lf 163834346553378)) (node (lf 13490495625) (lf 6493992582353198022670) (lf 13490495625) (lf 13490495625)) (lf 2023669)) (node (node (lf 99516339658901) (lf 1135014319756378152) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466531) (lf 135802840023108) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 1062930883168305172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329366077)) (node (node (lf 12684861581) (lf 15033794656) (lf 12684861581) (lf 12684861581)) (node (lf 12819341499) (lf 6936615357632695353352) (lf 12819341499) (lf 12819341499)) (node (lf 140202699579551) (lf 1062939679261327396) (lf 140202699579551) (lf 140202699579551)) (lf 1157564759124410560)) (node (node (lf 55528088969251) (lf 900818893063913524) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744829) (lf 8707502790911056789516) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315742819) (lf 9445795923012080205892) (lf 7315742819) (lf 7315742819)) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 8412616113201252728878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 8191147079233580695564) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 1153043558988234832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147336437276676) (lf 3391859) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449485359) (lf 806232304161914900) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1062927584633421838) (lf 7449747535) (lf 7449747535)) (lf 7852564565)) (node (node (lf 1253401) (lf 1135017070347386952) (lf 1253401) (lf 1253401)) (node (lf 417815) (lf 1153057307581481030) (lf 417815) (lf 417815)) (node (lf 16711950549) (lf 8707655924293503942688) (lf 16711950549) (lf 16711950549)) (lf 70927023726687)) (node (node (lf 10805829775) (lf 139650862661696) (lf 10805829775) (lf 10805829775)) (node (lf 103916399599773) (lf 9445453616455050592264) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821409) (lf 8191246178216592326704) (lf 17248821409) (lf 17248821409)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 1112470480947937288) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 9395896332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203773485287)) (node (node (lf 113261375774854) (lf 3441021) (lf 113261375774854) (lf 113261375774854)) (node (lf 855780697969049742) (lf 1112497970349654048) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510223433) (lf 738671708118220820) (lf 6510223433) (lf 6510223433)) (lf 2040055)) (node (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 1112519964743286878) (lf 2023591) (lf 2023591)) (node (lf 1558312547588464722) (lf 1153009474127659040) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 9408965512754617893054)) (node (node (lf 53328528777241) (lf 8412616101106624823320) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523358271) (lf 107761266884616) (lf 8523358271) (lf 8523358271)) (node (lf 64328208785445) (lf 107764756545596) (lf 64328208785445) (lf 64328208785445)) (lf 3522835))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 1153019920025387016) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466154191170060422) (lf 8191020979543525720078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8657936465)) (node (node (lf 46730922074131) (lf 14362894422) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446912544936) (lf 135801497845808) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916693) (lf 7305793440084505690132) (lf 14295916693) (lf 14295916693)) (lf 8523833403)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 6051162634893771505672) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 7305793448880598712356) (lf 53332690034775) (lf 53332690034775)) (lf 70926620958785)) (node (node (lf 1008911880453079196) (lf 9371810766343270563868) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356260913) (lf 129751499767816) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029808365639) (lf 999906875724660804) (lf 61029808365639) (lf 61029808365639)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 1062947927746248716) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 8707601871202370748430) (lf 1695949) (lf 1695949)) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 139651064365182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661720085) (lf 13154803780) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038151) (lf 8707863083279293595668) (lf 14967038151) (lf 14967038151)) (lf 141304224768237)) (node (node (lf 10805813397) (lf 105564793733166) (lf 10805813397) (lf 10805813397)) (node (lf 35738222026805) (lf 8781289765007005958152) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621381278) (lf 8707863092075386617892) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 1157563659344150720)) (node (node (lf 10773348921001831055364) (lf 1144013272942362676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557171377) (lf 81373255860236) (lf 106115557171377) (lf 106115557171377)) (node (lf 876643) (lf 1062958370958999622) (lf 876643) (lf 876643)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p34586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c7eac01702b93f4e00c821e9fa3006410d4fcf82ba3f3600b80bc9f971b9c0ad4fc9894638627e3c4951f5d3f0e00d848a8f8312347e14083916e1f02040c083000202027e1c4251f86154a7e2c4ef09c23eaa7e1c4ef1f8313847d64fbf81e21f0e45387c29f7b22d44154861915e21827ddc23305810dee17a837a9ef712547bd4fb986da0d0a7dbc0630076023a7dac1791f67166c2ac4fb1839621443ecc81f0fb13ebe0bc85589f5b122c7d5c6090c0e1a427d4c5931f4f05bc2ac4fa5853609d27d1c1af1ee13e867b88417052a25c27cfc30706853e767cd8e01095237ea7cdc49f093a3822774cf711dd215fa7ccc17f0aa93dee0c18f7a9f2f007c2454f558b323d527cac7350afd3e4e396864e9d6312347584f91819e056a7c7c6e706f53e362458f8b88561a427c4c03b01493e1e0bc81589f0b05ac0ab4819916e20627c1c36508213e0618381029eff3d3c0f04f7d833e3dba7bdc0a5015201141484f7982f202927bbc063017d3dd60d780bc912f06bc756481b912e206a3d6c81f0f593dce27285548faf225c3eb4f718e5a16442bf4f6f80c602f27b6c16501393dae24a8f69830602927b3c02701353d962c7857e9ec71b1436085789ec30ccc34685ea9db71b0436a8eda9ebf06140f14f5d804e01fa7adc47f01793d660d7857e9eaf13a40c585569eab1cb42bf4f53808202427a8c27b05bd3d3e1fe840d06853d3617c82f70045200e43788029e9706a42bd4f1980663c627a4c0111e8f125c0554f4580961234278843c9e8700bc0b080989e8306940d383429e7f08b471d489390de224a79ec49101553cee243857a9daf1b041ea8ed68e771b0439d439b87421b9c38d430f85ea0e6c188830f0092081c79cc0cf00453cde020847708813cd636d86b90e8a18e43904f3385e603dc1af83109e63079c72747af8f5e22d43cb4f2f89d2156a796c5930ab12126424847c9e5720b44264f2980663c9e04d8f2589823c8e3d6881f10a13bc62ce85589187026c3d3807f0f37229c3cd48239de2230a181c82306050dd617683749e4323144614f1f9e2e026a78ec7b1105b22dc4164f199e32026278dc4e90aa93c662198f178f5a207c41a4f159076229c3d94f1382820232788c0e71a09205646288148d9f1adc3674f0f87ae0afa786cdab1b4211946cb4f0b846e17b2784c3cb1e11201640283029e1308cc16d82be9e0f1994330865b1c4d3c160a3808c9da31afc7684f0389fe15ea780c14703b93bfe26d86909dfb1afc1b58ed09df70f6432646d78d7e0dac36b4ef98d7e1b5a77bc0fb0aa9399e35b86971c961b3442ecef110b9201e12883251cce1f9a3c7c78f100d0c0e17583029deb1b04371873690ab22f442a4eeb9dd604ba779c2f3074e0d6c35783109db31b0c76c4ef1918a22a2458c3570d6e22c2777c32b057d3bb641288ad915e22b2775c7cd11650c5617983149dd31b8c38d48b184aa1b343f6c7ed113622c2773c2f306b60c42402c80511551e36261878d10b21362772c1c51dc71e9445b87d2904f1e3c41347cb915e1f2a770c8631117226c4454edf8d7e1a9476c832b0dad227635f86a906c21b5a3c8c791113a19d276ecebd0f8d3b6e19583290e721a142f54ed98b5617b2411c823100b22f44024ed78dd61cea404c79110120c9276ac8250fd722bc3f54885918a2212769c12d064a399c3e34ed18d461b5a767c68906853b3615983429d97051c0484ec988ca291a3e6c78d0f993b1e17a86c10dd61a42762c2f3061d0c4e17983129d8705040484ec1910a23143e34ebf910a23143f34ebd918a217275dc6e30e710b165b38b6308ca2d92161c2c3066e0b1275cc59d027a3ade0bf81e29d6b07bc12147c5912e1f12759c2f506f619fc1a1430d85e60c32410c6850ba5176e1de83f1064a399c41045d58d8608ec2d985ea8837175433d85da882f106c19484169d6305fc27885549d5f068c756c0cf02ad3aae0c18ea9808e0292753c6b10ba13a963b683cf0e7505f60be8ea380860292750c72f0ef93a7e20583fb06853a7627f845a9d370a2c24b8045014d2246448882f914e20ba74cc36304d63a5e19b84129d2b12540218189014939060238e409d270abc19287ff115e203222ec42708b93a460238491014d3a3e13e80a69d1b0be408b8e4484db08dc2f7426784ce0cac1364e8b847e16ac2f54e89817a02fc047808d02360f5c1b48e449d0b3a14743c8b50fe53a1620f87a3105610cc269809f1d07057c2ad478781361e9c3c3882f08693a061ad84149cff107c2de84348ff3107c2de803908691e2e3c587f89cfb18042454e7b8072107c21a82011cf320cc3f1c86f0fc51fd645b87f49cef0a840594e758166394e72987f49c9f00c4727809a9ce700e412584671ce3016403f4e6f8bfa0a7c1394e6d86d20992735c8bd113d20de45a88369cd31f7445b87989ccf23144044e6585360b8a731c25f011d39863f988b50f45397e02f80b29c930f6c3718e489cbb02cc72dc47b04e539663d18e57916a1eba72ac1350685394e45b87b09ca3224c43787aa9c9f07fc726c7a70fbf229c3ef487190e621c2725c4c309ed392636085730eca1cea723c4b50ca1391636182370685390e25c80c29c83124421f4e3f8d82191411f85f09c7b168c2e04e3b8b46178a102c205041a008a364c6b70d91) (ReplayFast.packedGroup 6 0x20dc41550718b6a118c21a506f89a603aa836c04504fa028a239c47300d20232835c1170232008a834ce570161419e0d0815b20cb21dc77850638de21852830c0b71ca609ca80bc047092a405a82fc017011941760f38272a0b712d4245505980d2008a82bc4ff08b141568158434a0a703fc359821706be3b127aac29d1cea3d52828c47f0149413e2338432a09b051c049504ba002022a754c4911d51412620781dea08f014c73b5045881e0782821c2ab04e5114627a8450a08307bc011503f881e0b9a81ec04b088540ee0b48f7a8b9f171c2e78690a0731a942d585d2a06f1cb43bd5035807e097c045500f87f2403a819c027013140a63858faaa00f12347fec04b09e2110a7fbc2b9017d3f9e02980b09fcb403c0454fbd8962116a7cdc2b9097203027cac05301653e3e259806f01853dee06780fe9eab17e414e82749e7f15fc774c6eb07aa0dea74ec2a11cbd3a2600e80fc9c970a544a54e3b84b6098c1a148c5896601bc05e48bd80a61e8c72b80b2917702cc45bc00904e522d60138ffc915f0bd47f248a7896a3ba2452c0631d111e1e01987869147107c80348a189723f9a44fc4b51ea9226e25a8f9490ff1aec79f487d895e3a72391c6bb1c75178e35d85e28867107c2194437883e10da218c41f086110d620f843489ef1af427b46cb8d7a392a35bc6b70d951b3635b86cc89f31af427c46b98d721c8a392c6b90e491c8635c872088a31084228444988421122227c421089d1136210844c86030bac180444b8842112a43cc1691f7921de17a8f8e905320a47bd4873896e3fda414c49b1f35207e25a8f708f2b20a43ca48179052205a3f8c8290fe11ef645787bc80c322bc03047fb903e1fea3f2c81f0fc91ee640f87b8901b22dc406400d916e00323eec8b70fb9203e439880e819721cc065478390e61e0a42cc87310b12106439884090eb226c43f483f913620fa437c8bd113d1e4e45e879290db22f445d486b917a21f2408c8c5102121164378844903b21bc40e4843914e210a3c2c8a70f0920ee453883a901722d44054781916a1e02434c8b510d919d6452867490cf228c33a4847914219d22d4c8790b51211643b85a8908721d42d4453f90d614fa408c8670a7d203e434853e88fb211c23e480d908a11f2405c84308f90c9640883248f7f203c19247bd901a0c923ddc80b0649032e3de80ca8f2b1efc06547938f76032a030c79300c11e0e3ca8060801b1e0c00647898f1200323c2c78500191e063c0800c9cbf129c72f4f37884a3cda79ac3c71e693c2e3618f0a9d771b0475d4ea58d823a92745c6c31d1509b6361826c88c3109c2304459884e116239bc6c10e6d1cfe360873e8e731b0439c44d18852134221ec42508791cf6360873c86230bcc18845ed8d8617b22f8c6c30be117a636185e88bd71b0c2f545ef8d8617ba22fc42708bd116e213845a8877109421d4443884a110a220c425088110fe212843e83e70bdc0f945098d8a14227cec42520513d8625c8f9c8d071a0c7b04f45884a3d12720c4251c8140c62698554a05f01a409d803d205b11d4046502b905a1e62814c04d091a13bc2e78442a04f16747b950258962122a811c42708e23d12810c26304b606840ce83429ee712347b94f03895e3c0a80fc47f0aa93ad61588eb4a03b067c0ab81df002e034c1fc84090176406e1588342a033123480bc42509ca110a7a5c4b70b263d2a80ac2b90c99404e0a381e2a0230104246842509ca11dc21e4fdd82763f72807c40920014036024821ea017017c21087990f6220e403e807f016202cc225810d078a08ac7fe5007806616f43c350058f321ec403e80b1023e063c0ed500180ca4002801c3f9056e0b9a800c06706853f767ee80fe9ffb3d7403e8ffb86aa201a7fcc4b50af53f7600b808a9d7f3afc1284fc9892a3e8e0c18f888f43207c3d04eab891a3aaa7d0c4f5023e14ca04ac84d0f4a0262049c093001e0252735c6ab0e353716212848d09ca013421e464380b23d7210ec643043a3722112c3250cea39ac405421d8936198c6e24013844a004c10e4f9d80da0aec05f4f6583560d0a321c6431eca3f247b28dfc9ef73e7425184a51c393d9624d849d0cc6381a321c4991eca06a47d08ffd093603042529005057a02f400d82cb1ef6164c2bf82951fba190c245855112f63d947d08ffd09360b2c7bd82950b26400480389769f4312647b281a9201a3d547fc4f659f463ff424c8fa1035e3d927d0c49b094a401480183e7093206bc16580c1017a190c00d848b092a3e827fccffb1ff13e8e24c8fa3201640347fd4813864a20a4409500b8932402a806c4990936402e7d18ff8a013007408150019ffa126c80050078eae38a2802cf071c55400e69d86611a7d40063308e249ffb3ff46ff8fff8cca38527fec6610cc6380a7fdc4a51c453fe67fc8dff093e384a7fcc6570cc638027fbc1af1f993fd63cc87a5916e1e927f9c20f04cd3fc6214848a9fdf134c29c4fed884a013421f4feb87da37427e6cfcd02ad3ef60cf8eac8fe73ef43f94fe980c600f40454fe78e5e0af43274fe59f1e15627f0c3cd1fc206d2777c3cb1dde10427f1c1790aa93f8619684109fbf047c17d8102911322bc4444fdd83be076c1b284129fb713343484f1b8b1e3c6a44fc89f0ce93f660218171019e04127ebc29b06de)) (q (ReplayFast.packedGroup 6 0x13ac31441ff83ce07fa8f2c83b109d435630082b909723d8486a8628a3c312dc2bd50cf88f2118c6e490cf09da110c2da8c251b862ee424d80270bf2026c3d587a51126213430a84c10de244d62c185529ca3394404d4f239e46026a867cdc923c230946e18d8f1772336c691913523ba322c32a865f0f4e373c6e8879b0572433c81f51e383523e6a8f0cc251b862ee466d91df805e477402c87a70f36442a89acdc9094230945758dc315de2ee42108059004e3d9c2fc87a30f4e1e9472b883710161e6c426900b1cbe02c4225864309820a9c15181110ac613241269134a3bb00bc04d5135a26a13da400ce571001476e2c88558a3b312ac0ca80b4a3af00248d64fad884e3eb23f9c0390fe639fa8eace570169474e72b91b8a3a3005c04851cf905a10ca8e6c02d094e119c7f38f1d0869414e0239052a3671acc8d951cb8a563dca8e4c435106620d43f187a103fe471e004807ea37f119c01691be9fd305047f44e799cf207fa8e2c3c11d25436e25290daa0e741cc21a51c3a03647060d880bca37f39cc2de9054a37b16ac34851bb807216f421b51b980be129c05851b78a06116a8dac5830a713c6e0c48f1a867b0cf40da5053819e3f648298f3ca367085c76251b18bf220328d7cf6f07ae3dda7d6c4b11f5946b62fc8272a3570dbc13b51a982b644540ab51a788ea4696259806908ba229422d51a380d2109c23a887c9cef12b473b51a1892a3de21a6c34d0d6d467e1558e5e8fd71fac12a519d867a0b028cdc5b108c1466627f85eb08c145868b08156a32f15642aa86ad0dca1a428cac4ff0b1e118431f85788dd7134c21943d58dd60f5439c519387ba0b9a4d9c3d302b526be4d089af088e26ca8c8c285014d463e0c781c4a31b16d4100515d835e02f4060848b002e0ad48ae815ca317170c2e48690a313410c7298e5ea30f1394238843c8737166c1cd5185807a13c480380ff020a1acc09f8ec4a307163c2a95181848a07ea8bfc14b02720d0a8bec7a51e853e3638190e91f1945ee35585d2a2f3172c8745177856a02ea80dc0bd203602fa8bac35f062145ce1e8837aa2e30074062822105f603a28b7c4e321d145b60a0916b80c640d28b4c58f0aa9459e0d881b30685406e1eb901aa2cb00fc0318e62a2c705d47c85161835a457e245815b22bb1bb41bd45078a0e13428adc0c50016041417d8200a2b30a5c4e242098412008a40bc375102e19d28abc59b0aa542ee0b090bb22153e060a18f80a2ab0af406051538bfa09ca8a8c4b90179453e035806d0685444e24791129ecb06b47b25119819e4464756514d82b606b443b514b90b2219a88cc15b035a44628a4c22d1d7e21fa42fc4c309ee136442a885ea28f401c246842509d212dc2c7848b0aa61b942e7914581a2448a8a1cee902b94506025913f891e13b421e513d80320882404c8090fce095289dcfab20b544e60a18133068544de2fc82771cc2027289ac81310c944ce72980b4a20b109c8825131a2520714897c7d70f693b0e01e8ec29ef705d47bd512d807e0232895c073068544a625581950161449e067803d09d2050407f512587a60dea891c4fb09a1448684a80b0a23f0aac05a511d89261c4c279855aa237180482d511990ee156a88bc55b02b644561e98876a227173485c51118b9a401a887c05300f944368778098a217049403e50638ab616d48314e5d853a079c72e510983ce07ec06e8784a20f125c1458045015544163009024a207125c14280a8a2031f143d450ffa1da397a87ec36304c9438e00c90e2a1f703f435a80fea1f306a425b8f6ea1ef12e47b08f411edd43d62cf85589fef12e47fb50f3828e40d2878c09b21df3c5c21a50ed8f6243ae3d2809aa1d31814873c6030d2143963598314a1c7086c10f85cb062143860c78156a1bf113414d85dd0c99410e2fe81e72085437634886050915436e2fe880ca1b316d421a50d7884a123c24550d59db21932869c4d30b3a1552868c24500fd433e12286429fdb123c7f650cd8f5e01ea865c52703c5432600e821e9fdb17347f650b5849642d4321500da01a0c42083c44d1e2a397a080c10700220402863cf671fea3d72862c06f0966231405f82b11e8210240a481e2a17f124c2e585c5217d430e3818690910f016401387a30f4e20dc3cd882f089a190c21a84330b4608b42f1869f110e21ac2e050c1892618947f8c7130e063fc434850bf8ab215543818efea17b0f4443b50b3a166026285dcff5013142e6300827f0c5142de73990b59fea3d9a859c7a70f3601f2858c7a31cae422a857c04d0b9a4062856c4b91edd42ae0738986a153396472f50a788ee0232852c4930e1a1892851c7ab0f4622ee3c58e571175428600480b2a13f00c40f3809f1cc239ba239c041028e11ca7f2c27f1fc9427684587b10f4a027284cc7812131426e1428e90a1331e8c04f5097809a173422150959cb2027a849c77f0efa1b8c39f509187aa1bac39f508f8b5617aa846c5c110ea211a845c29d1cbd422625682ab1f29421e23f84870c51222e44587bea10b39841395083817a01ac1a150818c0218a2823c4ad208d41fe8158432a0fb00fc031825f20f7051c0455079896e15fa275c6050c06137626e84eb0d213f9601f825f05c6400c17482b31fca39560a28e54a0ef20d483ac7ad01313c162318f04a0e7) (ReplayFast.packedGroup 6 0x107c3c34f1d9e3a397a22ac50908aa14e22a3c547091a358a834c05320d21e8a2a3c5471ae915460c7857a8a93183c40545478a92344c0b785468a9315242c185870b1635f46c384931b06151c2a8848308fe2b5c56986550cc636146ab881f0e5a1eec08d877b0c9e0acc74f4549a4a64564661847f15ae2b4c24984950a8e15242a88d83182e3d0c3d2884d098248fc231846b0cbe19543318d6f174e361c6c28d5700d2116c22e85030bce3a7c3bf877b0daa1cbc1a1525388fe128463e849b1ade01bc24e8f751af9492e9338d86a2b305d42a349e388d611944f149e7a34635ba4f1cd6f12b7468c5d34547892635d46c18547114f197c6c345479aea151c24e849f093635f46c28d6f0a9b164493345478926123420d8d63092a305c6c18d7508fe151c231846b08ca2e9c6b7859b00d2468c2a6845b1afa1c447ab8cc324d6492c42689e30cc605849298d570806344a2a3c48d1ac6125460b80330926106c6c18d7522b2151c3888d5b01361e94331865513ce21346ab8d8512b6278c5d388a71afa161c6899013881e404a453c495182e12346b1803309261c4404d87a31cae1c2c2a3848308fe229c396818f0c9e0a6c15c80b518f9494e231846b08ca2e9c6b7859b00d2155c3bf924d8a1a116a8accd75091a358c24a8c170066026c80ec7a70f4a20bc42684330982134c2c1855693cf35d432f8d870cc6355c2468d63092a305c0198ad715a6059c0b2809b1986344c3d1859f203a3ab49298e5718fa063c5d389e589423f9a4adcd751b06197c6c3848d1ac611ac20f8495182e491c78c84d30aae1c04385895712a612f42468d63092a305c0198d7508d61e8c72b86551b0a198c6ab91491ade256c14d82b91f2a31f24adc48308fe2b5c569864d08aa1794348862f81ae13422a6c495182e12346b18d5b1aea49342a68d6f08ca4562308c05f0899153624a8c171ab649342468d630066360c04d87a5109a106c6ba848108fe01a443e845b1afa12744f185870b0a344c6c381470a9a155c29c877103c515366ba8d83091a358c20d8495182e00cc6ad809b0f4a213424e89e30b0a1e9c41787ad083e2b5456884d30a9a143421b85b70b76256c30886f3109214ec43788ab0c5e25624f1c4c113ca184c21789e70a9a278a925c5870b0a344c9258d86a4d71e942ac849523ba305a934c3d70581499e27f87baa4cb023404782331cd9498e046808f046645fa8aec1af22ba006c05e52618076464292fc18d24bb0a04054525b82de055a92cc05f0895495e05d82b11ca9419e8338156a4ab08ac45a525382be449a928c7ab0f6e026c00080b0a49f17e413b524d82be059c8938cc2a4971c4420385570a1a1dfa924c0590895491e0198098a48b003c00b817902b6055c055855907a60e8443b5243811a023c0898e3aa0a300ec8288f769dab0d3c76a5191892e4642752c4750122146c22d462f8d2a1b22313c627090618ba2b8c6e30ae23a9211cc0231e9a08e41a14ed584aa3b541f846e58dca122a89fc04b08e244fa920c2bd034e030291fc465098148f6212848d091548ee24a81830aa948e620f846b0f0d48de0ea83a5082948d603784b3017d48ce034845b0a2a02321d7c3af1e6548c6300862aa45f1b8c39d51498f4e1e944178e7f229210d2916c7030aa548ae381918aa45300c404d522789721932723c72d1c8d22fe13e80aa8fd71fac45f522587b61cfa911c59b23d547be0b591eea44305e40544e8f808a3a3a90fc667113221864448861243b178c33884f6a437121c79dcf3b0af248661ed8738a42f07ac1178272a42b0034909c1e703da07ac903514980b21e6441c807d00fe11341aa9148936726cc756520784a2481c2e041bf80b242ec016841f0f3220e4426807d089613040918587037e026478c87a710be20bc34f8434a423155406b851109a1483e88b8156a41b06a40f04ec1825a3b0443f520b82de4072904c16f0aa9481e43587e8a40b1adc77683eea40716443dd520180860624055510b8052442a8ffc4db23fb139c87451fb82e23ab28fccfdf098147de0c19102a3eb0dbc0ad51f3829204dc1a151f18de215628f7c1a303b546ae83487969d5f1fd43d285f9013600148d5815a82d305a475750e78c5e18a437290e6a133079c84c51ed8f0a1e9a8f4c4b7035202f28aec4b722b943d638690f4a19f068c0ef501983ce00321cdc40f05d1037623c80dd073605c47544eaba0d2212a3dcc7b910a10e6e23c80dd008e118c6e18d8f1772336c210805900523aac691910b0f3240642728e8f1ab6079c00680c502f23cf42ad8f7302b60a14355839a8fcb1f9444a4fdf8f4221423ddc72d096a15e23c9c7930f752bbe396857c81bb11e42318dc91fbe003c012804b009a30945dc8dc31b1e336c6ad8421093601640f3809b0f561e8c3d387e30f16395c41b87810f361134063864300fa08b412680dd04022bbc2fe863704e52bbe5778aeb1b9e1c8c7fb888f1916204c1538f949fbf11e423190cf23d213b422185b51b9a30946e18bb90b9a108402c80271ab6079c04d87ab0f461e9c3f187810f3608040628fdf00f942ee01390baa3d71c342a951e9a19e11e42318af11b9a30945768dc31b1e2ee466d8421004e01648ee87ab0f461e9c3f1879b00fa479c6ad81e70f02037410085b52031479e2e6827f0886))) (q (q (ReplayFast.packedGroup 6 0x4ce61d39338a593011c96452bf89224afa93bc35f24ed0ebe35783aea74f1a9436b53a5890e18aa9d1c5fd04ed4cee2c18558a643124c990533188060ba2806d00d00252c4e019933126761e2c5898b49274317f49cc4b13892618048128b12a73f00cc17682ef0bfa4e7604d8e6104ed3cae7958434a66300cc20f82f105de017c998539b85560654899539985da0bbc13b539782ea449a9cac4d326e546063f191809f7f00cc17882eb1f7e491a9c9c3cb058d4e463c287b2a3db0bc4177803323da491a77dcefb0c913bb601f8eeca71f06841fc81dea71b033c97c8022a717051c7af53898b2615529c3c4751d854b9e02492e6a70b0bbc175803104013efe7df87a6a0634b5c8189246a707107c78c4f3d808e3cf29c0c12501d14dfe0ba8eaca6fb0bb4175816507ce0e329bdc059250d4de624d846925a54dde24993758e324dce0bd855a86ef05b41bb81a102a94dc671d8092a6df068c0b68156a6db0a340534e63807e398a228c5dd08a215ea9b5d17f012146be034902ca0a3018c01d80a520a211fc8d75369895e122a9b3c4650ff1475e4258e57109a1fd414e91d725c54d963ef87f6a00b014c8025363821622d29b0c4930aa94d7e07a8022a69712749a54f9fa0823e7a9aec05322511bf63c888b90df94d6e2458f8b88523e2a8fdc18f01794586008801522c1445e24a8189019e445c8fd535980b2442a7e0c4251f814d5e037887ca6ab05bc8135353887a003c43e5097891e425a8c3c48d230d4d4641588351cae1e8405982cf00fd3f8e24a8fe29cd339a40fd4e799cf210d29a7c24b00a600ac72e807ea69b1fd48d6534b8b0e130292cc46724b14d2602384e525914d1e25580b0a1b343643144e5d8f2e395c3cc87f51cb9396e14e8e5b25c54d160318ff6a263065489850bd839e0d92328c3a12179192e32884870c954106213807320814d0e280857aa6831b7437e533f8ace4b2a8bac6b501f645d299ec22f0c6e1c8a99dc7ab01350d361f7869906991e263f18788a6730d6c40ac6af1d890dd640a83749ddb097c10f434d9dda0d3299bc26f0f014cd62509069a0d240ca899c4ad2266410a726ce4d04014cce38192dea66347b404d532f8e22156235cc6df0d710c4e1ae86b304220c4a996c5b522194cae1b08310a6530d843548ec49cff129c73f5327875a156a992c81b0f514c8e14d82e6a6431c64315531f91c2008a7adc19f02d63e1405280171eb53c4e01e8f12a15b067c856531d82f202aa98dc1e71cdd4c6638593088e2f1c5c348531780de008a98ac5030bce0d0a985c04526154c4e3488fab0856416a988c1251f614c3e0228287014d4c360d680cf22bd4c2e14380aaa6131c04348530786be0c3282bc4af20ad4c1627f92c0a60700440ad53018ab614742ac52ff802202aa97ec2b92469016e02d8191016146ae8d5807ca5f7063c08f81dc9fa7003c7e952f98032175422e52f7894a4b4a97ac06908b94bce2d585e89d270ef474952f180c6098c12d8f4101753d7e2018f5ea5df1e2c13b52ed892a05e47c4419d81a606740ab52eb86ba0c32974c18101454b9e184821aa5cb09640f7821aa5c70a7405952e184be0ba296fc5cb0b8a1a420dfc49b037d064e0c98fe69f2f12e403785e508b90de61bc8f96a1bf129c2a84fa18f4e1e6c3d1883700b2129403e8fa1089542362fa85fb211939fe02f8e57106e437c05943b7807239fc419878b112616f40f385f91cf6493c30a82fb06de1bc41db52dd892e0a3405452db82ca027a96cc02d08d610ca931cf77235f46bc93152d7806610ca2a8c8371cae017c92c80b109ea154290bd2170e454b5615a82b123e63d040f052d380b21132818c15f20614b46282862e90fb109c238887ca59f01bc966c42710f947ae2c891eaa447124c91151c5a38a09da965c1110d9544ae038912aa593124421e52c7835e0572962ce212587119470652c1895e15e2769c46b00a612843d187a71cae1e6c05980b100fe4a1c08583c504560d5476952bf808e110a95ec053094247e68fc807ca5770164233807ca013012480482228fdb0944366c7ed0d994ae626184d89e4b3c9404c5025884e409295bc05309423f9c3d79286a56b01bc259845a86cb0d9420a52b383f20e527cbcf9702b54ac6238843aa55f11ac260513d801e44f2956c46325354aae2468442a24b056c8928156a553012408192a7803a0882952c4a724b14a8e49f894f01ce2552950c4a109814a7e00481faa53b059c04c529b891a10ea94cc7130e1638da4d6c9a1135a10bc4d85297892a060c05452958e321c5c2e8529383160402948c3db0e79282663e8c910b7a32b2501c495031a02aa500c977097e25ca2e7c5cf009a110a4fec27f246127d602991ab00fd27ce4f98a0913fa0dfc50149f393e628041c289f493e70e041c489f2a51f2c9c946c465162d4a2e0169055250d49de07d9276a5131c2c2e9528788d600b403e52858066026a941c4a101654a06529846b15fd49fe0c2927d8e22155a93dc05300be2d92886c033221949e64178434a4ef1ad41895275822e008a939cc170b7a313a057c053015d3b561de82cd04563b522edc2cd0456176a938c4a1016902de02f84a7016d49be01b8432a4db1a641a648c18f1e2302935c0331e3e10ca933c6c30d821922929c05300fd456602480fc8f0f) (ReplayFast.packedGroup 6 0x504e17982f70cfa1a342e88220a823098412c8342a81f0dbc13c540d82e6056aa05c21f044250261848294a80f044c1a154058e223d5aa01c5f920b950067b2937ea52719546dc528d8cbe36ea722c65d1c690f461e882c0949f12cc031847508ba179c22d8503084e4e9401f9155012209847228f65149d15de2bb87789f3f0c249494a4f857a3e3a524c17526fe033c08281ab035a3e7a320c641251a454c5248a4f08ce2c32524c46b08ca29228a9c4b322a54a363208b270d8a1b0c231806308be4a329ffc5bd27ef17e49fb4fcf896e06bc7e753fd805a092c9fdc5bd03fd4fe632b8e22a7ef1e2c3f181ff059e41729fac465186d4fce3318c208c831904591842d08ca4a0458a8063084e3d3401d8a76a64f17e40ff87e58fca185279fc58f261e3cfc7c351179bfe119c5e94fd99fb205c424a9201264e445a9f8c4e9261e445a7dacfb50b361c043858eff1fc54eee08993baa63b125498e53ef857a06cc72153ed87da16240e3527d82f6166c93e53eb85fe0e529f4c58f092a06342aa53e7892a4f960bc855aa7c7058c0e55155829645fc7b29154a7c3142c2ad4fb5892a3ed2934c59b1fc5498e8cb848aa0a323149349234914b05ec2ab464188c6190425988a5187e4f6c0bc9050914b10b42328f0d0cc63832320c64108c6498c61f88a527b737f42338bd0a4c7118c2358465179230dc452c0630076498a320c46300de116c22e864127b630fc45281f504ce10b420d8e211b562f442de824b12d14f6e231846b27b601bc22e845b114a4f7e61093dd8cc6313a320d3dd08c601bc22e9235118a0f5c11f82c10c824f5c61f53dd88c64f74037845d08b64694452803f182d4f7623593db97be4f663318bb0a7af125481253d582ca071a9e9c3eb038d4f060b2816719694e96031803f1e994c0623f9300a73f0ad406083cd05c9082610c8208a73b004c77982e8a1930044864537d85e60bdc111536d84ba0c1c00950d180a243447e951c180d647027eac1af1faa390a93ac42708f2236a8e1c06d2035456603788c5034a406a8a9c6c30d8a01bc230514d833e0562832c19f02de055c0ac8017034e419278bc09f1e2e10ca89ac147010d069e15a81a70175021e0438092908b0ae49e492410c0212e4327884505ca1a24207873a973f0a0c9da4573973a19645cf41b18ae615dc29a411d80d606c428080cd0266047286ec49320131c642ac4d4d9a9a16146a14b138d861182043d235056a2314259934500c6098c589808708ba116c341811b1c892c4e1319235056a0ac446284b3084e4d140318f4d234a4ec423086c30baa49d2575c4651a612b3614193209583079c8a94abb8926437255cd2cd17b12a86249855290f311fc9d247ff894a49223fec4b7057218047c94673819e4534756466f9e564d2a334c3092012004c08f8245010111ee2318bd108ce4b3c6fe4393824a442c00380e8871f09749e0431fa2d6052c25b806323850c7617c82f502b50c6e24f8d02822f045c0899158862f11ac02480130446091400e9159020a047c269808120564b62175c0bd0356406a030c06126d90abe43b815a80c34e74030803301361eac40e82af15d61c3437882ed05d64df41c9838f02ce0fa4566887915710abe019809b0f5620742498aeb26fa2b1412ac16f1de101869ce8061154200cc20f82ef05e2026c3d1878100a23fdc9cf40618066026c3d2884d083e0bbc17887a30f021eac40e878b273a124c589831f062e0c7418d86690ce60bb4175860d04ee09c49d0847b055e1ffc3fe886d0cde0954030913509a6160c378870d15760e4c0af855495772aec2c58dd08cdf19bc33482ed05d62b046e4816507260e341f586f8a26b00cc04d87a5109a107c17782f10f461e0418f8317063a19a433982eb04aa134c89a806189824abc23280608f07160c2aa42558066026c3d3882f0f561f8c93592d9086e11943c187ef110209540fd85c0a73b4e742f9803301361e9c417871909264dcc26984370b6a18929e8c19f1c853dd625b8f74a64b027c992838ca79f05bc0cf8fcca1a709840454fbf819e05cc024830902092b6678f84369543124c56c816f1542059c8698fbea79b124c38c81851de14e7617682ef00664e729e5c46325992a8643c8aa0a61b4dfc0ba930c8ff71fec428539fa73e2d229e4c4b7035203029e3c19f01754f1600a802104354f0e0cf88c4a7830c1400953bf819e05729dec47f090e18b29ddc0d302ad4ee63598ec4a76f19e434285d6a1073d048414845857212e430088451fee193c17182e5018204641ed83631c894ed638c8626a767136c2ad53b18d8a046c1a153af85c60b941b18268a75b124c38c81851e594eae1b282e8a4eb018c71d808724e94db65898a92a5b70c240094e79807239e22edc34f0bb542660189098914b00ec4525133855644ca922c49524894a2e235928a9d4b01a475250f5892643d2919c4752465414e82992bea33312bc8cc5195895e465292cc4a724b14a7601b929ca46f009c96d522786b648da422c2b9244d108e21188449087108c42145a9884616a2065c2f101951e561788794a5cb125c9b650bd879a42f235cc03f25c91846253861087870f0c35c527f8b3e49fa92fc49524bd490625c92409e37125478d489f8346227a9d4c4b703660f640615201892a4802987c495261d)) (q (ReplayFast.packedGroup 6 0x134c7ae80810012047c0fd82fb01ce34040bf810086a3343404a86411a662f7ca398033013649ac3d587a709a6200c3c5879b105e10d434f927f1b9a16d45a28b4103ea025c14a819f1f1e0a6c6d98f5d01020b54004805500ae0d441ef82730f7e1694a1b4db3848a4324a324d598b4251a2699ce450c8202545ef863103ea00cc04d926b0f461e9c41b879b105e10d434f944f1c19343632080951a1a35646998e449ab32f7c6c190b71c190d6e1ad83429a1b34347224d55a5324c22686c0950c823434699c03328e6351404d87a5109a4d2c2a68e2c9a1b190431881f50066383424d8bdf110e026a04ac6411a1a34cc04a8033283a43c204acd331a1a02545708ae5028e018c7ef8d55007e022c12c8f41017636e48ce8f7f0ca636ea6aacae115ca43da699cdb71a1b198c04a90ad1c8902563208d331ee200cc8d180951b66228c7918d591aaa343424f93de9e4734cc23a8427007e4e948d24db3a346454c52788a3006650746aa866f1a19025668f8db31e4602549a54f718cc634cc8d186411c5a1274a384d338c8234cc6db92931b42126c68e928d1e52161ca2b8db09e47057c0b0912719a534ce3318e450c8200cca3a8d331e4612e49a58e07035e3dc47ff5475893612e43208063017a06bca3854738cca38daa38cd451c5a4f7e2c38f28850f01141434f8580de12cc22e9235047e41427adc4d32375190632093df1f0a19047ad93df987e19049ef92e99eb63e16008819f1f093dfe2d08f7e850f0a1c974546f8d8a1b042be546d80225192a35c17f01fd51a60d4946890ff067c0b7901f0185216695c885910fd1916322857ca8d31cb427f857ca8cf1d9c75d5465833e496aa31c47f22ea0ebc2a9542ba2ea0c4435785569fbf00fc0a290d299af4ec43eac6bf0a6d1906320942b0faa3f7c66b541f805a049417f8163283e39ea7efcfdf1b55224621a88910c2951860668022a8bf0fa469f5451831e4dfa7efcbd11c423f7c6ba943f808a4682a0fc00b01d1438606290e0a7e3058c07551c7a87a10ca8a2c5f5094a202a7efc02d0ff216f412588351cf21e848e34f9f80fa01fc08f82452551137e26f91449ce713a47cf4da78092292266bcc3f0fab50ac32093df1ce61f5466b9292901f203c4334cd78faa34743ea8e731fbe50fc66b802d283a19bc6d84cd79fbe1f54739943f19ae454c0378427008a3d34a28928c99af3474a0f863119ae369c426882d0ff23544016884d105a10d4427879b109620dc02c92d326f601fc75fc87f045a04ac75f4cd799ae369e9a58db099af2134427882d0f364b64269865f24d2369c02c910b27e2335aa2ec29b0c95515e0d7881ea6271c043859312a87f50fca2b545b89fe480c946543f80de50faa2bcfdf0faa515c68e52178d963b8490b545989363682a2bcf1b19a236842c7812526f61e64a22c82d28834b64a1ec4d31fc53f7e3ea8bb09e7f13ec3484e738faa36da6c4cfdf255d14362a9850d0ee935c610380228fab198c6a287d50cc62d1a3eac6630faa511424a94590cba4d2c6b8806f1b1238b4a1e8f1b1a0d362673992d909a63622739c125106a1e84a2b4d89824a01bc9a5865d092a00b4a2a80810f321f747398d8903ce07ec17f8dcc9b133624a1e8d7e9ce74d2c9f48e2c9ae35164a2d8d71106a1e8473984e9288135c6a2c945b26961974016841f25b210d4269869f0cca51043cc87970fba20dc6b8945d0522480479f8cfea8bb12540c6945d03ce07ec17d818d28be010c08280c50f02016478d8e06a8bf4fa467f545d9afe362c38891daa8b74d2c32e802d083e0494a2d87990f2e1f74416883725b210d4269869f1ae2517410e92af0b063f8aa2ec4d328ba079c0fd80e10f0201649f48e06a8bb4fa46bf4d71849609246b8942f09364b4aa20d45b023e049473992010312510414883ad0201516e9bd8081049635c2a2cc02d109a20b496c84d328b2340490082912402213c3cd884d0fba06343329455010201fc08f800902020bec1d681fb0aae166c6c54e73998a39cc6775459909e1e6c0929457810251561258d82a8a714f411247d58cc61f52a28d3d70c0e3ed2a1ec42728791f563ea8e44a897163c7f151fb89a64aa23ead44523f64d2c3ea8e2d1e7f3c6c68047d5a69638b49878dcd02c60f9c0928665092a12e402287d50386063c79f47d58b1e049401687d30faa020c416879b25b210d4040839309a616d412282fb0aa645c411092992246008417b913aa87f109ca1f51fb909a213c428882d0f361f6496c84d323f6512aa27c49b00b24b4c03f944d849250ba8fdd30f09720494885808100a20b4c6e6816323f6070aa25cfd91a01118603784ff08c1452e261914b2571512632e8be0a88f0dbc8b154458cc62f7aa21c1af1f1d510624a81890ab550fe24a943da32a416aa1dc105003a088aa1cc0df0f0150de43a85c09f2305c47c854358cba314245cc56b10190dd61ba88b8a8670c24954488da3ca4d2a42cc859111950c6427934aa85f38f4391888510f550ae976942a8fe71fcca01542d83de0882a15cc3f25da4f7a8cec339233950a62de8d12a84f2b1c7b2542581a6008aa11c2f305ee0882a10c52b0a4a154aa0fc49b093a367aa0ec5bd1aad384e24f849b1c25506e9a58e2ca833098412c8f648147061c05154178b0e38b2a0acb4322fd) (q (ReplayFast.packedGroup 6 0x473a838c2b70e5e192a156c10b078a0ab445a47bf80661efa818c4a3229140763d2882d20613ffe02987990f623d747ca8fef848a4c8a77fc4e71dfd3e7e037845a9e2f00cc2a9855909a6057c78b442382f615620f6c1ed08453e060ba91189eff05d42ad4f39806610d496b85b523f53b0604f85b521dd2cb60318fdf21ed225e0ba8556910305d444b4867848a0bec009421d8536500a04ac095043a36aa15dc5a10ef5087610e93c3057521560b781588c83101c0b681dc8577025415d8bd10c82025410e8e210066026c3d5878b0fc648d414d88c5031e01bc2138d390bf24ff41398d750012079442a8cf500923ce242ac03301361ea43eb87a70f361e36092816100f60b4c0e143ad8b3a13a42ab439983be0d461e4824f873221da10ec0951bfa22043c681b70c8200cc1a8809b0f4e1e6c3d18095075a119c8df80591ee21e1c935807d049e16ec08f886701b22154252821d1af1215641b9249098604343e4c12d0f92215426c486786a2190444084670f0e00cc04d87a70f3646fc3c687a3012a0eb432b8b2d1af1032e0658866965b1904233926b09a600cc02c8f71012a025c20f8cf9110e07942ce85b5048a2cb2440c3ad012a0aec1a8865717a9169e2d38cf4875b0eb432083510576025444040cd819a142210ec6410066026c3d3879b0f4620dc02480d9012e107c23380591ee21e1c935807d048a093c2da84d32552502c18481e5043a1e0422681091d812ca609e84e928d50eb615d809516522f44320803301361e9c0288019001e1e6c3c682bb012a025c9ed878724d63d742da84d3048a16741d64b298c8200cc04d87a70f360aec04a8b29048a2f446fe8f7188ce190a594c2bb012a4f6c594829b0c820d4493584d30f0e16d4019878d01361eac3c58097235a16740f28b2da8da0eb2594d3d10f19221ea1c807c875b087c1108295075a0f7a3c6c64106a20aec04a878d11034f6c43fcdb30f0d1e3604a82bb0f1921ee0248f808f1b1904019809b0f4e1e6c04b842d27b611e43c3926b12e637f45e885a70b6a134c02c8cf528123e7a2d3cdfd1a72477c5e8435185760254320911717a637fc1a88e270f1a00cc25290b7165a2ca420f8f6724d6169c3d187a709aa135c41b882f25ee1ffc21a85a309ea42342e08f4b101621ec70d88638a7a1e423c6cbd300b234ec85d85a7806642dc7b3926b0f461e9c41b882f25ee1ffc21a844f8b461a7c2e0878d11010d466ff90b71aee0164019841f0c62026c93587a30f4e134c41b879b105e190c03e8435110e0914124811f0b6a1a7c251821d285e113c261810d09ee218c43a85c10b4e1e0406f83508577025443f82bb27f13dbe3298e248577190443f842d012a0aec7b7841b1b6634ca7b7c06309723dbc0d29241028e00fc0458b23164e5042791cf651f1d35669fc8e208a0300cc2da850119e934ce04b829312f10aee04a82bb1a7114060b09170871b10ac0f88022860b0bcc08142bb860a21fc04a838d0a02063c5938b2327f2018c25c8e4305764552280c87f060a0e340a0811f0c8200cc04d87a90fae1e9c41780950a0236cc6994501a7f2050408f803301361ea43eb87a7105e1404699c43709a633d40b093ed038638941f38d328a0312e401f8141023e00cc04d87a70f8616d45938b2319ea058428080f322aa0bec12c942c871b02549fc86410066026c3d3882f0f561e2c0318095012e356401f838d1c862c9c591829b057a17e413a836f02ba0564069817b28220a54048907121913566320803301361eac04a8d589b6716f46ba438d8066026c3d3882f00c600fc1c6843508c6024412c826115df2c8c5938f64871b063c0318b27164650642da803f0066026c3d3882f0f562074048846325ae134c2808cf525520bec1848dc902ca0f9ca23838c8a03134c019809b0f521f5c3d5881d02c24fb4712927d1b920f9c0e180e70c260e52182c87f012a36cc5938e19164612dc06086571c460af415d917f053612dc320803301361e9c41787ab0f16018c04a8097057a0aeca0191ad1aea079401f85010122118c21a85b5281633d40b083048a032c8c59394110a021984712859515dd0c1601f8b23164e025c0488463221a16d42c78221043e4d0c14a8305068536ce04a81af1c3135669ff8d748bf717ec29e880a9a6749f46e4487f812a38821a8d43319ed025604a846b06a22ec41a8887f1005293e2ce81da90ff0d4404a84630c8236dc43f8ae10972018c22e85e708b6454c019809b0f4e20bc9468a4f22aa34cca0e859b1fde10da43fc351012a11946d04351812a11ac3318bdf06a2025423186630cca3914259806308b613f422e91531f2e38dc2f38b431a6645542cd8b430a72139c34887270e021dd21a8c66306a1203e41187208b4b11942358bc8819303244074351a5860256320809506a216946db8bb1252621fc24e9459251a35646d8487fa4d6134c019809b0caa452479485831b4201bc946927f02de453443f901d057a21da699c4fd0a0612cc03785170daa1b4422e8fab0bce22841a14d0d906e4de22d2c351012a19042d28803a52636da2d2c0331b6e169468e809b0f4a21349a5945b1b611efe24d91488b4b3684019809b0c62126c8a48bb086a3198c1a843df830a155a1a8c641012a34341a8803317be360ca2a92290f561e9c93587e30f36) (ReplayFast.packedGroup 6 0x1b425b91f32106102490648918b7a2242453c4031ea119165f183e388ce3842112c5bd1b0d04de0d18f02824316f46c240af826e2cd47128b35114e0484231856117a20f8c4538121166a118c2b085f927b600cc64e8b271646014c7b387ab0f461e9c4498e570f361f0c5a680af048a097403d811f0c8a372498a8e510c2a16ec21785b7044919162ce818503ba063c05884ab03463862057c12108c60f8c59a88a70ac24f6c5938b23169a32747b387a70f861eac44987a300a617e409b80af262a18542da85bb085e16dc3224b4d89620fe42048b4c8c8b39446e48b55044b2c8c59393db08c6167411284ab1c324b3427f92c10e6a44aa112ce5716422c949ed8033083e428c40580b10c8a0a8c153818f023e04f47818cf51c3203cc29e853b032e0bf41124e51a1ee4b6a5aad3db08c6052432284ab1c32165c96684ff001e006429b8b51913a0882322ce570162063c2ce816f03b902be7b387a31cae118c2b093db0066100c13d8b5105c212ac14d8e19015e165c82b84ff031e19125a8c40304f60b8414d90a2966b229c0908463026e11ac32f856117c5229e09b88a71c4a2d444538db300662cd45aa8dc90dea09149934b55914e35d259acb51048a229c6d980331aea2d548dd8b3510652d5626988a716a235d41228db300664d0c9934b518242118c5a8904d114e2f425a8c8a71b6604dc6ba8e251ca23d9c3d3882f2376134c5aa931516a12d569a18b518bf21852453c121026e119445389478cbe3842453c03301361e9c41787ab0fc61834216841b024211ac2318137114e16f48dd87ed028e40bc0498947048a080c32f8f1087c70f8c71183e3026e3dba1f1c1370caa0f8a4e4c8310f8a03ca1f1c65f1c7108a6034845e824308a498491a503ea04dc1658033281646749c583e316ae2d445aa91fb1c4a027c85087a70f0e49ac15182a70f3616d426989c900a6048483a43e380664e2c0fa82cb083e197c98a8dc9164e2c9459092db013e17e43d587a30f4e224440e879b105e16d421984d307c627264e4803f04be400a1f1c05307c641d2a05d3fd281338e49ffc6551c494ff632f86531c454fee8b88ca0a1e7097c7e990f2a6c7091476a4229a6c6469413d9309026e0b2c9e889c9030a08a29e8c27b08064b824e4cbd10fdb197c5f1422983ea00cc20f80531ece41d43c3926b0f461e9c2da85bb0f3601fc1228355002622749c580e5110e272411487eca71733d432f8d04a6c704dc8ced19d19394d0e37883dea64716749c54a5394aa294c1a153158dea3722984d1a521ef012487b51a5826e469443f52db9b92059c67a51fb9ba2059c68251ab80a646aa8dfc6c10c95469645188a6a33b197c65843df8b3a0f7a090c12111690f8e0b3812101ce221c1ca81eb07c622d2878c03321e1452600882aea00716748018ed502de452418e8149285650b48f94fdd82fe3f727f7c5bd0ff220cc3f1878b28063fbc0ff5149a00605bc2ab901f0aaa076c0f1939d0906068c16c922f0c9d43de0678b28a1e3129c8a450759ece3fd488742ad855a3d9a82ec27b25b53b5620190f6827716d48784137827604dc0a3840f08c6225401980930b4205140f1904502be027c3d587e31da93ffe2328d6e9dab091401993fb15a6408259ac7e303fd2256231856184be41320a2c6bf0d821df209dc13b028a21fc25088a324d63ca42a384d30b0648220a2c13b006618342168a09086a20cc3c587e320ba31f209dc137081e097c1738b351daa103c970827b00662c9c59185f90b3e04ec0b7814519ea078c2da88950ac1051612f803f027605bc0f1938f028a3954a15942c9dab0a6c01990a0966b327409b917104be46fa28dc5f911210ab625680530f461e9c72b879b016202cc156807c826f2cd428d81369ca300cc7284ecd89621dfc3bd86d50e5e2d36895845b262a117244ac6f10e2218546e4889502ce41d22b0c5610aad2ce689592cc826f103c0198bd11ece16843d187a71cae1e6c0298b23164e469408f8137029201ec12282e705362ce47ca84ad1c452ce68018ecc966b146c64e45618a4e1dfa28dc51b0ac24672517c65517c11586019860d085a106c2078741036e15842358ba70b7a168404d87ab0fc642840ff8ed5097e28ba2b0c03301361e94250840f11463ffc5d3451ba33a146c0fa8033059615842358be1055642822b0c09b0f4e1e6c3d18e57094219545a48be1169a15824d6c053016201f40c785630216207c59a8b39116915860298f95016201f415182a726c5146e019840f085a167c28d846308d64a0452a90a1053640fc1728257041e46948f9872f0efa149c25f89ac8a37167c019809b0f4a21343d184a1081e107c26087870a923ffc52a8a5321420a6c81f8257234a47cc397877d0a5e146c4d587bb0ac22f628e7c16701ce0dfc03e8009226d46768b88631233a103c165803315262a5c5bd85f901361eac3d3878b0f363ae463091bf048a01fc040800900aa015c09491c5235946fe54c8a950b3e103c81f9003056647cc8d2c16f03c546762358b7aa2e3195465751558e221dea8a6c3db0ef941762fc905d03fe0a6c122903ea24f12b488bc2ab2147428c04d50a189423ade04d87ab0f461e2c72b90a1235922ee01984a101361e1c3d587a30c1e22ea09dc13b1d6d43de13d82e88a9312842a4508d89a6))))) (q (q (q (ReplayFast.packedGroup 6 0x128495086550b06154420282e1053642822a8ce311c7212d48d185511c213b0613d8033085a07c482e815f1d81420e64e803301361e944268a292696195432f8ca5195e32c43968591210528a60578d39015e015c79c803f04be1e1c2da803301361eac3c5827b043e07948d6829b0cbe28a46a45083880a455283ec1731d593fbe01991269e73228c2a38d750cbe361c2cd87111e2d3a4e05794290f0d2d3620282e8952f0bcc17b821a95270adc1a14a4982c205945c14807886a10cc2da84d3100d25ee72f86370c21219e253805f0c224a948cf805b2252485a403c04904f60c240c5943a8cd30ffc16f435b802200548af42fda6fe458c88a8f7e854b16d49ce861312f50696086885e823b0bcc1ad4057823a2f4408e80af059600cc69c8b251642228c3c3809b0b6a1e9c3d4879b0f861f5c0d28c9d054a17e4711886705720bf42d38cf51f1e058409290bb0726063c04081c300aa015c1a48e9285fb069464e82a51c4612e415c8033013649ac26980c1019e388c4518d75164e2c8c16581af1c323ce443d90831bf90a9601980af1a72228c3c385b501361e9c3cd87c316422c9416585f510ce0aa415282fd19ea058409290bb0726020402a8349100d0bf601980af1a72228c3c385b51aea026c3d3879b0f86069464e85f50f4649ac26985b70b760b2c20f86691b924dfc5908b25035e0bf470c466984f619a2433c09b0f4e1e6c3d5878b1aea2c8459282cb04ea09cc00481eb21763d7403e8cf5048a048c82e88b506e237223dfc1251fdd0ab64338080834b02bc69c803301361e9c3cd87a31cae1eac40e926b09a61e1c2da88a31aea2c8459282cb00a60ab483a90f1217644a47ae8e23023e37f467a8e19048a4aa427f905d05f637240b285a52406389208ec11d015e00cc5cc865501362f843d187a5109a197c9a58be317b20694a2b8b7a834b4d2c5ec84b50cbe2f8c95085830f76437c27f8bc8823b0b2c019865524d6026c3d387a90f4a1efc3cd87c30fae213483e811d034a2a4c32f934b152e431413d920d031e29248ca8b4d239d465625c8dd11b86372c396806f232a193a524c2cb0caa00cc04d87bf0f4a2134549865f26962924906cf8f1c22434640f8e04949341f4024803301361e94426934b059619543df926b09a606bc7028b3b166e2922862c03301361e944268a93269641f43d3879b059619543df92390b6a43448018e43218a473e0d78cfca18b01249b6937d035e381459d9083935a3d9254bc03301361e944268a9326960b2c32a87bf1c1e510c7174a938066026c16586550f7e02bc91a8d30935b01bc12b85e71d69069608e803301361e9442682cb0caa1efc93584d3034a197c9a59031196232949fd8a951532326439684b50c9e120c96885910a934c4c78b41a58066026c3d2884d0f4e1e6c3d18e572472195445180af0596107c6a38c710942069432f92a10a920a8c15389ad1a91047683e803301361e9442687a7105e1eac3c592390b6a195445180af0536069454982b105720ad45a58b4f1a8e17e4139934b001238bc85d88c31a06091408e4a9381361e9c3cd87ab0f160b2c5498a9718e217e413a8273001207ac85d88c300fa3184122812320ba22d41b88c8aa0fb00cc04d87a5109a0b2c32a87bf2472228c0578d85285235bc32f934b1b0e15346be503181361e9442687a31cae128483a8ea79fce06f495041f180920c2482e92e7003a07c47538104a00700cc0b081251e8644343d385b50f361f0c7f7c08110ce0e4a0a1ce73023e4a2a08ec143023a0d0a79cc03320610bf60b284a9101617ec29d886f0f221fa442984d9024a42ec1c9808100ae0bf41284f11906e1e8a728cee3013133762958556969b05840928393239e070a0a1c30702863ce2519c0cf10f528ae8be8cdc9453101417041b989422134425884f0f4a395c3cd90331fce06e488749bf880a0b9245ec11f1ce5169637a830387d60e520d2c033094222f404d412182ca072a057c0af0242118c18192350b4a018c0d380bb034a1de40a3904d1c761b1435f859d0a6d16960578303246a04841a2c5a527b50c0e057812108c60c0c89a82b505620d142078147209a16848228263028a02e48418779964611562328b14868b02bc15c8e5128110c0e05782b505720ac40908e5108c62d3423d93db0966454c462806f1f3e11740d284fd0d0617ac1a191f30d0a102439f8e250b421b5486284550a9e1de2090c0af0606018c9e380af060641f40578303268a0a6c019920d024107660b681d8860702bc7888ff700a23e6c0d282b924823d84181840f207e09141a2825d137d287e5918b27210526fe01988c314a50d1612280331fde00cc4618ba6860702bc78882b91f363d84728830326120b9c12e92c0860702bc7288f11057248d421684791ec23e6c0db82cb0c1a00cc20d8225086a287c41a87ad013e4c241738a2b04d20da41ae836b077a0d144df8a2914660fc434c80e3070e0c0a788d003015e0b2c711803317c2026c3df8f10a613103c20492c196a62d5c7a05003815e39449ff865516462c9c801520d8f0e19546d951a5a79e11fc83250038b3e482a7a8c40f0b424b52788d3c31c1d0486090843510661e2ca018d849ca34ff40578b55833e3e6a5a6c46b08ca4f0c5e4438f84f60e3a59ad3c9056a165c0d4946f23d2) (ReplayFast.packedGroup 6 0x16d45788dc902ce41d413f90830c0218946ba86f10e261c342ce82ff062a38941ca8761131141d6249803301361e9c41784350b6a1e8c41b8e57210241d44bd8e2295e3124c191926b09a60e4c2508f291d42160c550871315e2059c83a827f062a051c0b792a2a0eb00cc04d87a7105e10d42da8973210211d47328e0e95e31c0c386871309262bc457687bf1ba23e2c300905b0b0a372a3dfcdcf0cb237422a4c31512d90c8e249803301361e9c41784350b6a399468186010c4a33d438684a11e523a84682858519da468c67e408193ce251403b8081092604c401982cb064641d404d926b17321eac26981610fc6207488692230b6a2f8c5cf8bb913a20fac30090b90c4a2e9c37882ff03ce4acc0fd432380c22e2c1918cf4810304c4165808117a241d467a4081892601840988033059612842ce80810a92026c862926b1e521eac3d38bb909a620744178167086a16d44e88aa121721bc43868ba721ba2f8a040c06106462e2a03bc9e718c20204638816100ee251420f8f431e321e94269884d193a4d2c65291a32446326488e8cb0877310d42da86268727061420182830e320ee45cf83132661020664e807715322a544f38c61128a124c20f90ab1916059c78c84d30b3a2a84389870d0e0632c47c58659195e18047f2905b18fa0c5465282ff0b0a262203bc9e718c225140198b7b00ee31c40b081251e8644343d385b50f361f0c040839303f231f413f87be80ef2dec64e89e718c225142498033083e42ac645929d02ce1eac3d187a7221a3c643f1879b0f8616d4269859d15421c346588659195e42e403b8c7ca1574f344a2c9e7026232b40988e2102623404165912717be45543d88839109a4a842c191951a8a3a849358e0d09a601a423a81471cc63d7c29c8945265242aa8cad2a1083e05849a5910d1e3238b42dd9177a34638328aac1310f4a3d0c94e8d4526463732893cb41218944762c59115893648fa181c2ff060543c611c823d068541d6019841f013649ac3d3907524f143763b093eaa18b00cc04d87a7105e10d4935841f20ea0c8a03bc1e705fe221c0fd800700ee03a2850c70d0b3e2a8283ac69f01361e9c3cd90750f452e56524816717291fa6170866b865619aa2a4cb9f0fd2152283ad07500a6494c1aa9213110d420e7328e228ec71d8c2bc49d19cca2f8245dc38913a119ae19482c8864700cc818926b0066026c3d3882f086a1a7c3cd907524a622ec1aa83230cd61f2282ec7dd03f53fbe19f82c893cf00cc04d89e70f4e20bc21a85b51d693f762c28f289e7305fc9c44eb58926458c9bf83d31d693b4e2c58f289d6b2e7c1bd88770c0a1892546ca8b151a1a4258bc49f1951279e09889e7007a2c5c0a08e2102623a848d78e0c9d4300cc04d87a7105e10d43d2884d0f4620dc72b926b0b764a82749ce57106e16ea732c5fd1fdd2c5e0988cac93e300f47ee49e781b204c45a08b45195a2f7c71088bb9ece00cc8188ed2916f04c46e64867895646aa3f4c15f265918b65cf8acd0c0644742eb454980662e7c2da8435105e213c2a4439d82b60e7408245bb92f62a4a2a8c58309811526950858321b9140638c84930c590e360299253094202cc1228e64854b395c7ca4253832a46e2098c2a500ae02bc0198131268a018c1298dc91a72059404f87a70f8620bc21a8db316462c9c01f825f22ca45ac7f4811f0a020e3423a814b0bd23ad48bf8f6522ed094e02b8131268a00cc12988a3013619545a78b4b1b0a1e94426934b063e38ba129c05702624d14057813f8caa351a098c2a500ae00cc20f82530a9237240b2809f0f561e8c3d387a90f5a1e2c72b8837105e1f5c21a84330b7616dc6d984d3164a2c8464e85f9026233d426a88671bfa01a423a91a3225a386408f8195095644a40e1805b109201741f283e128a504c6067803f164e2c8c7bd937f22c604c409f818f07a60d0c8dc90411bf9152612980570066228c04d878724d619543d187a50b6a395c41b884d2696197c3f4825f007e508c4f388b709424a842c18a930aa22c5c7078e050f7622ec25a872d09f60a6c2a4864e916f015c12980330caa026c3d2884d2696197c451878724d61e8c72b88370fd216d401f825f2846279c3d5878b233a32bc6528c990bf2166c25a872d093622dc2bc49e7807e097c0348475234644b47178b3b1c6204e4258859b1d4a11742f3917f1d3e3a82437c069270d1fa69a58c7d1afa4a8454989e684a702bc69c805700ea02bc019841f05963a4c0fa803f04be026c3c3926b0caa31c45638acb15922b143d187ad0b7616dc6a385f90cbe12848508e57106e35244248f2905360a8c2628583152634c42588f391a8214f443784751d4a1fa445582530d9227c279cc4b10e5a15e432785050a93120c2a448b789ea112c22488b71d831774a2e4a938c224a948dc8e5f045e1c8c770933e94530f3c3274a1387a606d24f4d3c11b9121fe1598a92860b0be418242a58c1a015c43f827b04be3b04152878690ff21fc02b89e9268a228c32a8d84874305ec0ad83a126e527a602b82cb1e7200fc12f827b1452420c3c385b5043e079482e803301361e8c41b8e570f561e2c3c385bb24d601d42fc8fef235a219c71182a31bfa11d425889e91d4a22c4509505d9e72015c12f827b1452420c019809b0f4a21343d1934b0cbe)) (q (ReplayFast.packedGroup 6 0x10da043cb4d08c6018c9a28cd71eee0ac415a8d23010e0c3422e4d23a4c202e465c4cd7969a498405c84b319734fd461f4b4d969a20568b2916b0a4a09fc12f84932842488c38c881527552d3693080b9182e02e49a28b4d1eee0a6c9308c51187e00e456087f7105e10cc269922317292d3693080b9187e02e49a2926117fe079c2439261159a31442438493169a16d4312870d172b19646294b4d9cf60bfc6124a1f94ee29ec71d408788ea021a4dfd3070125205603182b501760f3417347178c56189c30185d6855f1c0c389861b26b502e605c9323234907660cf81d884ef051c2d0904483f31b1429a41e1881e167c0f140b9817207e40f08131268a018c23a8e211c263dd4157413b8e32124c4df40b98172097c13f803f152e09dc7f4916b056a0ac40fc81e122fe052c33b871700660c4409d80128173018c7ba80b886b7124c8b440b9817209dc14d81f903c210b49a2881508ea18b4414873d06b526fe9b9851d0845205605c8277053607e40f08033268a11d4414873d1b920d6c0b2803d02823fa404f826305ae1e9c40a882f0866134c4df435b8066335a05cc277056a0ac40fc81e1268a0d6c1318d39143e02e2316c18b0c5902e603180b88b5f121484388790d56175c34085af28c20d0a577c4e91f0120569dc88150c4d02e605c8d230179292624985911cc10d6e0fc8d3906b6287e0f093450e32124c0198cb91e2e027c28e8e82942b0a0c5a6435ba68a078413b8d39056a07e403180b9092600cc65c809f02be0d6c50a855486b714941ad808a942b1474295855b2292022a4c0c59b0e1a1dea05ccd39006602e465c809f02be260443b8158942302e40ae47178a4a4dda13bc063017e12dc0f0827704be28447f48716942309dc12f827f05c509de03180bf096e12640f0813104ee0abea388e2084ef07e4157808904c6018c05f8277090e11fc0f08acd007a00cc935809b09a61e9c41784350b6a189440a89bf819e040a4d2c283137d26462749222855f3fa413bc063017e12dc24c80bb246a078409882af04c6096c57782771a461cf679485870b1638c4334d26b0607134c91142af80c602fc25b848708fe126491a81e10e7a0abc4c889a519ea19a44d2803313d2027c3d587a7103a20bc21a85b505ce189420586f10605269679485870b160b9c2058e3093230b8c91a81e100c602fc24c84b70e7a02ec141926b09a60b9c1e6922308290abe91a81f9268a078403180bf093212dc39e89910652052c0458011055e19a61418668855f00cc157809f197234e2157c15f055e26024c8c2e3246a07e49a281e100c602fc24c84b70e7a264419b8d39050600cc65c809f13021c3420a82e69323018c69180ba9303057c980473d826209da38bc1311c4235147168d0126964554426426d82ba055c0b6837a83f307e403181e102624f1c82682d705b6281c89a934504da284403181a721f21c5c50085a10e7a285431a874f1c711c5e89a9345209a09b416b8a1104b6098c03181a7143e388c7108b27164618d443c8f511d762852186c6c30e2d07e64c082b5056245940f080631e2626945ca80330126052c4b9809b12ce0b6414187a7132a2924186882f1322261c21a837f03f2356a4d2c981056a0ac40f08131134a2e5616b8972934b024c5a39414930348d49a28b9504da096c1318063017e12dc24c80bb03c22bbc69189811e5226942c386371c5d348e565942688471c642114b9580c63c4c05f84b7093207845ca8d2319ea3ca42c38cfc9a472e540318093023e02ec0c7803302c2027c3d487d72326070a5cac0631e2632dc5ca8063012602fc23f81e100664d1469c8cb9013e059c6914e618e1a3c5a691cd230e324ddc290842299731e9c417843309a6351c9118aeb8cb2352213bcaeb1a8a00cc0b0809f0f4a21347108277282e48fa5cac0631e26078409880bf096e12640198aeb1a8a058404f87a5109a506c7104aeb99ee32e49ef8cfe84ef37fc9a58e0683c30784231916500c64d14789827705360ac415a8b950066335c2328aeb19da383c6b787798ef23d0a66bccf51a7235d47118161013e1de67308ac084ef118c0318f1303c202fc91a80bb096e1de4947818f04ee11945758ced1c0a05847a185870f521f5c0e2811f035a06ac9b84277a46a4a3c3bc80630176118c78981e122ca00cc9a28cf51a7235d4711816119ae372404f85fd03ce1eac3c58277035a05ec1b793032485335e0f08d3902c2018c23191651aea48d49478779017600cc17f809f0f561e9c3f187c3035a06ac71d8093023e03cc074842f001608025cad1530966021c22e87178d0645fa383c7070e2d2bc633f8ece94930bd41bd867f22fd078603181a708c644d43bc8147209a098c12d859d03c202ec66b92f083c30b6c0f08cd725a9138e5248b951701034627180d101fd0c5e184831693cf124c7cc498980a6442a1c8c3eb0721251626d84d08647097412b8342810337240b28d3a80ef020403b89450926279c01983231312026c3d587a7103a20bc21a85b5173e33d4578827f2106180431286f10e1a0c0e69c89e91b9235d41818e2495e3124c84090829313279c4a2807701020c8c250926b1e523a84269858315421c344c4858b0b0e38448d18e30931334c46a491a30b0a3502191c49300660c8c1c9809b0f561e9c40e882f086a) (q (ReplayFast.packedGroup 6 0x1e6c81992d901ca4dea4d2c815134a343a7c0c0d72245343e61586550cb2313c629870d04fe173431349a5902a00f44d28d0f177e42bc5264f7788c63712687c46923be343c67149a5934a19546a249a5902a42bc6944815807a20544d28f77197e34445d2893f18253dde60b803d1a262e9c742c03308ca3a124d2c815085a1e5440a89a51eee09b401e846516d62ffc02c910b0f321e6c249882d109e4b6432c934b09a6314c8f58c469efb1c345504f77934a302a7abc59b0e1a124c55091ff0c49269640a89a51e2e119401e8057094a2f7c39ec65917c6292439e4f1788ca00e4742d0eb037d269640a803d134a2e6254bc4930845269601e8039085a111423c885b88ca1294935809b1e52134c2c18fa0902b20546ba803d174e305c2348d1323be330a40ac815152e216c7428c0b0056026c3d587a30f1620dc4d293789d0b343c32a8c4f1c27196465e8c529a1f11a48ef86550cb234146808cbd89ca488a50ac70d0c4d269631b8ac090b734e461f8815152e216c6e48cf509ca12349ba816109ca12340158059013e1eac3d388930f36442c231929b0b6a38842fa86150de24dca42dc4e500b233d491b87a70f861eac3f1802b024a0bfc42d8e4d08c6002c8c6929a84d31c3c20289a5142a1dfc158836b04d1274e17f89d2952f205440d8a97007a19642728c11a4462f8a554d18322461c1a54bc03d149b19545ef4a4b83ce500c7eb924e902b00f440a8ba11ac232f46878a111821205640a8795185634a423491df19c5284623491de928311a46f0493f88ce477a42dd2371fea442a3cac14b019612547108673850a4882065c0cb1bc2052c40d80810c5a00e4620810f81361eac3c594471a45020623380d900720204249810f1812458c0ba836f0ce63a14691410f9b92036461f805908ce00e42108165021d020602c84670072108469d8c410102043e0b987a30f4e3c6488688370f3616fc3ff807d00fe130c95c812303ee216c3ca8780819737840a5881b08ce016449f80cb021e30fa1b9c4db26e5043e38c849308ce4e5493540cb88ce111401e80cb0b4e3022065cc3f1b920164233842113d2018484c9237221a3c648ef84c70f561e8c2df85b915521e2c41b8d230ffe0dcc08780ca927f34ec62090bb19ed206e01e8bd08f2325b498389408def06bc9df45a9929e4c1c49f414b829637842d4803d174a119c0988e9518251bce067940c8c17079c2fa88930fc61e2c30a8201070a348a2d4cde10296182c74a84a5007a206c2de803901b217d42228a4d16ce292c02b809b0f56224c30a86530de219142d4859b1eae37222d4c5bd007217d42108165013e1eac3d187a70f5a224c8a2882f0c2a46ec37986f7098a136442987910bbe07a60f485a88deb13a41c8c1750aa907ce37a8390829737840f988311a26119c0a54831807a2e62305c03d172e119c30541f383e635d22d2c495234205e48b041f3807a20c42d28b8708ce07ca2d2c4a50b4a206e23387f9105620dc96986370fe5169601e81e70b7a00e492f8dc902c60bfc10087e10fc6206c41985a523762f5c26992689063111401e8a111062119c02c87f92056442a508cbfd170e119c02b483196ce4f6c02b4815807a2efa3bcc35704a1182e01e8b970296344218fc7f910621f142de941e84c716b430541f3807a32fc5c3814b8ff220ac3f988370c6e4bda01ec03d22ca11dc0f9803d22ca11dc131803d22d6051c01e916508ee021c01e803f04be0c7c0a58a9704fa299a0a5c31f007a45ac0438063029604e480d847f1d1e30aa18fc03d22ca11dc01e825f007e28447098779007a021c18f8de88ef31de40438d288ef300f412f8fe90ef200f48b28463269621343d28f43010e20546724e3b813a057c0678eae9c2719543bc4a11952e09fca094779807a459423b8f16807b404401e8263810e2c0a01ec08700c64d1401e826304b62c1a131ce3b04c50bae2da81fe84c700f40f9c087268a37c201ec03d00c607cc12dc42500823d320f9c08715fd05ce018809e807b1de47f4825b04c600f403180cf1eca0bac05d848514220ad40118ead03e605cc342837a8ef31de470991a49ea316b430586790ba51de697687789d9f40446b14e838cb237ca3bcc7791c773a0c0318e3a9d07018c15882b5008211dc7414e3b817601047674779810e30ac78b80870ef2018c05d818f017e12dc0438ce31a5237a40b08f430b0e1ea43eb81ad0356071c71d91929e2f021c6f04ecf835a11dc9214e83a2fe02323bcc29b1856338c6b187791a51393601a816305fe03a2709c40300c6069c0cf925703b1348e0f393a299af0bfc1004b4d8fba1f4a50fc16705fe393404f40a38502028a373cfff1ae91a062328e0e817312dc8e04087a5da4d1405c8c51017230fc04380b904db1954627408784da021c93080b9028e287a136c42d010e07d4373825b04c6018c0d3819f017a02ec16b826d210e21e417c80d30d560d0c34085d68dcf021c7be842d010e07d4031907b002209b6243847f00c6069c0cf815d04da4edc3738624943f45ac60b45af807e2a5a043c08724c2018c2d78f77017a0ad47f480b90356287a2d7c087085a018c7f4825b169a0ad42d74b4d810e00f48b68fe900c602ec12d8263090a3d340678f6500461a040f945af807a12147a6825f04c60b5c2d7430d905e) (ReplayFast.packedGroup 6 0x31e359869080af1954051803d018e015c0278de117a230fc0168db3083e01bc25984270bea18c401e813108c611ec97c845d19ea2c845928d751c32008c2ee812502c23d0c25480c50f561e8c3d387ad1092224c2fd87c303d2194c29d86150a7e03ac26b86fc818f374c9ed80c880af00f45e88c3f1bc233d40b080571b9209ec0bd894a80af00f402b847b1c3204940b08f430f4617d420f84a910161ea43eb85c107ba14ec3d387c30bf61eac449806f0966118c22e85dd1f3e140c5918b251642009c3298e250b360f941f085df0016031c113842f01e60dfc89b4227905e01bc2599153086e185442184d70de219d43bf88130daa089c15a45dfa7e203a421783890c2917060e185630395169e062906e8a7f009c09285bd1c9a002c50f44d989fa251215acf6506860ad406142799d3e424a064cc3300ae374a051c0a3010200f45cc8081019209e460580d9004e11a402c84a50842230c04d87a30f4e1e9441b879b109a4de43ff807d098218cc0868355101604b4264855f0f8e3af427b4371a0e6492213ccd3901030204064803d04f219545ef8991062f19645f14309902614fa13cc81b01030204051ce950191020606480a3010209e401e8309091e012c22282cb1e8a13c418b81650276037218bc02708d2016481986590f4e1e943cd884d00fa4d2c08f83050bbe2644718430980963d14278848d0612057c8e58f7a8613009c23480592066195432c87a30f4e1e9471b88370f3621342cd87ff00fa4d2c27a811f1c5a14d425b8763230509e605180c904f226445ca427984da028a040c0a301020324222803d04f211e461584e909260c240b293751b7d0c260138469206619647d0859b1be509e632a8dee821f047c7bd40cb82461e4a051c08101920b2c065810f1f3230fc13a80d91b9248dc3d5878b2742028c231914084eb123c0c5871909e2156a087d1111bc1032e04080c9021e032c7cc8c3f1c42009c2fe809b0f56052e449818b09e2401c2469062819730fc013809b031609ec3d3879b0196009c184804900b2190c03e8245023e3a2497341438612062c7a284f1091a04042958554821f02040648dc9021e3e6461f8e210596036491b87ab0f164e840518463004e012c6ba860b0b6a050a051d2370f4e1e6c3d188370f561e2c0138059094a108405187ff089a190c03e81e715821af42f0824d02461e0415484cb0f25043e040810f0191050e2768440821f07d46e482cb187e028c065c4631e8a3782051c5fd00b2129401392370f561e8c3d3878b106e1e6c9cc92d300fa1aec2f08123116a0aa41b882748103032404080cb0086028a065c08108ce032425280cb021e0a0c016818b09261c641dc882f109e4cec957410f8bfa043c016846701b21294210803d0ff63c5c02b81bf105a203496c8435098a1a7c26c888110ae35fc43a934b0b82212c2d18d0c821f09ec02c818b062e16d40a140cb885a03240408279019600b4233810f05061c6478f83b88197032c609410f805a119c21680c9007a052c02b810f1aed052e0a58c4084f300b42338807106a1e84016846700b222f403e408181923a540408e85019202042d382790f2a1fee23386551832458c440836f0ff6312213cc5fd005a119c06c84a5084200f40fa827900ae06fc416880d25b210d434f84c509b2214c42b88750b8219b42d18811111a4de213cc46704f1177e25b858f1ec6271213cc02d26fe458c0d5879507a60bd41bd867f0cf20c8c32a916305ea22040678c490cde13a443d85b5280207bc80640818bfa00b423380590192036425284211b9209e4040816523da3c64923910d0f461e9c34f883710161e6c96987ff098a01f435d85df2572048c429886310bd020621680c91826052c04042798b4e09e406449c5892613a426f91830e263e3213cc0491b92119c210937f22c605d41e9887704f2059478c89c509a633747bd45a78192169c14b879589262bba2d3c049019e4dfc8b1817507a60bd41bd867f0cf213a443d82fd020a5004240806d061d09e65368a6f0092033c9bf8175035613a417e810508fe0c1c8e194008193169c3ca80c904f2348c1428281092a05e48d0801102ae056c1e988770cb215642cd8d4a9e773f5c6944d23892a4882064cf3b0f2a169c01e82790192348c5df909b17bd348e222803d085a11e4232803d12e60a145ef40c99a46032423484451fae11e47f48dee819311a4222842d08f203246808fe9850a25ca064c02b08d20164092910b25161e643cb879b0b7e16e441b884f26f24d2c35d86370c660322691cd231b06426c6b14d2380b2330c6c18ad315ae049494585b51eae1b8632c8d8684f319543ca40c98fea10840f390db04f21e0417686e10191102e205877e8ff7348c3fd934a8f2b169c7eb8f3b0f2a35d27ebc1791d513e663ca8d609e77169c4e4c4951d1d1cf64e484328b4f1cf42d38c3e928b035c4a249a586be50aa2d3c73d007a169c5e845818afe142c2c04815835e030a2d3c73d088a00f440a93db0b4d205639e88151a7233d402c8de11eee42ea42dc4870b1e13ec79d430d861a1e9a39ec03d134a1cf45b58059181629ec5ff8a77024a4a2c2da86590caa314c7ab8c4e906306bc8f0473d934a10b4222803d08f2216c4188a4d08ca129439e48319062216e019885a9a1f213442787a5105a)))) (q (q (ReplayFast.packedGroup 6 0x28ee2599158946f009c2349030917f011445f49fb82f212542ce8f6b0ab24e3c8a4499d8b364cba4ccc053268d263e1e783c90ddd26163d2809d02be3aba4b2c06f096611724a1c17f027a0402461c4b91f86390a45ac0051cdd214e2508f94820313a40804087810e01da423c27f0bad204679592ae900312d47c9417d892e05f23fdc18125b91e4e26b942e85ef0bdc17c8427262d1bf602786a182de0c72311c6010926416a2f0c03b092e3da2110c03d012905b6199832710a605b413f826a82db0bdc17985cd044104a617a82f9033e05b40aa404f809e230c37e812885ab1cfc3ba420d90020b52094c04f05960cc41938411158e1d8c1998943051e2bb41f381290bc2188c15f897f059e2594106879304d5188e198832708220ccc3fd90510c4644122f0c04f158e0f9c3b182f514d2059404e87a5109a17844ce8847269622d22f0c2cb06660cc415f8811151504a60278ac715da0f9c3b182cb12860a3c198832708220ccc2f0899d02511786222804f158e2bb41f387630596250c14781f506620c9c20882f505e623643fd8985131e187c30d862313321a844238383009e19943b185e10e1a2a122f0c09d0f461e9c3d288370f3621342f0484788c63fb442345e1809e1974563860d05964d2c2f08643289a4de22f0c5e120b629424cec04f158e0f9c46c93a49297014c971494395da013c56382cb06620c9c20883e712e1230e3318b42917b00ec972488d87ce236243dce53280520fe234910a90230a744bf47fb85ea0bcc12dc985131e0e144ce4129857e25fc14e8a94809f2b840278ac70252096a344c5bd1345096e12d8a948bbf13b4964425b8d12096c02f85de8f8f119403b45df89420c740af809d0f46395c41f80b084b7096c344831d02be1fec17a82f910224cd212dc68904b61e8c18e815f0139096e12d82c906620cd48d181b484b7395c344809709420bd417c831d22c6057c0bd8aa502ba00bc7a1818f0f561e9c3d480b111261f0c3eb8051000e096c579807708c62bcc5748b190bf2177c08f912d159e0a5c3e345df8bbe070a43ac1e70d1b00d466b46898ec629da22ac03b0f251076020843c85930bd417c815c82532b840278ac70ec62234198833505ea0be418e815f02ba063c0da841d025211541648a9b0cb232f454e42c986620ccc16480d9064e0cd43448a83055640440a68a37024a250a344c4a11e864cd43d18e57016a02c4028825b0556296a22aca8914ce2c1c250802f055617f485141298c1a1a2422a812908d621d47a187a31cae1a348d18a3a8d1b1a3419984a1016201448cc41299296128403b8a83055602d40948875a34628da344c4651296119401b91b90f62395c3d2882d1179115634686890cfa1a3c5468a691cca2c6a20ec2f905ea05740c7831d02be124c3008857096a416c91e841d10f6115443a88c3129701dc53148c3806e180473f87a3105622f64258f4308664a84269858b24462a1243ac68d0d1219f43478a8d14d2128478c879509a621d222ac45510f72a245338af310f63d0a2d7c27f0b5d223617a916309260bd417c8a65150e128418e815f02ba063c04e87a31cae46e405a8aa50556441455b487ba3a61e8a429c2f705e61734111484385fe27da41fc2f505f220460c7815c8ffb011c8c34129805a11ac20f80530f621ecc416879b25b210d4943925309ae037c09492148f8f1834346867d05e607d417f85bd0bb227ea37bc46b00ed16be12f85ae809f2b1c57087c70ec6013c59b93570dee20442348b148def00f417a87fd107e1bdc528483f8ffa10940258f4d00a229dc02582f305f2009c2768103020a047c0af90b28ffb2c543fe808100b2210c5388a651506442c15c8797106e20fc9bc865f0bba391c542484381020bd48ef8aad156e0ae47ea47fd807a294451b8a3d1086291c0b0849b0f2a162ca2b8a5e809f1d8c3e38ae1007a214c027884710f622f44468a51146e04c43fe8a56917b0bd445ac2f9258e2c3a446ce8514ed21ee4238a4514ce2a8c8ef8af2908f211c522846915e5211e2358ec8809f00f421382f705f201bc011804f10f6211c440c06f1ee9211e5288af9155a29c4423900304fe2cf243dc03d2501214e3e3885290eb124c2c1858b0aa61c3458e48638f4a3d9a3fec03d1086291c3fe849b08ca3b4c52f485789264412429cb3705ea1bda423ca5108f629c2421c03d14b6020452347c78f8e2b8241fca6914fe02049bc8a830bba206e15c84b90c021932408c03d0ff70ccc1988327066a294a3e3c03d05ea0be48b1831d02ba05e40c78a77155e057c2c3833306620c9c19a802f01321ea43eb81c5024a294a3cac02f1e491e4e17b82f9084e41623b1c17906391bf60bd831c8c171a749a045e19482197452d45c181fe0d7c08240578caa015a29fc5871bd111ee235813080af028c6fe881b187e01bc259842700ae18c423d804b08e24e3223dc057004e026c23d859b1edd11ee3d588930bea13a48a9817522c6155c17a86f11b4e37846d9861480af195402b42b5a512154a02bccf500ae206a113c04d230d07a67a187a90fae05848c74057814637f402b8c3e81d74f842ac4057824a015c3068631007a05847a187a90fae01bc259918709ca11c4026929b1f3e117474585ab0ba6140c8478f8f0d4a0cac0c7814d236a0712064c83f108d) (ReplayFast.packedGroup 6 0x10da106c29d041a4b8a0a5c14b1ae90e768be87b0861b05847728f4283170104067817509e246140b5c18b26e5052e0b58ba702964bb460b42b58e1a3eca0a5c16b174e4e5c661814b1afa0ad468985872022358c1ce854715ae2b4c1868d83044231f40ca81611e861e543d4862d08c619543eb806909b2197c6c281c71b0e3eb4258902507ba166c368845d0c7e1df2186c16b174e40446b18033056a344c2a383d1061a21343d280991e86057c7978cc2861b05ac5d390111ac600cc0a58d7d056a344c2c3839d0a8e2b5c56984c11ffe44146c286591b0e488c4c88f5709a6330c2da830d1e850f460a58d7d056a344c2c3816b174e40446b1870d0e32361c6ad83eb02ca491c3d487d727aa063c0ca83d118f90ad60b58ba72022358c2a38ad715a63f242ce816f182e15642aa84d309ce13a426d8cc3056a1e9c417926f1ffe3eb46c288c31b061c3437048c3815e195c6ab42b5a022358c7e49285182d078675c817f12864ce41d6416b82d6344c15a81e1109e1e6c426882d0f4a3d9c60b88c31ac611ac016843309a63f64661910b00a6016463e8d6f012a2716259895ba4be1692461c047269213948c384631fb235bc9ac8cc282d70ad46c181e11096395c42687a5073a230c63e80531ece305c0b589fb25c6355a0b5c16b073a151c8eb925d1aad230e9748f67182d0ad64618d1303c221343d282b5182e40cc0af85470b3a409c6b1846b2039230e0f0884d0f4a0ad460b90330a8e3d0c0b28cc31ab622be274937490fb4afc79e861f0ab50ad615a8d570cca361c457887c910f00a444348af856a355c3328d8703c22134416846b005a22ba15ac1e1109a20b42a38ad715a60a1484d8d6308d600b421a85b5210218a46c286030cb23ed46c341e18a8e07842348d6f056a361c32f86591b0644146c242b583c211a46b788c31b0619546c284b108d6358c2a384691ade118c2cd84e5230e10ec007845d0b560ad2461c1e108d621f2439c463269107860a58d7d073a4d2c2608d130b0616146c38873182e060c4618d830caa198c6c28d57081e3dac0f081df001e009408f818f1fee46ac63e48c38306151c461487390e63d9a461c70d0ab121ce013814b1afa0e7426085851b0e4d2c68987a7105e22bc6c186550cc621cc6c28d5700a2014c7fb8c7c915f2b5c5698f570b6a10d443eccbd1ac521ce01387a70f3601fc12287a31cae052c6be839d15a22b5432a86631b0a355c3878c7d13323e540cc819724a91c3e15c903e8dcf0a7475b462d9aea35bc3d2884d0f4e20bc3d188371cae0e7401b86e7247e49bc2dd843487a3151c32c86651b0a355c30082b9118509a6213936883834edc312414b9aea070460b862d174e052c6c2870f18fa09a442687a52066057c4394269829636140e08c1707a218b45d3870f18fa12dc32a8d83073a151c32e84c10cb2355c2c18d8704d24572387c0270bfa0e7488b462d8c5a3b3a1e8c62d1ac60f44387462d8c5a278c6ba462d9aea070460b814b1b0a19546c18a490dc10f466ba8469083a35ba0e0c1c107a214360bb887287a307041ce854718fa05dc0528f8901524b740088ba70502360c0ad80531aae0dbc7aa42af9eea06bc7e7806d07a203020e0c547234205e4008815b02ae0f4c2c788ae8297151c0e08d57055e057c0a58c17014a3a8c92f80111986356c0b18d1304eb068c92d414b855e07046ab850d1a2605840b28cc31ab6052c6c182750c59052e157850d1a2605946ad8161198641f40c7815f10e631f41ce895b0bf2358c0a592508a1b0abc0af81c11aae164c2868d5b0806433a286c16713890abe6ba82af182e07046ab85470a1a360c8c880152235143632f8d870a8e2b5c56984dd8b221eec39684fb2626143220ec87d001e461a157c2af1b06256c6b1854715ae2b4c52f86090c0e02743d187a5109a29946b78d7514d2118c2348ba709ba1072534c4b5073a130432f85831b0e437c3968f5918f9299652f8d8312b6358c5328d75073a130432f85832495299630386090a8e2b5c569846309ba4d4a531c00f0879256e0e08d57026235d4373847b12b5297e0e08d570a8e416c812801b084a35bc7fb8d630f8e35d2157c4b50a8e180415786250b6a409486b8d630dce4432157ca5f096a151c56b8ad3055d297e300854711a2416a4e2c16919850c0e2cc90368383070468982cb096a151c56b8ad3138a060c94b8f2d055e360c1488711060527160e08d130596151c4e2828f11a2446c6c18661113e361a4e2c1c11a26151c0c28f2d0e321c446c183038cc2361a0e0cd7514c635d40e08c7d14ca358c52f8463096a2b5c569860114d2109c6b789c50b1e330c47090df006e162c41584330606361a534c547091507065328d6314be118c16584b50a8e2b5c5698f61012a446c00d801524ea02f4522917f0b1e459c464808b11c20d8c0e088d894cb151c212911b14c9297e532860114be291c6b14a678f460a748ea4a5f8a8e446c8828a5e94cb35d4531c6631b05297e37388da94b73f14523470fa0222e9a2d9c28d0e1e48c21cec39d18fa12846ba439d873a35bc24d8d74873b22046be849d1ae908ee11d85b30bd9062e0c580cf0739295e291924c94a74d343d84a518cbe3742523c425091a416a522c0bf07ae02f2520c03f043e0d74a089001284928f6249870d2461)) (q (ReplayFast.packedGroup 6 0xcc56c401d810a0e9433f801d072e0e9c0ad862d0a4a155a0ebc6ef1f15074e38b841a803b075c042801d03a60c4a0ebc1d7010a0e941cb835f078605342958e60900b054c4b34779884a120431585d88de719dc990467f803a05041894579879e1cea22dc3cf0ed610621e1c1d301090e8e2338130843f12bc23c4089812a366200ec085011200740eb83a5072e0d7c2cd858f02b20f34402803d083107be65c8c2a81f705846714089810a00740eb821e803b02141d28397074e0d7c2ab80fb003a1de40a6401d810a0e941d3855724ee0e8c01f801d04b207ba00ec085072e1de404283a5074e155c1af852509ca143c6be927701120e8c1cb82f30ab211fc240857902b6056400b801d21920f340da845b1dda2904746809515f62bdc57a8abd0b0e26ba0e7c085074a0e5c0e78085043f0d7c0a681d3872e1bca0e7c1cf02b1022604283a3276902161af808501120cdc10f8410823b082c13240f98e960f0a055c291015503d602280a4811304741e68d7d010a03e48ba867f08fe05640ae81d31e6603dc07a84170d664c1c79b81790b36488c2bf8295219202244bb897312ea25744be85691bd210bc4bc467fa2ea19fc1d78553010a19fc0e9859b082d0f0e3648823078519fe07c811d079a05621b2c47f0ab504761af808508220d9408e4519857e4544160423d879608f408e430b9be6021c62942439c0a02047174085861603e404282430112146479980f70d664c1c13e8af12192057228cd06d1f224c1a121c08501f20d7c07a8f9102b2073c0a640f586be19fa042c0f922c60c2c231917506be4c1c1888ef30d66087c121814d0a56146401f808508ea03d4a318553090225242bd814f1ae22bc24a4c1550d9a021c6948de11bd22c846eb46cd981630fc6238b21186d055601e8bf5010e324207ac35f043e0c2c0a6808922ea0c4435986a9260e03d407c815503ea0b2c16c86cc843f03e43bc41ef83de087a3bcc1cf10a903d60af830b01f245d40ad80f51de63372366c94912aa25344ac822b0ef20d5c34b86cc9b0712b42fa911682ab2bc486481548cef120c2ad456d8ada4b2a185c30b1b064c1a185cd850cee0c2c07c835f05e639144d281d7029a097c730c62d02b539160e9814d04be00fc579862d079a0572528cdcd14a237226c2c35f0622360e07c91628bab2dac2358c3e845308a422d84b10ba9250635f86c10ee9054e1a281531282375a6bec6c1079e0472578c35f062219dc17990bd039e3a7c0f78d848cff074c07b814c86cb19dc09e831084873cdc0a640f986be0f2407c8e451d8908d603b8c9082a70d145df40f9879245d41af8e6706ca39bc730887706f62bc407c801b1b0616542ab40f99cfa0d7c1e4837b15e2399c2088e6f1cc2054c33c831101f24104179867f06461bb43428ee91afa08d412184850c9e17a273ec35f07920dec578867906220bcc73384110cfe0c8c376868510ee35f416c823d201a08d421284811ce318ac2e84e6f9c8a3cca733c1cf03a639867568e6085630f241bd406d80da0ac405d4e6186be0f241888e458cf20dea6f2cde51b3619546c94de58cc6195c6f24db380da02ea6c3c3571ccd36161af8311029a1acc7764d83879235f40e781b502a61044036803d004601240a64d7d83de3aca11ac0f926bd08c611a82309aef01a40a3902c8f13079c3c481fe8373009c0dc4d7588d21e52433c19510cd35be72c91289ac700cc87691288c6718cc9694d5b80ee30926abc02d21de3d9a6a5c601092a05e41428f49235218aa689c4a1105620bc72b8837109e34368dc92a50ace130234acdc91b7e370c5d38c24846308c401146398d2a1ada1e3c6390e920f1c35b88230e49335e3748736998717e49774c7d8926398260cc2ff03f9305e11982c6974f11940984b43897239f259ec4830aa9080e015807a83fb080c00281fc816f02dc7298270904319e441048918072224259bc82324d92c1e9c1910d0f4a2c1c59b47b9a3721ee488a4b37909a4452595c4e91e71284e9bf916302ea01c45094b2180be2bb258dc89d0a712c661e68412826f165c09b4a6980b229a258acfab148d2c3e03e901d0f31293e0a38a4e960f3a4c3d14af989ce460a579c093011e019c8bf42bd857a390a1bac6dd06ea1bea112ce37044a37ca402c3cd03a206d234cc699100a49b2577c05f2252395c425846326952bb69a587b922512ba6092910e95af00ac1258e7095ab092c0a54ad38b7a052a0c5c48d031505b6026816c8c170e1430549fba4be27ea568c2f7234d02060db8080959f198c9fc4ac78cc6391255bc66325252abe331928c9477454c51d417182e2414a4d9c593247517fe06789b28b67125c2d941ed8bfe07b21d6c17f07592ab637e8b2a954b129c80545418a823f02551c48f23cd2a76001915a95373b8c9234a95809604f4276903a9527395c41b8a92951b11d47894a8b8942014c75592ae9513159c6e5410780be1cb425a864f0c920a6c2ee8106950f10848a242bb881e0aea542c4651d412a0e74d822094ff079c3c04a718056092c03f4a6d9fee01bc86a4a69893611a48fc4a65a45e070439d407180e2034c22d811b02ad297e23292d6808301048534a358022417a4f1c97105a625824c8ce5f11873c5495246e1906e4a92316c011002e023a2a3c75d0eb228d21e8c03320ee) (q (ReplayFast.packedGroup 6 0x185c30e821320b60b1c316821925bd087e0b38ce284333bfc89142138432145c10987030b8a185c30e82c90d86087c4b9845709621a0c4c8421f8592086428b82130e061c3438c821f009200fc02280250b8a173430b85b50bda17ac9798eb70932114c3a583708593086428b82c904261c0c3868719043e00542e285cd0c2e187430f85b5107a1ffc2458049007e01142a88049007e01140128371221a17bc8fd437194ee29ec5b58c3706e213d44c8ceff0a611d2e88691fb134226ac3a589a688a730ac6f48de11b7e2efc6f98ce308a6375a3ffc2130e06003c3ff483d84261c0c00785eb0fff117c36284fd0c5a4b7a2f5c51705921c0c3868719009200fc02285c50b9a18742f5855198562c0c6df8ce315fe059c77f85508bd700fc10c85170e1a087c30f85ef0c89086628b82130e061c3410c8049007e17142e6861f0d561afc76889af064e0db496f8eff0a6613f40a989bb140e27dc5068a0f01ce1d846824575a21a30da1b8c49906e115466488de9177e37cc6718dd700be482469481250b1244c228bc0110a961c648d442c9802a185c30e82c90915144635f853085931c0c38685c5097218b416482c71dfd0b2625c84b3096e1c0c38687190b9a00fc0a984990092011401280110b6a0b1c96f84d109ea14441648dd11be617ac6824511986e2dac1b88c2a8593054c24c82c91bd2375c6f08dbf177e338c229c58502ce35d2164c435105e213c24c910d02be4b6c2a8901e858f2c9c5ab8659169d084e01f80150b9a185c30e82130aea122a109c61f0c3a185c2e68015007e012416487030e1a1c64109801108a61cd428b85430b3a144426892df065e0cec19f841505d20b1a28bc61d0c2e173400a803f0e6a17142298517002216d402280490592118c381802513c64b7c77f90bf09a2057c27a84fd0ffe20f48868dd6907b0a6c4c88235846a32123ffca1b16d62ffc5fa8c370ffe20f43d08ae92412302a50dcc0316de30ec5fc92a5107a1e8457492091819278e19d8fee92e7005424544538e320044229868f8a9646a2229c61d0c2e005401f85170e1a187c10982e31b76004402482c908a6087c2f7c9770e9a1d6c50d45eb82ce443228bc61f0c3a185c2e68015007e084c24585750a2e0cd22bac4b308f1145e28b861d0c2e173401f87350596187c386871904260b1c195841313c5145e30e86170b9a005401f804905921c0c19d92df09b211e2229c7030d7e148c96f851709a10cd64b082cf12d50b2638683271da20c9c347833505920c74350848b0a9e152c0a685350aea114c284421f8bd600fc00a85cd0c2e187410f85ef0e6b409423c45ef8dc6004439a421f843e122a2f5c6e3002217ac39a861d007e173430f85ef12e517ae00a86170c3a416c37186c1007e003c2e285cd0c3e1c3475d833125be17ac4b94735a44a42440ae45efa20a054a2f5c463066e1cd42f581530a0a117a2d8c5ed0bde16c439a84b50c9d3c4e2eb827f0ba13bb616e80929d470cdc39785ea848301a412085ec9adf35bc7a143f186d23a8a169c2d304a20c841f8469986b2038c34c4ee5896e3d621d2c3a51dcd3b8e3b889ae87df0ef41f74edd89ca155a767c4771ea53b2602f820c9d8b1a9c4d740c3a29e030a75cc7cd02592bc65788679135d1b360f786cc9d6f192411f864e9d674edc9124809847617b42158022869f0ef4115834f1011394e386849304fe3d5c31585cb21d2136c91146e7853a1b9c2fc8005000209cc72992e29d5f00e40ff4ead8bae4ef23eac6c50fa93aae30084930972499c7c58b429d4708cc4cc4e9d8512189a749c6e50ab50f7e27283de9d1b167c9974e8988ea179497a4e7d8cb236ea4b3c4d312cd39ee2ac855509b61c1a270c4e124c5116636286c308b139be97d80b09ccf13847d5923c86530cb419481b49cc30da41b58536860b0c1424980d12186156a379c7190de505ae025848d09e205aa38ac18726151c260f382d31cf11c16382862a8dff1bfc3848f8a8e0b1c1438a8f8a9cb311ac722c02d23910c4635783108f5f092c01587ae8c7b08bc31e872281ef03dc9834d85879a06d205dd465033e005c05d438d906a1e844158e57071935f61428f469ae30aac8c44ad9896a2b622fac5f509420aac8518005000219fc8d64cdd82ea4dfc2ff81b4930b033c4c24cc388d242d257dc053094200b4235935095e31dac39c4ad988ca20ac41790df157b213c2c191148bcf00b482a925280e701cc2f3845c8a8b12e42a24a418cba50bc9bc47af80a6494c3d78e76916b01a423a8e628a8b15142a787c08a83180456644ef89de150242ec8b5013501ae05f806b05c64e7c191456d8d2e15b442e86b6935f0d9c77c499987ae501a180c69d07120c0227cc6a9265504be08684c301ce13e476e812e9327335c77a862a931b0634804497d831a4b724bac01102ad0c0e2078302908f211c31249678b6a02124aec46725a521262fe84a510912566142908692ab395c9ae494d83ce16f42fc87f9112239ec419838519852526155803121450cce72c899884d70ccc193826b282514960298524835312dc2c981a90afd208e8218e5321111c5e3d5878b20851b3e98d878b0f6e3a7233fce53250518b637e8b228a4b395c94143c3931a0dfc4c941cf80a64a2a00ec01d039d0d7e3aa86ce8627109421585d6810b) (ReplayFast.packedGroup 6 0x8941a58429090a109c0e6833906620f3c1e683c903ae0fd4499891111e615fc3548509121a24ac1c28a88839b07341128367082612040c28558839b20f410a834b0dde0fe41128af1044a12242408485084e073416c864d1dbe18941128427091212140e682d90c9a3b7c01082dd080600545a882968ddf1d5c49941cd88060d2c00f88ff1dd21bbc0e6815c8ddf100c1a589011dd223fa27cc90311b1089648188d9042a239c3aa8021002a006c00f931f042a1d54112815f03a3007c0e84447845e234a112c22503aa232a1a5c34b11d208543a188e683af122419d83c903ad0d2e38e8215123213e428f86ef01fe111c48582c9084e144c294852d1252247c477842f069624d49d38edf11ee04bc49c40ff8a3e0bcc07f44478e8a0852097c079088e04ba377c745124913e63a2874d12610e5e291855281ff1afc2448015003e14b43548f8b0dde0f241cb922701fe13e248cc903042a1d1448c4903920623a2490c921126e10bc493492f873e3ba2496c42f1259247636086e30c5a3e2a480c01f02b51b4e21584251201088e01080150da6088a481c7590429176635985d891f710ac21288fa92031a942e848fb8d4a17621d3c3a71d0122362448485079628a2423c61311f520f600a8f6a8593085416484251bde197c6f042c9842a0b242128d970cca37820e8c1d102ad1f4e1958e968ea71b043718f8a86030d1c180452f8d4a175a1b5c52f01150b26244836b05921d4c242897286d7109457f42c98912120410a82c906d618ac4978753884a2c0a369d3a704350dae21584251e26187c35287d30da622341b5867d9be20aac648436b92021d4c48142c9923a08542448425090a109c933836b15fe211c4bd82c9125e19f441e87d30cf215e41e7893c92f7109457f84850912499c4b9c42b2181211e212836b15fe12142449267042a12042158427065617b43268ff10da71224240862b05b21f4a33ec489090210ac2128f8b0dc6211c315436b890a1224933848108561094213889d0cfa25cc195836b0da617b47c5897b0c921b8c423497b890210ac2128429278a175c8734973891212047688ef90d4a189233ec3270cfa3be249ec597082924be2448481085612147f8491d8506234248dd17f2069243e2448367131e1052446c01b090a0b6405f483d907a24bc3a98930907b1d5c3ad893c8fff246c3ab891e8fa71f4c48c8753122d1f4e3ae875912791b36473875311d1085610a88d0874300cc14e90fe86f3129c37342258042005400d801f263d08563668c53044a120400f821509a60e8210ac21506f24a143d3882f14be38921bcc7d3044a10ac2138b1d163e122424084850ffe0de477f47ff82f608923e9c225085610a42138b1d163e1c1c24093728d07395c41b897a8c87017c6b14635a46e3fd432145f1846e17c230bc8e50c6a23aa112c4271c22389434182250fa636ec2128df30d9a1f1c62942258d9a08942128427181e34d469686171d4231c2341c2251a9238943ff82251ba2059441e86831b7520f604e87a3106e12242128485084e00f441e8ddd178602049bc8df90bba405241ec09d0f4e20bc21380330c8a10d409885b5044a013c4468e8514c220f2446c489085612142138b1f2182385241ec489085612148608be68fff1b3462947d39ba2089416586828e97241c1c2890e8d9b120400a8f788d07105c4464617844a10942138d3508ca34b21f1c00b03f50c2e2328b07248d089610a83e31b7612042128015084e3894366830b012e3a3c8c882250c2e11e2112c4250836089448e430b9c4a1b341f18dbb084a0c2c34147058912120414187048d9b109421386cd0c8a37742348bc28d9b005400d8f048d6f109421386b687c7109421383e30c2e1ade0a992748c2f12047d18c5287c710946f98425084e185c03a83e324e91a0e21284270c8a49d230bcbe30856109c00a801b20f63c2c5a98e1116ae389401985eb091212143268efb0c92198c14d8e370c2e43fc658461789121204212801b23d22cb453245eb9c4a175632e8e38842b10946f94207840e08540114359821a0d6477586b68aa30aac938417382ce05ca1b9c48d09ca4ac210cc5cd0432171494a849314f629dc2a8837325bd154630282892641086610c8a7b02de0dc424987031de10dc617c912484330dc42a88bf50e0629ec53b92df0b9a171417c821909b21b322a8c3710b9629dc61f870d0e06314c75584578cb231421b8cc2506e217342e285cb0b6a154461f8a7b185629dc22b846303de109c25992b509fa2aea22bcc0b17fe00dc53d8a770cde311c2c784b70926115c2a94551987e17346058c2b06e22ffc01b8a7b14ee16d45fa84a10aa210d4337882b106a20bc6238e570f42213c57484c116d6162c8d18c53186e394c8458c208aa3124c5fa8c3f1816058c615803708c617540f78069259a44b4623811f0b0e065489881c5000e1f4c041885727e23144269865909a3455c629445790623b940d784cd1d8e2aec00f815c886f422c3d8882d086d0dc653d85cd185629dc2da939716d600b422b8c0b09a230fc33783708a2f199462944d1a72e17342ea8c2a86e30dc462344578b96171453d8049060b04f4274817f06090dc6274849309be4ccc8c142f985f2035c96f42c99d6e3b6432442c7802213f426842138e061c3400a80110b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239a127c0f9042a029c475874908b6239a07cc0bd014e008400a801b003e1d9c3b9877111d64c7c47383570d2e03fc1e380f911a6235c1e5824e8417185c59f40ff841603fa05ec0a70856109401080150036007c4678293082a17c4475861705ae1d043b98771263e239c34b86c91152221479080bd11c61aac5a58b4f0dfe174205ec5f111ca029c20a88eb0036121431e872311a60c8416d83cb182e1c9410580bc85af029c10a87491dfa239a149c8cf018e22341498363014e1224215801b090a109c3b3922f083247a478486c6852712242158485084e0b6c3634265846635646d54233958e200a105c55d0aca142446f412f842e04ba08ec0951911029e053801500361adc045808f0902508207fc5691199031e24480150036121400f84271d6e202432440a791d2031c05388d1041e0daa053c0ff018e183416b80a705322342053c0ff018e183416b8481002a0a4405340ff81fe0c4c11982d721f903fe08e80ff0766031c3068292823b031c30682d7073e234207fc0c701fe0472097c42b084a176208ec48908560b6410886b30ef103fe1ae831304660b5c08e40c78912120427c86250c56031c07f835d236503fe240848909f223a407f820b0c4a14bc3bb80c71dd20c6406382d71b1e23a4244848109f2189429786a50416099418980ff0eee0f6431585b506be04bc3a082330856109400a8429003614647dd83f10aee1c9c3488ff324ca1ac403a846306b2052c3848dbe84cb0bcc17a86fd06323722063c31311d203fc1058489090213e4312852f0eee0f64315835f025e1d0411982d700360df428c8fbb0aee1c9c13280c7076a0bd41f888e711aa232434c88ca818f10ac21482f3018d0996497826507561a941be80ff0e8210ac214832706d21a447f986b100ea0d6446b83bb06e90d664768907122e24541ac891289f3082c09784f90b1a0d74468829385ae0e7c149817707691636189823305ae04bc132439f890200541cf80a5052513e609782d70522234218cc6cd0e95082e189823305ae43f4097c12f041e2342097c8e9063204bc105435f8d7e1b043bb420b83ea236447188e50d3638f4441878f0602235410588d0863312242408625062608cc16b842506324e4c04a8d991bea19746f1431983ea23a4471812f0d3618c407f84890042005400d8485003e1924472876b0eda38f4473931f285e21ac18c88ab06bd0fc611984890036121428c8fbb24ce0fc21cbc80f24d90c4e2428489072e193c2f888e911d6234c47287451e6a231c44488ad267a238c29788e724da235410886b306250e5e1cb83cf09f21cc42c6876911d21a0446c458d8d820e5c198842b08520f3c27c872b0d221a84474439785ae23a407f83970eda1dac2c64637853e0aac640458d81fe1d0400d8021002a007c469931f11ce1a4c36985f10d4e23942ae8637045e1b2445488ab1166221443688710bc619b42c68ab70df1163607f87410b191b4e244842b090a109c36346a78d2603fc3a084250e7e17c447286c91152221499e88e311a2083c9db45f18856109c2f8439791d203fc16b84890042005400d8485003e236446982d1072e1a9c340812f0ed21934472931f0c6e36bc2c38db48d03234c16883bd091210ac242842711ce1a04363cf0b0c991a061a9869301fe1d04848868111ad1a9e31680ff0d8210ac21486a6872f18b447480ff0d8210ac21483970d4f1ca434885950d4303fc240877f0d4e154a1cbc8d311b20b4407f848505ae12242408397025e193484888d707021a846c7439785ae109468b84271a32120468d846511b6166c1cb877e86b3039c1ac45098852109c08d85088d4b1a7434989088aef13e42148427023614242ca85768a5f1224240842b084a14bc352820f1ce11a061c0920485b3211c47e42d78d6e00f416c825f084e10ac78588e90d020b5c468468191ca12242128015090a109c469864d0c6e37c4711868100ee31448c8841b1c6a0dae30988e285b30b641b588e685b323a416c80ff119e0b2c36386930eee1b4c37742d986d60b64473436b802a006c35b836b011d0b6646782cb0d26234416c88d304561bbe45880750d6d1b4e2158427045608b44698e3f11c91b361c48381120914be21584250a5d0d2e01a8a1e82db05b41a541bf88ce06fa354c02d25751a860c28e8c8d0f1084424422980d208a22a3c74f0a8d17ee01984348b5f12c474445138b1e3c0a0b6c5af02d9116e3518ee280e712c40394415879e519a07fc6f101fd104e0138aa487eb051476643cd8fbe4422083c4a7020d0e96343885a86cf00dc39e434b809a2a8a16ec483232d0b26246887c844b00a49c04057836e015a111c4a90bf5075e3408e2283ab1d8c7da41d18b5e3f920e6c6a1241504be21584271e1503fe10a86cd03a2147c27c83670d7e07341a582c901fe243c20a8331079e3e2c3528529124103fe0e8852903a2147c27c834b0592109c0ea80ff13562484493890d274e3b7c289852d11f224ec49588f1069204ba0eac1cd09f207441b3845b0d7e0b2431687050a3e1b4c47188db085e23720e8c4f91d8a08540e887ff039a13e41b3834b0dde116c35f83cf082a18b4382802103aa23ec13d93a725ce088c352842b0852007c76383a502b5075616482150eae24b449141d18a4612042a941cd89f207340ea81d0839b) (ReplayFast.packedGroup 6 0xc3c6a34427851e18a2212d2eb137d04fe2328087027d10662328086882b105460542eb8bf20baa20ad2ed027d03de07b8986873f11949b383af129a0e7a1f8c49502f2035c90743ef808a4c721e3cfb30e023bfc2aa43bf8e1a36ea07bc315265203dc2738538877720bc55e43af95b24d9a1d5c601020d0e3623280391cf210d41678f1c86af404409f43138fea4c6a09fc13f17310bce00a848d097210fc21e85c70a8a13bc27042eb8fca21d2157c4b7055d04fe6988059093611a4175813f00560bcc1d58d470626302c91490c71e4e1eac3d187a70cbe091c126878b1cae20dc3cd8d49249201f408683af18e20d5c8dc872d07190ebe5628ac9059602b419843139a6204fc17983ab1a8e11a41d78c710cbe35241898d29076b166c1d9c4e51fc50c4e1899366875f34c409f82f30756351c175846900ea12e41d78e91050216921d7c60d03ea106c23c86891a510eae698813f05d6028c6b88c70872f016440f8591072e1eea1cfcd131b950e5e0c784f501623c54924436b8d8646fa1b4c28114050bce6a28369027e00ac698849b08d20bcc605836b0c0231c47b38f270f46395c41b8e7f2372492425a838d8ace35021b5cd47104631c2179c36905d634c41798c0b1a8e206c2ee821486d30da41b58d4486eb163c86f436ba1360baa1b4cd45002a125409f802b05d634c4142836906d648c484086010c4628f438185b5064234a21b5c02b08d2351c32c86831a523524415870d07710da61758285240201d423c8495027e07d4698846906d248c484087190e26175c18a85ab1036315c4218c6c86d30bac0b68c7086c72b64375918286bb00ac426884b109e20b43cd8435086601fc0fb8886864311a421a85e7105609141ab8e7f0c8e15e417043198ace49220b6c2f31a8d04fe6988321063205b4246849b08d210840278c0b159604fc013809b0bf23c9c3d1880b0cbe20dc6a4924909ba157c6a043598e223b720b6c14b06420bac565816d1a890d5e02c8e57106e4a0c7609378864334a418c82eb0642302c23d8d4486430c641758d3108d2052c19080a300ee302a190c27f06420b2c234804f0926351c85c92310b6a172c38184351d560e3411a8bea86330bac24a831886a71374193c4b51ec50c66747814a86272b646898d4085d734741948d1d05d6199465e8d4885d70c6469882930f36213c3cc882d0fba092c015849b08d213043328327062634b430082eb21490c9e2c1843309a63df46a443199a3a34c418c8327069b42bc0a5432788d20c9c6058d290c02355c33283478b6a42946a4433183ce17e48e294028653198c6a243278cba351a190c027005a301a124c24914810c6674d814a862734ac32e8d16862310d4341882a861f197468e4301855619fc82142f58a720b6429b410b80a61284425884f1cae1e6c05980b124a6443c15382a302163fea179c0a31a610bc6774877c85df0bbc1788780846f08dc76c42d98d623f6a07ec18901da4802079c095190503b600a80cf00863e440ab85ff036a0ca4089811921f60c3c07e400381e6000c07642d789260bf438c8f7e858b00541ea86231dad0a4e2348ad6814f0e24053424f880e1dfa10ad37904173c447b341bb831a2672097c469058903fe362851081f314fc69440c7893644548f2844c817b02f4232846b178d02f61278dfa814f1a7418088c10df50086150803321fd007e69884651a71006e16883ee802b008410a801b017a029c00a801f01f2236446a80c70eba392447388cd0a3e1a8c29688dd0ea62324081833101ce06ec9178597153d03e605382f30d5e1d4c063c021042a02f446c874f11d5008600d80a7091210ac21484850e821d9410580210bba1924063835301f20bcc35788eb0c2e0efc5a786ff0d221b6439088c7115a234431c812e81f3006c053876511d6031c01085dd0416006c05387650e820efc07c88d105b21b7c46a8617072d03e6063874101f2235459b820b077e031c01085dd0036029c3b287410c2e235c390926d0cda22a444288d10bc6194422340f984160efc063874111aa0d4c1bf834c818f006c053876f11cd008600d80a70eca031c472401b817a236401080150036007c98f80f9014e03fc3af829281f3029c16b854f11ba10ac21482150e161c0418888d5068e03e41bf88d705ea05447638691119a23ac36286bf11be15b447340f9814e1c04385871101f10b5e05384811196155435682d7042a1c44380831111aa0e1c07cc62d01f10c4605387010e161c44215842905e61a441978311062613a40fcc6bf03f10c4e24083af1ded04be09788e285b3029c46b865105a2234a16bc0ff11c1082e05e88d881ff02f446c80a70ea2247447540f98042007c00a801b263e029c2158429090a1d4c34888eb1ec603fc6e540bd802a03e405e80a7091210ac01084290036121400f82d70ece1dcc31688dd263e23ac35680ff05b21a4436192671ec6082a16cc01f1f950b5e16b82d9042a1d3447042d78c5a029c16b86ad0ea623aa16cc0bd014e150c46e42d7817a2372127c467179d03e605380bd0a9e2372063c42b084e031c2f440bd814e10ac01080150852006c00f80f9042a093c36086e3017a4c7c316875b0d220a4e35188e6817b029c1278e49119a15c446f8111079e03e4917855d0dc61b0405e842b085218b434886a31b0e)) (q (ReplayFast.packedGroup 6 0x10b4318849500ea0d6c2c1858b0b0e074c13181931fee497c0078d0108f2373405282ff01ed098e277853f0d5a32aa0e9c63106b6161c2c1805908ca074c27794450f32442c1498cce83a702540c9c6a318c504760e9811d027e098c0c98d710295064e0a5869900be126c234819300562bb432f92a10b060ecc6f68df91e3606ec6818dc1221604940b187992356020c0c7856884c704fc32a8262854f4bb45df42638d32052c74a8d030c1a126c23480590056442c092879714d220dc2c18587089613d4153804709ca4aac6578e2f1042098c34e42a7992a20c46f6411d83a604fc08e865508ca017c576849b08422d240a580390b7a4d9c419882b105e1f8c3c58e57106e079c2fc861703fe016c30892a50f020804927889108fa0a9c15186bb09960d2436e83088b1b00dc02f8465221604943cc879725164af44168a9324dd047632a860d029616f433193671066197c3f1811d1d2a163431e803d18ca497c43a8c8c8c7b3a542de8b8f17d206ec43a8bba8b1b4d9c41a87a1105620dc419878b0cc600e4232805926f2442c9bd807f0d7604ac09182470b19074e0e981a51c6a017c2d3c301029515a60bc858f1fc6169c0ab41bb892a06ea0d2c1d3034a052c2b4863d24c2426c5df463d8d321b3c34d431386261ec2188c03908ca0c422b4c13f029618e40a580c70b16160c24a8e390e1a3eba063c46500be2bb401c87b9222a031c0c8884d109620b472b8837086610d472f92a50b720eee11786cb1dc2178a0d2c1d300be126c210813f009e11a40a581a5077615a431cc05f060115a61429201213600ac673910b024a079c3cc91ab001a05e487043bb88d2017c180934f1b710696234805f15da069488a85830b1615a42da86c707760c0434943bb88d2125478d8681077618f44ac86388d8f1c344a08f568d4b028c04a41d383a632b471a80a304651a8e01c846500b2442c092879914d220b42c194408a7314e46dd83eb1b1d0eee2328623077618a234ec495096e0d5a344c05908d20a4c8858cd083a7013c0a581d30d121ab435286a30d391afe5ec90111bd11a7602786ad0d391a8e027849b027e11a402c86a3009e1ab438684950cba365c35bc4e522ad1a8e3568db914e21e6c42786a309811ab62cd870d092a0a1431589410d4f47fc2a946a5807204fc35386a50b0e19746d846a78d461a96232870d092a4454426882d0866134c8ab453380ea1194216859b09364454534884d1096047c416883725b2492426984f508f214ca351c5871c5d1a2634486a1850a348a34ec6990cba1a6e5d890111b2d1a665f090111be11a2634c86890cb21a666dc86978cca38e2349c35b06cf162c2c38e3286b700ac02c8469093629a40639115024a2134425884f034a20b441b879b0cde4b64924807f0b7e21620e9c495027e013c1b3868106b60a14349870d2446074c3134693a4c21254340863d096e2dea1adc49506b605e415a435b892a1a04027835b0c7a12dc346cb7b20223242340c71315f10d6e1ad86810b161a2632e8dba8d0300e4232858f222a2134328c82d238d0d6e232804f06b6213488a858b1c710d6e01c858f0c463c6c24a8819105a10cc269835b2306057c37887130c7a12dc6448c65191a0bfc1ca83ed196518f62c784951ec60d5c1d290e886cf125409f863d050a0d9c38692230c4e139c0e9c4e503a50d9e142858f0c463c6c2ae83670ca2028c84d8c908ca30a14328858b12ed0d9e234849b034a13042c58dd10ca2028c63382ff02c60494a1e83668ca3374468582ff024a1e4231ec13f009e18f4328867f9b2e19b632e8df08ca3125480b84e52306187c74846478cb2366a31ec05908d2163c3118f1b0aba12540d291150b1618e438692231282134c26d84e71eae4b6487485b5106a0d5c94587a1096e04941498c5a8c7300ac6dd8dd10cba092c5388d0b0f32079c17f905c8c531c6414692e5004a0ee2227c05908d2126c0169115018e29a4426884b024a20b441b92d9086a113c2254623892a263230bc87b1cbd17c663c803d1a9d17a615f864a8bcf002c34645d985de0cc22e8c42d15a6106c23c89a282ef05dc75445c785720daa224c6bb0d7a11222c6cab5066115de06785ff0901064e234805f15da00ac24d84211096213c72b883705de1e6c72f805b03264de492492530d7608bc1268813111e219427b867109922a1c2f14571824a219a2b6c46500b200b4534937900fe3afc21a4569a39a06f40e74565a5b210d41498a930f2d151600891d08a7f125c1428a6c834b00b402c846509362134425884f105a20dc3cd92d9086a49249bd910b0b7e069229cc3e71fd514de27c8de882e313b40b843f38cca33a209fc13f1a610ade25a849b01363c9c3d1858321bd081e15b82e305ce0fcc14b4015802a081a297c0151d25146600a906a8a2300548784231802a08c2284c015168513e600a911a89df00543114209802a0822270c0152749122e00a930c8913005455d4485802a1b9211cc0150471120600a915e888f005489d442b802a416a1abc0150915081600a820480470054011413f86ae04fa20ac4771fd904fe09f841508562e9c694442b827e105421586631a2d10ae30680950cc62a1463544298e320d1e24d926b1e52134c2c18aa0827f34a420a813f1a8a10a468e860108ca19941a387868853) (q (ReplayFast.packedGroup 6 0x4440f5817921ea36ec14883f10cb236d21f8c17921ea12542c98f2d13664eb40d1870302b20b14158857d0a1e0772148c3f1022207ac0568495088a15742c284bb06ae17cc14891150c8d0a4602f849b084221344258e57106e02c445c92a4822305e41399107012e1114063817904e606dc1f8849509f218c40f591070c1a3a5424d82910ad21b2c6ca91150aca04422b4c17921ea36ec2c291151b2d0a4602f8421109a212c72b80b1031e055c062814b0d4633420f5c27302f2441c04b8445018e3f2487a83f10cca167474a8179220e0a443068495152e15646e891a9018a07ac35686c91ad10fc60bc8273220e111404b9027018d0a46663934f172109ce31e8db704660a4430b863d0db2125421585f307e215a4332908b053a1ec43d987f5107609cc952800b09ea07ac9018df68ad30a4431e86d91d2a15a43d9883b0cca4a943668d0887e3125498787631f3a2d1c1f846d9888a3f2409f8b211c5918f633192930cc61d8c24a863d0cbe36ec2c883528c7b0a442228fc9027e017c57686631b610fc62238a5b07e1185e14884450c790a460bc849501ea0a422b2c4d30f050a467eb8179092a3a5404b8445018e06dc14885650c2e36642ce855509a649bc4158d130db1185e2228097018e185c5e0865d17ca29643b18179092a16742aa84d309b6139c93784471a262f6a30bc445012e031c0bc84950b3a1554269861715f649ba2b2c49b198a33945c68cd305261ebc2b28d888523198c2228097018e05e424a859d0ab2197c6dd871105224bfc8d441119b2a0444415926e8db31a0c088ce57106e0442369c65d17c9036e0db80da8ba318342e846cf8c0e39ea366c4f5240502260448c868d97333c8fb8cfe8d5b108402f81eb21161ab45d046c98052079c125829305fe39a2356c7b10d4700d480c469b94e2052a1e2c2cf24a5066e4428ebd243904468dc8e5f0c224a941e2822f0222066c43087ce8d27180456c90d88b771ec441c85ba83d700dc32e805f0842422c3d887b3105a003441d926f086a079c0f587930c211a2684581e72721033606880cc81b7111406d463d9f92036a2b2c02d15f6159230bd34f1ac916ce6438b7d052631fa184c30918f516365ba8095175914fe25a853e8af7160c802456d896e205211ec01900ca08f410d4569a116334a29fc60906ad14ee016866e88fb0794a0743b3892e12446f740c7827e036c08e80c709360ecc306835b08d201643318c2108fa2fd4576865f188e0e5c629447d8296031c1ad802b1856139415c84cb188e161c23e8a68899712e4272848d2306291c303917b2556003c40a43b3818e052c1d98c4f18562fd4272835b08d200ac2778c4710ce11f608f812517fe0fce0258f7a8767313c1cfc4930a11031e02780c7073e160c2c5858718a6311c0a583af0cc62fd461083530572120c400439f8c1a11943189115109a212c416883726ce0e7c5f6805f15da1ee49528c15031e13d425a858f0af50e7e88a884f0f36212c41b884d105a088404a8b5f059615b2063c04f189e052c24980c70b06162c2c38c5306a6311a063c4930c62031c2848bf4862313bc110411d81b6047432a8c50823b036c62780db023a31447098c2a823b047406d8c4f009e052c62883110b6a29ec7ab8b94871b11a41adcc2b20222daa08ec0db023905de01e8c20823b2fd462880a301e7197461040db823a029624a813f009e029430680db06b6017c0798179071a011c27292ab1ee605dc2ad836390420d8a1c6cde915da3e240a9435b827e029406d860d092a013c0a580f306b61a3425c82a7008e139495581790ab60d5c303917a86b73a5430684690cc60d6c02384e5255620841c68a0305021a246d8879b28610e36306849502f23f8c2ad83638b3639aa1adcc9104c6365a07bc53b102d03ce24a842b096a163c7b180f681b718c424a846501b6052c06385830bf20e7c448818d23e1036e232860d009e052c01c85bd0cc64d9c337882f109e44542c180db01e6497c184c94d1b95036e24a842b096a3d8c2f986070c123bfc8c186f11121029609f804f014a3a5418480db1a02052c01a835b20224d242728bdf08c604944338fe30b1e38b21adc05f06b637ac12987b30f3620fc9768bde86b72c140e4c4950856163c07bc6070c123bfc7f140db80be1084027860109de052c1ad86bf04a61ec43da87dd0fae072407b80da839316cc386859b12823d5c65e85b519c621d46df40db8d36036c808866517c5036e0ca858706c6036c01d838d1785036e01a92e50a72071c0e480db20310e365d893ed12fa058c5da436387e633221adc4ef08d200ac1ad8867024a338c577934886b737a4164c4e502f20b22184c05f0c621254027846515da0c241ad80c70072160c2c58e2d08ca1254215832706c60d4c303860925323bfc9f4871a86b7017c2328aed1afe12d42c790df109644542c583531b150c2602f846515da18c402784ef0612052c063858b17b22cec71892611eae36c42da81e707190c26277805f08ca2bb4318858d19f9029605283090327180407bc2852642352a052c0a501ee36dc6f784e50cca49a471b40f781ee3f5c64840f7892a1422052c13f0296013c74a80a5032603dc184c263195903de24a926101ed098e25c895a8327064c0e9c0951959064e24a92ed01ef14245bd40a588ca) (ReplayFast.packedGroup 6 0x344c21a92d90d3e0164210879710964dec03f9115049a07dc2dd800d0212037c26387c88633395c41b831923710bb60a5808101b60294176842d08ca2dac0aa8451188e02941d7c3af189e18e42778c50875f029432a83af18a1114621680db014a11940aa8039088a02040638d130ff210cc62784d30926112e2ce920886b7031492d42ed8102082e052835a8197119424d87a30f4e20dc3cd882f25a63dc49bd92d70bf608b41aa85a30d3e481a040c14b0196082c74280cb04164a1406d80cb08ca01dc5d380870f4e1e94417884d0bf644542da858b01022f7c5f083f117c5082e0658445027e0bb4105928487e734042148cda872f057c02c803308ca343c88a819f279e160c0ed847f023e2c3a105c20b08ca126c02c844b08421e8c3d3879b105e3dc49bd92d70bf609340fb810d098616fc44387c885db036c065928508ca021c3168077015a0bb45d38bdf0f4e1e94417884d25ae44542698585072d032e065814a8257009c02c846909361e8c3d387a5106e1e6c42692d3249201f47ae934b09820434095822d0b16094490f87e707e63af426484f6833709440cd87e6878300448d442ed96f62cd45ec4293903e37ca123c10902590876228864c821f14640da40cb888a0a4c09f80cb146e043c018901109ca08745ef922317c6026c3d186591cae1a6412984ef0d7d087680892290f46395c12991b90cbe1afc0c78be30caa207c34c410f806228dc5df805f015a126c9cb8ce302c23d0c6b791210f4637a40c78e571cbe043c6f7849309f219f2087cde90cbe19546f9881f1be1032e14980db01960874087805908d21834222813f00620b2c24d809b218e3c9c3d187a7048e162c2c388370f364b4c924807d0246487c65e863101460ada087c48d0d1a028c28486988197036c149821d088a04fc018901109ca032c6568bdf0146284471a8d010572012c2658e2d0b0e043c53440cb81b60a4c10e8445027e00c424d842124521eac3d187a70f4a224c3c588370f3621340f385f92806493c405829b05da0f042b3846900b2284410a90c7249201f43c086bb045a093426480ca8acf111409f865f09ca404424680db0d1a2f8c05191570d321bc426586150d7e16d4956934a843b111409f849b192200f405181531be200c49148f270f56162c2c3878b1be608746f44293a6aa0a4a15bccb10cb232ba149c03101b60a4c24d809b1e4e1e8c2c18e57106e159c15b86831be1159e58181cd19210a4e06d844508c6054c9cb904d2646338c97582931b7d0ade24d8f2723720adc95285671bd10a4e17f816702de253a06dc0a50526036c61043f3884215ea06dc14b01b60fcc542857c87e70fcc14980db088a17622bec5b301b60fcc2328293085a126c11a8bb10416492427a857d1e9636c22d9c0db150a16ca214c465085116ce1f9829301b611142d985d9827e119424d83470e1a3b4c6dd45b387e60a4c06d8465085a08d487c8db10afb119424d83470e1a3f746dd43f381b611944518293085a2a1404442938526052a1d5c59d13410a4e22283f3018e036c23280a5007219941d585b316d6314c1498799105a15f22d9c6630aa90eae332865d01b600e42328663088a0fcc06380a50aaa314462990ad17ea0eac6238d130afb10cc26990a08aab029462744df88ca02946898ad91891109e04a8bf684934a143d3879b0f4620dc232926b0f0e1a7c33182491ee10fce32e849b01b6119433180a51e522a143c385830cca16d40e98493068e31f438c8e390c02109a06dc0a50aaa30842aa80db1b720fcc2d9857d091a1554570844509ca176409f8ae51b622ec48c18a110caa33446db900709be48aa1f9c14b088a176409f80310b0e16cc2be855509ca2ec45088a6919a2047c1f946178abe202a2ecd3550af916ce808857d8aaa365a2bdc80b106e18ca2aac555029648a43d5878b263615540a58cc301b61a622b4c7a50fea21722b2c0a518a1155606d80a528690fc630090a481b7036c1f88d970aaa324210ec4ef1bde163c57f8353090608722aac663073e37ba1f8c55501b6052c246901107e232145d885650a1236da2b2c05908d22b8c01886310936108491487ab0f461e9c10a90c70f1620dc3cd822d049a492403e810d0bb10fc6808848d19861a34331850917bd0e5e8508be2843b087440042738eb2072a06dc14b0aaa036c1398d9681b715540a5805f088a404406d8273176236dc234839709de36c21cbcaed0521036e808814b0aaa126c91487a31cae036c5d883f108d236c41cb8aae8aab029422280c726aa30aa1f8c44504a60a469aa813e84e742c491441a58532280208ec863109904460528b6a81eb15ec09f40db89361b9a052c495014a3a3c04b8445018e27ec052d2ed014a11942348873177d02960bc8495088a029409f80f501b5029608880a525d23212052d2ed02f2125407a80a5012e11140d2811d092a111497483f109760d5c2ce81eb82f2125454b85590c363d248d441a59fae029404b8445034a4ba408e40a5892a05e407a844503d63f2405241eb888a07ac97480a483d73f5c0d2849502f2025c22280c70b3a2a5c2ac8445012e031c0bc91a900223daa0d2c11102f2125474a8097088a06940f584d30aaa167406341eb8cc6324c2d9803720fd06963318c62822304440bc8273220e183422281a504e6)))) (q (q (ReplayFast.packedGroup 6 0xfc040815502be058409f907b002e055c13a81a109760e4c240437580fe0d4c1ba90af19c50556318815486a7033437e8353071a01fc84b85cd15ca196427590a51b750e3632e80cc86a703341a9865d1b2d0d4e0408465068e197432c83be82ab00f404080a502aa0d4c185802f01321e8c72b867d1cbd0d4e671830b02a9033680880cc862300f41a940cd8102033401e831106a71f1c6f7431180fe105418883531be20dd620c808086a701fc12f8353064e091a1a9c07f0c0209fc9908081088a082c09f832182ca058466d431186220204190803d0102106464a4321861637c2188c07f04be11141888327064204fa193c4e913e10c860db82468623020403f827f0c024c8424981ef0616017c222820b027e338c6b78536841709fc12f803f03a241ec19790e283df02940aac03d02aa119464840cda02207bc6f781ef00fe00fc22284931be2365c1cf8c91041604fc9e68dbf028e0c44671817f0a6a2cac0668b28862302040b3909c84170e7c648805f010213bc6f48d6f272e338a0f7c1ef04132a1404041ef83de124c1048c850a1236e2104c46501020d1c38686fd00fe111434b8209027e19946588b57165908260db846501020d1c386807f0416091c104425da69638c2123c601092610ac00a420b88ca020424d81610f2a19942c38cb1062238c2104c4650102126c7698d0483df074c6f7408183de195404041ef814a313c0528451010104be38c8e9c810302042b240df89e645ba040c081014a04bc21680df03de017c623838d15d9037e052807f010206dc02780df025e313c246804d17ea29ec25c82f308c607bc623934b109e1e6c9f9803d16d6016488584e517fe3efc24541ef810206dc027807f014a29ec089812f814a11140f7812f01020294104805f15da311a104c0a518560824105812f0cbe0204052844502aa314c6238b6b0b0e091a105c12f01be020403f81f5014a2fdc2138c2d189200f42c3844f16d904be052844503de037c25a812f045e082c04080a5185a31542c5911506ea212a097c12f014a08245fa8081014a0ae432f81b7009e314c2c8880109060d4a104c0a517ea037c052857a825f037c2aa4119891a111c52d862e822f05ac17e41139f3a2c5427d8944821712340bd923d1f56399c90840df810206dc03f80a509261804085821921720fc406f8539082e13bc31281130b0e06544cb87b90a86308484b86651861044e60f8665075d042e052839f17e90056300849302ea4dfc06783570a1217fc0da81190226045c7398015041246a49de40df85121402040c0df014a0c1412e812f021611a4040412f821611a406f849b084204bc12ec0df014a0974190865f17f50c862618445027e0c6625c93ce860b197c629425d888a04fc28b862d00fe130c052811117e9091e0168532825f06640fb91b082233d847cd840f0b420514387825d1e81042e052807f088a04fc28b812f0222037c085901102aa0204105410b814a01fc222813f0986145c097811101be2da4123822f021504be2318dc50ac204ba0fbc1f72542212c72b8837237215ac952411181be145c222813f0222031c105c65f0609031e0b780c68223044410580df0332029424d842116c646c40fb92a10f72212c2b586e083ef158c2af81f68223145c052811120220552182c0a518a5020628b862d0986111409f80a5081e16840a28081188d091e5ac91e316d1042e32f8b7081bf145c16584c3088a04fc03f80a5084216cc02f857d08ca0c14016832109be4b6421a869f01be312425a859321be1e5c425937b24a644542dd83550a31037e2be8465060a00b42d9807f03ea145c16584c30642137c21a92d9014a2a0453e863101be31542c2810b2229037e23281990d3e00b402f849b084211143a0853306321e5c9bd925306aa199c9098899001a1f2c06f8246864300b4232807f0c0209fc2498a3d217227f434985b50e060c82182c0a5189e145c2618445027e01fc05283050b3a10c40e8832714e510c62778b68860b130c03f8517092642e42da857d08ca16cc222813f014a344c218843509a600dc24989fd2172084c2e285cb0b3a0c140e8814703f10c1651c830516b515f6052807f0bb215f461645d98a2e130c03f80a5222630aa040c597010116ce28b84c3088a04fc03f80a50aaa09fc4228bf48a2f02946108663014a313c261807f014a08641f885168a6b16741d6894309d21c3438983071df214d2105c42d041515f68578c4e884f109c616457b812a30aa2b3c6d50ef9130e05284c318a11466909800d018a037c6008049165104be222812e8987130c052826c899708647e944c980224a9a263c60506ad130e0528c51014a114603f8a7b0dfa19746108e5317290ebe2778c4c85db2dbc01e8bf8845f207c901818f09ea07de46191b88333126c3d88839109a3432083cbbb007a323206dc4930de9031e2d090128103103c39681070efa182430386d11e7e1eea03fc4450102031c03f814b01b618b40528b3517ea06641d78c2a80ff0bb422281990102031c06d80a5036e052c6238c2b00fe2fd40e6ca7b0b3a07320ccc44501024d540634109896a437a03fc02b00b211a424d84211a2610d40848e57106e0bbc18c8e5f23724b4c92491150332065c35d822f0ad62134427880d0f3618ec03f8723049a222a084c4690056) (ReplayFast.packedGroup 6 0x2ec065862d004e11a403f849b088a034409f807d0caa3c9c5a78caf0b0e451c717407d888a01fc04480810176032c331862d01ba034409f802700b211a40fa849b0c623d9c86382151e4e1e8c3d3822d0b0e20dc3cd924900fa0d54086819a81bb020405d802701ea044c06580dd0216032c316807f023a197c63081111a09047604480810176032c01384690936111409f811d02be3c9c190865f0b060d64682411d8112123404080bb019618b40138469093610848198ab10f46197c2fc88371016341479392490abe137467e410b8112111414880810176032c3318a1119a103d6052809a819702ec07a80a5019503460bf813d009a123427880d10b3a07e480f852f0b9d03d608580f5011201fc2228081017611a408e849b0982160c37e8cad168e451c7588e2d269604fa085c10b01e9046671a86591c6d03d604080bb011201fc22280f514220a42089c44501760204508813f26aa022207ad0af1a01037632a8d028177022405d8f7700fd03362fa8be0817704ac06e80810112126c24680bb0982160c06691dd01ea04262788390819b126c08480bb8226020442687a523ba38ec05d884b106e4a9427a884d011201fc7ce81130dfa033424d8421147e46c40fb8119171104262608583017603343d187a5021206645ec411380fe022408991130176017c066849b088a050c2608583025a2e34758813f15da162c5ed822f17cd04b60448081088a04b43d887a51e860a42096c49b028613042c1807f0112044c88980cd017646e40c7812d107206649528bdb09ea3fe20a1c07f0112044c88980cd017621344258e572372063c096937f171904b63d291dd0101044e08980cd27b1044e0968089019a01fc8578112825b03349ec808900fe03340a1808101760224066807f0cca087c2e683f1025a374484e911102ce2e420a1d0af1765044e3698bb282170224888807e817702ec09580dd819a28ba05dc0cd16f6022409581bf0c5a01fc06684450176213432f8be30222295409f934b02262f6205dc1bf00fe02240668081088a0b2c15c80dd017604fa06ec7a5091a18b40268f431eda042c52180dd05e5042e0a184b91f3a013451f810b05e507c69a58bda837f03349ec812b819a04ac5ef412d8b9a04ba095c089215e01fa07ac0cd171502260f880811ece02040f880890cc6009c02c846900fe07d424d84210f461e9c3d288370f36213492492d31eba01f432a84c106aa08b408682510fce221475e85e30ce217dc30b84f6811307c404480f5014b0204013805908d201fc0fa849b08421e8c3d387a51cae20dc177879b1cbe11247ae82cf082502260448def00fe02040f88089004e03d4234849b0f4a213426087a3106e492427a92d300b21e9c3cd8f5d00fa06fc0868355045a091406681f5014a1114095813f04120b2c12887ef0f9a04b406c823504fe3d2c1cd8452841302246488089073e19fa095c08103e211a407a87a5109a022403f81f502564d2c32e8df109de37a20dfc5830dfa37bc2498719051204bc31585530b8a2c0c0aac6051dfd03d60f880cb9ece0202044c081150a02040448ba702a9022604080890616057c0f8802708d2126c22280cb109a06fc07a9114811307c4234808100fe07d424d844501120b2c12980cb0f3220e40df8f7126f64924969813f06aa08b403b810d04a20e5c12440cb84120202044c08903e2020406582098f4a4a12065c469010201fc0fa849b0f3220e40df8f7126f64924969810d06aa08b41048d8f0196094494e82499d721fba104c08100fe07d41244089810207c403f84450112082441a882d0f4206fc7b89363027d082618881f10596094c0af8081004e01fc13d84290f8e1bf423485fb100e16d41c78209222a160c1a984031daa0e5c7af81df05ca095c559899886a7111409f86a51422341a104c08103e20df4104431181021f1c0f8807f088a0ae41888835105a1e840df8f71027e0914453431181021f1c15c84b903e20b2c129815f004e01fc13d837d0dfa11a496b880709a60c4488a8583167a01ae933806a862307c404082099a1e0fca044c081085207c403f81f5049202220f8c1f101022a140408465019a0c44104834782622f7a10fc0cd17bd082610f8208862311940668081068e1c341888317862e2f82188c46501020d1c38987030dfa03347558b7a852720dc30885dd1cae46e40c78e5f0536180473f864b210e21e436086e305f2055a129c08100fe07d40659246843f198c2c64209812a2df20f8c0cd177d07be24684f105f9033680880cc81f742a47a140cd84120204066807f04be1834052844501f607bc0af81f10d2a0594193813e83e309ec0f840fb810203341048ba7014a11140f780fb0526087c34a40fb83de02040668209174e03ea0f7c1ef041218b404080cd174e01fc12f803f088a094c09f907b013a1e8c72b8e5f05362c0c80782e6852708249e8807e84a707bc04080cd04122e9c01e809d0f46395c72f91b904a6197c33e818f052637a20f7c1ef041109d66cb80951909082680882091b2e0334040849b0dce09d2104c20904e903ee22280fb027d0556232815484eb0334188846504e90c46040815504eb198c6cb41558c1a02543318234819b404404080cd062203341c68db6819b4e5c066807f06a60dd4857844500fe18c401e825f0926)) (q (ReplayFast.packedGroup 6 0xbcc7124351932e1d3c4db434d8eb61d344dc4321a25646dc1a14319807e10447c190d285270a4c3ae874f13710c465d88d1d024a33420c9c07303250c2e3bd877f0e5e3ee217cc9df13ba1d0c4ed42f39be611ac5f142ef93c222ec4eb41e383b62c640f142bd934e1d0c4d541ad835a0af2174c6c516250a4e4cd8749133d096e12d83c307020e244c1410b821630fa0c5c18b17710a466298be30dee37ca108c27f0b96084477382e884af46a4313422f87ba27ca0c9d3b122563ef20c5c46b1b7d007e12b801f045d03460e58b4d03f5007e0a581930c0204ac12b801f001a2f240068257032613bc1cf818b003e352c0bc802b04ce370c64c8da100a6092c74a8ced03020bfc47a80d084af064c30093d684a7014c576425188e24ad20c9c193001a215c6fe424992da25bc1bf8970848f179432441f79ece431c3d182cf0a49064e0c9814a833306540b280a88327007c006819310ae2f220c9c8570326215c249801f001a066423181531e8a33b42778e050a1232640298d6f0521066642b800d03ee066424e802b1e4e16146eb823d997a38420ccc23d1b42355c2da8665033108f61cf86f683ef215c00681f6846b16d41a5401f873e007a117c00d1bf9007e42b801e845b11d47de421f8b360fd210ac069151908260b189ce83fb0654186409d8b16161c705401f801a37f404e801f001a04fc0fe8c990296368414e8209117a30da104d2290cca1e8c7088e5724e2063c0ca90d083fb003464c800d013a007c09f8da11b860a741f381fd092e05e433282b51c2107f6147896b1dde25c204ec00d1bfa007c0068c990a82052c0069261027e370c61b8165013a1eac3d487e30fae4e5c2778ced1c0a21d40ca80a90b6a06661f88e10803f178442b800d1bfa007c006859d152e36840cc86651c2107de2778e0480ff0a3c313401585fe059c00a401fa022003461b814b0c022b34006803103ee07846e1808719da026c0f3801f05fe01fa0fbc00d1bad074676c864a8327003461b418b893a128464b411d84be00fc11e891a81e30be4078411384fe2112086c71907bd03c624980ed82de419a03fd1810f55007e231904c802b0f8c078400d801a064c03e8015003e0e7c5f8401f80fa003403f9113002a30a4537827f088a180465c8493159a28f485c89fd1b923114381842b187a007c60483eb021a06542c487d1038e057c1b8401f892642e42e2862d13fa1c0c77f844a802b00343008acd002a01f4006807f0c5a124c85c89fd0b961c0c7558c9c802b13bc02f807d001a01fc88980ed092642e42da801513d2007c6938ddf1ade338200fc05f094e01f42228033221a448400f81951c3103b6006827f222618b403e84450926167485c80ed02a605bc9048293217e134c41592d715ed03b60e8814704161b1429a407f801a1804566807d00fe30fa054c58927a501fe30084930a1210ac03e800d00fe03b40548c9c81db057c4f48eb522c617fc16b837b09e24eda054c07d015203b43d1809f206600c4040818b174903b602f807d01d902a602f807d01521e8c076ce571a7244a470c40b7887e10ec008854f235101fe249850900fa372403f80ed02ce044c3d180b68227017c03e84211cae46e40c7937f24b6020465f80c514fd03b603e80ed0f46027c0548a95010103b602f816f21ea180424983570932395c41b91b91cbe063c14d8855058a192c2ee844d26aa11145278152816f4d54942807d24523582054d285013e00c46b04081806200bc65f400d801a3a6c0898080801b044c03e84450926003427c850917e205e40fb80a9016e0ad414680ed18de029420b8dc9023a31720fbc4930a124bb45f8418189260c5435a87130ab504760b18950815305e424980a8801b003406e40bb831e0dbc42a400d822601f4222800d04ce022404081791d5202ea05bc1790112099c24986010b3a047491d9355152e1564273873502a6372418a89eb13860e1c1c189ef06a227b2006d011272e02040bc814b00fa003401c803519c1003602f8421030246e43d881e7053a003405b81bf818a47d20c0c05f0842063c0ab80c50d1104ae1469320822704ac06e811300fa40440c08de08337124c31289670aa506061d0807e82570c64089812b00fa40446f0412b81ba01f41cf818102560e7c03e8643193904ae1cf80dd00fa124c27c812a83330a3c51e4181874231ba095c3a11935044e03e8dab00fa2f44095811303ea124c22286010496099c4b0842b017601640cc8059092601f469c8cf51c3235bc0c0419989ca124c7a2903d08c616d430f8f5d0f321e943ee903303fa057c17d8edd0a560402095c11300fa04ac85b8bd082574d5409541818a123272089c07d02262f42096c59d075a250c09e84e90e1a2c6a089c07d022604b40a58d39127e091c67a4113825a167408e839f085a111423c8467092601f431889a10226060494e84231b910606233807d0f461e9c41792d70bf62a4c64e414395562a9c348412d869a04ae03e8de0823b167427489e681a3092c9718e5d01a21eca089c07d19e9043602f807d1cae39fc89484b51879042e03b8de081eb060488140dd80fa36aa068c3cd0405032e0678022814b02946e440bb88f22012052c53928be346a044cbd115aa36aa040c07d187d01fe64e807d810202ec03e80a51ecd01f606e80890102) (q (ReplayFast.packedGroup 6 0x85c13888510b6a309c3ec83eb1d6a300c09293e2825b00343a085850cb20834027812d24c20a14124824117c2085c2da86270a963d2412b4241850a49840958b9f031a181430185b50de6085c12042498c460a1490092610cb212742c2824916fe319464692af024a058c1f58fb08493498432c8585032a2a2c5f0420d892604fc6069261050a15cc9008cbb041a31d4259897d0b490836235841f00a64a841ae8179117e3452083c493185e19cc6cd40bb841a022c00680bb003a196424e85850e82003401e824904e200f424e8585001a041c0b292470f4a21349578be0820f01f40568493093a371c08384b3255e21342458a2a84e300f40068b9f0b6a085c5f0424982fe15ca106c00d003a02ec32c808b001a351c1068caf1b9e06660cc81651535083632c808b009e003456686050c062d3c0e0ceff26ed02ee32c80ba8117070470c808b001a4f3413882490383070432d8293041a36aa149c08b279a09c62499064841b19640e0c1c1001a37c41068255801a0072106c49d0b0a00348fb8c51011600f40068be102ff11ac79440bb801a37c2045c08b02fe02ec6d4800d0cb6387205dc20d0cb6083405d817f01161d043168d931902004c20f8d5300723f245d78053190212a431b81e70bfa410c83087f7031e0d6c3c2420d817605fc0458741001a2cbc6d78ca1002612ac6bc8fc90ff62f546e4805304960fa410640bb8176196c045817f183a320405d8e651b2502ee0bf808b0e8200345978daf1942310c00984ab1af248a43d18e570f561e2c0f3829d04e202ec05a42498cb219946da424194ba3bfa0f1c00d0cb238ba0bfc00d0566022e8fb808b187e022c096c00d08ad042e029830081db0ccc7b3408b81da38643a0862d002603b400693cd02fe070438f84930116078c08584630259078e6e48cf502de0bfc0b3818113a907060068e2282ff1d043168013029503b600684930e8218b4009808b01da05fc0e08e2f1cca32920e0c58500ee118c2ce814714023bb41a8417f801a0b62078c717245103b632c8df08117335c39b8ef50381007615980ed1b55004e74d808b003a004c01f84151aee0b32045c2550026022c00e800d1dea003411d8543212e03c2045c17f1dfa022a0bfc03f0c3e4e9c768889d057d03c61598de11c4632747328c3e81db196c71140dd81ba3682009c01d04aa1c64009817f0b3a250c09e830703c5004e12a801d001a0b0c77a80130c3e03b42f58dba81db003477a833f0e32124c1498efd113a132407640138e32004c6dd833512d63a64168897080271c4c38c80f106a60a4c7798e99002503c638c80f1067e0a4c77e889d066a09246c742139bce31147158e651945007613f90af04820cec12a8213215e090413f800d05b6007418542dba15e0c64120c25505b6116c0068ef5048100761fc825f003a3fbc171433f88b6090216dc2db04a903c638c870301e221da16dc00d04fe0b6c0068ef50b3a17ba19dd0f3061500761fc840900390c6613f92e106170a4471242db9dfa1fa476842d98cb231446f886f717c10b366dd8e1100fa311465183a11bcd03c619d80f0857f3f447ef401d84be007482542b580fa3842159c6650cb236e212dc3891fd909062ce823b869a26dc3a489b4846f454c791421788d614ea105c59b0d8d07461b38d4c823b1b1416c411389260ad206ac4930d01029e35e914a81270b341a7408fa2a6369a035c3370b61019619f833b057e0daa00fc0d50a0d0036006885701260194386801f1d36007c8578857001a024c047801f00d60e4a047c4ef001a215c249801f011e42e41c9408f801a215c04980650e06029c2bc8719011e04743e98112823b003442b809300ca1c0c0538579003e1c6411b8217023a0c9c105406b8972180413f82b900d5047600f825f007e09fc053800d10ae024c03285b5011e48bc1d3821b0476192c08e8af5251e074211bc23705b6192a053c0a7003e124c85c8396811700fc44e8ed1227a0db404540a7801a215c04980650c02187421580a6842f0e1c1c040a790ae0034053839282273b642f440a7801a215c0498065003e044c05341d195ea2c345888abf14d600cc33741138c3e4b82053c01f0b9a16d442b800d070e029c6fe8bc91c0a375c29d8d30814f003442b801f0b9a3a6c08940938dfa2c2a032c4ef00c9019e09f8d2e80cb0acc1f8838d10ae1884032808f0a12019a047c337079e0f2c0e84067803e0e3413f8289073e01942e2808f1fc20c6400b806704820afc8a1864a811f0acc00f838d073e083c032803f07fa10342d081471282412a032c00d10ae0e3400f82891b86085c15981f50c1a019412d8ee90ef61ddc29480a680cb0acc1af838d003e083c1cf803f08c6023c0498af300ce0194185872f0a5a1dda1cfc2b307e2007c42b8387071a0a24145800d0b6a173410b8dc308f226a44c38dd7071615d2089c38702260e0212ac49304a90ace1598397801a215c1c9ce111b4219946fe438d892648c21c4c523212d029e4d489871356265436d8747014d0e1e2318fed02a50af615e89a88567007c24989fc823b007c13f82b302390e0e0a98381986e01dc6eb437588ea087a1b8c06908ea3b2a09ac4b100d20ba423a807326d5007609a801d0d7239521acc02d006e00cc5ad4321896201cc22c832086a7227436b801285e7) (ReplayFast.packedGroup 6 0x18b412a8ab681a702fc04682311b7502fe0468dbb047602fc0698d9704b6166c2388dc50349096e03e8da0841f1b0c22f40d39b1e364c60e93551a3640445d792370f561e8c3f18e5726ba320410780d31b39083e5d78c1d1b1e48dc3d3879b004e123402c84e50b360e441598ccc81a712348118373041e33342da8d530112306205fc08d1b7608ec05f8dab18424a143d2884d1a3a4d2c2cd8463052a280205fc08d1b7608ec0558c21093a18b405f816f250a1e94019859f012a32145d8846b200902fe03e8da102de363c572902f19a2059c05f803f01a502fe216829915a6106c4e340ab9b56023605f808d015637ba0f1c59f03c508a66de816719bd078e93f81e30a4e1902087d15315e902ae33180bf011a3782048c10f26fd023605581d3011a08a404880ab04762f7c235805315da3512114c0910156023411d8095155a12741148e37158e068415f422997be313c016846b00a6026c86387a3059e0a92046c0ab03a608ec04880ab155a096c11492ed007e0afc0348475042a02346808d45189e09ae08f82618b0e07f2114ce37057e00fc1b8826104523f246278e651c6908a623a859f028e1f5403485af1f7a0c8427e83fd0451096e0558e37012208ec0558aad04b64bb4556849d057e0ca4563814b189e161c01c8f2708c609542cd81a484b738dc15f8069158e2d1c23a85af1f7a01cc27e85031e9e08a66aa837483cb01f464c41a18b3e060c24a806505d9034e0d083708157198c048ce210156024405f8229287e08ec1358091012a034c0ca81e4821f01240ba85ff021d079661f80ed03c9034e25586e7181102461358095017e08ec0488d3f19460654069825b261e029420b8dc9194634fc0bc80fd19f6058c14e89cd059a270212dc23b012a02fc135809104b5034e11d8095017e09ac0488ca3095634fc0ca8d7b007216f414e93f704e1024604880ab812a3272048c0ab05260254048817908aa125416c8ace812305e424a930f0b3603f47f185590e0246a406980910a460ac47c38d85229a06d2158c2b105e102468d48dc90b3612ac04882451a7237f41f38ec88123005c269803f0122269426485b519ea37f401b84368527095c61f40ab852606ec0bc80aa85b301a42cd85af09620ba41e340ab80761254055429395a6106c4bc8265053234e45918c3f04aa190c6fe426b85b202fc11d8e2505b602541498c9d0b3e12ac61f8045092a060c13582e302a6099459382ed878e1a2c33d8fac85c72f44016894b0f62423491d42db812e08c46e4829321ee33d40b3816f1c9509660248f7a834309642cf816f033a50447a781a11e010b6604a8c9d047612ac7e486e7187d0b460008e7684530224133841b04510b3678783d706790a4e044826708363784114cad312d102fe1498229017e0afe03e8e0c85271ff48088229189e08a45ef802701361eac3f1918706e601342da829303fe052a149cad517bd093e03e8c368453198c05f420f88e2013421f820f0879008e03484cf099a08a401142318b3e061420381e3219649fa05fce2126aa02fa107d15305ee032a0f2c29316cd078e2cf8711049d032e259806f256a259452b850b0a1e16ac0f182f4817f02fc1da8e24808311dc7208e911d52011c0318fb70082083c73692650462053c6d940bf84760afc8088c3f159e34e45e884b1004e3d9c3d587a30f4e1ea43c58e570f361f5c9ae8c9d00de02fc462829b031e46b4a01800903ca052c02680cb0f1a33d215fcc3f202212347128d391bfa2f440138f6700b21e9c272859b0f360acc1c88cf485670494885807b08c6371404441bf8fea079c35181bf249d0a4e12b8b7884e31edc05a425b988a328c12bc4ab0dcd08ee6d8823b1c59095623a871106ea10041fb8320849311c491a824186e63a2c4b2423b8cc6386211ac5e71c99078e242850b0eea1ba41ab41c18b3650120a1d3550175047612a8143023a02ec3a0800d0f7e19640068b4f1a8e1bf4216874109ca1a6403e8e0f06e644fc8c382c70b861724681848902c612cc12482b68287196408e814304fe01f405d909b001a373c6288e0f029644fc1b981e7046a340a0a1c59d023a12742c280bb091e1d04006899300fa426c6e78c511c1e11cc5f080270476096c44e814b1e4e27e423182ff1e8a340a08ec00d0cb22d3c08e40bb8176386405d81e2823b18b4141811c8277124c38c86a7159902ee05d8254823b124c38c937702f64c8431393b30d6243a205dc4930ce6090405d808b04ae04746e483eb0b12003409d8143014630fc01e803302ca027c3d487d727aa072c0c7937f118a33ac0928bc482a3282c4e592270a9605444ff8a1d070a28120a1c0bb0482095c045811d187e37240cc8c9c82770fac2c48c4302ca0664650803d17aa491c3d487d727aa072c0c7812526fe33e208ed25f028618b45cf8acd0c0a180c0e080a326ee04ec08e8eff256a2c320a1c1c1173e2b34301860505061c642498c3f193a09c40af81610de64ecc27486b1028509c60ca84a9006602643d18e57223d070656686030c0a18b40068b310381095e05d8de0849306549ae912f0151090604580bb1a7108360068d468177199405d412d801a36e2083c19526ba02a40b18b8e817702ec045800d0cb2041c00e8659092616143a0800d041a04b433980ad093a161400682ed255e))))) (q (q (q (ReplayFast.packedGroup 6 0x454c2388f9700e601bc0d682b9046e040c24684e506e637142da917b22ae156c9b9815f20661eac3f1865f14a20e246824103809613b489c80cf04a6110408186b30ba504460068110830b043c03e8013030a375c0068def1922065c2508d29056e3f9c99a81610f622614671419780fa0e0c0068def1922167402984a1004e3d9c3d187a715fa2c0472b879b10a63f9c0c785131bd2197c0cb8291081e05bc9bf81b519c6078c18c81671b7d0616087807d002618b49aa8185027e326403e800d1c1a07fc03e8f670f46255470241ff80fa163c7b9815f266a063c40f8946830b1394006847106e6408c6e285b5030a32b47b387ab0fc631840a588750cbe322c93e8cb0830b01cc013800d1ece1eac3d1814b0fc6395c429829b03fe09149d782e7040e0a5c1ff8320821f004c0878c2a82233fdc007848d09ca167495582ed0c12181c59e8553030a45ec35581110e350bb625c923c854313c4246817502d64462129c4ed1465043e127848d001a12c48c3847106e61394007804d08ba17948bd8c4f0cbe134203ccbf5188e094c60540138c5a01e4009807d1bae37c49e1810f054104ee2cd813a821f124c259807d021e0d5c30186051dfe488c741423d892612cc11e42a19a52015c6f7423d898e0d5c301858f09fe3bfc911921a802701e4615801319220a8403e8d29047a375c24982b7266a05940b08dbf115e338a15bc18f032a144c6f442a180fa32546ed8d2b0942014c15080b110c61ec2150c18f032a144c6f642298b1e4c12009c0791be218b403c8c2b0542167454b82f500fa052c176903302be08a487a813700250a86648823d8bea37ba03cc079054201f49aa82b71c1e01f432c823c8663161c79342b7827e01f4707807d00ae3832150c24900f109060af90330f561f8c6c58d0910ea05ec6e641d988e2090203cc07903ca01f41508e0f00fa07648578e0c854301f432a8e0e80f3107403c424d849a0cc203cc079049e0a840f281c100a601f49aa813f1ade2bb423186551e8a33c2150c07d1932093c03e805305424d5409f8d6f15da118c7a28cec854301f47038e09215e208c6b640798c5a01e431682a122e2046e2fa93551c5e11c48c3800f09ca0b1c0088dc506e6408c246811b0b6a3d9c3d587a30fc6395c9ae8cbb1a2a21d469242a18c5a0a8432a8bf8854311c46e280530232312c1808c14823311c42729187058e003c0088373091a4d5408d935500a6408c32a8c27181a300c2c3837681ff13948c3847106e6167416380fe80f301e4246812109ca0a8408c420f8d8a083a150c71122ad04865668b9f090e17241c2918708e20b1c22c90e880f31394811918708e20dcc012804d058e01e46278cad00a638b46808d6f26aa351203cc5b5054203fc2c1859d0b360c4408e814b056e48a43d587a30f523c9c3f18e570fae214c14d81ff048a01e417383dd02420ca46a3438990ea052a1c2c38509d50476623811d18a506d63d3879b0f46395c0298e6f221d046e0bd937302ae056c1e981b50682046c38385ab08bd0e1e27882d681ff139424780ff245a462a1c2c43908b10dde092816322610cce9b7833286e311c47c2436d801a36da1b5c55d06bf197c05542e389420b8a1adc07d17910d4e5b6805716b90d460068bde869f410c0a5434d8cd6144219fcba9067b17f44a4433b8bea2dda19ac37b0dda0d5a0ecc823029501b6201819f03b201b48f981a7002e0dda199cfcf1dd206a2194c0530b4d0c660db81dd023e01ec2ed84bf13b10c466e8811d1b950c2e639800d18e9042e0858d64860f014c155928285ef0f540ae42f590463242178d2fd1bad0bb63d18e5721123242171c49f19110a8624e82a085b70a7c65742d9801a383a152c2ff02ce03a2077c59f01dd00563f187c30029070603e8e048117468c0454021a022070401082a501150b46250849d17e50b3603e8dd883830b346db81c10cbe0082114d0f704510b360e08665004107066d581c11c410a962cb8147034605bc0ed41c18cc20086010807d054a0acc0e042a58382468c010807d054a003415ac65d1c1d0a9615a802103820a943318020856b0704010807d0567468c6d042b189424482152c07d22ed084e8d1824e8043389401081c10b32051c8f740218042070487c82a52022003410942a589261c347d440219b560a9461f81c1234643e471193f9193e37fc01090111bc50a960e090f92346227c6dd8e291c0631141bc8ca2838302ac2f081c08543128458b423b854212b42fe856921461ec416841c1a022070411d8c5308ea02ac0068f85001a37cc71c8e65196108ee0e082b5047507060e080aa853301f46eb42938b4231f211dc0ab1c4a07062d081a5892603be3868fa6815702340558db681bb01f402391871b4102ae05580dd011a0ed46dd40dd811a365c11d808d01de36ac68e8587034a023405580dd1b5618b40e08dba845b13d40d041c1892a05e416c8ab6807700ec56841a584ea06545458bb0834301a411640ef8156023407780471b56461c12d40ef811a36ec0558d9701ba36ac316809503424a4a069c00b01dd02ae04680ab184102fe1298bee8157034c11d80ab017e02346dd81a50e2207041498295891a1ada149cd1d0b0e09c4118c311046106960468dbb017e06940554271812a365a118ccd11a3a07f464241a584b6) (ReplayFast.packedGroup 6 0xae44d687d9024a3e3c11b818f071e07140b18c24811f00b4235810b042e4d2c569884d105a10cc269808e820f041c15f8107027e11ec0e6410f88d61742085c47b188d041e08393c31a89041e23d84b3279e302a073c01300fa039c70680fd80fa11ec61b40e79102015203cc4ff10610156009807901ce03f402a8107050a00b42358ca52696213441684330c52134c0bc93611e921a3c1dc4107a3ee31c202ac0fd01ce01e4009846b085a041c02a828104fa04440854055802601e407380fd07de4804083842d021e049402a81119412085a02aca8f1522329c63d865500a9043e6318c5f021e3162083c46b020e0a0413e89fb0221042e1848ca6820f4a5c63840fd80f2004c07e828508d6046c3148a97105e160c42792a081fb014c0738079002611ac07e8aed1c5a041c13e810a820f48041f7846b005a041c0928989257a1e642c18650820f014c2358aed19fe041c66040fd81ce01e4009812104fa27ec6a280fd196e014c24a802d08d6107c0a5817906ba16f495085830ab21bc428d412180f20fbc0098079252e04846a2818d08d60edc0a5412180f2004c08dc49502f24c7400881572352063c2ac8583151504466398c6d129a31a2073c0e70c5a01e402181e481cf004c03c862d13f600b423580e709421e643d8884d221e3f9c95081bd008604fa073c02d08d620b421984d3289501e6009846b00ee2fd4088801308d601e4088862d01ce183408d811d0b3a103c0a28e530651039e03e801308d610b41c0826d0236004c08882d104da3144216862d188e039c32f829081cf00b453a8a79036e11ac20f87410242063c95b8fe713ea1ec41aa8819105a10cc21a87f909a61a7c2db861324e6183c93f880d1ab6131429e90f70cea2ffc41387f101ce039416983948243103c53d84b10b3a05bc0ce84d910aa07740f181491dd221fc15d90290c9d0446009846b00ee2fd40888013023601f4235842d07021284016846b085a313c289818f1fce1ec441684330cb2134c91182908237313c08cc00d18a10446009847b02222fd202ac46b0b7a1fe43f9928b1066396411580550f160932088c11100fa1954009847b08d610b46288c0b070208a4289872d031e0a442c58a8a822301f432a801308f611ac216862d18a229ec1c084b50cbe0a44396830324061c2c38085050d223eac123410f8b7a085a085c14b020f128423585bd0ff2073c415882f1cae213c75340ff83ce421494240dd86560cb42d086d504f1004e06e80131761037606e80131b2d037600980dd01fe096c0068db7001a4d5c1af40ff81ba004c124825a81bb004c06e801301fe0db403e8da1001a10741b58db081ff004c642810b002601f407f804d0222461c08740ff8216004c03e8119020e04443168db71b62408c07f8d1d0b0e08c208cc0131841044603e860d02220dac6cf4111822218b408d411180fa18b460d8119183d042e009810a821f42bc6d1410b80fa10746d041079b4a208c6a8402580a24f2a009c013177e004c012835a82070dbc7d240cd82de164c0d1815907323cb2012c7fd0026009497e935516d62dec113800d204612c42468471230e13941b9800f0b6a11742f2917b17322e2c55c814b1ade00241a593731771011e3f68bde804b004c012824916f5009631680132046128402380cd020611c48c384e506e610746e2800f004a0b1c107810b197a17242e1918b09121c0c1b2815f01321eac3d187a90ae61e2c72b87d702420c441a78bdd020e2fa2085c33f17c9040e5b6841d197a0472066c0cd01fe2f92066c0cd094211c407f8dc5067d033607f8b6c808f004c0668b6a803f2d641a98b6e802718b4009801f001a040c02382cd1d2a01f40858263191d042e66f810b13f604fa085c05315ea12540928179039237542c3913102c6197c6de899d1bb9011e0238491001a0da4272901702f23f8c2ad88bf06c5040e00f800d00261ff46f78013003e1ff458193d70c0e075432f8df28167294c059401f8026007c0818fd7092a497c74a8e8f25d204fc03e8dbd19be357c092816305fe05e42d441038026271400fc013003e3f5c081807d191d040e03e8ddb00a612540bc88bf0602357a00fc0130c5a1ff408183b31be2007c4fd8c9102f2010c694810b024a0c1c3d987b50f361f5c4c48de9032a161c0e281630cb20bcc6f78b03027636fa085cce50226196467441038ffa12544fd86551a562c2432f8df90b3605e402181d5037622fc07e8ded0cf637046b38ce70b0e0c540b189d2808705e426c8495095e13fc2c78269248a3d8c8cd82dc803f010c0c48d7d117e37d40858c928027004c03e801f05e2061200fc013030a0ae4087807d001a18b40888103027e065c24684e5003e381c24e8587054233bc0928161061a1e540c7846314c6390a0cbc62d0026043c0c28111020604fc25c8027001a007c15081c1093a161c0cb8dc508c63c9a0cbc07d1ece1eac676814b0f1604940f48a4a803f123415c84b90b1e007c0d78fd511360cd200fc48d0972163c7b18a470c0e3dcc272918305721c1c55483a90762007c008801708864fbc8bd832305c1040e15c84b9001a01bc8a984711f1e11747cb8073035a08dc0818197091a13941b98dc50b6a45ec81c923d0f82455c2ad93730c7e057c1208dcd052e151c0a881b58e8a1d2450c4197801a)) (q (ReplayFast.packedGroup 6 0x1c400b800f07fe3b6c730834d0a620b7c269827b010a052c2de8bde816b0d1c5b54047803e023c02a8013085a011c14080f5050e106c5ef8ad312f1011e00f808f00aa004c9e68154803f023c02a8013085a01f400f849502f222fc05a8bb717463a540128b85179616f402340b5803e023c0b48055002618b405a93d70c0e05e424a88bf06a2010c5cc8ad3029610b401c8bd914aa19bc0ea80dd8cbe0bca05ac01f011e05a402a8013085a18b405a8bbb004a19546e640b581ba12540bc88bf085a3a5401280b5008604ec0ad86551755056e24a85bd0caa2e3c023c04705d61f8c37888331eb64f9209dcbe517522df49cd8bda816b2e745b98b9317022e6c8219365008d009624a8179117e0a147a481572352056c1e9837b066a19e43428eac803f01f404780550026007c00680250311011e2de8874804b007c0068169011e0154009842d0c5a05fc5b58025173200340b292470f461ea45bd8e570fae128409d8bd9008e161c0ca91290b364f544af80b5030a01444ab83dd05360a5c0a7820505cd04ee1a8865f0a9a2f8a012c06f057206b42b68b9916d60ae47c7818f00de454c0068165248e1e8c3d487a510d21f5c426802508c64ad40c98ab909ea12742c380a90ade4f545f1871d07ba166c2b34025826207c200fc07d00aa2f240b4808f00aa007c5cc813b16c22eec01280551b9605a4009818b16ee06542a887b10f4a491c32c815f022637420c5c4931b96161c24f842d0966122c5c184e303161e5209dc62d002601540478169003e2e6409d816716f627440d1416797c2015c5ef413b9732065c09d8a3916de2d645b481950aa21ec43fa90430cb2059a09dc49302762dfc5ee819917d21c34105819d813a02fe2cd80be832f2f8424984b306ae181430191530cb23bfc608401f82d2023c02a80130c5a065c00f8b611776066c012cdcd00ae0cea00fc197003e066c5bd82290a263ba40c7916306b2067401281a396de19545b6402580ee0094158419d82ca058c5ad419b892609a430184af0452136406a86c10911039e0ba8576803f065c03e80ad01ce007a0cbcb5d11022dcc7328b9c82ff062c0bf418996ca2f2c1a2813082ff22dc5b0401f803e2f7c098805702fd061605a81c705360f74172417f88c64b3c5e64169811e015400989fb02aa124c8328b6b16f600344e8416796e2394c5af415597be02bc5b5413b9cca2dea087c07716d503f624b84b7098e06bc2868fcf22e6030205fc6190335023e5d8805580aa02fc6dd808f0cbe36da05fc055011e1d0405580bf2406015427f825a817f0154401808f80aa004c07e810f00aa02fc009800d01fa023c4be813b09a64b64417884f255e160c083413b817e1c3424993e4821f10b4090410b82f21c34016846b0cee155c85285830b6a204205fc055001a03f4047801308d610b4087813b017e042c09040bf983e02fc602410f80aa003407e808f00fa004c0878c1b1b3e055409f858702fd0556006807d1b4a16740d28e7c821f015400680fd002618b48a984b300de055452281670e1a166c9118a5709b6139c0874167801a023c6dd8659184607440bf415580aa03f4009813b885a16740d28121817636ea087c4890d0a0b5207ec07d00aa18b407e810f1d2a25f474d8d8f0086035409f8ccb1aa20c540b182ff02f2253a087c00d030643d400e8dba81fb003403e8055002611ac07e810f184634846d28a491b76162c09082e3191206e49574121801a2b9c316823c821f124c02a80130c5a043c2578357098e180c73e859124463d8c77f410f80fa11ac09040fd8926003403e8055002611ac2c993ad1b1e05a407e8c2319aa369452481672706134c2a987030452486428940fd80fa0154009846b01fa048424f8593092611ac0878513031e3f9c3d8901d1841043e0878bee81fb015403e801308d606a407e81219836043e5248e7c81fb12dc006923507b20b0411f8460811f127c24e8db480ab023c24a867300a902763868a150b3618ac4a085530b5a055202ac01300aa023c4e28e9524be11ac07e812125d204fc03e809d021e373470a8e0719de058c1f593112695043e24a8e8f021d0486047925f0b36041e24a817923420f042ac40fda4be12dc2d240dd89661692047c055002600b4235862d011e003424980fd01ba01f4083882902420274957884d0f4a20b4219843509a616d412792471e8605945cf82fd19b10486006882900fa042c61a8a6b042e16d47ab410781ba03f40068107027606141b3812102fd061632c802d08d60614426825c830b1e944169247086a05942da8b9f1ba104ee006810b093e048624e8e2e820f03f408e80fd01ba454c7ab85b5042e311a06ec0fd001a11ac21680dd027e041c03e829308f2048470b8e090b0a0eaa090c46b052601f4088c6591c21041e06e81cd027d037600693c31a8e03f408380dd27862baa06ec00d01ba044208dc49f093a38ca088c10b093e12746a1410b88d631f42c1817e820f03f408e8c0b01bb01bc8a9800d1476069c06e40fd8926003423584b706ae03f4524858f01aa0e947b190e881fb093c00680e7a2a608f2047c055002611ac073810700fa023c07e8e07021630e2047c01300aa039c083846b011e313c716810b893a4f7a047c46b0c5a11ec02b808f0216085c9a5858718a216d4569885117fe) (q (ReplayFast.packedGroup 6 0x8840098065018e118c10782750caa32bc0d080730a06197c08d8cb0818f02d402880130262228c063411580fa014400782210026326207cc00f016a01440738221002631c2073c00f015e0082028c66300a101c60328c9080a301940078051007a09c2028c0651922004e05a84a10dce02d4007805100d201c400980211a3a01ae8d18475042a36c4896826b19a1004e038800f00a202d4035825f025621bc00780690262118c258845d0bca02bc8968fbd022a01cc31680f9023e083c12f803f0026197c09a8ea50a2a04e40738d0503fa38c209cc00f0b0e046c718412b801e01c412f805110de02d4007862d00a201c403580af0262118c07c8069225a047c2fa8d032346098471740f9801e01a4896820f04be00fc09c85f51a8e12c47de8073026a16bc22e8ea50a2a197c6a480e79d3e3a8c3be406b801e01c412f8051016a039c035886f001e01a40328475225a047c67181b700ca03e40fe8de880e30144038800f23460d7a081c0651b2d01c605a8103001e01d4569814b0cbe48a43d5878b0fc6224c01985f901fe0a8c038411b9d3e043e0d084fd0b5e4c641ba410380d60144007862d016a019407381030cbe37cc32a82551be1040e0db807d094201940078075029648a43d187a90f4a395c3eb884d00b62bf45808de91b7e03e40ca9129269605940e3805d08da0f841f288410649039e007862d00a201940348475041e197c6948df3209a408413b408f82de40840ab406b801e468c028c25b01ce003c05a825f00d6023c09880af027e118c03e800f1c0a06542c38d6300a23b0c8968ced023e0c32035c0e70c5a003c12f803f016a01f4250808f006604c4231928f1cca17e48518e0f0536197c7088e4700d62bca073c0b500fa01940738d511b223c3445140e7801e02d403e806500ea040c073813f0cbe375c702814b00662b4c9428d630bf21eac02e88930fc61e2c0384103816a01f4032841b015a025c32f8dd70702384456984bf0b2a26c2073c07d00ca02bc6eb40c780ca003c2f8822118ed02d607a86630c5a308400780b5007e097c32a830518a2093c2588069034204d423a8ea507f61cbc89685150ef902d6007862d01ce49cc032841b016a040c32a835f060a31442cd80c7049e302c12a8587052e285a063c0c7001d040e05a8c4681cf039c07ad2ed001d039e0328c2a81bb15b40bd81af0206056205ac00f25da084c007408f80ca0a62038c61503ce3cc4927820106921fac3054065a022003a02ac0552085010601e804080ab4d9443a401f893e0cf2009d1a3001f003c009866300fa007c706800d00fa007c0388e0e803f019400f800d00a901c6007865d0025019600f8bde80ab003ca248012803f007c3fe800f002601540328cad094203744a54065801e004c1658055001a0b0c00f84711fda2b541338963053a0b6a02ac065001e004c02a80b880cb003c00982cb003e00341b84055a6ae007e0078def001e004c006866c801f007c331800e803f01c402a8bde801f003c00f925f011d003e03e8055011e003c038818880ab01c402a80b501ce03d403280b8821705e44ba91a080cb12540278afb25b2134c16580950cc61994119853f00ca4fa48c184dd25321c6a07ac0f527b9039e02a80710172015405a80710cc62bec96c84d3136603d403e80e7187103d6029846b03ed039e57d92d909a626cc289818f13ca03763d88863189d02d602a866301690346274813d04b2078205cc2cb0cca023205ac07100aa0b2c0e940a182ea033c02485ff208217047bd93bb068501e620b820880e301c403e8bc900f20034050407980f225f432e801e814301c45f04079801a01c45f0865d001d01c60388055001a01f415a4071814201e402a802d08d602d403880b9086a16d437e800d0cca082c71c40b988d60034306882f15f6213c185934b195101c6050807100f201540c1910708d6003433290f519664d3c6c640b580e21bf402140a1885a0284038930f031a0a3438c812b0c4e1bcc30180b8814301c474d8055059601e4038866508d6003421680b51aba374412580a11c8a372c2da849d01cd02d606e805500f201c43329153005a1bf4006842d016a127425e831b01a208f408d40d18596003405092e91b02350c12582ff03ce058c09283e701a102d602a80790cca11ac00680f51b1a092c05a8e4481eb0154038802d08d6039c2da843510661f8c56a8eaf0295039e852810b09a64b64417884f255e160c0f540a18e1a124c34e91db2446180c050862701731ac42eb40a180de12cc8a980a1246a23148288a450172053c195823881bb12cc24980e680e301c403c811880e3015403e800d056a0154038805508d6355c05ac5b50dfa454c00686651eae175203cc65d00a901c632e846b1ece00b43d18e570f4e1e6c03883c510a501c60068cae808f0034717400f808e007c0478055002618b40078b6b00e201e403b8463173202d42588bd90b0e2f7c0bd8a131716058432f89570b362f8a05aca4d17c101e68a98071173201e423192b509fa059c5ef8f970e0e1fb4202821e80f300cc0988bdb093a0cc2038c4930506003404e8316801f007c0478055002618b427f819b001e480c038810f085a03741a8407180de4f2c05a400f8336163c03c8b6b0a2608a41ed86c10b1e13fc257807708c64b3482b8b3902f6) (ReplayFast.packedGroup 6 0x7460078b30839f003c56141cd801e38820e3c00f17a507060078dfe837b003c70d41b9801e38a20d4c00f1a75069e0078cf6834b003c6d641a3801e11ba0cec00f1b25066e0078dae8333003c56e4197801e2b6a0c6c00f15bd062e0078c3c8313003c70f4185801e34da0c1c00f179d05fe0078bbc82ef003c6f14169801e374a0b3c00f1bbd056e0078de682af003c6f04155801e33820a7c00f19e505160078cf88283003c5c3413f801e2ff209ec00f196904ee0078ccc8273003c70e4135801e2f52096c00f1c5504ae0078da8824f003c69f411d801e36aa08dc00f17a104660078e18822b003c69c4111801e3892087c00f164d040e0078e0081f3003c67540f5801e2f12079c00f1ad503360078dfc8197003c61940c7801e367205fc00f161902e60078e02816b003c5eb409d801e2e5a049c00f175d01f60078d6080e3003c6b9406b801e354a032c00f1af501760078ba480b7003c6884051801e304a027c00f1af1011e0078c1c8077003c61f401b801e29ba00cc00f193900560078c808027003c0108d1a801f0064009800d001e0054657803d1b7201f47078b4f0dfa124c23a8665003638e200cc65d00261bf40078019007a2b9403e8da108ea19646dd84930037488c065820a8033006400a801b1532004c37e86591962013c7ab870d017d006e32e800f003600f4023803b04b5011e0078177003719740098015001e006c9308c84803700545fa4019801e006401e8102803301c400ac00f00b6085400a800f00b601a40288475225a047c8d18019008e004c0068e2f04c2340a00cc00f00320b2c0108047003500660238013001a36e400984930032016c007801500d2014423a912d0282047c8d180470dfa003413f809d06ce38bc0fe8d0280b701f402380928033011c00a800f003201a423a8e630026003402d800e803301f40238013001a369400c813e80b70084690405180a20054007801305160192028c051008f017411d805b008e017403e8015001e3684034806a80bb004c00a805d0516003c032c03f26390176079805b8026005413f800f04be01f437e8493013a016c437811080b70174056805b00ee118c00986fd0926005413f809d001e011c03e811100d2468c896811f0cb234141308e3080bb004c00a827f0dfa0194249809d1d05016e009801504fe003c93086fd092602745ca4047808e016c02e823b1a39017602d813f002a003c0348475041e004c37e8e5315d5016e009800f0042005413f825f073601f401f8d770221011e0078047004200540098e9b1815011e00a80131d36003c01f825f04fe22d409f84cb20f5006600a8013001e097c13f803f20f63f4c00c821b064e4c8c108401580ba004c00680f50cca38e407a801500ba02e402d80c700261bf4007814b24521e8c72b80b52346011c0ca8d6324e200241678e4f0b6a082a05ac07d0199016e02e80b501ea019400980bb001a50d402d8e3881eb004c05c805d02590336009800d056a3692063c013001a01943368d9a8173031c05c8065002602d405d805d09261bf4006800f019a01a423a820f1c721c340ce8f56819b01f4009800d1c2e075c33440b580ba02d2063c05d002600340328df08173003c00992610232017602e80b90cba0054063814b273636c2063c00f0026498405c801502964e6c62340b980ba197403e8013001e468c12792610171011e0238012816b003c8d180b481730acc007408b8fea410a027c0130dfa007e249809c802b052c00a801f0942004c006833d1a8d007e00a8065001e01f4009800d003e01740278e0f011638e200fc01300ca00340a5801f1be102d603e809385b2004a02ec01f0295013e2ce800f0042004c006840f0526051402791a303ad005600a8013001e302c930830f0035005600a8013001e0084930811d0b42103c0a2804e80b705e408940518232004a027c065001e008400986fd001a3d5c20782771d66260200dc20d0025005600984930199004e009800f234602e400a401380260afa00ac0131b6e003c0278221002632b4027800f0442014403b84630036097c00a8013258601a48d1886f225a38b41358d0080a3006c4e480b48037004c6db801b001e004c07a401b801e013c1108013195a014400a84a11e861e8c72b805b0f521f5c4348161001e031c8d1809306fa013c0098b45168238b42c3819522520c3493881c700ba049c1de87bd104a006c732874f1c6a08b42b74093809e003c1108013195a004c6e6800f018e024c07ad3971a01024e00791a30942013c0b292470f46395c02d87a90fae1eac3f180330026003c03a814b168a2d0471682ff0b0e06546b7927101264f52063c04f0026003c11092c300ed024e049929e80a303d405a4015801e013c110801300a2031c03b80151a8a22540074015802600546a240e785fe00cc00180e9085e002c1a54015809e003c11080c700a201dc231801300ca052c826841b258a091410a8d012646118c0198dcd084a4a7417f898b0f561e9c2178014818f02d406380131a89031e7e4800e816b004c62740518026003c0108d1e809f004c0328dee8027198c05a80f900a2039c027800f0442004c08a8069018e468c23a820f225a047c0a08c611e8605843d487d7194a161c32f8655039632c465783dd021d031e007811500d202d402880e7009e)))) (q (q (ReplayFast.packedGroup 6 0x21c04587b0810f4bb40e3802d211207fa000c14b010e00040f48045263a00b40a5808703fe00040f4827d0121021e74d800480b70e9402d407187aa0562017c313208d001601d800180e2001401780010b1e036a038c0c5039900be9cb8005805e0752000c02f0002053c03880af015a021c274813300920012000c071000251440764001810e01c401380af005e04f49ae87b10f4a032400081a6819300bc942815509ca4ddc1094087815e00bc9aa80d11cca0552038c02f028202bc0388a951cca05fa038c0af0bfa0aac0178141030602b404e819523b244cc3d8805d0fea01c202dc0d521d100be01681fd005e021c08a402f9cca016c155802f01f605a2017c0c900b605fc0b0802f2346059c84a91d88193021c072811480b7016c06480cf082a046a067c0f100b600b4808813480b7033c3d887f5019200b404384e5212e03940f2904300b503961ce80cf805a42240fe40c9805a021c06281ff03523d0c3d18e57019242240e340c9835200b40ff82ab23b2397c8bb81bc818b00040574087805a07f415580af010e00040e640af805a07f2043c00d03fa021c2568f950f621e942ce80af02ae4a7454b81f0815f043427281f1212e05cc0a540a1805a37c2043c0870236023e8088156810f046c010808f08c6021a047c59d028e413451a87d50c5a023a040c021026901de0ff80a3038101ce0f580a3019501a61218184806747a400b8332805b00b49aa811500d201cc019802d0c5a01dc0f88165096a00b4246858f083a13948c1853f05fa3d8c7c084470b9e1aac040929b013e118c3d187a721be1e6c07a898901f101de2c7817b1ee501ce0168fd7007500ce019802d09da012c05681328067045408c803300d201cc0a0802721da4d72039c19509560584834811a80d34044016403380d200b40198471269200ea019c02d001a3f5c272848d202204fc0f080cb24f6078c0c581e900520494210935d0ae21ec423180830fba371421d80510b6a068411a81f0805b03240ab80e5015e02b401681170252033c006803309d205d48b1831d06de01cc2318077018a01247df80a1020a07c40e7818d05f605941f3932480e705d42ff831d26fe13a4258845900e6284c0c99139045206c41b0810082673dec0998cdc822f003408b80af019a07341bc811c82534e5c016411782ae02bc01680ad00ee4e5c0a940e5801a0732064c0d10059031656980c8815f00b4034ce95007500b60068157039a07540348117018a12d40168597015e039409b80cc805b15743188115005a163c09281611e86033478187a90a9a063c3eb8111038a1d840e14117818a04a401d40e588ce0de44518199032e104c3d2882d21be491c96b879701ca1aa2074c5b502c217e430a875704e500b623384a7005a04944c491ab0f321e5c0c8882d1cae20dc21a84331cbe49644ae85b7077503160ea80c5012e01a4016805301d2026c3d28379019a18b410a8119022a12ac076859d031e05bc42a81c903b6077c1e4846302920c82074c0e9022a02bc08e40e980a6045a062c0c50596087a062c1d500d2047408c803b13f61254029811526ba1ec40bc88bf01c2052a034c11b02ae07540748069018a008408a80cd1e861e8c72b8e5f053a0472062c0e9015a01dc03492c5015e045406680ad00ee4b140df858f096a3d0c3d18e570f5620749478033083e46e40c7889b0afe207c39981111cae46e40c78e5f00be0584316818903460dec0f8815d03e6031499b41bf819a017c08b4189890611fc72b816100be397c8dc8d6f0536063c32781bf1dae05640ae817b018a07c43c0826f03e606220dfc48308fe163c02f84a71cae20dc8dc8e5f031e0a6c10e41a386ae05ec3674129896a163c7b1812881c3079c2de8037083e1f7441686a3040203848dd41a182f606fa064c41b001e099c4b440698236055c0e68069083606840648ad31a65032603481a1015a01dc0ea80af022a12c423a92f50bba2b4c2228f4302c21eac1e888930fc61e2c26a84d702964e142fc81e703da493c30a86dd03ee03240d141a580e6166c74f931907e9068608d80e9a5da00ea034c22d0456046c0348177033a468c12b816680d301a401091a30352069c0d281bd1e8612ac0ca8a6680d3468c10f81a100d211d4896850f023e13f4258803f246616bc8d1803305d22b8409d8013025605847a18d6f032a1e9c3d48009000e1f0c3eb8227226e03a40e1837f03e108b6115811b007e08b48d081e8845b468c10f811c845722d408d42278e0e229210fc6610155086e5698156842f008404940df86ae037c16b42158076045e6b78118816713c42468116812318c41324071812211f48b14005904601c2000c4ad0556360c0028001016503c6078814a8427081404f41c9804e4012046cf070119009684d802482531d8c0e4406d825201b2046c2cb011904262468108816f123405b420f895a083a073c1732202039a018c0310549084624a83150d5e1ad49f2420f85560822106c24b2199034e17f80d30401082673a9042816b410c03540898cb602d2007c00f011102060078080814b003c0524207801e18da102c00f13d107fe0078e2683fb003c71141f7801e2c920f8c00f1b9107ae0078c4283d3003c62041e5801e34f20f1c00f16cd07860078c0883bb003c62241d5801e33d20e9c00f1665) (ReplayFast.packedGroup 6 0x640004039822a00ec01c8042806b000401a805700a6040a021c001085a007c316803d039a00fc09884b90572118c0a980431f2e13640d24045822a00fe000803f0399004e01d801f052a055c2cd8045022a004c0e6800100de18b402b813103fa118c0d68320808b0a540ab801f008a07840d4805300cd0116000859b00aa007c01e811b007601140d3805301f101562748896808b24fc066401f8002166c316803d02362a5c0088493003e488c386820b022607c47d3827f09a613942da861902be055c1e88357008a078402884b30011014e000803d0746046a021c001065a0ce40d580c28063000419b88a1006241c2020c16d006a00fe02b81fc8073000402380a30b8e074201bc0470146074201ac077000100ce1578000802f057400b93a88063181c2f640218066000200ec7390366007200dc01b0041009625b80008023008c1be802500460df40bc8031235200448d0403180024ba4011837d006a3a540bc910703024bb4164815727ce00c47e3403581fa0002018c521001a0df4089851d0a3e142c0528417256a00c4162929102b100c60188035144228945138a230e86191201ac38b145a28c44de8645017a038c38f814480630bbc17c8644805f12dc263402392fa07c200ec3d90181006e01e800080271b54205400b801607c408d8001002622f4110802e8027008c08d800100c600f400e800b03e2004c25b81af0ada006c0188157044200d47dd8581152e14742ca854505ed00d60d784b700c64ea42c04031807a12dc0318ecf0b024ea47dd401b8a42143c41840138236000400d803b0062008c08d800b03e200d4009817b0226010c0294013800200f40cd801300d500d6808811a8063046c000801b0236002c0f8801d09b60a2420a800109c205ec54b81130b1e02ec097932103a645e2011c11b0002003400dc221011d002e08d800b000200740208035007200fc00084e1006e118c7f681570062006c23184930002007465c84b3004647f41ab4031806a00dc2318fed02ae00c40b2801d09a60f442da800109c2015432d820b0221015600e8001001a00dc27384db08c63fb40ab849309c2074487483570966075a01bc01d006e00e400e84d3007605949c14047a2a602fa020c221006d00e6000801d150600da01ad2ed003a0df40288165006a00de2728156806b0144000803d00d60074269822107a200342da804f006e1c3403f4031800200f408e400b82364bb4005402f8082055a005c00b02ca058c0f19397027d002e08d8001007a4e5c80881570442003400582ff028a04fc84f813a801707d41be828f0016007427385488017078c09a909f012500260928009063e002c0b990bb0f4e001c3e180308017049417f8039019607a4354800d0f3207ac04187dd01463934023800b049607ea004c46701ce032a001c2ff02c600d41258125005e000c0fd87c500121e7403d402f824a1f843f187c50f3e39340038202803b4044000801d005d01160ba813e805f00bc0228001007a40440ce822124460482022c001202200f4017819d0442124c0c6862d096e488c02d8356805f0004022803d005e00540964053817604b2022c02f0cb60442021c5fd053e196c03280ff02b500de84f865b00c900be8088001007a488c1108de502ed0076006822102ad00660d78118802b007400681cd0cc20472000c0010031004e9bb88bd008e004c3c587ab09ca4a140ce4013800222f402381e70bfa0054031801326ee134c54b837d274603741b791630276142c01784e5033900be0008161002a065c20f83d127063d0c2dc85bf08c61e8c3d692b5018e066409581e715824e8c3438223055203da014c1a701f200340518144800b061402b8138800300140008657015d001600280290231001608e8005139200dc0578001005e194c032402f805e017c10780ae806f00144e4814b008600140dd8f1b006e0752021c005000216d480b821a806f07c402a80ae805f0334002862d008500a60148e95000900b692f8106805300149768005005e0114014809d032a12540bc88bf00ba00b48998134805307540148005092a00bc000802d00a600dc0f2935d0f6205e445f80e1009d00de01b802f022900de000805303aa00a4002812526ba1ec43da80830fba1f5c01b81f1261e06ec03c80e100c901e63298000806f06540ea8029006e10b400284950002058c0e2858302f23f8c45f84d30436034c0a54045800a4684000802d008a04d432b8092808b0014022802f03aa00a401b802d00a601e40cd81e5009e0494106935c80f3014c00280450956042c0c780b10f621fd405a8657000100a60148005000200b47eb8de4805300140148fd7054d00a60ea802900a6001424a802f1e7615c42319349014205e445f820f00f900be017808100f20004306855d005a0232040c9fb000901e66dd8001005a194c0cd402f8aba00143a080010c1a27ec0554001800a00040438079005e1fec0f8402f80f21a84016802f0336020474a80530056092c0f3814505fe07ec3ed8e571d0e396a017c0790d4202b42568207005e085c0298208805f01e47e4849701de00bc0444079822a05e4350802d03ea06dc4be81f11d2a0844048819b028a044c1f382ff00f1024605681b712fa00b416182070226105c052897e81170d04197814d03f1021e016800103fe)) (q (ReplayFast.packedGroup 5 0x2009c001000a0252004c0050239001e2598000800b00dc01d8001007207c4009803d0236009c0028007022a059404c87a90fae0024000818f022202a400c400980020014006801702ae00f415c8f8f0081001e5aa8000800b000401c91a50002001401e811b004e005c01b803903e2055c102801f02a605b401a813100520264886893f0012049485d87a70b6a03cc003879b0f8609fc1568224803f00dc02280550002007c00b81af0175007e0098110800b000401b862d26fe067c0188005005a007c2598042800b00049bf819f006206bc0c7803d0236009c01b803903e218b401f84b30086001408a81651ca202a2021c49301bd00fe0008175002e4dfc0cf803903e200f423c815302da05944a94017a6aa00e400b81ef0086045401b80530075005e0008043091a00dc01c81f1002600f408d860d001a0e1c0b6802d007e00a41f58205024a48dc3d487d70396070c2c18589031e13942a98069002e41e2021c001006e00e4009803d2046010c08881150236075401d800103e2058c09283eb001a48dc3d487d70386063c0ec8f8e8087004c0888001096600e4246806f008606b419a8013057215b41ab86090e7618b48a98e43204600dc0f8864b230e0dcc128804d1cd6439481c80eb052e1f0411781b502be054201bc00125d2004401c85a504c612cc01b802c8073497c01c803a80ab2314000403f80e6000201cc00100722d540008039001a00f401f811500ae0a8402a4057807e00e40068053800200f408d80270026044406681cd03aa0164029809b217604940ab87ab0f52118c27288930fae03a494d405582ae01060a98131039900fe00092fd0073000401c819f008200fc08a4043800212cc8c38373247a01347a84041800200e40cf817b0082004c948803d09262a5c38c937701d6139428e851f02ae4ad41a282bd005900e6000803d20fa010c24384b3007205b402a860d05064ddc280802909ca16d40b0815702a6443202ac00102da00fe04b803e808700040bd8fcc8083000400984b7035e163c038857e802f00040d783d5002e3aea01cc001021e01b201bd3fd039900b60008013005a04b200fc0010026049c00f812c806300dc000402d814602e200fc0570371001600080050379004e000859b005a004c0cf816f2091004e000859b007a00e40ab84e50212022c01d80010072055c009870b0e0218b400f847109b20dcc8de8964803f000400f8041000200f408d80270072055c2cd8f7302be1234009870b0e22007c31684b9006248f419a85f31f56251406b84f502ba027c3d587a3112620dc06686f10086128c92481cd08c618542da80b68087) (q (ReplayFast.packedGroup 4 0x49481987a90fae072c0e185830b12063c09c8013003e000200ec65b0011006e00481dd0cb607aa008c00f022200840a1400f8006166c54b4003804a0074004800b03e200442cd8f7d09a613940ab862d041616d4042800f0006006c0284025804a167408a4025804a124c7d38114804b1c3400ec01502210006012800080373a6c10c4013804a15fa003c0070289003e09f8007801e03340078029000e004c0ba831d0085004e009902302ad003e0048027003a124427685df08c600b40c38715003604540058059001e1e6434d400f803604540058075001e009c00e84911ffa16d4025805908421f740a5802b153a1e22016c02702e20072013c1570026004400ec03b0012007400d81150016036401381571e8a118c016824b0c6a05ac0f8402d803a052a013c00b004e1084009846700c242dc006804f094a00bc3d187a7106e1e6c417895d24921aa482785fb0b46048c34f802c805f3d9c005402d90be088c053401d803a003400980b302ad007600e8157250a006c00e8157022a002c02480270f4e1e6c41786a9209e047c2698f7a803b444400481fd0cae073200dd0f7152a055c00d811b0012004c0be814b216e00ea002c0050065000600e80008053011c000401f805e000200cc005015500560028014801f00140074017a8ae) (ReplayFast.packedGroup 1 0x2a00040888019002e0012000c00f0222003400480010cb6001a000c00306fa008c006800f0022006c0048493003a079400583ed02c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34586 : (runProg 6 (evenMask 217) (s34586,get4 s34586 0) p34586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h56 h72 h77 h85 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u110 (R u101 (R u77 Z2311 77) 101) 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z908 u22 22),(R Z5443 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1645,Z6914,Z1645,Z1645⟩,⟨(R u101 Z2729 101),(R Z7774 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z166 u8 8),Z3782,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1135,Z6091,Z1135,Z1135⟩,⟨(R u101 Z1890 101),(R Z7110 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z508,Z4412,Z508,Z508⟩,⟨Z1329,(R (R Z6555 u52 52) u116 116),Z1329,Z1329⟩,⟨(R u108 Z2203 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u110 Z3187 110)⟩,⟨⟨Z711,(R (R Z4816 u8 8) u72 72),Z711,Z711⟩,⟨Z1504,Z6749,Z1504,Z1504⟩,⟨(R Z2434 u109 109),Z7559,(R Z2434 u109 109),(R Z2434 u109 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z5598,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6978 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2798,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z290,Z3839,Z290,Z290⟩,⟨Z1158,Z6185,Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R Z7150 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z567,Z4588,Z567,Z567⟩,⟨(R u27 Z1371 27),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2262 108),Z7432,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3233⟩,⟨⟨(R u77 Z753 77),(R (R Z4861 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1535,Z6796,Z1535,Z1535⟩,⟨(R u108 Z2480 108),(R (R Z7656 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z982 91),Z5982,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,(R Z7013 u104 104),Z1762,Z1762⟩,Z2845⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3879,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1196 u85 85),(R Z6317 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7210,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1392 91),(R (R Z6689 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2366 110),(R (R Z7479 u52 52) u116 116),(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3264⟩,⟨⟨Z796,Z5062,Z796,Z796⟩,⟨(R u27 Z1564 27),Z6845,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),Z7695,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3413⟩⟩,⟨⟨⟨Z113,Z3719,Z113,Z113⟩,⟨Z1029,Z6028,Z1029,Z1029⟩,⟨Z1817,(R (R Z7049 u52 52) u116 116),Z1817,Z1817⟩,(R u56 Z2874 56)⟩,⟨⟨Z469,(R (R Z4024 u8 8) u72 72),Z469,Z469⟩,⟨(R Z1249 u120 120),(R (R Z6478 u52 52) u116 116),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u110 Z2148 110),(R Z7249 u104 104),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u57 Z3124 57)⟩,⟨⟨Z682,(R (R (R Z4784 u8 8) u22 22) u72 72),Z682,Z682⟩,⟨(R u91 Z1424 91),Z6720,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,(R Z7523 u104 104),Z2385,Z2385⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z828 u72 72),Z5155,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1609,(R (R Z6879 u52 52) u116 116),Z1609,Z1609⟩,⟨Z2613,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2613,Z2613⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z918,(R Z5462 u22 22),Z918,Z918⟩,⟨Z1649,(R Z6938 u104 104),Z1649,Z1649⟩,⟨(R u101 Z2740 101),Z7789,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z187,Z3787,Z187,Z187⟩,⟨Z1139,Z6130,Z1139,Z1139⟩,⟨(R u101 Z1899 101),Z7116,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z515 27),Z4460,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1350,Z6564,Z1350,Z1350⟩,⟨Z2222,Z7291,Z2222,Z2222⟩,Z3195⟩,⟨⟨(R u110 Z715 110),(R (R Z4831 u8 8) u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1513,Z6759,Z1513,Z1513⟩,⟨Z2445,Z7564,Z2445,Z2445⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z938 27),Z5611,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6993 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2802 u120 120),(R Z7816 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3858,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u21 Z1163 21),(R Z6203 u104 104),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1972 37),Z7165,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z579,Z4644,Z579,Z579⟩,⟨(R u91 Z1379 91),(R Z6617 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),(R (R Z7449 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3240⟩,⟨⟨Z759,(R (R Z4866 u8 8) u72 72),Z759,Z759⟩,⟨Z1542,Z6803,Z1542,Z1542⟩,⟨Z2511,(R Z7662 u104 104),Z2511,Z2511⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,Z5996,Z995,Z995⟩,⟨Z1786,Z7028,Z1786,Z1786⟩,(R Z2853 u120 120)⟩,⟨⟨(R u1 Z415 1),(R (R Z3976 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1200 u85 85),(R (R Z6335 u52 52) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2076 57),Z7228,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u108 Z610 108),(R (R Z4752 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1396 27),(R (R Z6693 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2370 110),(R (R Z7485 u52 52) u116 116),(R u110 Z2370 110),(R u110 Z2370 110)⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z802 u8 8),(R Z5099 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6852 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,(R (R (R Z7708 u52 52) u104 104) u116 116),Z2584,Z2584⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1039 u116 116),Z6066,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1825,Z7068,Z1825,Z1825⟩,(R u57 Z2918 57)⟩,⟨⟨Z480,(R (R Z4044 u8 8) u72 72),Z480,Z480⟩,⟨(R (R Z1253 u72 72) u120 120),Z6498,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z7256,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z698 77),(R (R Z4793 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1428 91),Z6726,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z7530,Z2392,Z2392⟩,Z3296⟩,⟨⟨(R u1 Z840 1),(R Z5317 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1621,Z6883,Z1621,Z1621⟩,⟨(R Z2641 u116 116),(R (R Z7759 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5468 u22 22),Z924,Z924⟩,⟨Z1653,Z6949,Z1653,Z1653⟩,⟨Z2758,(R (R Z7793 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z191,Z3813,Z191,Z191⟩,⟨(R Z1143 u85 85),Z6151,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z7133 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z531 27),Z4512,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,Z6584,Z1356,Z1356⟩,⟨(R u108 Z2254 108),(R Z7403 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u110 Z3200 110)⟩,⟨⟨Z729,(R (R Z4839 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1524 u22 22),Z6763,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 Z2464 110),Z7643,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z964 91),Z5752,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1733 u38 38),Z7000,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2806,(R (R Z7845 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3862,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,(R (R Z6220 u52 52) u116 116),Z1180,Z1180⟩,⟨(R u101 Z1996 101),(R (R Z7169 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z593,Z4668,Z593,Z593⟩,⟨(R u91 Z1383 91),(R Z6624 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2270 108),(R (R Z7457 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3247⟩,⟨⟨Z768,(R (R Z4883 u8 8) u72 72),Z768,Z768⟩,⟨Z1546,(R (R Z6825 u52 52) u116 116),Z1546,Z1546⟩,⟨(R u121 Z2525 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3384⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨(R Z1011 u52 52),Z6010,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1791,(R (R Z7032 u52 52) u116 116),Z1791,Z1791⟩,(R Z2857 u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 Z1210 56),(R (R Z6385 u52 52) u116 116),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2112 u109 109),(R (R Z7234 u52 52) u116 116),(R Z2112 u109 109),(R Z2112 u109 109)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u77 Z647 77),(R (R Z4757 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1400 27),(R (R Z6697 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2375 110),Z7503,(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3274⟩,⟨⟨Z813,Z5117,Z813,Z813⟩,⟨(R u91 Z1590 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u116 116),(R (R Z7729 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6082,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u108 Z1846 108),(R (R Z7078 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6520 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2161 110),Z7263,(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3158⟩,⟨⟨(R u77 Z702 77),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u21 Z1449 21),Z6730,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2414,Z7536,Z2414,Z2414⟩,Z3303⟩,⟨⟨(R u65 Z866 65),Z5379,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,(R Z6893 u104 104),Z1631,Z1631⟩,⟨Z2646,(R (R Z7764 u52 52) u116 116),Z2646,Z2646⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z5506 u22 22),Z929,Z929⟩,⟨Z1657,Z6956,Z1657,Z1657⟩,⟨Z2786,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3828,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1147,(R (R Z6156 u52 52) u116 116),Z1147,Z1147⟩,⟨Z1958,(R (R Z7141 u52 52) u116 116),Z1958,Z1958⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z555 91),Z4548,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1364 27),Z6590,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2258 108),Z7425,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u110 Z3204 110)⟩,⟨⟨Z744,(R (R Z4853 u8 8) u72 72),Z744,Z744⟩,⟨Z1530,(R (R Z6789 u52 52) u116 116),Z1530,Z1530⟩,⟨Z2471,Z7649,Z2471,Z2471⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z973 91),Z5956,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1752,Z7006,Z1752,Z1752⟩,⟨(R u56 Z2815 56),(R (R Z7851 u52 52) u116 116),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,⟨Z1184,Z6229,Z1184,Z1184⟩,⟨(R u101 Z2000 101),Z7199,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 Z600 108),Z4704,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),(R (R Z6675 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3259⟩,⟨⟨Z778,(R (R Z4902 u8 8) u72 72),Z778,Z778⟩,⟨Z1552,(R (R Z6835 u52 52) u116 116),Z1552,Z1552⟩,⟨Z2551,(R (R Z7683 u52 52) u116 116),Z2551,Z2551⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z6020,Z1018,Z1018⟩,⟨Z1812,Z7039,Z1812,Z1812⟩,(R u56 Z2867 56)⟩,⟨⟨Z459,(R (R Z4008 u8 8) u72 72),Z459,Z459⟩,⟨Z1229,Z6449,Z1229,Z1229⟩,⟨(R (R Z2140 u44 44) u46 46),Z7239,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3105⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R Z4765 u8 8) u72 72),(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u27 Z1404 27),Z6713,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 (R Z2379 u109 109) 110),Z7510,(R u110 (R Z2379 u109 109) 110),(R u110 (R Z2379 u109 109) 110)⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z824 u72 72),Z5141,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z7738,Z2592,Z2592⟩,Z3475⟩⟩,⟨⟨⟨Z161,Z3774,Z161,Z161⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6087 u52 52) u116 116),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7085,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2931 121)⟩,⟨⟨Z499,Z4312,Z499,Z499⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6550,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),(R Z7270 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3179 u46 46)⟩,⟨⟨(R u110 (R u77 Z706 77) 110),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u110 (R u77 Z706 77) 110),(R u110 (R u77 Z706 77) 110)⟩,⟨(R u77 Z1483 77),(R Z6740 u104 104),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R Z2429 u109 109),(R Z7544 u104 104),(R Z2429 u109 109),(R Z2429 u109 109)⟩,Z3313⟩,⟨⟨Z898,(R Z5436 u22 22),Z898,Z898⟩,⟨Z1640,Z6899,Z1640,Z1640⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7768,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z909 u22 22),(R Z5452 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1646,Z6915,Z1646,Z1646⟩,⟨(R u101 Z2732 101),(R Z7775 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3783,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1136,Z6094,Z1136,Z1136⟩,⟨(R u101 Z1892 101),Z7113,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨Z1330,(R (R Z6556 u52 52) u116 116),Z1330,Z1330⟩,⟨(R u108 Z2205 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u110 Z712 110),(R (R Z4826 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1506,Z6753,Z1506,Z1506⟩,⟨Z2435,(R (R Z7561 u52 52) u116 116),Z2435,Z2435⟩,Z3319⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z934,Z5605,Z934,Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6980,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2799,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2799,Z2799⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3840,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1160 21),Z6194,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),(R Z7151 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z570,Z4596,Z570,Z570⟩,⟨(R u27 Z1376 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2263 108),(R (R Z7440 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3234⟩,⟨⟨(R u77 Z754 77),(R (R Z4862 u8 8) u72 72),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1537,Z6797,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z7657,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z5988,Z985,Z985⟩,⟨Z1763,(R Z7014 u104 104),Z1763,Z1763⟩,Z2847⟩,⟨⟨(R Z352 u69 69),Z3880,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1197 u85 85),(R Z6320 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z7211 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z607 108),(R (R Z4737 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1393 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2367 110),Z7481,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3265⟩,⟨⟨(R Z798 u8 8),Z5078,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),Z6847,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,(R (R Z7701 u52 52) u116 116),Z2573,Z2573⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,Z6030,Z1032,Z1032⟩,⟨Z1818,Z7050,Z1818,Z1818⟩,(R u56 Z2875 56)⟩,⟨⟨Z471,(R (R Z4028 u8 8) u72 72),Z471,Z471⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6479 u52 52) u116 116),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u110 Z2150 110),(R (R Z7253 u52 52) u116 116),(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u121 Z3132 121)⟩,⟨⟨Z683,(R (R Z4785 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1425 91),Z6721,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,(R (R Z7527 u52 52) u116 116),Z2386,Z2386⟩,Z3291⟩,⟨⟨(R Z829 u72 72),Z5158,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1610,(R (R Z6880 u52 52) u116 116),Z1610,Z1610⟩,⟨(R Z2616 u52 52),(R Z7745 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z920,(R Z5463 u22 22),Z920,Z920⟩,⟨Z1650,(R (R Z6942 u52 52) u116 116),Z1650,Z1650⟩,⟨(R Z2748 u85 85),Z7790,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z188 u72 72),Z3789,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1140,Z6134,Z1140,Z1140⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R Z7124 u52 52) u116 116),(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z518 27),Z4464,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1353,(R Z6570 u104 104),Z1353,Z1353⟩,⟨(R u108 Z2250 108),Z7292,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u110 Z716 110),(R (R Z4832 u8 8) u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1519,(R (R Z6760 u52 52) u116 116),Z1519,Z1519⟩,⟨Z2455,Z7565,Z2455,Z2455⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z5711,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6997 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2803 u120 120),(R Z7817 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1164 21),(R Z6204 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),Z7166,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z582,Z4648,Z582,Z582⟩,⟨(R u91 Z1380 91),(R Z6618 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),Z7451,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3241⟩,⟨⟨(R u77 Z761 77),(R (R Z4867 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1543,Z6804,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R Z5997 u104 104),Z1001,Z1001⟩,⟨Z1787,Z7029,Z1787,Z1787⟩,(R Z2854 u120 120)⟩,⟨⟨(R Z429 u13 13),(R (R Z3980 u8 8) u72 72),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1201,(R (R Z6336 u52 52) u116 116),Z1201,Z1201⟩,⟨(R u57 Z2080 57),Z7229,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),(R (R Z6694 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2371 110),Z7487,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3270⟩,⟨⟨(R Z803 u8 8),(R Z5101 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z6853,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,(R (R Z7723 u52 52) u116 116),Z2585,Z2585⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u116 116),Z6068,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1831,Z7070,Z1831,Z1831⟩,(R u57 Z2921 57)⟩,⟨⟨Z481,(R (R Z4048 u8 8) u72 72),Z481,Z481⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6517 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),(R Z7257 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z699 77),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1429 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,(R Z7531 u104 104),Z2395,Z2395⟩,Z3297⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5342,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1622,Z6886,Z1622,Z1622⟩,⟨(R Z2642 u116 116),Z7760,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z5470 u22 22),Z925,Z925⟩,⟨Z1654,(R Z6951 u104 104),Z1654,Z1654⟩,⟨(R u56 Z2764 56),Z7794,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3816,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z6153 u52 52) u116 116),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7134,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z544 91),Z4520,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,(R (R Z6585 u52 52) u116 116),Z1357,Z1357⟩,⟨(R u108 Z2255 108),(R (R Z7407 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z732,(R (R Z4847 u8 8) u72 72),Z732,Z732⟩,⟨(R Z1525 u22 22),Z6779,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 Z2465 110),(R Z7644 u104 104),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z967 91),Z5776,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u38 38),(R Z7001 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2807 56),Z7848,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3863,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,Z6224,Z1181,Z1181⟩,⟨(R u101 Z1997 101),Z7172,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z595 108),Z4672,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1384 91),(R Z6628 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),Z7458,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3251⟩,⟨⟨Z770,(R (R Z4884 u8 8) u72 72),Z770,Z770⟩,⟨Z1548,Z6826,Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z7679,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1012 u52 52),(R (R Z6014 u52 52) u116 116),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1796,(R (R Z7033 u52 52) u116 116),Z1796,Z1796⟩,(R u56 Z2861 56)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R (R Z3996 u8 8) u72 72),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u56 Z1219 56),(R (R Z6386 u52 52) u116 116),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2117,Z7235,Z2117,Z2117⟩,(R u108 Z3094 108)⟩,⟨⟨(R u77 Z656 77),(R (R Z4758 u8 8) u72 72),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u27 Z1401 27),(R (R Z6698 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R Z2376 u109 109) 110),(R Z7504 u104 104),(R u110 (R Z2376 u109 109) 110),(R u110 (R Z2376 u109 109) 110)⟩,(R u56 Z3275 56)⟩,⟨⟨Z815,Z5120,Z815,Z815⟩,⟨(R u91 Z1591 91),(R Z6860 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u116 116),(R Z7733 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z6084,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1848,Z7079,Z1848,Z1848⟩,(R u57 Z2927 57)⟩,⟨⟨Z485,Z4252,Z485,Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6534,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2162 110),(R Z7267 u104 104),(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3167⟩,⟨⟨(R u77 Z703 77),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u21 Z1456 21),Z6733,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2418,(R Z7541 u104 104),Z2418,Z2418⟩,Z3306⟩,⟨⟨(R Z878 u85 85),(R Z5431 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1634,Z6896,Z1634,Z1634⟩,⟨Z2700,(R (R Z7765 u52 52) u116 116),Z2700,Z2700⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R Z5507 u22 22),Z930,Z930⟩,⟨Z1658,Z6973,Z1658,Z1658⟩,⟨Z2788,(R Z7809 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3830,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1148,Z6162,Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R Z7147 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z557 91),Z4564,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1367 27),Z6594,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2259 108),(R Z7426 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3206⟩,⟨⟨(R Z747 u13 13),(R (R Z4856 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1531,Z6790,Z1531,Z1531⟩,⟨(R u110 (R u108 Z2473 108) 110),Z7650,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),Z5958,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,Z7007,Z1759,Z1759⟩,Z2819⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3874,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1193,Z6305,Z1193,Z1193⟩,⟨(R Z2009 u104 104),Z7200,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z602,Z4708,Z602,Z602⟩,⟨(R u91 Z1389 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2287 37),(R Z7465 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3260⟩,⟨⟨Z783,(R Z4956 u22 22),Z783,Z783⟩,⟨(R u27 Z1554 27),Z6837,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,(R (R Z7684 u52 52) u116 116),Z2558,Z2558⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1021,Z6022,Z1021,Z1021⟩,⟨Z1813,Z7041,Z1813,Z1813⟩,(R u56 Z2868 56)⟩,⟨⟨Z460,(R (R Z4012 u8 8) u72 72),Z460,Z460⟩,⟨Z1232,(R Z6461 u104 104),Z1232,Z1232⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z7244 u52 52) u116 116),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R Z4766 u8 8) u72 72),(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u91 Z1421 91),Z6714,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R Z2380 u109 109) 110),(R (R Z7518 u52 52) u116 116),(R u110 (R Z2380 u109 109) 110),(R u110 (R Z2380 u109 109) 110)⟩,(R u56 Z3281 56)⟩,⟨⟨(R Z825 u72 72),Z5145,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),Z6875,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u116 116),Z7739,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3488⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3775,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1132,(R (R Z6088 u52 52) u116 116),Z1132,Z1132⟩,⟨(R u37 Z1880 37),Z7090,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z501,(R Z4348 u22 22),Z501,Z501⟩,⟨Z1307,Z6552,Z1307,Z1307⟩,⟨(R u108 Z2197 108),(R Z7271 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3180⟩,⟨⟨(R u110 (R u77 Z707 77) 110),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u110 (R u77 Z707 77) 110),(R u110 (R u77 Z707 77) 110)⟩,⟨(R Z1495 u85 85),(R (R Z6744 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2430 u109 109),(R Z7545 u104 104),(R Z2430 u109 109),(R Z2430 u109 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z904 u22 22),(R Z5437 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1641,Z6900,Z1641,Z1641⟩,⟨(R u37 Z2714 37),(R Z7771 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,(R Z5453 u22 22),Z910,Z910⟩,⟨Z1647,Z6934,Z1647,Z1647⟩,⟨(R u101 Z2734 101),(R (R Z7787 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z176,Z3784,Z176,Z176⟩,⟨Z1137,Z6098,Z1137,Z1137⟩,⟨(R u101 Z1894 101),(R (R Z7114 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z510,Z4424,Z510,Z510⟩,⟨Z1344,Z6560,Z1344,Z1344⟩,⟨Z2207,(R (R Z7289 u52 52) u116 116),Z2207,Z2207⟩,Z3193⟩,⟨⟨(R u110 Z713 110),(R (R Z4827 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1507,Z6755,Z1507,Z1507⟩,⟨Z2443,(R (R Z7562 u52 52) u116 116),Z2443,Z2443⟩,Z3321⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z935,Z5606,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6988 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2800 u120 120),(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3841,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u21 Z1161 21),Z6198,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1970 37),(R (R Z7163 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z576,Z4616,Z576,Z576⟩,⟨(R u27 Z1377 27),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),Z7442,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3236⟩,⟨⟨Z755,(R (R Z4863 u8 8) u72 72),Z755,Z755⟩,⟨Z1538,(R Z6798 u104 104),Z1538,Z1538⟩,⟨(R u57 Z2493 57),Z7658,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5990,Z989,Z989⟩,⟨Z1765,(R Z7015 u104 104),Z1765,Z1765⟩,Z2850⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R Z1198 u85 85),(R (R Z6333 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2070 57),Z7212,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z608,(R (R Z4741 u8 8) u72 72),Z608,Z608⟩,⟨Z1394,(R (R Z6691 u52 52) u116 116),Z1394,Z1394⟩,⟨(R u110 Z2368 110),(R (R Z7483 u52 52) u116 116),(R u110 Z2368 110),(R u110 Z2368 110)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z799 u8 8),(R Z5092 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),(R Z6848 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,Z7702,Z2574,Z2574⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u116 116),Z6034,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1819,Z7051,Z1819,Z1819⟩,(R u56 Z2879 56)⟩,⟨⟨Z472,(R (R Z4032 u8 8) u72 72),Z472,Z472⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6480 u52 52) u116 116),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7254,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u121 Z3136 121)⟩,⟨⟨Z685,(R (R Z4788 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1426 91),Z6722,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z7528,Z2388,Z2388⟩,Z3293⟩,⟨⟨Z830,Z5172,Z830,Z830⟩,⟨Z1618,Z6881,Z1618,Z1618⟩,⟨Z2632,(R Z7746 u104 104),Z2632,Z2632⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,(R Z5464 u22 22),Z921,Z921⟩,⟨Z1651,Z6944,Z1651,Z1651⟩,⟨Z2753,(R (R Z7791 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R Z189 u72 72),Z3791,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1141,Z6136,Z1141,Z1141⟩,⟨(R u110 (R u101 Z1936 101) 110),Z7126,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z522 27),Z4468,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1354,(R Z6572 u104 104),Z1354,Z1354⟩,⟨(R u108 Z2252 108),Z7399,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u110 Z717 110),(R (R Z4836 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1521 u22 22),Z6761,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2456 u44 44) u46 46),Z7566,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z945 27),Z5715,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,Z6998,Z1712,Z1712⟩,⟨Z2804,(R (R Z7843 u52 52) u116 116),Z2804,Z2804⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1167,Z6214,Z1167,Z1167⟩,⟨(R u37 Z1974 37),(R (R Z7167 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z588 u44 44),Z4652,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),(R Z6619 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),Z7452,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3245⟩,⟨⟨(R u77 Z764 77),(R (R Z4869 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1544,Z6819,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R Z7664 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,(R Z5999 u104 104),Z1003,Z1003⟩,⟨Z1788,Z7030,Z1788,Z1788⟩,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z3984 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z6345,Z1206,Z1206⟩,⟨(R u121 Z2093 121),(R Z7230 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z612,(R (R Z4754 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1398 27),(R (R Z6695 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2372 110),Z7488,(R u110 Z2372 110),(R u110 Z2372 110)⟩,(R u56 Z3272 56)⟩,⟨⟨Z806,Z5104,Z806,Z806⟩,⟨(R u91 Z1585 91),Z6854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,(R (R Z7727 u52 52) u116 116),Z2586,Z2586⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3750,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u116 116),(R Z6070 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7071,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2923 57)⟩,⟨⟨Z482,Z4080,Z482,Z482⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6518 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2158 108),(R (R Z7261 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u77 Z700 77),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u91 Z1430 91),Z6728,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z7534,Z2401,Z2401⟩,Z3300⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5353,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1626,Z6887,Z1626,Z1626⟩,⟨(R Z2644 u116 116),Z7761,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5472 u22 22),Z926,Z926⟩,⟨Z1655,Z6954,Z1655,Z1655⟩,⟨(R (R Z2778 u22 22) u38 38),Z7795,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z193 u72 72),Z3817,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z6154 u52 52) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7135,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z548 91),Z4524,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1358,(R (R Z6586 u52 52) u116 116),Z1358,Z1358⟩,⟨(R u108 Z2256 108),Z7409,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3202⟩,⟨⟨Z733,(R (R Z4849 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1526 u22 22),Z6782,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u108 Z2467 108),Z7647,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3347⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z5872,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u38 38),Z7004,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2811 56),(R (R Z7849 u52 52) u116 116),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3866,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,Z6225,Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R Z7194 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z596,Z4688,Z596,Z596⟩,⟨(R u91 Z1385 91),(R (R Z6673 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),Z7460,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3257⟩,⟨⟨Z775,(R (R Z4886 u8 8) u72 72),Z775,Z775⟩,⟨Z1549,Z6829,Z1549,Z1549⟩,⟨Z2541,Z7680,Z2541,Z2541⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1014 u52 52),(R (R Z6016 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1799,Z7035,Z1799,Z1799⟩,(R u56 Z2862 56)⟩,⟨⟨(R u65 Z447 65),(R (R Z4000 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6387 u52 52) u116 116),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2126,Z7236,Z2126,Z2126⟩,(R u108 Z3097 108)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z4759 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1402 27),(R (R Z6699 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R Z2377 u109 109) 110),Z7507,(R u110 (R Z2377 u109 109) 110),(R u110 (R Z2377 u109 109) 110)⟩,Z3276⟩,⟨⟨Z819,Z5126,Z819,Z819⟩,⟨(R u91 Z1592 91),(R Z6861 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u116 116),Z7736,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z6085 u52 52) u116 116),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u108 Z1853 108),Z7080,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z488,Z4263,Z488,Z488⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6536,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2170,Z2170⟩,Z3173⟩,⟨⟨(R u110 (R u77 Z704 77) 110),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,⟨(R Z1470 u13 13),Z6736,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2426,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2426,Z2426⟩,(R Z3311 u120 120)⟩,⟨⟨Z883,(R Z5432 u22 22),Z883,Z883⟩,⟨Z1635,(R (R Z6897 u52 52) u116 116),Z1635,Z1635⟩,⟨(R u37 Z2703 37),Z7766,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z5508 u22 22),Z931,Z931⟩,⟨Z1659,(R Z6974 u104 104),Z1659,Z1659⟩,⟨Z2796,(R Z7810 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3833,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1151 21),Z6166,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z560,Z4568,Z560,Z560⟩,⟨(R u27 Z1368 27),Z6598,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2260 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3211⟩,⟨⟨(R u77 Z751 77),(R (R Z4857 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1533,Z6791,Z1533,Z1533⟩,⟨(R u110 (R u108 Z2474 108) 110),(R Z7652 u104 104),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z979 91),Z5962,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,(R Z7011 u104 104),Z1760,Z1760⟩,Z2824⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3875,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1194,Z6312,Z1194,Z1194⟩,⟨(R u56 Z2019 56),Z7205,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z604 108),Z4724,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1390 91),Z6678,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),(R Z7466 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3262⟩,⟨⟨Z784,Z5010,Z784,Z784⟩,⟨(R u27 Z1558 27),(R Z6840 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z7688,Z2560,Z2560⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1026,Z6024,Z1026,Z1026⟩,⟨Z1814,(R Z7045 u104 104),Z1814,Z1814⟩,(R u56 Z2869 56)⟩,⟨⟨Z462,(R (R Z4016 u8 8) u72 72),Z462,Z462⟩,⟨Z1238,(R Z6463 u104 104),Z1238,Z1238⟩,⟨(R u108 Z2145 108),Z7246,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R (R Z4769 u8 8) u22 22) u72 72),(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u91 Z1422 91),Z6716,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z7520,Z2382,Z2382⟩,(R u56 Z3282 56)⟩,⟨⟨Z826,Z5146,Z826,Z826⟩,⟨Z1606,Z6876,Z1606,Z1606⟩,⟨Z2594,Z7740,Z2594,Z2594⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3776,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1133,Z6089,Z1133,Z1133⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7091 u52 52) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨Z506,(R Z4364 u22 22),Z506,Z506⟩,⟨Z1319,(R (R Z6553 u52 52) u116 116),Z1319,Z1319⟩,⟨(R u108 Z2198 108),(R (R Z7283 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3181 u46 46)⟩,⟨⟨Z708,(R (R (R Z4812 u8 8) u22 22) u72 72),Z708,Z708⟩,⟨Z1500,Z6745,Z1500,Z1500⟩,⟨(R Z2431 u109 109),(R (R Z7557 u52 52) u116 116),(R Z2431 u109 109),(R Z2431 u109 109)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z905 u22 22),(R Z5441 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1642,(R Z6909 u104 104),Z1642,Z1642⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R Z5454 u22 22),Z914,Z914⟩,⟨Z1648,Z6936,Z1648,Z1648⟩,⟨(R u101 Z2738 101),Z7788,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z183,Z3786,Z183,Z183⟩,⟨Z1138,Z6102,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z7115,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z511,Z4428,Z511,Z511⟩,⟨Z1347,Z6562,Z1347,Z1347⟩,⟨Z2209,Z7290,Z2209,Z2209⟩,(R u110 Z3194 110)⟩,⟨⟨Z714,(R (R Z4828 u8 8) u72 72),Z714,Z714⟩,⟨Z1512,(R Z6756 u104 104),Z1512,Z1512⟩,⟨Z2444,(R (R Z7563 u52 52) u116 116),Z2444,Z2444⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5607,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6990,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2801 u120 120),(R Z7815 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3854,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u21 Z1162 21),(R Z6202 u104 104),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1971 37),Z7164,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z577,Z4620,Z577,Z577⟩,⟨(R u91 Z1378 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),(R Z7445 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3239⟩,⟨⟨Z758,(R (R Z4865 u8 8) u72 72),Z758,Z758⟩,⟨Z1539,(R (R Z6802 u52 52) u116 116),Z1539,Z1539⟩,⟨(R u57 Z2497 57),Z7659,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z5994,Z992,Z992⟩,⟨Z1773,(R (R Z7027 u52 52) u116 116),Z1773,Z1773⟩,Z2852⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,(R (R Z6334 u52 52) u116 116),Z1199,Z1199⟩,⟨(R u57 Z2074 57),Z7214,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3052⟩,⟨⟨(R u108 Z609 108),(R (R Z4745 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1395 27),(R (R Z6692 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2369 110),(R (R Z7484 u52 52) u116 116),(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3268⟩,⟨⟨(R Z801 u8 8),(R Z5096 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z6851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2577,Z7703,Z2577,Z2577⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u116 116),Z6062,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1822,Z7052,Z1822,Z1822⟩,(R u56 (R Z2881 u52 52) 56)⟩,⟨⟨Z475,(R (R Z4040 u8 8) u72 72),Z475,Z475⟩,⟨(R (R Z1252 u72 72) u120 120),Z6488,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7255,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u121 Z3138 121)⟩,⟨⟨Z688,(R (R Z4789 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1427 91),(R Z6723 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z7529,Z2389,Z2389⟩,Z3294⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5176,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1620,Z6882,Z1620,Z1620⟩,⟨Z2639,(R Z7747 u104 104),Z2639,Z2639⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z5466 u22 22),Z922,Z922⟩,⟨Z1652,Z6945,Z1652,Z1652⟩,⟨(R u56 Z2754 56),(R (R Z7792 u52 52) u116 116),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3792,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1142 u85 85),Z6149,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1937 101),Z7128,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z528 27),Z4472,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1355,Z6582,Z1355,Z1355⟩,⟨(R u108 Z2253 108),Z7401,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3199⟩,⟨⟨Z724,(R (R Z4838 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1522 u22 22),Z6762,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R Z7639 u52 52) u116 116),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z5732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z6999,Z1726,Z1726⟩,⟨(R Z2805 u120 120),(R (R Z7844 u52 52) u116 116),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3861,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1173,(R (R Z6218 u52 52) u116 116),Z1173,Z1173⟩,⟨(R u101 Z1995 101),(R (R Z7168 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z589 u44 44),Z4664,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1382 91),(R Z6622 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),(R Z7453 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3246⟩,⟨⟨(R u77 Z765 77),(R (R Z4876 u8 8) u72 72),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1545,(R Z6821 u104 104),Z1545,Z1545⟩,⟨(R u121 Z2523 121),(R Z7665 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3382⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨Z1006,(R Z6000 u104 104),Z1006,Z1006⟩,⟨Z1789,(R (R Z7031 u52 52) u116 116),Z1789,Z1789⟩,(R Z2856 u120 120)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z3988 u8 8) u72 72),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u56 Z1208 56),Z6366,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2100 121),Z7233,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u77 Z645 77),(R (R Z4755 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u27 Z1399 27),(R (R Z6696 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2374 110),Z7502,(R u110 Z2374 110),(R u110 Z2374 110)⟩,(R u56 Z3273 56)⟩,⟨⟨Z809,Z5116,Z809,Z809⟩,⟨(R u91 Z1586 91),(R Z6858 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,(R (R Z7728 u52 52) u116 116),Z2587,Z2587⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1053 21),(R Z6072 u104 104),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7074 u104 104),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z2925 57)⟩,⟨⟨Z483,Z4116,Z483,Z483⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6519 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 Z2160 110),Z7262,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R Z3155 u109 109)⟩,⟨⟨(R u110 (R u77 Z701 77) 110),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨Z1447,Z6729,Z1447,Z1447⟩,⟨Z2407,(R (R Z7535 u52 52) u116 116),Z2407,Z2407⟩,Z3302⟩,⟨⟨(R u65 Z859 65),Z5363,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1628,Z6889,Z1628,Z1628⟩,⟨(R Z2645 u116 116),(R (R Z7763 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z5488 u22 22),Z927,Z927⟩,⟨Z1656,(R (R Z6955 u52 52) u116 116),Z1656,Z1656⟩,⟨Z2784,Z7796,Z2784,Z2784⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R Z1146 u85 85),(R (R Z6155 u52 52) u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1941 101),Z7140,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z550 91),Z4544,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1362 27),(R (R Z6588 u52 52) u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2257 108),Z7424,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u110 Z3203 110)⟩,⟨⟨Z742,(R (R Z4852 u8 8) u72 72),Z742,Z742⟩,⟨Z1527,(R Z6785 u104 104),Z1527,Z1527⟩,⟨(R u108 Z2468 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z971 91),Z5954,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),(R (R Z7005 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2813 56),(R (R Z7850 u52 52) u116 116),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z326 u5 5),Z3868,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,Z6226,Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R (R Z7198 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z598 108),Z4692,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R (R Z6674 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R Z7463 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3258⟩,⟨⟨Z777,(R (R Z4888 u8 8) u72 72),Z777,Z777⟩,⟨Z1551,Z6830,Z1551,Z1551⟩,⟨Z2547,(R (R Z7682 u52 52) u116 116),Z2547,Z2547⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z6018,Z1016,Z1016⟩,⟨Z1808,Z7038,Z1808,Z1808⟩,(R u56 Z2863 56)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R (R Z4004 u8 8) u72 72),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1228,(R (R Z6388 u52 52) u116 116),Z1228,Z1228⟩,⟨Z2137,Z7237,Z2137,Z2137⟩,(R Z3100 u116 116)⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R Z4761 u8 8) u72 72),(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u27 Z1403 27),(R (R Z6700 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R Z2378 u109 109) 110),(R (R Z7508 u52 52) u116 116),(R u110 (R Z2378 u109 109) 110),(R u110 (R Z2378 u109 109) 110)⟩,(R u56 Z3278 56)⟩,⟨⟨Z822,Z5138,Z822,Z822⟩,⟨(R u91 Z1596 91),(R Z6862 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u116 116),(R (R Z7737 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3472⟩⟩,⟨⟨⟨Z149,Z3773,Z149,Z149⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z6086 u52 52) u116 116),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u108 Z1859 108),Z7083,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z497,Z4308,Z497,Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6540 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),(R Z7269 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3176⟩,⟨⟨(R u77 Z705 77),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u77 Z1476 77),Z6737,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2427,(R Z7543 u104 104),Z2427,Z2427⟩,(R Z3312 u120 120)⟩,⟨⟨Z887,(R Z5433 u22 22),Z887,Z887⟩,⟨Z1636,Z6898,Z1636,Z1636⟩,⟨(R u37 Z2706 37),Z7767,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5545,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6977,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2797,(R Z7811 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3835,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1152 21),Z6174,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),(R Z7149 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨(R u27 Z1369 27),Z6600,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2261 108),Z7431,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3219⟩,⟨⟨(R u77 Z752 77),(R (R Z4858 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1534,Z6792,Z1534,Z1534⟩,⟨(R u110 Z2477 110),Z7655,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z5964,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,(R (R (R Z7012 u52 52) u104 104) u116 116),Z1761,Z1761⟩,Z2843⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3876,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1195 u85 85),Z6316,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u56 Z2028 56),(R Z7207 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z605,(R (R Z4733 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1391 91),Z6684,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2299 u13 13) u46 46),(R Z7467 u104 104),(R (R Z2299 u13 13) u46 46),(R (R Z2299 u13 13) u46 46)⟩,Z3263⟩,⟨⟨Z790,Z5015,Z790,Z790⟩,⟨(R u27 Z1560 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2561,(R (R Z7693 u52 52) u116 116),Z2561,Z2561⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,Z6026,Z1027,Z1027⟩,⟨Z1815,Z7048,Z1815,Z1815⟩,(R u56 Z2873 56)⟩,⟨⟨Z463,(R (R Z4020 u8 8) u72 72),Z463,Z463⟩,⟨(R Z1248 u72 72),(R Z6464 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2147 108),Z7248,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z671,(R (R Z4777 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1423 91),Z6717,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z7522,Z2383,Z2383⟩,Z3283⟩,⟨⟨(R Z827 u72 72),Z5147,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1608,(R (R Z6878 u52 52) u116 116),Z1608,Z1608⟩,⟨Z2606,(R Z7743 u104 104),Z2606,Z2606⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3780,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1134,Z6090,Z1134,Z1134⟩,⟨(R u101 Z1889 101),Z7092,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z507,(R Z4368 u22 22),Z507,Z507⟩,⟨Z1324,(R (R Z6554 u52 52) u116 116),Z1324,Z1324⟩,⟨(R u108 Z2201 108),Z7284,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3186⟩,⟨⟨(R u110 Z710 110),(R (R Z4815 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1501,Z6746,Z1501,Z1501⟩,⟨(R Z2432 u109 109),Z7558,(R Z2432 u109 109),(R Z2432 u109 109)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z906 u22 22),(R Z5442 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1643,(R (R Z6913 u52 52) u116 116),Z1643,Z1643⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7773 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34586 ok34586)
