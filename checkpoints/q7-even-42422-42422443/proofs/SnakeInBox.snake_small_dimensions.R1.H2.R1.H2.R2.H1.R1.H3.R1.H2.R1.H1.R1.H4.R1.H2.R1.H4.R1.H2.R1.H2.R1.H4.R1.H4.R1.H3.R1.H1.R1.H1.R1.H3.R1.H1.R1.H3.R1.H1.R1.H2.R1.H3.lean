import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 126455112319016) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 16577003528) (lf 8523341883) (lf 8523341883)) (node (lf 8121016361) (lf 7231844330904412749838) (lf 8121016361) (lf 8121016361))) (node (node (lf 900812293645844612) (lf 3252619) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12483674274) (lf 139653010145376) (lf 12483674274) (lf 12483674274)) (node (lf 98530627489893313900199942) (lf 1153009474127421472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 9445615752638705991700) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 878300894658461736) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880040) (lf 9371954881531346681884) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1098999269653250196) (lf 5239505895649074839560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249050875) (lf 990888681219162148) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521223397525) (lf 1035951072684589152) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751533025091634) (lf 9371981911925203976236) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195735) (lf 7305577262904345001996) (lf 123710025195735) (lf 123710025195735)) (node (lf 9482770506747171700928) (lf 9445804943405474496604) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 138550008840236) (lf 1368227) (lf 1368227)) (node (lf 70922862567473) (lf 806232303759261710) (lf 70922862567473) (lf 70922862567473)) (node (lf 16980517093) (lf 96766553096206) (lf 16980517093) (lf 16980517093))) (node (node (lf 1171471) (lf 3178881) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 11811577904) (lf 13490512009) (lf 13490512009)) (node (lf 8389566517) (lf 990876586591158298) (lf 8389566517) (lf 8389566517))) (node (node (lf 88520954912905) (lf 1116999921515298860) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 8855301933377975222302) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255152219) (lf 8190993954647226564616) (lf 8255152219) (lf 8255152219)) (node (lf 70927023726687) (lf 17180917796) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103914386137229) (lf 1144046259834699888) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504365) (lf 9372026958916594040896) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 9445453618654073847820) (lf 53332690051105) (lf 53332690051105)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 6912598055) (lf 116560715481146) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 9932529684) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192058031) (lf 120955809267726) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 6420223628153316507676) (lf 16040452263) (lf 16040452263)) (node (lf 16107962568) (lf 13154803780) (lf 16107962568) (lf 16107962568)) (node (lf 974951) (lf 8191345245313766752282) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 1116999922454822970) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 8486403086197690269736) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8191075019440519381000) (lf 1810525) (lf 1810525)) (node (lf 70927023808609) (lf 140749300564016) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52231030431759) (lf 105563585773596) (lf 52231030431759) (lf 52231030431759)) (node (lf 95509714830349899919622172) (lf 9298240000213807661152) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6778806307) (lf 107761535320076) (lf 6778806307) (lf 6778806307)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3211615) (lf 13355835527) (lf 13355835527)) (node (lf 2751766537) (lf 117661166649416) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 1071941381091909658) (lf 1613893) (lf 1613893)) (node (lf 141303419363505) (lf 7231844334202947633172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108525703317) (lf 878296495806578716) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191848) (lf 7084360458003596869660) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327672045637) (lf 14899634270) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 7305793446681575456800) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 1117002671837872200) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 9150666016837537234984) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 130851011411976) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304359002361) (lf 9445723865418042146884) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8191210140627843104918) (lf 123155906297886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 135802302988339) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 6493920524759159963662) (lf 131407143526599) (lf 131407143526599)) (lf 3408159)))) (node (node (node (node (lf 286727) (lf 3506485) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 1112470481216372748) (lf 12953575583) (lf 12953575583)) (node (lf 7584129065) (lf 8191075022739054264334) (lf 7584129065) (lf 7584129065))) (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 136354877866086) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023044231) (lf 108856349188132) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056403) (lf 122055723565076) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 1008913530189774888) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 8855473069064303984668) (lf 483379) (lf 483379)) (node (lf 12618104422856248573974) (lf 76974940848136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067049149) (lf 12616957988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 1144037463741677664) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 8486457139288823463994) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 5903651734897633214476) (lf 123710025162911) (lf 123710025162911)) (lf 9482761497348356702400))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 123156980039726) (lf 29140078370853) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 891811142040076302) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16913400036) (lf 7231970431693979353102) (lf 16913400036) (lf 16913400036))) (node (node (lf 81605370723245044522893318) (lf 13087522846) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 647179) (lf 990888681219186736) (lf 647179) (lf 647179)) (node (lf 16980582645) (lf 7231970438291049119770) (lf 16980582645) (lf 16980582645))) (node (node (lf 6789122479188201341064) (lf 1116999921649516590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857885867424759956) (lf 9372026940224896368670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586587) (lf 7305577260705321746440) (lf 6107586587) (lf 6107586587)) (node (lf 141304358887647) (lf 1071978764487606308) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6936696433977169445004) (lf 85772107743256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860077) (lf 8855464086054305038408) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337444088905760) (lf 9395535884) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 138550948364346) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 1153002877058211860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131957436235950) (lf 8191345238716696985614) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 7895963154052764991516) (lf 131404458745999) (lf 131404458745999)) (node (lf 16107962568) (lf 1153029268759904324) (lf 16107962568) (lf 16107962568)) (node (lf 2023655) (lf 882793492458536992) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 1026927930309902400) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 8412679160297501147176) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 96766150443016) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023611969) (lf 108864268189756) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521357615247) (lf 123155772080156) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 8855473108646722584676) (lf 106115557187757) (lf 106115557187757)) (node (lf 1035953273856082082) (lf 108861046964236) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 138551887888456) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910645915652) (lf 87964353069088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974449) (lf 8191075026037589147668) (lf 1974449) (lf 1974449))) (node (node (lf 7822122132367603810436) (lf 963877533110681628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333661736) (lf 7084387479601361141788) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 121510330785989) (lf 15972884590) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114833147) (lf 108862389141536) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 1008922877850550356) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 9445723832432693313544) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304358969537) (lf 130855172161606) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1318945) (lf 138549069316126) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 666607515064238088) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108016365720846502) (lf 8117234003248553295886) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277089)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 864779649745649816) (lf 105564659515436) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 12013633548) (lf 17114325179) (lf 17114325179)) (node (lf 8121098313) (lf 882783596853886990) (lf 8121098313) (lf 8121098313))) (node (node (lf 1206980094170578948) (lf 3375485) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1450157) (lf 138554572243056) (lf 1450157) (lf 1450157)) (node (lf 1035945575395639430) (lf 974884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1728691) (lf 9445723839029763080212) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 1116999921246863400) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532083) (lf 9372026939125384740892) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 5903597689503081414664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050813) (lf 990899676335603748) (lf 17249050813) (lf 17249050813))) (node (node (lf 121506572230797) (lf 1135032463510175844) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325083) (lf 8855446067257749012544) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 84671790792716) (lf 140202699612319) (lf 140202699612319)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 138550143057966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744829) (lf 16577052686) (lf 141300197744829) (lf 141300197744829)) (node (lf 138554573095084) (lf 107761669537806) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 95668115988614) (lf 13087703092) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702695) (lf 8855193843688383250456) (lf 11879702695) (lf 11879702695)) (node (lf 1786050) (lf 12617932860) (lf 1786050) (lf 1786050)) (node (lf 16980549861) (lf 8117450182627737239578) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 1026927929504596020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516147) (lf 9297996775047603634216) (lf 516147) (lf 516147)) (node (lf 16846135515) (lf 9445399573259522048008) (lf 16846135515) (lf 16846135515)) (node (lf 9445881518900173848766) (lf 107763951239216) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8117414157133615890572) (lf 98966247473176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311925) (lf 9371981927318366765128) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321377) (lf 7305703363693911605260) (lf 15101321377) (lf 15101321377)) (lf 3260685))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 123158187999296) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 846761396367941658) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8657969263) (lf 6936669407425293664276) (lf 8657969263) (lf 8657969263))) (node (node (lf 83418980732527781374738436) (lf 900827138058944536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 16577511494) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477940) (lf 7231916398394055458848) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 981886983818403986) (lf 1135014321366990912) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 8486529186987256873000) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 8117450172732132589576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889525345) (lf 140750105870396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 105014166282383) (lf 136349911810076) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 9150666049822886068324) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778560549) (lf 122055186694156) (lf 6778560549) (lf 6778560549)) (lf 3162395))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 828759099802173576) (lf 136353669906516) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125908377182341) (lf 891800691847618592) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007667) (lf 96766955749396) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957885309060) (lf 1135014318951071772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 8265006121918684200988) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330671253) (lf 17180917879) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816699) (lf 130852622024736) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537319477261) (lf 1117009268907638868) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 9371810775139363586092) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 78074720927756) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224751841) (lf 8781650087062056714310) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 35736342732825) (lf 98967321215016) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 74770213535752) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7584145509) (lf 6936669404126758780942) (lf 7584145509) (lf 7584145509)) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079192) (lf 125355869110316) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1153019920293822476) (lf 1581121) (lf 1581121)) (node (lf 13282196226605658701864) (lf 999877188910350350) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 10470137988) (lf 3539325) (lf 10470137988) (lf 10470137988)) (node (lf 103915728511117) (lf 139654889193596) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 122052099334180) (lf 4899528713) (lf 4899528713)) (node (lf 8121131093) (lf 6936696432321592819738) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428900450345598984) (lf 900827139401121836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661720085) (lf 7084306415907579953182) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 7231763262812585050120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 990900775847247908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506840682645) (lf 1135033563021803622) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026805) (lf 9150620994035402981440) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 6936696424625011425292) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608580) (lf 116560312827956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557171361) (lf 792714901700608020) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574767) (lf 9445615749340171108366) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570207763) (lf 14228676692) (lf 5570207763) (lf 5570207763)) (node (lf 131403519221927) (lf 7822284261949826400280) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 999902477677985843) (lf 7449862223) (lf 7449862223)) (node (lf 16443547829) (lf 120956614574106) (lf 16443547829) (lf 16443547829))) (node (node (lf 85231410240267290920763402) (lf 900827140340645946) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 9150449844055423057960) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 9445426594857286320136) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841393) (lf 8191246178216592326704) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 18144022421519) (lf 92369446043676) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 9371972926716181774420) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821409) (lf 7231970430594467725324) (lf 17248821409) (lf 17248821409)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3244381) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 136352327729216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 16577151002) (lf 1614019) (lf 1614019)) (node (lf 17248952559) (lf 8117261028144852451348) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657363) (lf 1080971123154092056) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 6862963500321660567580) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 14764703795) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 8191147090228696973344) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143888236557) (lf 1008916280780783688) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 8855473075661373751336) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 8781541966586139164680) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926621089857) (lf 120959433146436) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122608365592731) (lf 94568603549726) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138605) (lf 9372063014101892137072) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 9445723834631716569100) (lf 1892455) (lf 1892455)) (lf 3293467))) (node (node (node (lf 110512261111941) (lf 3359091) (lf 110512261111941) (lf 110512261111941)) (node (lf 102266259734690) (lf 139652339056726) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670170696942895236) (lf 16577200160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007267) (lf 8117414150532183326740) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 1080971123556745246) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607917) (lf 8412616103305648078876) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 1112519964743286878) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926889361469) (lf 9445804910420125663264) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237020685) (lf 1035945575126450262) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 8486529189186280128556) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 666609713080860684) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224555201) (lf 130856782774366) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10625756967207516225560) (lf 116559507521576) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592287) (lf 891787497708085256) (lf 4362592287) (lf 4362592287)) (node (lf 8121098343) (lf 9445426598155821203470) (lf 8121098343) (lf 8121098343)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 990866690986631176) (lf 4228243487) (lf 4228243487)) (node (lf 6912811049) (lf 7305631307199385174030) (lf 6912811049) (lf 6912811049))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 1153057305031344160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 108861583835156) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 878307491728326696) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564863656) (lf 8486529180390187106332) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1761367) (lf 630578717038575624) (lf 1761367) (lf 1761367)) (node (lf 141304224768221) (lf 999895880608120868) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521223397517) (lf 1080987068958376032) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 7084387492795500675124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 81373255860236) (lf 140202833862875) (lf 140202833862875)) (lf 9482770506747171569856))) (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 139649520484396) (lf 15235080355) (lf 15235080355)) (node (lf 70922862567457) (lf 1112477078420455438) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175112365) (lf 8117360104038119899150) (lf 16175112365) (lf 16175112365))) (node (node (lf 9961593097067773902854) (lf 3211649) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189316623) (lf 8855139800492854706200) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 12013928496) (lf 13490495625) (lf 13490495625)) (node (lf 7852564565) (lf 1153006175592415258) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715631349909) (lf 1135014320024813612) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460757) (lf 9150449838557864919070) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 9445372551661757775880) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634747966) (lf 999920069864292388) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572181645) (lf 1135043458626453624) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 9298276011418640646208) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329633) (lf 792710503452672012) (lf 70925010329633) (lf 70925010329633)) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 11342766243) (lf 123157785346106) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 12013699092) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735727) (lf 122055320911886) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226767) (lf 6862945485923151052828) (lf 12819226767) (lf 12819226767)) (node (lf 1835208) (lf 16577495108) (lf 1835208) (lf 1835208)) (node (lf 974935) (lf 8781641055673546145818) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 900827140743299136) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 8855337967672552390696) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 891787497707962376) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023808577) (lf 8781650074967428808752) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 86441664369572614550798358) (lf 109961632350236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714816837451367415836) (lf 9372026976508780085344) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504023779) (lf 8117450174931155845132) (lf 15504023779) (lf 15504023779)) (lf 3178773))) (node (node (node (lf 13355901063) (lf 3277151) (lf 13355901063) (lf 13355901063)) (node (lf 3288670217) (lf 126457259802696) (lf 3288670217) (lf 3288670217)) (node (lf 55531042054213) (lf 1153006175592538138) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 7305631310497920057364) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190661) (lf 878300893853155356) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126824) (lf 7379508363183486566428) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51132995510293) (lf 16577708126) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833451) (lf 107762877497376) (lf 8523833451) (lf 8523833451))) (node (node (lf 51129237069845) (lf 1135017070347386952) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 9372026945722454507560) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 140746616209416) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304359002337) (lf 9445804930211334963268) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140627843104910) (lf 126454441230366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103915996946589) (lf 135802974158899) (lf 103915996946589) (lf 103915996946589)) (node (lf 127008828350631) (lf 7231790287708884205582) (lf 127008828350631) (lf 127008828350631)) (lf 3490079)))) (node (node (node (node (lf 548871) (lf 3522869) (lf 548871) (lf 548871)) (node (lf 123705863938201) (lf 95669054717996) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 1112477078286237708) (lf 17114341567) (lf 17114341567)) (node (lf 8121000009) (lf 9445453619753585475598) (lf 8121000009) (lf 8121000009))) (node (node (lf 122891) (lf 3539321) (lf 122891) (lf 122891)) (node (lf 33538124849165) (lf 138553901154406) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789314) (lf 135802974158884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2056371) (lf 130851816718356) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1026927928699289640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417827) (lf 9150620974244193681436) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 9445363544462503018504) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249050869) (lf 990895278289027108) (lf 17249050869) (lf 17249050869))) (node (node (lf 103914386186389) (lf 1035953271707844708) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107355) (lf 9150539925943575281722) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862815) (lf 6493947545257412608012) (lf 140202833862815) (lf 140202833862815)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 126455514972206) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 1112497969141694478) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16107995308) (lf 103363622961166) (lf 16107995308) (lf 16107995308))) (node (node (lf 10604372102) (lf 13087604776) (lf 10604372102) (lf 10604372102)) (node (lf 61027123585039) (lf 7084306412609045069848) (lf 61027123585039) (lf 61027123585039)) (node (lf 876635) (lf 999895880608145456) (lf 876635) (lf 876635)) (node (lf 16712114405) (lf 103364428267546) (lf 16712114405) (lf 16712114405))) (node (node (lf 720660063086346376) (lf 1135014320159031342) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098979476296319124) (lf 8855211866882985787432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8255135771) (lf 81372987424776) (lf 8255135771) (lf 8255135771)) (node (lf 9445881521099734106334) (lf 7231970450385677025328) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117288054694580748428) (lf 86871619387416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 9150611991234194735176) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321437) (lf 990868890009763852) (lf 15101321437) (lf 15101321437)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 139650460008506) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 720660606197432346) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654084812974) (lf 9445723835731228196878) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 8412471988117571960860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1153057307447263300) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 10737713184) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 1035935129564659776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 8412724196293774934056) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 103363220307976) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889590897) (lf 120958896275516) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 105014166282395) (lf 125354795368476) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 9150621013826612281444) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 8117459182130410602508) (lf 1876069) (lf 1876069)) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 101166882300070) (lf 139651399532616) (lf 101166882300070) (lf 101166882300070)) (node (lf 125908377215173) (lf 792721498770374688) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248952497) (lf 9445453623052120358932) (lf 17248952497) (lf 17248952497))) (node (node (lf 7822230220957885309074) (lf 1008913529384468508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 9150422815860589019164) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785941) (lf 16577839214) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 9445624766435030515744) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 1026937276360065108) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 9445732839631948070920) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304358904001) (lf 140750776959046) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 35736342749213) (lf 139648580960286) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 693629112828510216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108012517094375590) (lf 8191020979543525720078) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457315)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 1008894837821505688) (lf 109962706092076) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 16577036300) (lf 12819226783) (lf 12819226783)) (node (lf 8121098281) (lf 891790796242845710) (lf 8121098281) (lf 8121098281))) (node (node (lf 1206988890263601156) (lf 3391869) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992653) (lf 139654083887216) (lf 12684992653) (lf 12684992653)) (node (lf 1646665) (lf 2023460) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 8781650059574266019860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31338296188949) (lf 1135014319756378152) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466531) (lf 9298275991627431346204) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 639585916293333000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224522429) (lf 999906875724562468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 1144039662764933220) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 9150593972437638709312) (lf 16845856923) (lf 16845856923)) (node (lf 1144037465621479638) (lf 8117261023746805940236) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 139649654702126) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691323553) (lf 990890333842407438) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 8117450176030667472910) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9371702677753190219800) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 16577429564) (lf 6375989319) (lf 6375989319)) (node (lf 16980549845) (lf 8191237158922709663770) (lf 16980549845) (lf 16980549845))) (node (node (lf 828750302635262088) (lf 1035935128759353396) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 417815) (lf 7379562412976084877352) (lf 417815) (lf 417815)) (node (lf 14832853147) (lf 84671522357256) (lf 14832853147) (lf 14832853147)) (node (lf 9408965512754617893054) (lf 8117450194722365145136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 9150666034429723279432) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 96766418878476) (lf 17248821469) (lf 17248821469)) (lf 3293453))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 125357211287616) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 891797393312735258) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7584210993) (lf 7231817312605183361044) (lf 7584210993) (lf 7584210993))) (node (node (lf 83418980840616371656237074) (lf 954870333587488792) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62125695688745) (lf 9297915703657241051164) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 990900775847247923) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 7305703374689027883040) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952621714) (lf 1144021520621748288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 8855464068462118993960) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 9445615746041636225032) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889525313) (lf 8191345264005464424508) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122606352326799) (lf 138548935098396) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399599773) (lf 9150666050922397696102) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789637) (lf 130851279847436) (lf 15369789637) (lf 15369789637)) (lf 3195163))) (node (node (node (lf 9740205152083657170950) (lf 3309929) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101166882300040) (lf 138552693194836) (lf 101166882300040) (lf 101166882300040)) (node (lf 1026937276696404162) (lf 10737836064) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 111830139851395718072385586) (lf 8117360107336654782484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 8855301932278463594524) (lf 132504104607919) (lf 132504104607919)) (node (lf 134705007206549) (lf 17181892736) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 140748226822176) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 1135023667417153620) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 8412616112101741101100) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 8117206980551277395980) (lf 1826911) (lf 1826911)) (node (lf 141304224751809) (lf 122060555403356) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625612834976808796184) (lf 102265856147496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808193998979228) (lf 98415417786376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121016421) (lf 7231817309306648477710) (lf 8121016421) (lf 8121016421)) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 1008911880453062808) (lf 126455380754476) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738356162593) (lf 1153057303689166860) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282160192310947151912) (lf 1071934784022020110) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 11543879812) (lf 3359103) (lf 11543879812) (lf 11543879812)) (node (lf 12685025453) (lf 6198808653873847435288) (lf 12685025453) (lf 12685025453)) (node (lf 4899512329) (lf 846773490995847216) (lf 4899512329) (lf 4899512329)) (node (lf 8121131061) (lf 87971265249306) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954929301) (lf 1008913530458210348) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337380) (lf 7822176178857304195102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 7305550239107557474312) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 14764703780) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914654638221) (lf 1144040762276560998) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 9371981922920320254016) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144036915530088606) (lf 7231844329804901122060) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 846758097833058324) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076833839) (lf 108861181181966) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 6198817663272125448220) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 1071960072789655603) (lf 6375989263) (lf 6375989263)) (node (lf 16443416757) (lf 122056126218266) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 954870335869190202) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 9371810772940340330536) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 7231844327605877866504) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841377) (lf 120958090969136) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52229017165839) (lf 94568469331996) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570745373) (lf 9372026969911710318676) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 103363488743436) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 138551351017536) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 990876586591281178) (lf 1630403) (lf 1630403)) (node (lf 1974511) (lf 8191048004439824875540) (lf 1974511) (lf 1974511))) (node (node (lf 99516071190675) (lf 1116999920173121560) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 7084324429206577840156) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 14765416540) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 7231970441589584003104) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 1026930679290298440) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 9150620980841263448104) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 9445624753240890982408) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926620958785) (lf 122058944790596) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122606218043535) (lf 109961766567966) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138589) (lf 9372081028500401651824) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449927751) (lf 9445804899425009385484) (lf 7449927751) (lf 7449927751)) (lf 3326235))) (node (node (node (lf 110512261243017) (lf 3391859) (lf 110512261243017) (lf 110512261243017)) (node (lf 11678351522) (lf 131956428636256) (lf 11678351522) (lf 11678351522)) (node (lf 1026937276495052932) (lf 990879885126164512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007251) (lf 107762072190996) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 9150485866255372320796) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653364884) (lf 1153043562411065438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025499227619420) (lf 882802288551657508) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569877) (lf 1080981571400237142) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 9150611975841031946284) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 6493920523659648335884) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956250817) (lf 140752387571806) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10625756967207516209176) (lf 117659019165736) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 891787500996575240) (lf 8523358271) (lf 8523358271)) (node (lf 7584145481) (lf 720654008121032718) (lf 7584145481) (lf 7584145481)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 1153019920025387016) (lf 12953575611) (lf 12953575611)) (node (lf 8121098341) (lf 87970459942926) (lf 8121098341) (lf 8121098341))) (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538393350181) (lf 139653278580836) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821732469624815622) (lf 96760446189604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023603) (lf 8117459186528457113620) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 900827139132686376) (lf 10671546503) (lf 10671546503)) (node (lf 1466419) (lf 8855464061865049227292) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 6493884492663606050824) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599005) (lf 882808885621522468) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914654638235) (lf 1117015865977405536) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104751532957909018) (lf 7822284277342989189172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 8117234002149041668108) (lf 123710025195679) (lf 123710025195679)) (lf 9482770506746634698944))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1859747) (lf 102266258800686) (lf 1859747) (lf 1859747)) (node (lf 35737953509409) (lf 135799215783950) (lf 35737953509409) (lf 35737953509409)) (node (lf 16980517037) (lf 8191147080333092323342) (lf 16980517037) (lf 16980517037))) (node (node (lf 9961593105863866925062) (lf 13087473688) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 9150287705672744402968) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514207752328) (lf 11812134960) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852564533) (lf 7305703371390492999706) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 878307492130979886) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571348) (lf 9150539910550412492830) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8255168603) (lf 5682263782215928414216) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634616894) (lf 1071977664975962148) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121508719730837) (lf 1144050657881211000) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 9372062987713613070400) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 882782497342259212) (lf 70925010313249) (lf 70925010313249)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 126456320278586) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 9933086740) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203773452463) (lf 130851414065166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (node (lf 16040452239) (lf 7084306414808068325404) (lf 16040452239) (lf 16040452239)) (node (lf 1966280) (lf 990899682174271556) (lf 1966280) (lf 1966280)) (node (lf 2040055) (lf 9445723842328297963546) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 954870336271843392) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 9150485872852442087464) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 9127100424) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023743073) (lf 107764756545596) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 86441664369572614550765582) (lf 116558702215196) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899516968988) (lf 9298276029010826690656) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789603) (lf 8781532961585907662860) (lf 15369789603) (lf 15369789603)) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 131954818023496) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953868501719538221060) (lf 1153019921233346586) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2105585) (lf 87970862596116) (lf 2105585) (lf 2105585))) (node (node (lf 117110136316053) (lf 900827138327379996) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678124) (lf 7896017197248293535772) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 64327672045589) (lf 15972810803) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523833403) (lf 8117450185926272122912) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 1144024269602144328) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 9298275998224501112872) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 8191345235418162102280) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304359002305) (lf 120959567364166) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8191210140627843072142) (lf 131951999451166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 2023475) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 7305577264003856629774) (lf 131407143297191) (lf 131407143297191)) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 98967589650476) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 1112492471449255948) (lf 12819325103) (lf 12819325103)) (node (lf 8120999977) (lf 792711602964299790) (lf 8120999977) (lf 8120999977))) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 12685025453) (lf 139653412798566) (lf 12685025453) (lf 12685025453)) (node (lf 963880284776317062) (lf 417828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859795) (lf 140747421515796) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1035935127954047016) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 9371981903129110954012) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 5460875831733246869512) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 891820483057057828) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 1080989267981631588) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845873339) (lf 8486529196882861523002) (lf 16845873339) (lf 16845873339)) (node (lf 140202699612375) (lf 6936669403027247153164) (lf 140202699612375) (lf 140202699612375)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 131953073193006) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 9529876494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16913399980) (lf 8117414147233648443406) (lf 16913399980) (lf 16913399980))) (node (node (lf 11678113926) (lf 13087637548) (lf 11678113926) (lf 11678113926)) (node (lf 11142112670088899641358) (lf 7379454317788934766616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12175328519692063621130) (lf 891816085010481203) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16712114389) (lf 8117414153830718210074) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635278484) (lf 900827139937992756) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098981675319574676) (lf 9371720700947792756776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967087323) (lf 8117233999950018412552) (lf 14967087323) (lf 14967087323)) (node (lf 9445881521099734106302) (lf 103365904662576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8117414157133615939732) (lf 92369177608216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977645) (lf 8855473093253559795784) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 1152998479011020812) (lf 123710025212065) (lf 123710025212065)) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 15503515811) (lf 109964048269376) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 84665818185754) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139654017630382) (lf 5903651739295679725588) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801187861) (lf 878300893584719896) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8486258964412544385052) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 13288128563) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 990879885126041632) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 1080971125838446656) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 9298167911833444024360) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 8117414143935113560072) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889590881) (lf 122058407919676) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606352326811) (lf 126454307012636) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 9298194966416557129828) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778806341) (lf 9445624755439914237964) (lf 6778806341) (lf 6778806341)) (lf 3490073))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96768366002312) (lf 123159530176596) (lf 96768366002312) (lf 96768366002312)) (node (lf 117111478853765) (lf 846764694902824992) (lf 117111478853765) (lf 117111478853765)) (node (lf 958547) (lf 9932406804) (lf 958547) (lf 958547))) (node (node (lf 7822230218758660702340) (lf 1026927927893983260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 7379562406379015110684) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 17180917811) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 120957017227296) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477269) (lf 1035944475614822484) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622761) (lf 8486313016404165951532) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520860) (lf 639588115316588556) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304358772929) (lf 8781641079862801956934) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 35736342749209) (lf 94569274638376) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 1112473779482869768) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720617126) (lf 9445399576558056931342) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773784) (lf 117659287601196) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 1112510063635562508) (lf 17114325167) (lf 17114325167)) (node (lf 7583899689) (lf 9529753614) (lf 7583899689) (lf 7583899689))) (node (node (lf 1206988891270258698) (lf 3416479) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1548461) (lf 138555109113976) (lf 1548461) (lf 1548461)) (node (lf 4899528773) (lf 120952453488676) (lf 4899528773) (lf 4899528773)) (node (lf 2007157) (lf 9445732846229017837588) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 1144021519011135528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 9372062967922403770396) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 6493893499862860808200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549853) (lf 1071964470836232228) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521223348365) (lf 1080990367493259366) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973726) (lf 8191048000041778364428) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 1153057303823384590) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856929839) (lf 8191237152325639897102) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 11879702671) (lf 7084360455804573614104) (lf 11879702671) (lf 11879702671)) (node (lf 7449731143) (lf 990895278289027123) (lf 7449731143) (lf 7449731143)) (node (lf 16980549813) (lf 108861986488346) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1080971125033140276) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 8265006128515753967656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 8117261021547782684680) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 8781532981377116962864) (lf 2105473) (lf 2105473))) (node (node (lf 18144022454287) (lf 116558433779736) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311901) (lf 9372026963314640552008) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 8117360102938608271372) (lf 15101304993) (lf 15101304993)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 126456722931776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 10335182874) (lf 565315) (lf 565315)) (node (lf 70926084202545) (lf 7305604288900155785236) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840616371454885892) (lf 1026927927625547800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446959) (lf 9371702679952213475356) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 1112510067527876678) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 96767761055776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 954873085252239432) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 9150611973642008690728) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 108860778528776) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889394241) (lf 108864805060676) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 87421577519247) (lf 139648446742556) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 9372026979807314968678) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 140746884644876) (lf 16443547845) (lf 16443547845)) (lf 3244315))) (node (node (node (lf 9740205152083657170948) (lf 3285391) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745468579) (lf 123159664394326) (lf 11745468579) (lf 11745468579)) (node (lf 954873085387358340) (lf 12013797408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2023669) (lf 7231970434992514236436) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 9150449837458353291292) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 1153042462899437660) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052860663316666) (lf 8781641058972081029152) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51131384602653) (lf 1144030866671910996) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 8855337969871575646252) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 5682263784414951669772) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224686305) (lf 130856648556636) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625756950164884652056) (lf 105564391079976) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592315) (lf 792708304630841352) (lf 4362592315) (lf 4362592315)) (node (lf 6913040457) (lf 84671925010446) (lf 6913040457) (lf 6913040457)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 131952938975276) (lf 1335331) (lf 1335331)) (node (lf 35738222010417) (lf 1112470481350590478) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449960547) (lf 1152999578522648590) (lf 7449960547) (lf 7449960547))) (node (node (lf 11544002701) (lf 3383707) (lf 11544002701) (lf 11544002701)) (node (lf 11879686285) (lf 6641530511643681980440) (lf 11879686285) (lf 11879686285)) (node (lf 13490512069) (lf 882803945067020336) (lf 13490512069) (lf 13490512069)) (node (lf 8389566565) (lf 8117288053041151606810) (lf 8389566565) (lf 8389566565))) (node (node (lf 84122774184073) (lf 1026927928967725100) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337364) (lf 8855193846986918133790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376104027) (lf 78074452492296) (lf 6376104027) (lf 6376104027)) (node (lf 9445872513900345000124) (lf 14898937892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 1117024662070427760) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 9150666030031676768320) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 87970325725196) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 105565599039546) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 882803943187972116) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826438324271) (lf 8191246159524894654478) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221903) (lf 6641539521041959993372) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 1112497972765573188) (lf 7449731087) (lf 7449731087)) (node (lf 991351) (lf 130852219371546) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 1026927929907249210) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 7822320299542938452008) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 7305631303900850290696) (lf 16846119067) (lf 16846119067)) (node (lf 70927023841345) (lf 122057602613296) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52231030448159) (lf 98966515908636) (lf 52231030448159) (lf 52231030448159)) (node (lf 95507501207548606221221916) (lf 9371981940512506298464) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6913040483) (lf 8117414146134136815628) (lf 6913040483) (lf 6913040483)) (lf 3260687))) (node (node (node (lf 10134610055) (lf 3342685) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 139650862661696) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 999883785980239898) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 9445426601454356086804) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657349) (lf 878288799225069596) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446953) (lf 9371720694350722990108) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995625029) (lf 16577691740) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523849851) (lf 103364830920736) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 1035937878545055816) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 9298194933431208296488) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 120955406614536) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926084087873) (lf 130855037943876) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122608365592719) (lf 116558836432926) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 135798813253640) (lf 139101174472885) (lf 139101174472885)) (node (lf 6912794663) (lf 5903624714399380570126) (lf 6912794663) (lf 6912794663)) (lf 3490077))) (node (node (node (lf 756688309476966532) (lf 3506547) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12483674284) (lf 136354475212896) (lf 12483674284) (lf 12483674284)) (node (lf 1630279) (lf 1112510064977739808) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 8117450179329202356244) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 10268893319) (lf 10268893319)) (node (lf 1080961229026328744) (lf 9150593952646429409308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098995421161226388) (lf 1153057309192093790) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020102025499227619388) (lf 891809487940616228) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 9150620983040286703660) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 6936642381429482881036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956119745) (lf 140753461313646) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88521357631641) (lf 123156577386536) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341807) (lf 9127223304) (lf 4228341807) (lf 4228341807)) (node (lf 7584145449) (lf 6493974567954688507918) (lf 7584145449) (lf 7584145449)) (lf 3244337))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 1153057303420731400) (lf 12953575599) (lf 12953575599)) (node (lf 7584129097) (lf 8117288046444081840142) (lf 7584129097) (lf 7584129097))) (node (node (lf 900812294652502148) (lf 3449251) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941055082509) (lf 131956831289446) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 103358119960612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 120956211920916) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 954870334661230632) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 9150611967044938924060) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 7305541231908302716936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598973) (lf 891816085010481188) (lf 16980598973) (lf 16980598973))) (node (node (lf 121506840682651) (lf 1135030264486920288) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341499) (lf 8412670162993851039802) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862871) (lf 9445399575458545303564) (lf 140202833862871) (lf 140202833862871)) (lf 9482770504547611443392))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 105564793733166) (lf 55528894275619) (lf 55528894275619)) (node (lf 70922862469153) (lf 1112485874513608718) (lf 70922862469153) (lf 70922862469153)) (node (lf 16980418733) (lf 8781442890692871716878) (lf 16980418733) (lf 16980418733))) (node (node (lf 9961593105864873598986) (lf 13087506460) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 6198817661073102192664) (lf 61026184060943) (lf 61026184060943)) (node (lf 745551) (lf 16577331248) (lf 745551) (lf 745551)) (node (lf 7852433461) (lf 96767358402586) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715631349897) (lf 1080971124630487086) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098981675520925874) (lf 8855473070163815612446) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087579) (lf 5903624711100845686792) (lf 6376087579) (lf 6376087579)) (node (lf 141304358985967) (lf 1153042459476590628) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 121508719730829) (lf 1144052856904466556) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 8486529204579442917448) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 891789696731217932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 136351925076026) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 16577101844) (lf 141300197630113) (lf 141300197630113)) (node (lf 139654084813030) (lf 140747018862606) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 7379454319987958022172) (lf 131403384938639) (lf 131403384938639)) (node (lf 1966304) (lf 1112519962998456388) (lf 1966304) (lf 1966304)) (node (lf 2089207) (lf 8781650062872800903194) (lf 2089207) (lf 2089207))) (node (node (lf 120409073885339) (lf 1008913531800387648) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564839) (lf 8412670153098246389800) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 1152996279987765256) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023743041) (lf 8117450201319434911804) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88521357615255) (lf 117658213859356) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 9372063005305799114848) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 9445615748240659480588) (lf 15504007331) (lf 15504007331)) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3342687) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 136352864600136) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940559313576148996) (lf 1153057304628690970) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248952497) (lf 8117288049742616723476) (lf 17248952497) (lf 17248952497))) (node (node (lf 6641530511650192507012) (lf 954870333855924252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678120) (lf 8486313007608072929308) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12544308438262509879316) (lf 15973376110) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255266875) (lf 9445615759235775758368) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237069837) (lf 963886881576763476) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 9372080988917983051816) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 8781641045777941495816) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358969569) (lf 122059079008326) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8191210140077751713934) (lf 136350046027806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905906333) (lf 806222407751811080) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720846534) (lf 81373390077966) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 102266124582956) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 1112496869495832588) (lf 12819325087) (lf 12819325087)) (node (lf 6778593321) (lf 846754799298052110) (lf 6778593321) (lf 6778593321))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 136355548954736) (lf 11879686285) (lf 11879686285)) (node (lf 1035937878814244998) (lf 1466404) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859763) (lf 8781641052375011262484) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1080971124227833896) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 9150666010240467468316) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 5682236760618164142088) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249050845) (lf 13153894436) (lf 17249050845) (lf 17249050845))) (node (node (lf 103914386186381) (lf 1117018065000661092) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 9298194943326812946490) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245099679) (lf 7231817308207136849932) (lf 122610245099679) (lf 122610245099679)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 136351119769646) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 12013649934) (lf 106115691421857) (lf 106115691421857)) (node (lf 16913301676) (lf 7305793436785970806798) (lf 16913301676) (lf 16913301676))) (node (node (lf 11678236815) (lf 13087653934) (lf 11678236815) (lf 11678236815)) (node (lf 11142328850567662002190) (lf 8486258962213521129496) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1794243) (lf 12616958003) (lf 1794243) (lf 1794243)) (node (lf 16712114357) (lf 107762474844186) (lf 16712114357) (lf 16712114357))) (node (node (lf 828746454143238280) (lf 954870335466537012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516153) (lf 7822257249148155150376) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 8191020976244990836744) (lf 14832853203) (lf 14832853203)) (node (lf 9445881521099733975230) (lf 7305793455477668479024) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414157133615939724) (lf 94568200896536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 9150620998433449492552) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 7231916387398939181068) (lf 17248821471) (lf 17248821471)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 116561118134336) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 792718200235491354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974385) (lf 6493947549655459119124) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 878307490654584856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 8855193845887406506012) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 13289021510) (lf 14430150867) (lf 14430150867)) (node (lf 13872528070710259515448) (lf 1153009474127298592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 981886983952629915) (lf 1116999922857476160) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 9371954888128416448552) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 107761266884616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889590849) (lf 130854501072956) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357582479) (lf 131951865233436) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 9371981942711529554020) (lf 103916399665325) (lf 103916399665325)) (node (lf 7852564549) (lf 120955675049996) (lf 7852564549) (lf 7852564549)) (lf 3522841))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166412513416) (lf 131955623329876) (lf 101166412513416) (lf 101166412513416)) (node (lf 125907571875973) (lf 1112492472791433248) (lf 125907571875973) (lf 125907571875973)) (node (lf 958515) (lf 990873288056274964) (lf 958515) (lf 958515))) (node (node (lf 7822230220957683957892) (lf 1116999920441557020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 7822284264148849655836) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 17181335680) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816731) (lf 122056528871456) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521685) (lf 1080980471888609364) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 7084387488397454164012) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 7305550241306580729868) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224751857) (lf 9445723866517553774662) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53328528793625) (lf 95668786282536) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 720650710592782344) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 693632410356760590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079196) (lf 123156845821996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 1112511163147206668) (lf 17114325151) (lf 17114325151)) (node (lf 8120770601) (lf 990869989521391630) (lf 8120770601) (lf 8120770601))) (node (node (lf 9887652997285959254020) (lf 3441021) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417357) (lf 139654620758136) (lf 1417357) (lf 1417357)) (node (lf 40136939708425) (lf 135804450734116) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389599349) (lf 9445804903823055896596) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 878307491996762156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325255864341) (lf 9372080982320913285148) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 6936615357632695353352) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549821) (lf 13288128548) (lf 16980549821) (lf 16980549821))) (node (node (lf 103914654638229) (lf 1117019164512288870) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 6493974566855176880140) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 105565196386356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 81367283302420) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826572574823) (lf 8781532962685419290638) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 7379508360984463310872) (lf 16040468655) (lf 16040468655)) (node (lf 5302181903) (lf 1112510066856788028) (lf 5302181903) (lf 5302181903)) (node (lf 16443547861) (lf 8781541976481743814682) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 8412580081105698816040) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 8191047997842755108872) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841401) (lf 108863462883376) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52229017165851) (lf 86871887822876) (lf 52229017165851) (lf 52229017165851)) (node (lf 33538661785629) (lf 8855464092651374805076) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 8191147079233580695564) (lf 141302345474209) (lf 141302345474209)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3195229) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 12013748250) (lf 581699) (lf 581699)) (node (lf 8657969201) (lf 84672327663636) (lf 8657969201) (lf 8657969201))) (node (node (lf 83418980840616371656237060) (lf 1035935126880305176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605737) (lf 6641602571436743295004) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 999907975236206643) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 8117360113933724549152) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 963880284506996808) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 9371972902526925963304) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 8191246156226359771144) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926621089889) (lf 8117459212916736180292) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122606218076303) (lf 92369580261406) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 9298276037806919712880) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155788370116) (lf 8191345237617185357836) (lf 134155788370116) (lf 134155788370116)) (lf 3277083))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550791341) (lf 138552827412566) (lf 12550791341) (lf 12550791341)) (node (lf 1026930679425286276) (lf 10738393120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056437) (lf 103364025614356) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 1026927928028200990) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 7822320292945868685340) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364932) (lf 1153057309057876060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 9445723845626832846880) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1026938375871692886) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 9150485875051465343020) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 5903624713299868942348) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224686273) (lf 140752253354076) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10625756967207516225564) (lf 109962437656616) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 846751500763291656) (lf 4362592303) (lf 4362592303)) (node (lf 6913040425) (lf 8781343811501069385742) (lf 6913040425) (lf 6913040425)) (lf 3440943)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 10699552943005363372067) (lf 136350985551916) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738221944865) (lf 806229005224329230) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 7231916388498450808846) (lf 8255299691) (lf 8255299691))) (node (node (lf 94568470126724) (lf 3539327) (lf 94568470126724) (lf 94568470126724)) (node (lf 12684992653) (lf 7084252369413516525592) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 891809487940640816) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389566549) (lf 10335059994) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954929289) (lf 1035935128222482476) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568007182266614972436) (lf 7379562407478526738462) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241869907) (lf 8117206978352254140424) (lf 6241869907) (lf 6241869907)) (node (lf 2089087) (lf 15972810788) (lf 2089087) (lf 2089087))) (node (node (lf 121508719763613) (lf 1135039060579942512) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 9298239982621621616704) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 8117288045344570212364) (lf 70925010329693) (lf 70925010329693)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 6912548903) (lf 109963645616186) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 891794094777851924) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735783) (lf 9445624756539425865742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (node (lf 11745419407) (lf 8855148809891132719132) (lf 11745419407) (lf 11745419407)) (node (lf 16175079625) (lf 13153894451) (lf 16175079625) (lf 16175079625)) (node (lf 1040503) (lf 140747824168986) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957988797898440714) (lf 1080971125435793466) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 8412616109902717845544) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 87970057289736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023808625) (lf 130853695766576) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52228882915343) (lf 102265050841116) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919687708) (lf 9150666047623862812768) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7181475939) (lf 7305793435686459179020) (lf 7181475939) (lf 7181475939)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3162463) (lf 11208351879) (lf 11208351879)) (node (lf 3288670245) (lf 116561655005256) (lf 3288670245) (lf 3288670245)) (node (lf 1859779) (lf 1112511164086730778) (lf 1859779) (lf 1859779)) (node (lf 17248952559) (lf 6936696429023057936404) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339658901) (lf 878294296783290396) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681343016) (lf 6862999529118679597084) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995624981) (lf 14898937907) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615723) (lf 8117414157129253093408) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944730714125) (lf 1080973874818842696) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 9371981909726180720680) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 122054918258696) (lf 139103053766813) (lf 139103053766813)) (node (lf 116061638510497148122693696) (lf 140750642741316) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8191075032088930599054) (lf 117658348077086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 135801497608240) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029808365639) (lf 666610812592488462) (lf 61029808365639) (lf 61029808365639)) (lf 3359007))) (node (node (node (lf 900803497552822404) (lf 3539315) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12483657890) (lf 138553498501216) (lf 12483657890) (lf 12483657890)) (node (lf 56630687899719) (lf 999887084515123232) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 8191237155624174780436) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880044) (lf 9298167905236374257692) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 1153057310265835630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658288700) (lf 11811553316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 1026943873429831776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9298194935630231552044) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 7231790286609372577804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303419248833) (lf 8781650099156684619868) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 106113677910173) (lf 125355600674856) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 12013600776) (lf 4228341791) (lf 4228341791)) (node (lf 8121016393) (lf 6936696425724523053070) (lf 8121016393) (lf 8121016393)) (lf 3260721))))))
set_option maxRecDepth 524288 in
private def p33036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f6040807f06f204b283dc1cf03a20d4a83cc1030a2540be3638411205d1cbe363872ea0ef197c26347b78f6e22343d05075867a0ce40f350738b5a15b2423c847095941c6205844a8f4b22043d2500d8d8a403236cc6c50db141be26d85688dab0df436a506d88161dac2284383861204dc1c1506b86120e0a44dc89d11351b4e362837b0da541a629381bf0275419e1a48450a0cb08342275063816e04ea830d057012520c64478830a0bf04ec82ecfa30f55416682c8090a0b7133c28a505988ca415e3da88251071415641f88810f7520ae415882d1131201e4438806a0a7032c18e4819913a2062828c1671ca5413e12485ea83c7078c18e487990f20c72826c6c50da5412e36286d4a0931b141bd86d4a08f1a2438e5045882a1922821c37308160bec225480b82f6364a3cec79d10150c76183831ca0831b1c374872a9cb7056472d4849912a2122441c883022d40fe18783dd06d61ad41944885910e221281ec6b10e39220e3cd8888865b0c3c19641e3900a220a0efc1df0692078a81dc1631b1140e63d69037911e1f9a728ce5102ce39e281ac6b50e3940ce36286af06e21b4a43cc7cb02291e7e3cf88790ce51f2e40287caa063170c2f54805912a2012817c6f10e5d20363cf880d06693ee608a83351f721f22816c2510c8217b2726c1731c9940ae35c832aa053209c21447cd82ce0564733479b8f361f32813c3110d8e1bc43494327861e0c9a195c30f06550ff61fe90258dc20e061848380909b227442650238dd21cb2810c1990435407e06888350f8f21d43e3501d8a660532192c30f0649406e36580ff099e144a7ffc6c50d56400a7e5c6c520352cee3628ffe88a71b247e541338cee1a2427d412b82660cf4095444f88a60ce42274b3996762cd43a08b38a0370dec35686d6a0332e5c5e18759178d405e19c834704dd40565ce8bd70e7a2f620e6c1cd202702f40a64873808a02620cac1950887010c04c4435888610d41a94837906e186c3cbc79710e520ce4408832a0230d1c22545098d861422807c04303460262806c3770db1402e02284768fef0cd43fb88871021123e22d848ea00b1b148025009808a026a802c37b0db1140680283490e6113e627c867b0a01401e33b868909ed401636385130d121caa139c2490bd909b6136833b04e5400e1bd86d6a0030df436c4fff86fa1b5a7fec2510b8617a27fdc6ab0da13fe601982871fef024c7fac2e31fe71eb444787fa9fb712647ed4f99856e19223cac0930f5e1e5441984669077153c3c8c7b10f1b21d442d42238f2233bc6798223093a1e347be865b1f32088411285eb0c8e1924377841504ea1cbc315862d0a6a1ac4349478d8f22088c24e8f6b0946358c0268457092612d42ed848310761e343d08f211fe300b413080709fd718ac3168fa58d62175a111c2231f33008c258422384463e647d28dd51f3e14c42978cef19e61c547e0c2250d253e961118f211f820a2c7f5871b1ea13e667908fd71baa3e647e042239ebe3c8401d84550f22124c10e82231baa3e947f886691e8217447e98fe508cd3fc61118dd51f3e088c6ea80151fde189c04d4fef852e18aa111cf5f1e4200ec22a879109263fbc37b822310b21e5441985d108cd3fbe7908feb1f813fb609080e69fd70a0c7cc862c84473d7c7bb8f21044616747e08f99098d3f060448f5f1e4200ec22a8791092617442338fc110653fa633484c69fcf00ec22a8467046e3f9641b87f390ca1fca7f0c5350d25088e28d801f002a33bc6798fe10a96153c26d84e302aa05f40b981671d1a3d447798ebf01d20c8c190811b0a7a14ec349822306a63f8e1c481cb02953f8600f80150a96153c26d84e302aa03bc7464fd98cb618aa7d9c0531f530a9c0524f9f852e18b23c8c023003633cc7ec8f5f1f6617143c8848f049a131432d85e88f231e446b18f9f1f513f7e29c84b09f53006c00a807f01020de4121826a9f3f3f647af8fb30b9600547908fa9043a006c7ef80811baa095c3f7c0331f3e024a3c8cf6b1fb23d7c7d985cb1e423ea410e802d0f22375404987af0f2a1fbc13082348f233f843c887a3009a3c840168fdf1e82097424c80709fc33c840168fd91ebe3ecc2e58fa9043a1eb43f6823504ba3d040498fdf1ba9024e04480929fbf00547e64fdd8076097424b8fdb809a01c236ac6a90da93f66790803b08aa3ea410e8023003633cc7d78fd11e82088411285e90ba23f4c24787f31ed61e5c24a883708cd3f5e00a8fd5852e026a052c08b01493f4e01d825f0ba208d27e8c66909893f3e33184c49f9b0a3c04d4fcb8b8e09342f44fc9856a02b27e3c08100fe0de41354fc586ea11427e1c89510f53f063ca87af01253efe446883a9f7b006c00a80809f770cd44018fb9913a20327dbc4971ed53ed608881f49f67008c00a84769f63014c0524faf8cb613127cac4170dd23e527d6c7ab1f5722343db4fa99f4a37547908f9909893e9e08f83529f4b0a0c00a809a9f4722343e84fa18fa6223c3dc4f9f846a3e763d78f9b91021fba7ccc2870cd23d02435c86d10d53e5e26585069f2b1b1c2c587630e5d037606c80dd00493e4e364824906a53e4620886f107293e3e36386451f1b09442f74f8b9f162f4c3048b5a9f1717c42fb8b609f1317c42fa8bb29f0f09242f44f8581fe144a7c1c0630921) (ReplayFast.packedGroup 6 0x453605b81630275452e3798394a29304040828024a28f3eac05151458fae1ef40515143816e04ea8a0d0d5223944fe02d8024a27b1ae489dc36f064d44e642a854ca26f445403e428f851e402289ac04b1f5144ce2238218a2630604809512f85660d4a896c2b5015d44ae291813ca25313b4349489f903e227a893c1790062025a892c04708f5448e0c0888ea23b138c234411f823e099287ac523016e04fa868c5db09054246219911ca10f00a40485069824243d282fc04709e211ea82cc52710c93e5e02580a29f13046c0918352844f089c3c5489d8096029244ac0612105224e03080b0911f02f4074488d854e3ec2443c1bf10be099e00380a284cb0994133835291030184055487f80961eac7d580a489d70c44275483788aa20da43ec08920b121ee046908690ef126c848486d82ae43423cac0350f292196018905e90bf023483447cd82be1f32280c6c70a01119622a846488d31154234446788aa119a1c2c3090709141e3618506905b1b0c7cb46cf8d7a1b3a392c6bf0e491c8e35f8722890f115c2434141811a050209cc08d027104fe046813e827b023409e448588ae1212241c457090520962f98f888277023409d40a78116029a18dc30706350c7e183831e8153022c05440a38116028a240c457090102460448090812b022404a40978112025a40fc82d103d1f3e41687ce8f1f221c3c74799904a1e623edc8250fb51f0641287c0801f223c00747ed911e1fb2428c86d10a1212e436884a8fbb21b43ee421f90ee087a422c89510f520fe44a88928feb22743fa47df913a1f7a411c86510451e4e4408792902b220441f44ad911a12b23c5c88d0f15204e446885e8ce721fc339481190fa19ca256c84509590cd640a83348fd7204c19a478f90220cd210fc7eb043d003e3c7800e8f331e6400747938f26003a3c5c78b001d3ec625b808b1f61424e02084768dab1b1436a50798ef64032827c6c9209d410e26a9078a0471b1c811502d8d9240b2818c6c920611dae3b59042a0031b148004ffb8d8a3fea801c6c520053ff63648ffc84e71b24139449188b61242245c45b09153e0e22d8f828e571b1c39547338d8e1cca396c6c70e59136622e84d88daf1b1436b46d18d8a1b42398c6c70e61030e18a80c286530c3c19445eb8d9217aa7c6c6c91f1917be36485ee8bcf1b242f34f878d923e1a2f4c6c90bd117b636485ec891b116c24645c988be1722239c45908e511ee22c847a88f3116423c447788b211da7c2c6cb1f09144636585108a331b2c28c45138d96144a28bc6cb0a2d1a163429092a1031164840476f8ede4122805c459201521d626d856a90c721d4431505f8112057c05b905f012d448641887a2a06f14c481b511f84ce09940e581c706a5444e0909112a23b110488a511b8dda09fa88ac0572229446621982bb0601445e147809ca22b01641a9511381d2006403e5111833a1ea601e8098810f20943d44085810a0044043510f856e09ea886c5b3098d3f0e0269088901f0cd43398fc3101d0b1e02f82c70159442e268853ea06f14bc3494817866a20b440b47d3911e1f4a42bc1fb206e215a23ac45908e943ee29c81d721f5442674c8d991b1a05746de4e999d3205640b98eac9d333b7c0b38e98a20f098c03951058f461eb644787aca207117425851018052431287fc4271ea13e461888f9090b7216c43a8834a1fb14b42b550fb829a3b0600c80aa9baf3b046eb81691b293b060b2817d1d81423e377872e96cf00a413180931fe60ba25b2c029211d2d365b28b4d0e822d9a87ccff305c943de02a90f5807e01f2879c6cb00ba145a275c56d0ad61bb435984ea872b0c4420783949b1336240b8815b02ea364a878c2c501613626878817d02d23622878cd9f02ca3a7283bc5af20ed43be52e8a510e822962876c311072943ae162827a8a2b1b2c28a50e98fd207ca873c41f05c9439610b821306ea112a871c4cf0d2543161318fda90f721ec33950a5858a43123f1c86d0fc513ae27590d30d251f4685287d0a13703ec83e407583ae426a039c075000201ca85fc04b217d438624984c0a1bf116425850dd8f621fa40fd50db848a43661b9826aa1af03543e2c8810f8921a64428868a1ab1f44446882ea1a7117c25850d18222129c867c1f3219b1f4444687e4a197006c13c50c9858a192a839c52d20e5416e365905aa18f107c0fb50c58502006c05850c38a6e12c2860c5b5098542fe1318070a17b043407450bb844a0a0285cc7290c9542de22f8692a16b060c04c50638b3e153a254c5b920ed129e25484a720c542ce090807ea163006c14050af88b2128c84050ad8b5e131a855c0550159208643a88208f6b20943da50a9821a01ba853c1f70fd321d43f450a5911a1fe2851c88f10ad428600880aaa13f02f480e509d80aa02aa84dc0bd213314e40a65097833a026284ac0290125164e36586c70b25424e1a1868f0bd1424601785d104c220de41b8466a11f02443d587ad111a223c3e887a30276001c038508d833e086a845c2bd015942260148070829f0e2c0a7508782b241fc05b905e8faf21d43eb46618cc2192a7fcc25f1ff11bd61c686f4888b10dc2228352a10b0c5418980249fef00a41318ff6a1070b14056480190ca200282cc03520b13e4e7c9848ea103011c2788474a0ff0224018816b0121)) (q (ReplayFast.packedGroup 6 0x191a982c04b00e14c0e04f801504fd4c06031848ea2df00bc8b7479588aa1e5297fc4af068a019c84252fd816e05848ee52fb85ca49dc7d851dda3ba217e7d0885ea5f34be497d86150c0e2d5297dd2f916c2183c5e852f98c22185c3058b52967f2cfc97c8ba90c1a2eca97cc6090c262eaa59fcb43168a181459f52f78f56024a97ac65f09814bce0259147a28e1eaa330c7290cc14bc60d98594a5df099c09d52ed82f24afc975c7910a994ba64189188858309fc13d840d05820d4a973c053090548e60ab9238a5cb05241404105820a03ec03f52e3806a4a2a970c78d0aa54b7e25c92dd8e4215fa96dc37904dd4b6621d82fea5af014c24052d59f4e463a969d0f501aa0e942a8514d8a464532968c29704fd4b3e42d8550a59b128426147db8fb62172965c4650883216c2a64433824200fc219843b0882473c88a80bb231d4b260e480aaa58f072484e52c5824a0c8407352c382a24b0600f827ea57f00c40bc8090a57b059c91dc03501211f0e0888157016e03443e18fab1f4648ea95dc0bd25730e2c0a852b78e621cac19c867720994ad632092b384a217a2958c025210a092c1a952af8dd612c2164c2c903a202ba7e5c19d0ad511e67ff8fcb08f11e163c387850d52400a956c5b5098d4aae20290eca553018405652a78d6a1bb48768339064d4a9633b867b0b0e144c1a4872ea54718fc3984395819604520a1c14307294a869508b45168217cc59f52a1a54218343008ba6a5432ebc2fb8baaa53f1ba439750638a3a418a94ec00101214a6e2ed88418c361e5c4205299882e1cca94bc04901554a5637b862ca527159404e524ba496404a948c1870a6615aa947c0430346027a894c4f522514a36014928b82e60242944d1470f4107360c081cca50f1e4c3d7528583a602aa941c44706054a064278506a4ff0134425c029109549f63878568a4f7476c349527985c6029c93bcfab0ff149d62e1848ea4e712ec0dd80a6a4e300ec2e88fd31fca119a937cfab24b949b629c81e4a17b20bc85e526b8d720c9a934c6ed21d9499e043807083b7076c0555265803203b2931c00700d949862e18692a4bf14dc29a9240a4bb014c25b80a2a17b00bc232806f09b642f292dc5a103ed49662be85030919495e15380a6a4ab00f47e64fa9897a3ea2929c19101314946271918910b645aa927c83510721f1c043924f01a1448601c804d092e4482927c00700dd1e663cc883908cd493605b90d088231bc4208872ca3f3012c01c9121a3f244848c4524b881e05428c4c0392311492626784faa48f06ec2d09216a48b14f4921c53b2483174c2ea8692a47f013401584990a56454c8fc523da2d6482c3e0885ca477012c90752398056012c8fc87a30f421f4c7d5920ea137426c03f5237836a3e5a91ac8150fa948ce1a9812521ed48c608385169f9301547e4522f8f5a41fa916c52d096148ae25c84aca4530dbc19451d3a3a6025a8b5c5a122d5489e0c680bd02a148963d187ad210d136605f850b09b1488e293887aa443207c339519b86720782868c1b70a4e04ea425c16b233647e2295c4b521a114a6294852b09ce204642588109093132c28384e71092213a90fc523036a04ec86681f4a43b148c0da91450275486e0929114a433116c2585217a41607d490ac7e90f79223e0c6888ea42701941a9520b8976482a908c12b1351483e0da84a7894e028a906c0b701a1482e0dd80a2a413014c25b81b502b2481e0518fad0121481638a84f30add480e8da8692a40309847ed51ff86de04c28fec04b00dd47ee8e98090a3f3044403751f78906415405151f584f609fc12291f3881a0b2a8f8c297013d47be14b809ca3db415c88e51eb812247a63e387b0a3cf0a1c04951e5844a1722113c22701a9478e0df8864a3c347447d851df856209ea8eec4bb037e029a8edc0e70d7603a208cc80d0f9204628ecc1d32139475e01a82870ba2475604991d3a0ae119a8e8c7b90f5a024a8e7c0e701d21aec19351cd8d720cb28e5c0b702be217a8e4c2250bad471e24182a10bb219228e2c60b15a1470e1628280a3831a34289515f896a457a8dfc53d072605428dec4bb113946ee24d91aca3730a4431551b7a26a1edc0365195897646528dac0bf09b103c624190551f6103ae078801301d546ce298853321d946c6143825d212a441484451af852209ea8d6c02904c245848909088a357174c2ea91a9a06e12c28d3c53b0d2546968828092a34718a48d0c71522071c1481b91030d25467e1439199a33244028cec15f2285466e88280909fbb0a1c7ee9199a20a42528cbc17909c621f28cac1bf0145464e24a918a9feb3fd404b51919f5a3ec28c7c26500f946363878628a3171744233518989c611928c3c6f70c5146163d58096a3073eb404b51818f121e1c8bfc6e90e6545f620886f10e6545ee2e185e8a2f302ac02e8352a2ef3e6c3d78096a2eb133c28951738cba18aa89ac4bd226945c62e5862aa2df098c24d8071224211928b6c523027d45ae28e854c9f4f049c7d351699072459e3da8090a2cb458c232515f8ba212548af51639f7e20ba8b0c5d10936119a8afc4670bb620bc7df8482a2bb1034876515b828e14ec29e8fc104fd45662ea862f0d6611ea8abc83d0f5a02428aac6b30e39454e7df87a0a28345048a65151808603ba8a7c05b00fd) (ReplayFast.packedGroup 6 0x12548fd50b38b56131a82ac03f21653ece02984b720aa3ecaa1bd057224d50d61be904c906f176c41b54338bb62a1a8eec0b7054e477283ec03d00b6128483e5431852e4dd2039d10500e550be06d80248aaf155c258542d89b64c22a15c04b241550a628e854ea84f12c485bc45d216d50960c885330132508e00b84b0a2771ad489d524d82ae493255bc0cd156d48360ab920ca8431274262541f8d5a1b42a0ed1c70f41506e0369419801208d2a0bc4590aaa12c2a0ac4570a3a12cc25654138b161cbaa08c5cb08e5073629c81cca81f0a5c804540d89764962a05c041093e11d28a5c149229515f60dd84bb0b4214742be54098976028a933d26710714c6e980931aa80f133c288540580aa427402084a30986500e102807ea45714749155401893214aa9ffc663242f128c262489f850e025a372c53b1f0911360dd92168803080c226438188021b941c0889f0e4542868508098a7fb02f40a553fb8302046c0e39130a7f316e426353f78e6240bc20583ee8dff1b8437f51098d3a1b8437e4d899b124422914c6bb01ca48a208ac0f70229409640c90249c9f393c0b38d7aa7eb1a8418e442d86c61a5c1cf86e1085a4fce41586fca7e30dac9f7c6b5064d4fb63b9837720954fae06f81a886bb1a6c1ae53e98d521b429f3c6e120d54bce20a8730a10f4bcc84347258dba0fec40188050f3a226c41488990e4a10b42d086fea7cb3e7411b53e39d56057c73b53e182ca05dc72b53df882a4a7a9eec1bb1d754896014804b244a01c29edc36d20554f662e591fa8daf195c6b146af8d5e0dc436b51c7896e471a9ebc0970786208641087b0a7ab198c95653d3a7a63a6c0b38eeca7a705640b98eb8a7a305940b88e9aa79f4f3c0ac815f1cc94f3e72b816b1d354f3633393cb8e2218b29e4c5b50ad54f1e3d2806ca78b4f1470281b71c854f160df81b51ddd4f0e38d862ca3d747ac06753c182c636425d7c45b08ba2eba9dfc8bd00491d863b0904a8ed30ddc3b49070a77b104c03f8081020a426c092824506a54eee1728ff3012d4ee61748ff301294ede3568b3aa76b09441655055a0aa14aa9d9c26b01094df68009005010915f69be857ca7631f0443353afa00a400403e53ad87be113a9d5c0a724ee0b923afc4210df21d7a9d4c17301294e9e0da8159014e1ee43d687d30122000c09c50e7850a439a9d2c03323cd4ae629992b8a7473ff424747198e321a4a0a7c5330326053a9d0c25d050e0ba29cfc42116cd4e761c5814aa577062c95d539b80c200920c4c18908854e6689a82a7272d21b60b081b5083e04444364b7589762dd29cbd27705c521b643681f3242a3e5a275c4eb02a14e561b984509f6b05bc7da43c188420f029c9c5b109854e462f98a04a71f0dbc192538d80b602029c5c0530a554e261cf81f68373013c0dc80a2a5134a240375131817a44c429d901d270f476c27b80e8a70b006c229848ea40300b490050d38bce17b434390bb21a60d1c29c90eca70712849c0c05b091d4dfe2e185e6a6fb219c3e080a2a6f709e400f8150a6f304342ce8218a6ef148c0da813ca6eb00f404d5153809a12647ed91530a550f0637c83c0a11b10ec8465373839608429b8c1910f514dbe1de875507854db6003813a818303040e3814ca6d70db4192536982ea431a9b3c0bb023a03b29b2c1bb16d14d8e1c5827ca5af12dc96b51c780a63eac7df91c701494d8614f809ca6bf015484d909ca6bb148c0ae813aa6b700f49acc29301354d5e0b88096a6ab00d42325353893a11ca92cc51d10263eac2d0920b0376012492c52d79f7e3eac02992d70146140c97853518936012c8d6534f8b56130a43ac15510e94d36232885b0a954d2e2679349820e144a9a3c49d08e941f603f848d01fe41f29a2c17322cf153c8b3885ca68716bc33284c0a6834bac04b533f8d6613ea99ec1d311014cee82e8090a67305cc909d2eb01290e561ad8394905b03e4416435d86ba1b3a031c06324254cde3578371064d4cd644387aa970b012c4254aef8f5605944434ab9808a11ea55ac04d092e01ba25ac4b509012a7e00f801501d9139e26584e6901f2bbc40780c9018e2e12407c80f153d2a7608883191539203e55a80cd157116f62de880ea667056491d526580c21232226c37508992ebe07f851497070d2419c813096ef00fc932807c937b12dc96b49a9935226f406589c495df2a7c57080cb15dd2dd60df8f9696df0a2c04b4b6b833a02725a2c6990d9d2b6e2c584170e612b5e0d3809e8d7b123c28a43b78d7a0da407a878e87670ecc1db83a717050ebe1d7839d15ae0e6456d439d875e0e741d18b6a96832ebc5a285f916812da6025928900e12b665ba8b730c0a2dda1d7cad916d20ebc5b753318aee212298ac0e526294cbe0cc84f1008e03ba996c03501254cae320848ea2a30c3c18a9150a653067c993c7130ae1221e7d18fab0976221a992c25f063208e2991c3191bc54c8632c862ca3f700d48fd531f8206009298ec60114cd4c6e289848aa6330c4c112903690ef115443b53178d921b1c32653158d760caa386c70d0d6e15c2989c413081e0a02988c3370dad4c3e02984b701514be61d581371d552cfe97c8b3ea61b19643144b098c022c22985c81911212ebe30985fd175d18562fd86110c2a2d6a984c03520c21192983c6c90d8e))) (q (q (ReplayFast.packedGroup 6 0x16b682e8215052a1c6c31785cb0b5a424464f81cb1912516c6568c7f18d1322682e8215052a1c6c31785cb0b5a424464f81cb1911327e3178c9f213e4e0c7fe845304f5427e32d862ca123417410a82950e3618bc2e5803508aa022c186830b00a6517282ec5ad001e32a464a8fe78ba2072e01a81ca8b5b085414a85ad1f271c6c334862c99bf2a5c52e874f153116b61668069001e00d42d6845501160c3418580530f1620bc8c98c9499a710ec1814c7f861a0c240ac8c7e999b012c24d82630f161e8403841c7838e321210accd3199a32bc10a81c71959334e6698ccc99b3003c60193511929335e24a852a99a732bc10a803508aa022c186830b00a612dc3c58793250e1eac3dd815502ee024c0518c41051606cc84f8c4c999b32bc0078c95038f17440e34cad989a32245f7c5332431071e01a828b038e024a10ac21502ca32ba2d6c5ad19a52fae2d88fe88b5b300c5f28ca8877f12842624215a4761eac443821519be003c61f8cd8842b0c34184923b0f563e8c09f851b027206cc44387b31046022c22a92870096014c5f5800f060e32b46698bf919ae16b45f78c410242066410a856d08321bdc1df4bef861a0c2491d87ab1f4604fc28d813903661ecc411830717de47ac26d810d0ad21bdc1df841904312fae186830918aa2fac63fc1b5247631c682e813897d711540458beb28be31c25f5c45b001e31ec91d87ab110e2faa62ac15902ca31b261fc45b24592ff62e5862e97ef14cc0c3856c97df00d4186830721ae48ea3ebc7d70f6248ea5f5d22d18fd2f8e20382ca8d070dac22843e98e3651020ecc71b0c5d072e8f38287038f1ecc3f99452801f003c0ec88350f8e3e4c620400f83b220bc7d18be318aa0fa401f81d910721ed491d817d02aa4b8c4178fa317c63eac0078ce5097a11840e382a7014e06cc7f381212261071e1f481d910721ed491d817d02aa4b8c22a803501160c34185882f0f1601242a0846118e602f401f8305024251848ed913109ee072c0e3868309a2463c0a8838b19350fa60ec88390f6a48ec0be92e308aa00d4045830d061620bc3c5804b00a63e8c5f18beb17f22fbc5fb8bf107d2479c5fa4be589423f420eccbfd001e339401a845526e646b40ec8ccd26aa124c1828be518aa31cc82a9091009230fc6504ccd89b6518a0eccbfd08aa022c0b9928700a607649b98c55011611540b9928700a633348d680bd011611540b9928700922ff401f800f08b64e140124c3f81160c341858c3e8c7b18f42bf51ada8a231025eec38b2582052a1f4c45b17ba0c8605e8fe3087606041c5828d27fa09fc1f4827d038e006c00a8321256142f6045830d0616012c89a87930f753f9e625939d18d93e4e271945698a7167c96e4c3f8f261eec7d44bfd97fa4dcca28800f19ca12f401a845501160c34185804b0f264a1c6208c550f7605540be80a3195e06cc9ce4be989b651825f1c16722d9143607f850d270d07662508ccc801f003c0ec8be323f50766007923b0f661fcc0ec86e5191928fe14494428dcb00d418583070ba20a2c11b41d9801e022c22a928700962ff4249800f01161154943805300924dcca2883051882120c092811d17ca333462a8caf2702123405e818b0bca0d4c1c493fd02a207643724483807e01fa007d451011605540be8173001e124c24a849b1882120c5fe905518e5120e9b9803508aa0c341858019002201243c5882f090611a426d80ef01d20dbc51f812128cd28fe00c830517f22f745f58bf717de3f8c03144838ba22fc402d8c88801f514401a845501160c34185800f090628fc024878b105e119c5f1c5d11919120e22a808b061a0c2c61f848308ce20bc3c5804b17d212847d744838ba230da007c03508aa022c186830b00a612dc3c9800f0f7620f47d884830542176432d8648947f05cc0be815526e628fc6298be317d6012c8d68c4c98a700d422a808b061a0c2c00a8c53009646b43c587ab0f4220bc049807108ce0a0c13185cb22e63212629c30b060e2fc42e891d71fce2fd4141910e97c702f40b9817d02aa00d4185830717c62fdc5f78bf10ba2475c7f38bf50506198c21d82b705fd2f8e22a808b061a0c2c025878b0f4242f251fc461060a00fc51f8be318a631c465680bd02423f8c03e93fb04ca327c8eb8c88947f00fc2509055189631b405e92c5007e0c14184807f010228fc08e83891f25519e22a804900b64a1c0b98c70a6e7059c95e905d22d9424601f90550242060408f909126e5518ea318c54a8cb0adc9b1546398e6518601f8121224545b6186830922d9517e0299287861a0c2c01a9287247541168228646a8bb12543cc545b89424302a2cc5c31f0d515e1868307006205e406a539d817a4e72a2ac5ad0ad5030605e81512026103c01f81210182463a7e0c6b11f81514601a830d060e4afc2719450a3db00d48f692bea8a70c2c1838033046d51460bc90d7a1ae1eba43ad35510ea48ea43ec45510f9513e332862c813f011404f544d861a0c1c08880cea897063484f5093893e424aa24c4a32125510e184830702e2510aa23c7710da951162989240a887107c1de51eb861a0c1c01891eaa88314cc0c9856ea4a305bc9284fe3830a3f8a08fd44100fe047c040544180b2015c7d38265010950fe1c3827ca87b168428e92eca87721743da92bea873) (ReplayFast.packedGroup 6 0x76e02e81da947f148c0b3854e941f10ec1f94a0d8d921b2c030849080eb05540b8816b1d323d4c03a8e78937f26fc0be81791cbd26fe76f81771ccd11062718441231120fe26784f69043025c82b84648fc3462486a914c8df7336c2718c428dcb048487b463185361c6c3184671a86e46221e8c29b27850f060b9916a8397149c256413f8a4e06dc09e4139862a0c440a8400f801e30b401a845501120c2c18681390506024c3d5878b00923e8c3d9882303960c241838295078216d419890c1255a02ac24986250cca4c2426d85710ad2055428d914b027e290c628936f18c50f0609c8283006a024c3d983c1052a208c33843c18dca04e41e083d08dcb072c650866f8b6a3fa21e0c139052a0f040b886e487a30a4463543c18522326a0e5c13905060c34185803508aa022404987ab0f1601241e083d10156072414a883f0cde072a1e8c3c1006a04e414180930f66208c1e886719fce19c21e0c6fb07a21f841e046fb82720f4437d89bf0dcb04e41488c9b0dca32123f0c29102711bee1488ca887a30a5409cc00f027230b2199c53325750cc60c381c91d824072182c6b709f9072e18581c7806a0a1c8bb8fd28273071c09c92ad0cb61994960830519420c34184803506624a1405581b30392074439881cb06660a240b28c7101250cce65c83331976479c7a841cb98a2318c6308c5d0512479a09cc305038e4b041e081390b96072c1e8883e8cdf19bc9b9817d18a119be65a816518b50f462e581cb061a0c2c01a84550112072405580490f261ebc37d4139a582071c18283c1066202ac0e4862b0c5e04e437b937326523142198c305061a0c2c01a8455011201243c987af01260a2419843c188aa022464d8ca926ca05f40e49297250d0c160e392c1061a0c24185803508aa022418285b50e36067c86085710ada124c26d851b0a661194984882f1f461e2c02480ab03660504627828718990c161e092c1038e0c142e581cb07a10f0696081c7060a0f041e8c83f26ee071a1e0c309060e0a1c3178a0d07a2283a182c30517be4d9461c8185039202f40558fe300be45e47c484390421071e01a866f0fc2071c2e581cb078202443d988230ce10f0663985cb039605c464341c78fc2071c3378309060e00d43158665078202443d9882310420a2451f83bd08423202410c03501221eac7d1830d060a0c245f0862f0e0a1c5485b84b10a3614cc09f8c5087834b0433781c70c56199422787e118aa0f046258c6d190214cc1448421122e12c21e0c66f18aa055496081c70c561994227865b0fc205c40b58c5118763d4465d853300ea18bc21384b1197241043908952838f19bc96080351042071c4df80910f66208c1e085cb039619c21e0c03501221ecc4118309186e31b4144932907821bdc64086650c6130de01a80910f66208c51f8cae8ce319c464349bf82fa4b1463641c7a58219bc0e38c9a8cdf4b0433785cb137e1c6c65081cb186e00d46348c4d02b24c9404881b70f5e326441985ab0a5a41bc2344c378b96072c38d80350a66510426d846910721ed4634907f257630da4dfc66f0b964b0465081cb107e19bc2e592c11942072c63d8c9528a219bc2e581cb061230dc0c5838b137d31ee33785cb258232840e5939d26ae31ea337c1d9195620fc655866f0f621e3464a935728a231a461b818b00ea4e0464c539d82e63252655cfe7258231ac0ec92c119524d9461c92e302e6062c03a87b119561e349c0c51d0b42153c37b862ea34f14f48d34c0380aa415241fcc4d26e632523f0d2c119411bee0498289190d19c651f8c688cdf32549718c68878709fc8ae827a86670a1c6434331a74a321a09cc1e9001e0ccc1868671066219bc1848307006a32d414480930f661eac4118fa31806316c0b28139027e0f0c1de85270842071437d883f0fc1300e01a845501120c2c1868cb50512024c3d5878b0092193c0e4909d0162300c1508ff6a6ef06140e48bdca6cf007c0a54c39987251446545365989e4dcc654535782e631a2994c309060e00d4144817d27ad208601a8cb5195231ec1448a3f1042024a960c00f258230b2992c30d061200d40ac933b02712ec63908bb0a62b02f40a952ff8cee1a1c2eb5179a0f645e2973c711253d0bf617e82ff06e609ba962c17102e632d2960c2b5254f09ec90fc01b01591b9601a828b22ee1b9290ed1c904fd41ce38d819f20e5483e2ed86510e422f528f5c11d21ed479e3908a22a3c71944a1951ad81f604b2286c1030a1944c60c091308e4b1cec3925197806e4c928c9c157241d463e0ae921ca28300e48a0516182ba487a8afd04127ed10b63a7842c876712ec9b2439d87660e7288ec52723c543d601d915ea1af00aca2650bd82ba4dda5a0c02926ad1f0e01587c28c2b18545a0509186864bfa82ec66b2219416e01d9192a08700b48b04f9388aa465a10fc30b043d336601c911c999b0a54a1f440188121002656c03f26cd327e25b92e68b6f16dc9944c8987a24a9a63fc16321e92fd61ee93f097e3011423a479986de4c5207fc0ff20b516b63659042842b1aac369400f842a003c01a8455052a16b463f8c890e3618bc31685cb0f32072c32d8bf119c91e6622a808b061a0c2c3cc8bf499131154045830d061632a46668c0298ff16b410a82951f2633623ccc04b09361e625f8d0bd17e1)) (q (ReplayFast.packedGroup 6 0x247e954ed83364d829cdc313062a116c9cd54eb8c465372667c691068a333c2899264a9d304444d654e7828a06baa72c28329b9538e14a94dca9c3107c45a4917883e245aa6fc18f24d95376189831104fd28f6188830f146f28dc51e83a514b54b46189831125a145462789150a9b73eb491d4237806e08daa29c3130622514a4d5c11113555366a6a8ca2a9af011c278861ea4db0d041a28311062a052c9368138a4df49bc3d554d586260c44148827ea9a7044462154d189e2336aa67c2bd0cba192289fc313062a116c89f515183464542639c53918e552a602a94a8a98b064ca6254cd866e0d1409854cb8d421bfaa64c13101cd531e05b918ea98b14cc09c54c381d20dbc07754c182b234ca64cc7ab25c50e3e05e838f193152fe1308da8a97b05bc6e1537b851a4deaa5dc1a50add52e622c91ab20bd52de1ba81308d6b0dbc35a5497a92e1ebaa5ac6f70aa551162979444a8030134a00549b836e4934293949aa91f523c2b854b3836e4162a58c49724fd313e0eb8c4e98b700b462d54af817a326262dc26122a50a6614c8c5aa95b0e2c0d8537b8a66064c9bd54ab8cf6144aa52d405294952a622c804121092dbe0198b6ea94f416474f54a58082128c98154a3801214aaa50c03702da0c640674237863208da9f2c17706324f9404b549f892a3722a4ec2b5235d3fae22f8feaa9371f4c430857e906f174441b54998e422a32a4bc83308d152563e387f0a467057c75651cf81f6473a823c67b208d3946728816502fa39628f5d1eb2465524e2698512a64f00d44188bfd08cd0fae81583ea9c9b3934732407582e601d254fc0fb03c11c662eb86b90d6e2a7a389c713264d1c263848718a9230a3413d548f8a6606a2a3fc5d120ad2ecea3f8e0702e238b25a1c61517662eb43008b42a91b1adc27b868d0bad522e9368150a9130f8c076535d80a643d243ad2050b561eac4178874a2cb136c8b2852a84cf06d4133935ca90f51d43155379a31220d43c687c709c61f8405b90cf03664de406853db8e422752318c05b094212321f9c19f08760a6c38d83f30c624f6c669537b87164dea9ebc05b0942415288dd11b078548162d593d68dab1b549f6821a88070d94025889d014608f42015203a40a15bc3829202a90b172ca3b5483852218b2a40c29b0c555156296819928a951fe0b9817d1bfd4f660b993d8a8fb00d40be8bdf20c71be4831547b8b563fa27dcc29106050bde17b82f104f5100e07a84031f7151e61108280a8ef19a48dc528989764a22a3ac38b0c5a1c5c90e50fd8b5643f2a39c0bd0302039a93dc22501f649ea9ecd3d9237151c61598ccca227055426d9112a26f047489b546f82ce34ca644c0eb191209fc00f946ea5bb12f429381bf25b951be00a80e8a43700fc040921b010951a6205864a85730ae4a34461f862a187a1eac19302a20f54a20546d8cfa4132a35c1d701554e36250938ca8d30aec1a952b983264ae2a33c1b510c9518e1469362a8bf1294262545d82e605ac73754578b3a13228a1c30f2285514e15b8280a8a30ccc74f544d856e192aa21cf7903ae3af2a1fc71f21de1d0c3a48a7ca3030c4418982808f0b46043c290030cee1ccaa1bc4470cd60bfa7dbcfb71ac5415e893905719b150ce24a8f64a853126c24a8d5497771c845dd510f851a443aa0dc8350f8e035a9fdc01b002a01fa9fbc5b50ad94a26025928886434aec2578320a7e305dc0be8e90a7af14b496b53bd8b6213228eac5cb23a94e7636286c70f0d4d9615b9364a70319ac9b95377a34e054a9b9c5b9099140860909020a6df059c9125365851a0bfa9abc5b325e94cee0ac81b718d14ca601a85690ada136c0aa8820a64f14cc0c9856ca64b00fc9815315941a018422d803f210a4c0e02a90ab277a427266aca0d19a94b862e891faa58b3e44852407384ba01cc9d252c18b4250a294bc1a5264d14a62918528a49f06642b85227892e3f0a0e5c4b30395479e1319152a1a3056499d90d0a317109c0fd41f98b46109c0fc461f861e03b2292c61f0a4a12b2582c60d160945de12885eca1a30564868516b833e15c20a0c0070fa605028a1c36b06a545062919140a27344e485a47dba19e1f6c8a6513980224b2287bc0ab0032039c1b58210a19f148c27181630a99166e28a859aa0df1b2c3638598a0470044841501d85060f0a7f3c76520450fb61f9827707d91ad691483290d6a15c27f1c24504d53d4e203844a9dbf06dc867924c9d8300bc088918909c605bc92747ff8fd21ffa74eca5715263a6620587309cbf4b8441a4e4d89c63bb2408c5d9091d139e265881109cd32ee36386c919730b143264cb5883e3c22657c00326b932ae01d918a995300fc08e80bb01d1326e1a381e09933062c0a84c9581f60d4a643c11d0176042a642c1b71903056c8634c7b86320ef2639c1d71d82054a638c34d04d531ae0ab91428fb3148c63547d5822249343ec87d518db1fcc3d2941a98d705742a64c69884e168c0fb4c63817a062c0744c618a3a16840b784e3227131761498c5b8716063c9814c5182de314262ac72117413146271916a839702340e54c4f8a724c52626c42705d1312e29992269877169461cc42303ed30de02a806109491f363e68c3702d605e474e4c378f9a393472c4c2d8b1e12425f0c03502ce28fc5efc791012d) (q (ReplayFast.packedGroup 6 0x19d433b91432556088403195b905622d4c00e84af202609ec200820305ea31bc12a81e50cc2434a5a9c2b10442036c071942f2b3a094c28b82f904f5145e28b8f8b17a22d4c5e555b9a71e0dbc193867500c649ac9148449041e048489284a50985018e1b7830f08b6018ca1749698a92151c4b44c7d84a650ba637c05f015930362a4854714d9302e6378c0b182a05d46064c6f98de32dc0b88c7c98df05cc0be8c6eab6f50bc25790131d7156d602f80aaab671bb495555b181b6038c914942f277e22e445385451e9556bead689c90a862712ad6c9d314e6151453f542f81c650baacec2472b3956ae9598490a3fb00bc25d92251f2602443d787a50f563eac01491fc96ef4014a0f8b76ab530dec1355533824254caad3c563098554b6a96885ca47b05bc91e532ba6564aa2978c08b1f5612b4051851b25e14a260dd9288ab4b3eb490551d1806a474490554cf8a5a21d27cac2c7057a533c81880af0c963e5431440f180a612dc07855a38da23fec3548628a1bb4a340b990dcab4306ec92b559f856e09f2acec24300494f7626d815510f94f1632d84c08fef12746aa42ad8fee0ab29bcc16326f143ce44090f3015508e69e28e9b27ba37d2119c02d00d9001611c80050465566e37983c2ab33010c7e6559788b6116425255958d1a1a1c29f55938b4a168c7b940fb81f656462c581e0966f17f42f88b3696a717f45aa45178a2e56445a985f316b1564630686011791145e30985f90c0a2d42244c5ad004a12240848516ab1f0d1c19c8268ab1b06fc5b4558988b25622a13d25f0c5544263828715284d100e201806e8b2b098491241d38b62074c0ed80af098e16548848514a2af00a48ab8c9eab171164a249589a4be12c2ac3c64b0c8e09442f555858a0615f625d81730af9560e023924108ed56060ac88870f564ccaabfc4a31f5d55f6204844a9f43472c7d08b74a78f16ac2604ab7a78e1eba550caa101922ada550caa101962b8aabdc4e3287955e600f8152aaef462c0b39334aaeb4c14ab9c7a31062410a884c6890a6a54e42cb45958b2a166429b953890571d4c1cf842b10564422985d30b20d555c61b693eea2ff10548bf52df88b2174c8d4508ba8f63d347f4859d20ba3d4480794251f9a39dc7558011249a06dc293908b0fa63d3c43092deaa93010424f805b0105532e0b9816b1cf14c561d294ca9fd711647f541cb88ae072a925c4a126292f7614a8bdc885b0fd4216477b86ee1dea353c0bd24950c7e353831ea94b52a4a5244d98a6a1362643c057190d46ae0839548844f00dc1134b6588b246aa046c08d16c903060c080c0aadf2b6c97980aea53b1ee43d693a4a4b3097401493a50fde1ebc00493c68afb49642be87ab25391ca6029872901e3192c32382a10bb203c2ab6c5b1098d002e25d808b1f5612b4005920aaad73e8492655698b5651ac0d65567805a0974038556588ce216c2a75563852e026c2588015229609faab0d11b0c5d557e3d493750946010403f820b2abb1324311900aaab7191c822908eaab316e497a55578ca60a9c7fc4c4d8cae3132aaac68d0cf213eaaa9cffb283e4492aa8d083058a006c00e84b1015e452c140554f89e255360239346a4af12f492b554b8946130a874d0e90f7954be249952ea20f126c88355498b1245d2a32c28d28c94de601c9378aa8f083c042512789c605e49759126aa8b0b744f65403a13a0154a01483b82f220ec8935543a066039aaa0c17d16dd54fe96b87aaaa7b125471d55398c861054396439b873632ca80ac4950ce10866203841304311036206827e97b7337ca9e901517b654e2a9ec73f0e8e1ce45d1553b8d1a3e125edc7590e862f6aa9cc73f0e6e2e7a5edc74f17b554de7bb8f5f09c63a32a9acf311e76138c7385497868a1a44289516985de0dcc7a94b7b806a525c04b4b79806a45a42344b7396f22dcc2ff8b7aa72f4e5c0524fe385e23f8aa99c03f226154c60b79246a56b1674976522f80e247f620191fca38348bc3dc50f7a4ca018424784c5110202b408391c12569093e05580af0022093c7c490f722f154be2ce84c280030f040b9923d10ba0004a96c7b525150e3e29e838eaa57060c3d4552982221132a93c4932685549629c921895af0a7c56b55239f563ea2a90c05b091e5164040551f89464e4aa2ac4f128a95476008806522f611daa8dc4a3269d54660d3936083430684221551784ee02baa8ac6632841544e29a85370e521964990862b0c8e1c2c9305511853e543e3889320aa1b16bc97a532ba6561312a85c8810986162493252498b0a131a5d2c65b098d2ba601480968b8f09342e385ea95c306d492e4adf8d5a49223bdc77b20990c7e1ad80cb063d0ebe36886d90cf20cec2f443a187420a241438f0487433cac1458efa873b1a4433e84f687370ebc1ce83a115be0e6c57043a1875a0e845744b97972e2e945c98747178d2e963a2875d17492e5e3ac87570e7e2e5aa84c0fb01fa02aa6c6cdbd1afa058c6c655078e6e296aa82d43f1501540e9a88f08aa03116491654ff815a104c05554fd8b0612c2a7dc70f2641462e0b3809089ab16948c5410389aa040c061540980965022a7cc6ad209927be50189f505aa27baa7bc061091d53d63e9813aa9e70c4418a81c90302052a7f6c03f1fd953c62718319147145ae38d916aa9df) (ReplayFast.packedGroup 6 0x277a194c6c7065109e61b7820f0efe09e420084c505f611441a3826a84f30dbc107877f10d60bcc03183d9078e0cbc25f8278910b29a4545847f14ed21ae03183dd10d30f6431648258e6e2822179c40705e6114240fc73714451dfe03183d90efe0f74316440180f610023e6c4750bad1bfe205872e8d6b00e466c84e3283516a62d48d9b297a35fa330c7cd0cc2364c6c281571b3d19d66c78dc302c635fa330c661207635da330c16f02ba35d230ac1631b1516a62d48e7d02d63b922d4c17302f2398206fc03101bd169e41283292285151e110827e8a6f12bc0124445880e4ac2197c20f23fd0ca683786c50d96185462f8cfd065e0ca2221cd0504c2368a21bc5372b5d0d9e2718e56865f0cbc1b3813713921d344e9436794921d34521432f93c21d344f4432993a2291c09b89e684ab018c1ee83d90c5d091e6c193c11b9d037e0bc92bf23d2035a031c25506de037c1a38449041e080c104806322764e3c91485710486091c06280e301b64cdc19485370886373cadb81652b610ca6ace8baf11ce237447888eb11d219d42a180f92661018e1b793ef266e018c194832f1492018c523843700c627cc1b7825501be0d1c224820f00c6290c12a836f01be0d1c225844903d2152439a85a708890cbe194836f04aa037c1a38449086e112c39a820306ce152434f83ab0dc21ad444b8891110a20641c1832f04aa0dbc06f83470892080c4f3438387fe0e0a197c445168a0cbc835813713ad0d9e1b7825501be0d1c224820313d210dc031825506de037c1a384490406082410792290ae24e3c9fe89ea865348a4539836f04aa037c1a384490412083c914857114da10dc1b7825501be0d1c22587350892082410180632452151c1b38b2517160ffc09b83ab0dc241ac756881f27fa226419486950d690d9e21b854706de095406f834708961cd4224820300c648a434b85a906ce183430086610d6a225c44286ce8cc348a41b7893b170e2e2435c866106511ad61d586fe8b532c6c59783ff026e0eac370930b0dfd169e444886b0b51151643485a6886f1abc89e836f04aa037c1a384490412277206fc6af04aa037c1b7826a875323b401240df8a8a037c21b83a9227a27721ddc6b507762c1a35ac6b5159617cc56646b58c021834581469980d204c2344c9d313aa1cdc4e846758d321a7c589443784124faa06fc67501be10dc107900f0d6911161b38b4481bf0dbc9f783a9104a095406f844f041248a44e2844f0412083c4e990331392150c7bb83278e9a1cec58a40df8a8a0c3c193834b088a037c3d4830f064e0d2c22291fe85eb1a2417a49dd9396274430689b88d131a2430791c48d132c1c30b8aca81bf037c0d645458cea15122ccc5eb04dd0bd617a8af88a8b018c1938409158d0ea6193840900c6055456383a8886f0c9c3d48b8287530dbc12a83a9041e113c3bf8437271e055422144379b1249ac8c643a982aa0c9c204806324520dbc21b83a927fa151453a8d888a8b055421b836f0f5204c21d4c3a9086f10dc9c7453782aa3034ad6443780c620941938409086e2bac819815527fa48a43448599175e14dc2a289dd13d64abc81a49eb82aa2924ad681371d7127762a389dd0756291c4efc74d1eed27762a38f511d5a1d3409b8a468a6f40cc5218a7d1502165c29b903514fe0eac541468982aa4ff4344819515f51a2630a8f850cf61a2438e89dd148629b44f08a7f026e15241d58eac93bb15142bc8a4b25f22a622a2c9dd13ce27ac2a287411eed185630a8a7913d615d44ef4afb9bae3d32575c15524520dbc53a4a798aee15e453c432786de0c9c8a14ad98e822c5a569cafd15fe1cdc580467581be4e3a193c675064d0e9e1d38ad31ca205e49194ad3874e3632563d3fd271d29d69f7857084f33ef413c426584ca486a30aca8114ea15ec4f04435886a2d0c30a85ff0c2e2d62561cac3158e2b342fc8ace958f184c5844ac395a22c3c2fe8b0a904b1b1c20591429017180454346078bfa2a2221acb430c2a2f4c3018b608803083c09842b18b96100415843a986de04b21d3c3a7075235d40b48d848753058440543a782ee394217acac70c1a2bea137c607254109561b783270cf219d49c780df17ea4cdc9358063061e09548a1843508160bd4141826f074e567c2f443a7875220945c68b0317962f345e783a715071cdc7a8482598fa2a0a1d4c3a91ea220942fb9390904b2a243068b5d0e6e2d7a303c6070bea183c3058b5a8c0f181c2ff860316a9181e5a88617179509be1b783270cf24cdc93582fb04de2b0c03d85fb85f2181c2fd8bc90c222f2a2fdc5ff0bf62f42303cbab174e17e45d442f9904a298c303860b17a50bd6205836f064e19e499b926b05f20bec17a826f00f62b645618b73104a182c5be4ac3a89a3e1a17cc40b06de0c9c33c8bf5266e49ac56185e9289a0be4acf4ac38a2e0be4317425586de4e3c06d80e3266e49ac03182552b3a198428b82f905e6432c9c7836f24d64cdc0318255044250ba1ddcb0b0bee2b421d4cad307520eec561860d15d52b4e59883a715a618345894b31971e17dc5984c7d8c0227fa5a9d48b029519861268c7c84ab008c12a82ef05010956011801d0cc2095417985168cc30944011828088031834302890e856324444ce8609131d018e1b78405271e49ac193933701be))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac75f8c5f8e42282260cc2950cb64f0a606c29527852fd636586c909152fcea22862e97ab14bc29892410c512f4e1438b0297a30a1c92c465d8cba18b25e7d03721bd2f360af81791d712f2e74381671cad2f2619e833903c92f1ea4480e8976b1c4414a9320975f1284a904bab96161e525d4c023174f10142038280971f12548eb4b8d8e0e1c5c85b4b8b84420afc13d4b8984ba00b45754b87816e148c2719189105e20d47d187c70f1a4b4a5b9c62d0c561bdc2e595648fc700d438d93c30c520a0c8ea458f8b1e4d220e1c3ff20d6070c3f1881c96c3108414282e496bb06145ee4b5b87a618ba5aac65b2b45277e271854d10b220cc8b88cd8938f428c94a854e84cb277c1328dbb1f9a004414e809d24aa352cacc8e770cd2271c7a2956d2166131c2628edd2ad23d2c24991f91c55277e7a682651b7649546a58b551c56012c14e809d02aa3f3400a95991cee19a4316911b13be060c7a58edd0b4254a25aac2651b763f34008829d013a566473b8669138e3d147f484c50156124c1008edd211649447a5426584ca29e471542659fa2124c33480a116b6352c2508f4916aa09947a78e77138e3d148e38f930f563d2c83f93d51db92d6e4e395031e892d5671589c71e8a4d7478449c796aa352c7e493ff1c563d3c1478f09138e36ea5aacb5b1e9e2d541478dba96b719a4784863308b232cc6589477052218b462d8f49093a4e1490c92af2486446a5acc49d14e92d567e7849d1e92124c9ff8d4b0052198c15e8e2b1e1209840384b5189b650424e3c9c70926555c7e88f2c968b14748b349c7938e555c79649c78c6619a48dc83bf26fe3d2402985db21ea3d142518a6284cb2d6413281211dba11f401f84a32892420423a86b71e96038407f8b3b02e6271c4e189d108fe185c5a889b90dcb0924818426580a632cc6588b550dca095c5a28f450946120c9fd80571f5e3c247a782651e5a0a1c329880a84cb099415991ae96ab2d547a78faf09462d665a28f4496ab014c5aa84a31e8a43d47844b559dba00fc6598cb1168a3d1484084751e96136c000958b1e992d4609080e11dba05cc4e64b4580a612545a286691e1243d482d8f4f238e20ba5a2c49516892d362bf82a10e3e192a372c121007e1b94715808500fa2d3402d81b316a23d225a6c121007e02143728e2b00fa016c7a484a322623aac7a28493169a06fc7a685b1042605548fd85d11e112d462518f45169b04840428493007e49743dc87ad106248ec8899354968b3cb48eb8f0896870104a904b39822239da598d11b0c592cbe3708382964b2dd40df8527016e2c6ea7a87b8962f31fc86a8cd8962b14d42584b0b850e3b2a584c24b05952be601a8af89607194c1319398960353fc0f04aff80ca17942474afd8cb6192a57dc29704f52be68e392f695d7012c98287b71f512b1e32e83d0950700cc8d2920094f3527415a921e857b19a47f482bd25523e52038c04d283a01c253bc659217129d6a8590f6913726e44e782dd13811c8e18383f91f76291a371c89b0dc61e7c30e872294db080c8d64a4b8816423a524c4131929291e35083b10635290e35694348f970c7c3e58394947b1d941ee844a8213042498f4a3b87ba1dcc2254a2987ae49a24f5d0410c5927a61308eca93bf0a74334809d0c5a064488d4013802605324eec297252618b2476c6330e6a19443909041176a2f542ff860317b21b4c5b148df8942130244cc6f722cd22262b084f690ff02dc8b048418cc2273a347d1c70f5516667d694088a6f0c644d844458e42526a1edc67d262109c6a728270862750042ed849910810bce43f909484e319a4138865b0d0a22249c194f7097e23b49544271866e0d04332827108a2328ca6e94e30c4a0bca138c3370cfa1994826888906861a4418990c107b609c429b80ab00225374222862308ee13da29bc33706860f6c13884c32726430433e8665209a1a2c348830f062a072410082050a7e508c07384fb088b1a3c33e83430f9a16621edc4c306860cdc84e820527650c4e44483370cfa1994826868f06860c4c3488315097e0f6c84e94a900aa4b1c0d9826b088a4b44a6e94e30dca189427e8899210a14dc03e88bf0ad207f41d388ef0c1a237a44cc0170962146c608889918ad0f6e32d83370cfa1994826868519460d0c13883db29d610fa476c337068609c433e8665209a0d04345865b0e5a328c32782a125a25374a7183db0c4a112c4768c191fee3012476cb39169a1cf43a78755178d23ae01491e691332194621488986860d0432d82cb230121ae5148a2f0e8228ca405c2a7097a4e5a3bfc0532a451a0618783151fd9169e24e900a8b1b1d0c462443f940a28042f989fe8863066c43943db84c6097c5f942f399620bcc67743c794760e6452442f3884228f213cc58d211d01de324872c80c701dc1b780630261095653e8a7f0e6e2a02031c063087e10bc101807704f20f641ed83c707ba0dbc09793fd0a8e169a03bc25506de01dc090902a81c7016404040db90162a3a03bc06305e610c412a86b906de0c3c815879901c61dfc06d8077222a1a043e6477f88b2117c2eb44458946175a06dc25506de40ac06d80e30f3209e403182f3252e0f641ed83c707ba1dfc222827c8eff10dc66e4401806a418423442f380c60f641e3836f10d60bcc13e432f8a86) (ReplayFast.packedGroup 6 0x239a18ecb8702b20a0c1ee8e4b072e03148a6840111ce0f9c1f183df07a625cc497894512761a741ab831d07ea3e2a8a6c0170042392c5e3914d1c9612bc22f845d1eee33cc6778709297545361ee8283265a2e1c0ac91470f621fa4725914d0a86229c1f388c6a29b0564086801d03ea06cc05550cfa19e48340f7914ca2c3075c89e514788b63dac7238b8705060f7499687ab1f5600d4725920924ba06cc75f913d895e44f28a1c29b1c95440e30088c49c970a4472550a9a00201f4acb501d80a647427e5c5f90bfa24427b7c61312193d8635585d69c9703042278f411ea253845c345ef9066416a124c2490bdd36664608637119133b66ea8c35852e005c04d4b8781823bca5bdc98d1216184c4c74231801a08c24dec45b1ed524ae35d84fc89d70a9c8f040c189d60304acb84c28f2b008c00b801d00424efa275c0c11ac6116c06085b50b621e541ee8fb709d607a422c8017004224ac100820501d230d2495cf77003a02ac257802119da33c47bd8e471baa47f40aa8167029a3afa3cac5b509d606547b044eb89d61e546ea488383360262197c161065d21d604b87910aa113ae26d80c108b2117422d8f5f1ed6358c02684eb09f2401c27b888302aa065c0c088749107116c0608fb7006a119441c8087002e008485491da89d733bc67984af08be220c27593f709e6440a441c45b018211647af8fb727b921d6011845b006a3edc23288390f6a407404b479588b2005c0ca909709f103063ca85b50182116400b801d1baa3d7c7bb8099032a42d4105820d1d1a3afc03f849326f11e5622c8f5f018211643ca8dd5032a444427c47958986124c06084af002e37547e58099032a42d40cd8f7702aa3a3475f8f51065f00e45c34139802e00749d740c188b23d7c09c80c108b20cbc0cb84f918690cbe01a81390182055422c8017003a0cbc10585b100fe124c25f879510ea3fac14180970f5e20cca9b935490eb005c00e807d08b20084ab88feb01da401c6cc479588b6005c00e807d00fe4014249845d0a2201a443a80c5110641cc3ca887d114a231445d86a306d1220e22c8017003a0084495862924d65234076487588b218a431685cb05062dea197c1390182055400b801d10ea4ebc2618493098e00d40118017003a00843349073012e1ebc4199355277e231c19788c490eb131c3128fe90aef41cc456413981820554257801d0b6a43049568187033e066424981390ad2220c2bb80ab250a3f240d990731d1a3afc82c8f7a8aef00d47a8845b0cd23d0483980970f563efc7238f6b095e008c00b801d0042014c25b89bd1c9621d49df85771ef5220e13884af08b2332c884413988b203040cc845d09fa19dc2b3819f2182124c0c385b500460f7480e813887bb11647af4139895e4ca2060c4af002e00840608f5111064fdc2da813909d6048407383dd2041220e45388831d1a05e47bb4f6188b230d6a9b88b89107116400b845d004204849c344eb895e116422e84f909fa1acc9fb4139895e4f22060c8a7095e116400e802108b605dc0b2817d110613ac75f8139029a06cc61a8f611ede33dc9f88053096e392c7a080c11d8b12947e84e4b806a0a248a38092986b008425781651d7e054409c93f70b6a1bb42b586b319e642da441c17d02ca12bc00e92c918ce3b14632910927ed13ae25780211c9637b461a8df90b6a13aa367c261093655d21b4c0f706d2220c3675067867a419a5b7c17716dd44ee0c2913aa27b00840a683d302a544ee0e48bdca2630e2c14a92c2a23712cc02981bb0146431e90a90c6a22b19949fc4b7baa6e2dea889c04b22dd43de1319224a0a3014c66b4e7d8a3a167c9a64bcd979a414473e49bfa1aa179a43cc9bf10f205c40ba816d1b09435612890310c8d434e271851d2115432ea1d8550a1174b3c66c50739ea20a247a0506d84c60eca835d545143941862d29166a0770d1c2f59044a04b562423b4d9987ce366272cc05b04a617aa728d5a520fd367e01584e309364b2a63ec37918f918565e686151b6936662b391549aef032c7f6469b86e60bec83641e38d36078c1ae4ae78832193c16e89ee937f26fc43c8d7702f6367a572cd7b02de36d2495c33906760cdc19f833d25a9222e495874f125121e643c94cb1ca236f243cc9bf1b31214626884f6909b102420380ae903b03d41fc880c8fbb101c177845087730d6c06386a1077221e23e4c75305ba10aa1cac0f707291dee1328f2c8cdb1aac3bd411586d21d0407b81150f921f3c426888b0a0e19b4367417fa7ce05fc3ee881c8a132b9c23f8ae4866b1b0c19a88510a11364e1318b68979739640af8d92848f091c0af8bca838704dc0e14fed86b64fd27dec5491cb13e5606680c911993e2e81288029d5b0dac1ec844a84a3191c128864a9ca305bc0ba8d7c9baf00cc14580929b37171c2f5845f004936369d8857e9b17107c0b893b89aeb010423a4c7d848a29225e0cbbf17821d3c5c8415f82be05e475c8d7502d6057c74d8c7d1a66516c2da8ba509863fa42498eb51d7a3ecc7534d7598fa05ac0af8e9b006237d42da92ad0986193c2498d3328b63f24a028eb51d4e3abc5d28e9f1d7a32ce12f8836992b17b48168253015931f60b5815f1d3605dc0aa8bcd1d5616d4034871b20e64fdc2988fe91d763a9c9568e9f174a1994136825d1d7a)) (q (ReplayFast.packedGroup 6 0x2222467c9a50e7a268a403c0c10c9a1d3c39e8adb13491dae3b58f2b084e3b6a3b5c42108463b42366c44b0d3b0f341f0827e8c9b1d3c3aa89848c1b236c3a788ce8457008c7a9822b089508be93b82e6845710141404077980e117c22d8077045e193434e86250c4208ac3b586cd0c1a182c4ae904f120908ae22f845908b6265c4c789210bce413c3208911125208ac1678efa8d9b08bc34e862504e201dc603845f08b61dac30686cd0d8e2e3440388838c7e179a403c459002e247c04d83a08d9b09c406088830e861d0440386cd08be116c36485eb171a23fe19d90109107117c22d899b209e2452403c45f08b6252c82789028ed7188413880c108be116c4c586c90bce17ac31f8b8d06760d1c4c9844b0e86252234ec64d045e01dc22f845b0d3a1dac32d85e68ed703044cb89990c2e1d344ae86cd897e260234ec64d045e01dc06088c108be116c2f3845f08b6413c31f891112261cdc48a464d88be116c32685eb06761b62326c07711810f3e2c38510845f568c22c8c070182230c32b8c9d124601dc22f845b045e15dc34e8b8d170e0c7482782b10d9a252218ec9970c0a262a117cc0708b2030446186570ca23cd418e892300ee117c22d822f06760dcc2f58f6f132d0c7622f845b207508be22c8c07193a03042578017004211442258883171a0f3c6d788071d5a0f241ef831d041e16d40a880e7179901de117890111fe1dac060822f120223fc48e85d9180e01dc32b85f91236253c86d864880ef08bc48088ff123a1764603898d133a25341b9864d018211644cf873725fe09ac4d08347048a01da491d307180924767e58bfd133923fe5ef88ff06ee25342fe8902920308bcad18900923317c42fb890e920308bc366876b8be617c44ce46cd88320304366876a91ff0dec5ef476b8aee19344c746cd8832030436687590aee2634326c6271fd5180636386e9216d17d61ab8a468a8745a43b5864c845f246411788bf0be62312117d005045d0eb64aa85f512d508be48c8c07045e18941d685f70c02263ca0f85f712d6180c4ad8991095e116432d84bf123625fc2b4825f0a863c421d6c017003a242c2fa85f3120a42a4488422f923209c460384590c5e23fc48e890b0be62444362903320962e344808377045e240c1d68f04923b11642fb8601131e40cc825893106ee08a44a482d71df523fe48e85f711fd246648c8c3518cd246632d891887430e846dc8daf050a369248cc2150c42188c2ec8c070182116422d89191236248c63282871e1a176c78a4923980e4dd4136488b9116249248dc45908b63cd42ed8f2e923326f4491892112321d3425f891a92c325844894c67a20622aa632c45908b636fc2ed8dc4986b117c22c8f60980f19a41488fea980b116c22f85e708b232f466385db0ca226525fec601121d2f7e825904d0d5618a25c3c45f23421ba481e4917922e26624dec9210bfe247a4b0c9030e9e244248bc9970e9e252a44bc94312c21d3c4b145778aee267c4ce874f1299201e4038985130e1d2c4c14807900e267c3ab89a2900f1d443a6899c8d3b1a743a3875913491c2638487470ea6269a384c9a10e7a267a34ec9530e7e253a2bbc57712a21d2c4a745778eb21d4c4d14401818223143a588c6863b0c743a5875311de08344a7431d91e2268c106875912a107d65ef854e81c3059c75440c18802116461a85771b8e07d46a980c11dce332c66489bd01c23d0418e8b8d0c5a196c4758f628aef15dc2008f408aef07d461a85771a1600bc4de80e123ce376c32d8fea8aef116c0fa8fb708023d0434e870901c215da384c1f523ae09c44de80e10e1218bc6a38b8d11d6196c67f4709a3ae00d42e584671072021c8628d468d3b07d42008f41006a116c7db89bd01c218ac31685cb08ce20e43da8087265a43148398c07180a2e32200c66901c23faa1eec4b700a60f560dd920683eb116c7b580e103ea0384011827f062233b40608459002e3bcc7af8cf3063a00d41c58ebf02b248247239303114e124c1eb8bfd23f50f3e5c6909e863b41cc7a080e101823d44227891683eb19a47f540e1986a375472584af004203840fa84db07aa392c07081f509b60c7422c9536863b12bc00b8021295e062c1e780ee83eb07d4725914701c245845c3828307ba4cb43d8878d0f5e20cc060801726aa124c18e8401078233ec67e9302880333d467b9302863b0f74141932d0f5e20cc9aa849303ea03848a38e4b0182005ca628cf3260507d61ee845b1f6e392c8a380e122c20c746b58c05180e44f40d98b8705060f7499687b10fd21ebc419801700424c2426d869d1ad205cc8c485a11a6210040fa469d88be11743849440863b392c4de8b8705060f7499687af0f4a00d400b8021092e52c455a9309021a136c5e38e8c81c303844de914707ba030400b831d22863d048eb8ea2880304345e3431d98ce31942498497260634e2070cb8705060f7499687af1066007422d8159063a136c9aa849308023edc45380e10905100614183dd265a1ebc419831d09b64d542498b8702b21a74ad388a6863b2e1c0ac914705060f7499687b10fd2392c18e84010d3a0e5c257801d0156229c45c81b307ce0f8c1ef83d30ad2231c45888b51166167434f8357262a07d444b880720a51a7661a80c10356229a200cc35018211642a081ab2a6e) (ReplayFast.packedGroup 6 0x16741d3817e838b131c83c80fe8387230c3a893be819b033445a40ff819a22d406088c50e9a03dc0118017003a00849df80c10e9a05fc0aa874b03d212bc0108207041e053446188a9119222940e180ff1165070e07a840b01821d2c46183090dc20eac1ff83830386206c2b983b71d324a8c32188c1048222ba0bfc795041a229a07fcf9100461bc41e4953904f503de07b88c701821cdc46240fb8b12078207cc017003a116c040942881ef403438f80cd00ee03044a889470e7203944a68945186a12fc4a484631285033603b80c10832033438f873d128e233c38484bf01ca30d44b1897308c62642066c0cd118d039622c801708ba008452186ad29f203ec1b8891a819b03043aa890101f2033448189252a7219dc369817e819b03e4066890100ee03fc61a81c5097e19040f683cf082a190ca9c8adb0e6219dc36d86f10ae650d436981eb01ca0fe4102890712da234c4b380f712750816231890b131623544bb893d01ef0d7c11f80f708fe0c2419a41eb920a25544ad88d112ae24e44ae835f047e1a7c07b86c309960c241fa85bc838b30d4060875308be116c384898d1f1e2654802891881f3033448080c100ee03e40f580ff200a071438484bf186a07b20e2c0c10ea601dc56d8139186a08144af890512b618fc0e24205872a18fc10284631216180c4c54205875a25b20f6c9651326118c4ba41eb81821d5480280c1124a05fc48140f9920203043aa80f912062494802817f82fe30d44bf417f9212220c2fb898081f3240480280f881ff116422e86ad01f623bc27b40f981f203fc4808c35097e01dc00b801d08b64004819941f010605fca148965120a220c0e2c5f712b905fe4b588f711aa242c49881ed01ea08a43e540f9920203043a9845f08ba1c2449388f9079e0fdc4bd86c301f205fc4c682150d56243ca1a902706be08f416888d9127e07b4184839f103a40a20bfc0c10ea64014487903306be08f449a822d0e4503fe066890100ee1164011801708ba007401084bf01fe23bc47088e50c460ea423188f111cd03fe48084bf116e03ec03b88ad1172118c31188be81f7116422e856311e1039647b846311e90336060874f0832005c0108155076a033406283610aee1934467891301ca039c46d91db01d2248c0f8894107ea03ec47d84170b164a8c19540fb88b2117409b817f0a8213da072c15501820d8432688cf122610642bb80c5076a1d3c22d80fb11f607ac1bc83f901ca03fc49b820512fa0c1c1ab93f512821b0c07c8803100a1bc4817880d0fbe20a4a9c8573038a10a4151888a86f307ac06283b502aa005c01080ef12e2248c2a4894107ea04dc0bf436182aa005c0108361148640cc077436182aa005c01095428657245c19586c102aa030432688cf122610642bb80c5076a1d3c22f845d0a8213cc813894106120fd410280e511b60d840f8817f026e23ec40391ab0c8625f444580f704821e3c40d83fc840b03141da8155002e008449b80e706ae4fd44018819165e23ec07dc417040a03ea195c6c10182233c32684190aee1d3c22c845d09ee401c35d92a52a7224dc4be888b060e0d5c9fa83f70482200c40680f911f603ce20b9412819b0554060874f083201dc257845b019a0cac2bb864d01e615bc4b885491d0a125444b40f381821d3c4a780f30bea24da079c155018219344678913083215dc1da874f08be116422e845b060e0d5c9fa88030772183407f897d09fa1b0c33b86b72a72263c44583f7130625848278379122e03cc120880c877303043a7864d119e116422e81f109fa4a944be80f707710e564c6846312dd0cae19580cd20660554494894f00ee116c09c8395092a126c6c087a91a510cae066903302aa24a44a780c10ea601dc22d832b1d0a12541ca81398272565a1cac3b501821d544ac892d12aa2594800835727ea0f3c468880912ae07c43cd83948657055403b845b12d215240b3896f12ea12fc4898955092a3952066c0cd206603043a7841900ee15dc32685f509fe25c4064860d06561ae44c78463112d13fe22c845d0d7613fa2fac155095e116422e8920819b0ed40aa80c10e9e106403b84af08be116422e845b019a15b42b789290aee233c49b8913060e0d5c063860d01fe25f427e86c30cee1adca9c898f11160fdc4c18961209e0de448b824101e6203440185d10be903ce07980f9025a081447d498387ee1b0c1ab8307045a08f416885f510062014406882901e603e421488fb03d2105cac840cd818203344a7900112a503363a78459126e033427c897092a73e5449780c711a5253e22c84f8928f240c4a989510e76251a495c92b02be36e40b08d8e925739d472981651afd24a6257845908ba15bc35684fc924b24944cf875d130d24963a987551305225e25f88969247117c22e8f910646409a489c4af00420544489814c919f233c3a78743134d2486495856e923f1b1c3748271216d247622c845d09ed0cae1b7832a9203240406043cf88ba116c1e748f18d5a13da477c0c1095e116400b845d004223c42b7874f11de290c81986ad1237039c27e491580461a72203c40728d1244e2c5902e9107117c22d88829223319c46042b185622dea33acbcd0ce9190622f845b0c823e32481c903134e1d244c349038eaa1cf44c449018e9e2312326c64d13461d6c4c348898d66))) (q (q (ReplayFast.packedGroup 6 0x8c00b801d004222e408581e9056208ac914903f06d60e0c45280c511922ea41b8844b118a1de49df80b1022a100445d422b8562018c0e188b90d6605fc00b8023003a008448e8561277e092416a8339045509260118021002e007403181c311721acc085891d0ac24efc2a088b103d21cd43b288c90162151412442d58562018c0e188b90d6605fc060844b066e0ddc30088c50e822322158c91500c5042e03181c311721acc15888a702fe005c04c80230d3a117c22e844f05b20b54349833702150b5619f834b089105fe00b82b10132070c03184af08be008c22e801d00420b3416a87770eca1de4223843d29b222e49df88c9114e230c35980b105b21a4c36493070b2605fa16cc4af00421bb438181511b110b56166806329b20b54359860111920bec16c88bc85ef018c22c845d11110b66031845908ba222416ac1c311710ac603181c308b2117445c86b30ace13da124c06301820d743b988c4847f117c22d83690bcd070e124806308be008c00b845d003a008416a80c103861b1c374840b047e0ac49df82f711860b643ab86930d52231217bc0630dd21b1c12b845f08ba09c431f869311821aa463342b180c6070c16a823f0492095c26d82b11186071431f89108563018c0e1840b05aa1ba4363824904ae117c22e864f05b21a4c35886a905610b66031833729b20b3416c844b07c222b20e1c2d50182018c46481c311861cfc17b41c380c6188426d82d505f622f40e18076838b071403b42fb8182018c3a082f7a7da231216ac0630eee0bea0bfcd9919f102c6058817e8493136c03188ab049208fc46482d511860bdc17dc779098d0bde03180c10e7e412446242d580c608fc46487770ede18840608077118a05343a084bf11790926455806308be008c22d8249209e1ddc34e8542849322ac1b4840704920dcc03180230eca1b32124c45f08b60bec17784ca82170d0422440cd9e3e176c78b406387fa018a058c5730aea0ffc45d406380c60334058810b0d5e1e02085c063019a131c124876706bd018e058886901620dac17b806327f241c4085406381620dac17b84490692018c16a420f841e3f121afc8ab1186184c4624359806a474a058c8c306b202c446243598492184c45542d58492005c00e807d2b2e1312058c0b1072e0d6412482f705aa1da4085877d098d0d6631486ab0d8a117c22c845d29b24bfc349417f8af222a2058c8c7186a131c362824905ee117c22e845b01621d9c3be82d529b23cb41ac83630d261a541b485e702fe0d7c485891912190d7e1af8b3712950d7e36e80b10e6a0d7c1fd93f30f910da600b801d0042116c1288d9b0c8d0d8e25786f486b302c439a890f126a26844a683590d421b741fd93f308550b5645588c305ba22d2124c3fd098a116422d84a508b611741fe84c7118e02c42d785110492091426282d5221a1cd417b845900d201ec135837b06da0fe41b1948d076a23142fc8979126625b41b488d6876b26744bd88d9126a0da44b743638492091417b83fd04d60dec16a831d863a267418e89950be6263218ec31d0be217e44c742d588be116c2f5424987fa0b54325824911860ed446042d587fa231c05882d50eda131a124c45f08b6092216ac8c701620ff445a843305aa1d9c26342d5915e230c16a83f708be116c46283630997413c324436386c645f4459882b117e51642fc88c088670ff485680b087fb0ff4463440587624fd2200c4af08ba116c2888515020e165a1b4c0cb06d10ffe22e845b020e14621fec66501610fe63508697126d0fd603484a4879f091405643b98d72175a1dbc24517c50eb6122958f05950bde22d845f075a413c46082f711860ed62fc85f1118a30d445f42f780460bda1d6c8ab118e02c41d688c50c2619ac46143ad816222ac22c8017003a116c33588c3098a129403e8b3b0d56182445f4205806e08121d5c68108650cd619a930280eb07a403a43a9866a4d7a1d3c02f15690e5622e8b148707102c51e437186e228ea1bcc29b27990d8602d848c86b7128c3fb4335a806130a195c03508cd0c261ba8a6c860f4f5c92542c1894635d2120c4d30b1d08fe2058fe681631bdc058423b80561f52116c4b70e5108a614a9474840b0a2c9f241ed88aa4a1a0f5d55d201104e62e28718826f12e429240f998064c9207bc1571dbd03960ba8c3a81930a148cb40b1818203940588023002e007401088c50e9a4efa058c0b1097e0324060874b118503260728401133902c626280cd019203dc257845d003a008422d80f906e60bec34d87dd20ce1144204840511fa02c40a9859b047103e645b80f900ed039603b813701ca04e40e2cc35038712fc0a64139827213120bfc9a1133617c44c9414d917e22dc23188b8826f03040118017003a00840e19079019903fe0df8e9a8193033407f84af06ee0714072820d0ade05fc085946d0191042e07b88c8819310bc1cb820d00420394107820706ee1b1400e83cf02160d4c11d8137116640cc064413780460f2416084108193008400b80e9095e05340f588f3119a238c497813701923ef20f5c3090042005c0748099095e05340f68953040a152446988f512ce0d6c07a8fed07fe07aa102cbcb026e22a20f6c30911ce237446588e907fe0d6c07a8d7703d71b0c7dd417f841a008400b820f01d202642578207029a) (ReplayFast.packedGroup 6 0x2a5a3abca8f15261cdc54847458eae1d1454b459794ae165c54848fd889608421e3c3c711fa1d643a38a9691fb2a3c3a18a9291f72a44547874f14ad23de47b8a068207040c012432f9d7e3d7c746832f1eed1d763ab875d174523e65e088f9178a1d645ca48f98ea61d443a58b9291ef27cc21689f481af337c06b950714b123d6109957d043520965038825140923ce20b82d4904300d4410432795a60c9c56c8b12873f0e7c4788f5082a302f48d3815091e350fc66f43c794ae296439f8a5c873f28dc1e3839f076228d2477c4170826192a3cacb9720322efc3a18b908c131e543048613160918265878609160d23a68a894b89117174444548e78ba2216a472c04b09764c143db80a491c70444025953091c33cb418c8de091bb105c94f488991124c1246dcf0305123d32453c1bb02e2229a46cc1670a46023246bc17b20c5235602580b091a72c0405548d182ba06d425d85a1119e3212445c88b19b1233e3f387e50fa63eac97748cd89de2f3a465c03f0f9523262d281b50fb5231e1428f48820b00fc0828c8690b7336442d8432918b138c84548c382f222d2460c167266a4af234ec2a10d3922fe45b8e0f0512383245ec8b71e020a2478548bb916e3bf41448f0684630c640bb8230916f0a2c45b48b995fe406caa4826b067a144a45bc2871e5922d62cf851d088122ce97f87730e5e435206ac5d106b1032601b83190192525406a4545852a1512458c4cb206922be2918167268122b63a18b108e531ca416290c921063e44858423184620352455c03f226d193614b864d03060272454c1712871229e2d18c38914b10d4443800323091ca684182950e51225e18a830f068a0cdca64488b9fca0322444c7b716e9220e14f93c290f70a5c8f880150d3d03fe0dd80fe90d3292c325485f80a6465240dc5cb230d1e3e0e4830c8dc3096c168878f077a0f1440d86e1070920ae00a91f09053109c2d281f6903b00c40b59183241520668c5928b1d35202624a8f92900f14742d0857e8f371e6c3d947f7a5fe1fda402c5a122351fdeaca853f0cf6175a3bbc77704be340a158c26b05611f7e39385ba8fbb02fc05e853e8fab1ba43b1871c8f9702f401247c9a48a08fa3cdc8011899181e21389f481b7036c30986068f2b2b3c565860515a11ace35984d789961c72061c4d701851e0627c89c50efb373c6e084e31b051dde13184428eeb00bc93384668ee70d1c8189044842f085c10d8c7d05fd1db68c8907e8ed30a0ca16476782fa3d1232cc65923191d9696b87a121891d86974883c8e6309346cd4729803643aa391c29526c51c6614189c68db71b6c72047098b960caa2b7cbf30add1c0e58d925c8deb14c411f46f18d86121a36ec29b25b11b6e7e48d5c81a70c640bb80d28da702dc21a46cf8c0236ea366d2c521911b26a5a86288d8f064c7844153a95a054a35dc17d20c51ae6088802b25111ab601786ce8d3f4f0c598469d86fe09f234dd35903591a5e1eb8b5a886b014c21a4681852e3f5cab0464d852e3f5c59846418a3608fa31fc53921bd18360888d82832714cc0c94601852a07620c9c193226117d60888de68be314cc11f45c58fa649322dec5c9206d166e20f80f6884715e47a084231e59165e39e8a928acf12bc2b34237801a08da2c9c6f914fd164608892888b1f0444743458d8b963fba2c5c02f007635122bcc41f21fd15de90a80e48acf4c1c7f0823e8aaf0a1418c86f9078915261bf8c7a8a8b0e3413f4543871a09f2292c4cb0a7d005e00b85568a33005c8a44109802e0422244c0170911145600b95628a23005ca7e44ff802e46a227bc0172109132e00b92ae8963005c95844af802e430a245c0171fbd037600b80dc804b005c012445f82ce3a6a22ec1b1139d116e1c382c304f911662c882d4889320f4418832a840b0874102443d8ba20a2c1ac443590be4652219c4e30a9910aeacd827e88174514895440784fe104c5844405802e48b2200c03b19650ffe42c87c501a50ff61628fd715f50fee7c8959e87f3005ca268fdf1f210f560b08b24876b102c3b2929e8707138c57b430d83024ff2185c30b061a1e2a1b8c1bf0976059c90343699e7656646e7436396164cb21afc6b721c50d76318938328920b04a2c901b2a910c76291887a81af1cf43a18a9481a7035c00180d285f7014c25b918f0006482217bcbc9239e079216cc0171fbe40ba129c8ff17c5093600b824d04a6009216ac017211e12c2158cb3f206210d2124c25f1a8908fe00b84b084570e2c0c293670501071624e848d2a3a122a0e1c26104c63bfa0bfc49924fd053613182611e0504561ab84048183472413d4071805201c2058c17307a901de12e8f0e80c730249288c1680430cf4638401d854e00d48f04017803a045400b80b1038a02c40318115004201da058c2f70039018e00b84bf003900860a680b1022a03042c6801700c61ac40104017822a030400b8063116a230c0bf8759118a1aa430083370ec105fe08a80c1002e22d446187471191045608a85d9003a018c3b8877508be11647d2831c822b007403187630eea08fc460410b82ca3a6a011c625098d0076263801d0cca030200ec017004622d400e88bc8047018c3548023117902c600b88b48047005c45a80630eba1d244618021923e232200ec75b1189005e0bf81c300c6)) (q (ReplayFast.packedGroup 6 0x3ba456d8afb9a7e126c7714ae7893234fa54ad00f26e23a6c3d481a709264d3c92a8ed51c0a0a9c7328eef25fa3b72521ca43152236748078633152a2b6c7028ed51a7e098c4cf8aeb005e398256dc045038a12749a3938509d204242028512952b0b3454a4a439b3a403c5488d9d1c0a2b6c166828f14863b247708c5b1a752b6e56d8d3d1cc6267c7694adb9f663b52548d4311b3929ee61f84888d9f2a443678adb14f6124c8408ae715ef370424d8d0895cf124c2da902102424154042805921b129ee56d8a7b15ce2bdc6b88a7b15f63424131802f15d52beeaa78dc095ef2b6c6d94ae795ce2bdc6808d6f18b635b257bcfb31a0e2e246d34ae79b62341462d8da294f706642da945b2042048420c8213036629ec6b88653054e3ecc92b87bf10020b9c12f8da695b70b3453d46cf8cde2b6c6b88ae7092616d43198d091b662c0c89a8499054e194c14187bf1b9220049c284c10cca36a46ea8b6104f601949d186ce95cf35c46848d83133e36ca56dd45b0cde2b6ca4f8a671b812b6e6b8945b1b663ecc6e44ad9a84209c455a4ad3aa3e0d72081c03d00b61284a95810295a33bb4567c669076d2ad62d381c5008a4d1c1afd55506bd2a5676a89dd8cd227747f44a91852e2daa53ec53312222fda53dd00f255a19a46d94a6d8cca4ab20f5c7a90582128c2b181ea94cf16d4aa54a4388c2299c53d8a6d14863b4a53dcdc914cf299c2308a6d14863b52536d2551d89299e6d98a47a8f6291a532cdcf14ca503c7994a65851e3d62523c6690c66374482e9477052237549bf89eb241d290e88884a5218128f692a8f3a9477405c3c24a378be23a9a178c291235e0bc45984a3596163b52333c6672505283e3d5928a842f111c941939d042d27be0da920693bf3a4c8f68f7e90b7138c42d49cb89c639b24dfce11264638a21c3c28d070e567a4ded2551b91269e2579582934b114c8ef917a819302dc064499f84c6267a4d1c26d1655268674581111de1267e0158aea933b0b34131826d1405266e6de82851b552666142939880270644299801324a5257e99981b512bd093e0e4830d03020e441274997852a18045c5917a893f108424f40658036019413f91f304f526561438d449327360c2718dce93230a1c78f498f9eea3e4c745498d83ae22023ccc19f05361c6c507908d0f3245aa4a5c94b1a8234dc0da8d20931705946994679847e14bc27e86790d6e468a4c4ceef07aa3b724c3c6ad1e3d25f60228ad7052e25f411f9159263210aa4c2c5d3127240dc2d69202930704447364981987e3d6a4bfc34d193515be14d871b033e15ba0a7d45d1d9904060a792b9056604020f2d17d22be1c441f741018202079230ac5410c2a393a4bec04523e20a5c11f915922b525ee3d687d3195e4a2a4a5c0ff129525e60da831c92ef2fd43e44939808e4494a61893892eb13b4289445d90f211724b9c22504f5136627684d892e30a747e6809d008606b2005c51d001525be148827c92db176c5d844138de608fa1f5d4e3052a1c8c1c5827f003e088411282cb17c60d2c19c841326ee1c5c1f5862e90b702dc01c852302ba216c66c914103de407a4b5c2971fde18b42e586f71cbe11a24b4c1750b4206ec86395a092cf0a146d449658a46059c97592bc819f0c640bb80ce92c70a1c78d4961851239da4afcfad24ad1c668ed885101d1100624a8400893f0a24018817727751236383862c88731c643dc442f852a47d220ec439085e0d4a081c48d270a040a12dc41d04b60b7a1b0c49f2816424c2ea836109f525769bf85e72aaa11ea44fc033113d256e14189de92b306cca994957a34e44c2070c0e11e8e059475840e182fa03824aad1632715254e93780948d4f06343534951a19a3ed24a7ced51a920444738494d822239ea4a5cd11036e343a051c0ff0145252625d852702b6233c64048ab86a222aa353d0130d4e32a40f24947868a0d0c03384f6928b05bc473494382f623124a0c4bb11a924fe0c0821291ab00a446a48418356210249ed23121e50d8626783609277044407b49358b5a24d40774939a4d603ba49bc51d02e6168490940e3a0621b9407141518726054249ad01b01cd24ce0888bd086bf04cc1af4931a70a1222486d093121a502a497c5d50c5124b625e923692534cec81c9332924f00d49a249258e56248e377823e92434cb4141862c923f428c451491d8dda40f248dc295290d16662cc909492330c645b78f9d0009241e37c8906922f45f4979827c922b375c3c886ba91a312f40df92dd276202a2256c0891f5612b431a889c915b3fec5ed4795972e1e54456875b0e922f62456c795172e2e843a08b9c8e8b2c3c4568af285a727bc3a28ae705a51d1652b82d114591b2e3658745151e1d0454946cb950229f439f8a7a8c9b148c46843b7a9da19321afc6cb06bd07b604481ec85df0bbc1db4913879a56ca361c039219d139e36184e691db15cc476491184e24422487c5c3137d1b8e1448d8a8d2f1a5c87646bf8d7e1b8a486c46b1685074e99e81d29217082c04242d385a6289a28cc51903cd24264e886051395241e0be9166920b19e4343871c8bf3299453385f914c5207e50f881f1441240e6c881611b0524067268ee291f723ec48087530eb22a52480ca590e96296a3aec7510eb923de47b8a0491ff43bca1f95050eb6) (q (ReplayFast.packedGroup 6 0x2e4e32d88b30c5122e616084a327fe22e431846798352196c983863109424e0c46f949726ae17845aa844f084608fc00b8679234614bc81b91cd1f0a4a944078bdb1d02361c72e95811d291c362b685710e1a134427e48d58976356446a8f6c9723011c24e8bf5038a11dca4b87c896d73dc40008f6c925f4cfc49784fa87b7172c7ec42b180820ac2053c4bb0cb63eac4098b4d014d0d0e5da85ba8563196c54a84a316d60cdc1a183db227e0ac25c6c65b260e0de414d94812ab618b43589260970f512416085d509f52dee37b883a96d7196c98387c928912d8692e8f6c96b7136c1604b538942453a5a1d2cd0c62160490c4b3b835e36244e047e5837650343f293689393272425f89ce9627130c58984c493c3278425f89e4907f00fc08e8ca923b620fa116c65f04592c56a10849d16292cde2c0823e965f0adca4885c71f312c9633183be9637533c7a14b1589862c4e32f85ba961f16748704b09808e063206ec7a90086128402d80dc8d3700f434d87a8960f15040b98ae4960b0a549c18453080f09ec20693b485ef0a541c58723080e2f72084c047093a4d1c0e29421270a2fd423b810904e256248ba418d8666512c62580bd031a0e4420282f695d7136c87e4ae3808a169c24e9347038a4e1427681092b12144a1c7c2a716160bca146c6b12391062e146838b031649b413f8015071d0406202810126f50e3e14680bd2576518c1c7818b071614ec1598b5327fa09fc1a8927a8a870a342a14adfa34e4862246c29b09192b6e24e84730aaa4862238c4712aaa2b7c7c38b3e94035124251804101c60b0430189f7263a290a1afc49d268e0d7c23b46038c06021450093b70bfe2812568c351067e04c209ecfa326da04f2284c50915c526762498fd0830753b414b8fd72012027413d827f0306103487692ff0d010e4e1c9903c88630a24218497da0ea23d2167c2971fae0f0a11ec2cf047919fe034899c82a319fc0a84231851608c24a7d4d515a1028e25d80a2849f53cc1274903a5a225f246dc069129d096e142825a9157196c2b34783916e236a394c3451155155e210855681a7400406946e18cb61ca2110c22123bd08f611e86e0873f1e0c1cf4231806208c22abc17b0aad1b0e27186c28f0f4f8448144018ca61002335c5b9088e19ac3c39436842f16e43358216934b51dc14889a492eb04244ba4a3b8cca4dca4d3c25d1475136624e84d9134d28ee02584bd054e0a1c5c493970926193c26047578b723fa226bc925078e1d5c21d84d68f13175427a91248f0f1e1c8bf87888d3b16e42238a3b250504f67d58fa301521a7409e4ad1852209ec8ef912e870b48841c240ff8366512c07f4aa78aaa08fa069d033283e03aa067c28b16de1ecc3d787f30f8a034c5a880ce846f16d426440cf846e033a34fc2910d3d29961318aea819f00cc06749dd830e14cc2da866927ee4a4438a89dd09f91b3e33486cf2905277634685d72371162e08180c90b8914ae20f828505bd07ae016804b04ba46da0d3c41f036a056c8749256819327740f581e9019209b47108d1d1c2a097c62d8e3b187e0a5c11f928f0a6604ac2fa81df04722a9a064c03d019218cc3d49375201e29940d382831c4238c470a8e3b0ba254f42ed825f0ca6186c438886f0fda3efc002852b29de26fa064c0c90c662b6c71d8d1d18b63852064ce151c421ea49b890af058251240aa81a71bea379c26d85cb019238aa0f5c9dd286207ac582858b04be2c1c5688297251e34ac5848d5528523eca584cc3f2432357c29995a12ad634ca583cd4f009600b489a82970f764a3c3d2894d00d9162e7988d490b16126c62d826107663cdc61f8f3c960b35147878eff1603098c017849b15d52b4624d8b88918f3cc43568d4883d718cc02281eb15b62b5c5688b01054e194c5828b0318b6231a582cd4b1aaa107c14292fa9603352462d8f3695a33bfc6a28f1709323eca2e2c5c51b9d24c6250863112624e0a54ac4a31fa129ee332910c845f109c1174a47869a17a498047138b661c4a405c1bb148d171608185c51015291e0da8d94901735c44058d091b5237440258261005a50ac1d987bb09262bdc3d290810c1a08ca405c80b148e34246d486ad1b81291e24e934e901734246d48c5b1b9117160818a471ae218cc6d98da90ca6097c4058dc90c624e0c2508c3f24324e146e8853314f656846c8803f0f7217146c1480b854e014c446880b0f7e0a0c14288011b760b9c38d8427289e3752353c5330d4d120e01f86312706016c250938d09064d3ca9d8f8694cb18c49c184a1270a4d3c2444a47948e2f946e44a4788fa291a51ec4a3099125763348c0c8d9f128c16085610991185e77484971dc510c6210865505c9040e36781031dd9037603f938501b9040e3678a950206373c0ca863308622b646ae849b1eb110c654a84930d9e040c6e793932852390430b84311eae12646a84431854e06540229009086242d41418b031a5a35946a692fd1a69185e0818a9528521b3c5324103952a1b3c6e78a3d0c66065408194331c823d643299375050618cc0ca8103007a0b04aaf895d0092202c301c49304ae185c3018085276e2a2251ec6cf14792a563678a951b9e06545688e411aba3cec4cf8b891cdd2a56a1886cf1b9d290ea2484a326fe298a367c6cf1b3a290c54a863315ce) (ReplayFast.packedGroup 6 0xe432d92ad0602196c6848dd11326373c1df84a9293e375473e85ad230d029e32d80a7091615bc047815f20ee06a40d585811c9a3bb474d896510fa16262ce849327891606245907f0f561ebc3d88fa30f8a1e342c08d5d0d8634ca2c0c81b20fe1ec43c687af0f8a1eac7d1848b02be16247c986c309263ad411f93c50b0218c22c4c48b0cb63d9475c8f770c622f9446f81b50b123cec32b8abe903741fc3d58fab0cb6471c7d8849305424f14364c51115f906a604793c709261f8c43e81a915d515be053848b080a110434d8d3f1aba34cc46481b50fc2549c6b144418916373c83b8d911baa23246ce40a78cb6110445880a70ade1b247268eef1dda3ba428e92b511bd1b2632d856f20fe05ac3d587b10f1a206c7b98f6709c647b446f85cb0b3a1b2240dc8131f56196c61a894311be3d92053c65b1a7e357c6ae81bb0b4205bc28e80a7103515bea188dd11b3a373c6e484a10add26f65f289bc916311042f888b118ca34fc6af95811a6531962f88c4b1dde3ba474d911d17ca28d2625c08f0be22f3433c8a919ece560475a48b18be2196c458887b1a1122c62f88bbf1b3a37245e68679983219e2220cc4b088222c44048eec9163014c72888091ee5110602984411a7e357c4588d5c88832a44029865b18c249549ad87a9098a08fc5d281550926146c2ce84411ee63cec88d8f4a98c337444c9923d1b9d312e02984b7007202842f882391896057c9034c4b814217c411c925d0f721f4c6258bbf047e34fc699851b0e05312e6e88d9d249a364261ac59d03761904053481b89c620bc42a8cd91036154a3b2c4990ec92f063568e6c974736cc9ea8dce8f871f0c7534b9389363b025a6c49b109507e608881bb285648540fc4a4b893616424c2c49312eb54fc83f4703816e055c0da8702928712ec0dd85a10a3a2d34939490589263f3a458c4e324791f2e28e89428dff17448f646e9837631a2359cb5320f917960048e508adf503463044fd8a5e13ce27e86b70c010f963c4945509e2417c0cc856f13090ee61f5815e876f011c24e954d038a4e144ba43b581fa18a21a4c49d0cb64c1c23789472b11093634386e92b0d019e0338fae81fb196c61a40678b72196c2d890df2ab616d424e8b9500ce0f9c48295870bd60d1c94f40678cb616d42d885b921be12745ca8fd901fa556c2e384a30996019c1a440fd94960f841da406797924554885846d0fba0f943e5824d01ce03f403343498b7216c432d849d172a3f6425185b5224a0d245d143b5920a561a180c65b076d0bae13b902f15f90aee387865b047e2f14aad42b98cb618a40cc924f27ee13cc2548bc12ab509462e88daa84233ebc2da8c4b02472e4c252411b8cb6046c7ec862905d60ed457e411b9f5e312c25285b904a24bfc37f40f38b7216d432d8fcf1896129408d821101e63f64314829b11621acc07540f39f9e312c25285b904a24bfc079411b859a536432d93070236048c15c86490602179496d4251859a53642da865b260e2bf4128864705763e242f0948d077203aa625c5b90b6a4f5c4594c3989960a5438e4349a53e23741a48339025e08425d1cba32b0d2e4e3fb9218968f174412f8b469167196c5c988b31fb20a6c61c4c3b8cb6191c82292e698732414ac3903b253d30d686a877305a90c162da916b0e36067c9fb86290a5e0c1247ec24109a6144c7c2833d069223f2105c4a9098e556c1058e59209e01f25a9c03d0f522d4c10592cc982f098cac64c09a7aa0b62434d45b10d1301e885934690d30efc1388868980b507c7fd935290d301049eb835f0c610b6625495150cc60adc4348f99289a171c16c828090d3545433190df056e3e64aca8869209e0c025d3d0172231146609085b5033217c48108213080a2e9c28c4c03a25255325fed41d24012e8686f80450cb64c1c24e85a7268e130481287c90faa2f223b1c6f7053618b227dcb0b233113462d3849d17e21adc27d84d1243119762c08ba084f308fc32d8fcf1fd20a747e684a51fb219740088bc50922191c822876304f12fce5a184a116252f7e33184c697bb2ec488b487b976221ea0d1c7a9034641f25ecc65713c92cde19583db85060f6a591c0a70f552c8614a862c963f0f9c0d747d5847e196c98388e92b2a1e240d08b1f2b0e1f547cf4b1f8cb64c1c47485bb047e5534276853f0e023e7a57ad3c5093a1e2432d930720be13c42e990370ad21c3c5ca4aed802e18a241fc23f0cb656543fb85bb2b0e1d8c31447cda892128c3e693c50cb620fa49ac585047d20fe28890d48f9b196c3188b3711bd0d0e1a193c487cf196c7ec83e70c5116b632d88b287c7196c318938311be17842dd8711289e18a41f1948d195a52ac2eb4323807e196c31893830942237c2d68935107e45d42f085bb06461c443e686288ed31c3c2d9944f0ed215c2405c0a103be00fc31884a1126a4d5c357844f08462bb457a81bb101605c47a64af5963e2c8c3088b2095db2bd4579861115d92f3682e8be51726005c5d2470d8cca1c3c2d9870d0c512f2e022957f047e196c983852d17922ae49a390912b112f26268892e8cb3196438785b326ae11ac2b84bc58d622f062e185d697632ec411f4bbf847e1ea45d8c55917492ea61ca8b8697470a5448245258a4a08fa5d0c63109124e0a5cbc7f7047d2e5686a8773253d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbcac34763a1c2471a3a5cf590f863d6a364cbeb27aa16067b3851986e23d92105c23f007e048428c956d2b2a1f7410587188a3308fc0cc803f0242146400f91db2631024e053815b0be21b2421a81cd01263d947aa8f671e6e196c48d8f49051251f42548f6a8127029c0ad85f10d9210d405e8181039a06542bb8f591eb6196c11f874b12363d141d08f0f012624543d58f5f0b02471a3a5c02700521c640908d4e8aef15dc21a46c982b6029c9ea81cd095222ca21ac0a702b606546e0865b086a37248e3882f195636a221ccf59017a060401f9533024206cc38c895325761d9a21ac195293d056e0ad843508721b247aa8ee91d6a00d432d9077036a05649998f6b0f621fa42028f650a46169441480e522ce3cdc3b18f488d931b247718e9b20ee3bcc3a593d31dda148c01a865b15d648ec24987b1278a1e342ce8a3f120e1bdc5908edc8e97196c3a593c68d931b2475782fb080a3d62364c65b15d6124c9e293c727a648ec3d58fab1f620a843644439891610d60ad843508723ba2403c4bb006a028c90387b927a21eb476e871b124110e62bb8ee2886b056c0508807047210d492e87b90f5a20fc9e9923b087120fe050823924ba1ef43f487b90f5a206c7ad865b1d5e05644528283278653ec7a288a71ebd206e999923b265a4f44141865b27863aaa403c15b0be2201c7aa8f6710363d92403c4390aef196c24a8aea88733d6c7ac865b087110d65488f54868749747b2415b82b60d0c25780a7201e068411f83058cb64b4414b93072a260c121a1c43502b636746e48d910cb641dc0da8ae11baa1ee43de87e9080a373c291815d068616944148dbb138e0a6c6d944358916056a1a1c57724b9056e0ad88b1014e062441f8ba482b7201c6e88d9d1b9236cc25d81bb0cb649743de87e910c6056c6e7851d0b424da42bf8dbb0e3e03c4249834282b706ec92e87b90fda196c6e085f11b2230346dd815b1b5210d4142800d1fa522c680780a6900f029cacc86631ba236746e4890500a606ec25d920b01e21ee43de871f0fa6218c45888071b9d22c62f88ac71b2236ec0ad813f06fe0adc4b7487f893643da402c49b05a11f0e0b3805306e2000c21a44398b4210e23bbc2890cae4e7a3a5c49315d51c0e59b932c887305cc02981bb0a3a482c21c89528d374b8c1b1468f9932204c7d589428cf31a3c84a4589896e014c8fb445f82e6117a1c4c38911de052a2b7c7f71fb1110e3bb84428a87097400243d5896e12645b44387a89a0adc1c385430e5d0c1632d8fd9207a18b2053c3d50916029c7578e7b060a196c202956d1eb23b8c4a692390b1221fa1eac3050096029c73d8f5b09760f547d08eaf0be208fc7ac853b0a7a238c0bc92bf1dc6421c3d881b30f1a15bc7988b5d1e8a3c3c83191b11ebe16062498a3a8adf3d6c66084a9171a3d7c8318f4487ab029c7ad8e7b060a37041808ee307aa238c7ac43058cb60c14ab683050916029c7578e7b1a9e196c77181b50ade00c418e92091eb23d5425093c68adf029c6a7830509161a6c6e04305814e196c6a78e7b1eb615bc6e08305077e12a45d292ad0b5a16747ac8fd90c5214741418b7a860b029c2b78dc11eb639ec77181bb0b020c147ac4581814e15bc7718f5b1cf617c475785270e062f3433c8f548adf029c7ad8bbf24aa4d6c3d486b306023d647988f4502aa3d544028ee2860b147446492be835316846c640a783522f0405342d18f5620bc59b909483530b4424580a70096196c182815f03522fac9de84931f264894202844184c63cea0d4c48b02be196c0d4823f0a36126c458884b1dd90c16168865b2ada029c168848b009601a4202844104f20c1424d84a71c9a45ba253d2391d823ae2182ced52a6a1f0a168c0a705a20c149a88e6c878b3a2428e8c43059a3fa42548b8d0ef616744838e8c860b0b44053802f00d23a246c183011cca09e424d906d1ce10b46053856f05a23ebc2498f9326a23c6a168c0a70ade00bc025865b0be2057c91d87b30f561ebc4118fab1f461e9425393d5046e0c14249922523f621f403785cb01963f6431482830dee05340af8fa1237a3a9c75582d10789129e05082390146129c75d456f814e196c2b792ad09f20c040178dd11b9e264c28e8581222636ca2c0c65b1fd212a42ce8a6f1baa568c4ce934d0e9629c22b7c0a700960f542b78581135639348898ed4935726ac5c98f72935700bc52549899ece238c7b2458180d209e22b7cc611b390f5605085f10472077c034812b0cb60f542b78bb111061c3422785810222108c554458193123a6a2b7c9ab1b390f562f8865b07a209945ee8dd107aa3642053c65b0ade55b4053856f0916160472b8d2b006a196c7329077279e06d490493331d1a06a474187b11d0e2f943f488291ce1160624585811a56360c34dc4050d3515be053865b0ade160469583bf09523a0c24a85ad1fb20a0c57c4aeb95f2471c141882f0e123f622c0c3011b0515be053856f0b023994744881b1d0d259628e88c98b422c8a40dc5a10376147459192e28b0315bc01a80a70be216047328e572412312a2c0cd2f1a4e5604692456f814e34aca188d82814f196c053956d014e15bc2c0881b1aba357c28e88b189c63e4c2c492ec9037196c1df84a91f5e16b42498fd9050619c457c8f648b03196c956456f814e) (ReplayFast.packedGroup 6 0x520c3338cd306064bfc358903d243a2774489443388c2020c21986ef1e7e10f4381474b8ba20a2c48c443d88c2020c0628669046e16d478f879913ba124c7a7815f08791c0e23080831fd23dd45f58be50b723de47b48f7d092a230a377c46101063582219c461010610cc6b0846101063dd4a2d8f6908c2020c5c78f1e8867118404181791f26124c95f87b10f1a4e4c51d8f791efa14742cf84328d93146c44c862c8d730a245a043d387a631cc0d5468f852e06b4415842a8d0f018499e92a91102565412095aa8cc7097401687a51f365064ab3463585be18d4174464b884e107c37e45958b2a3c6a322cd451abe34fc6ae8033037625949454387870e01da302c28f1a1117866af8d5510be34ca2e3cf1d06e23a7a1fccf3d06e23a9a15bc2b70cc6192432585110982127459785c707f20a022cacf1d1d9625046a24577841615ae77f82611a91149e1c390df0cc65134377910f28ca2cbc00a8c06870f198ca268f99056e4c5ca2985f1070e3e4485d9479050223342f58015268d0e1e3318b2f070e12749ab450d9ee650ac77642d99b9e374403b90df0a360adc331864b0e3e06a416c8d9c835312ec0dd81a92855112e6aa8d5f0f8634ca21ac2712122127411b43e39daa3cec79b82fb1d4d0ece76a8d491e7a250479d432384e2508484843059daa3cec0008f3c85a313b423a42bb9a5625d46aa422d80ee358ca868493045a0d6a15cce711e7a3b5435c8d4884cb12642ca415b859a5364069829b1fb1034e98387c8814f06b455d40938f6e08ca03bc0a700ee020c32d80d327ae06546a78dc1012607345f593bd1d5e3cc4249840504c64dbc7ac40938106029c06981951b8201dc9eb8d4f0052012c7ad815b1eb20dc4757818101263cc478786872361056e04180a700ee034c7ad84bb032a37049eb8d4f0052196c9ea85f1046e3cc47578493182d034e32d808300ee3b8c069848b1d5e06d40ad815920ee3d7c61f8f590a4625ec2d287e7105203947988f45164a0a6c6a7862d005222620adc08300ee034c05383e31b81046e257830481a7020c77180771eb6034c6e0811b1eb225046a784a12b0a18c208dc0831dc6034c6e08f5b037612ec32d85f11d5e05642938887119e1eac08d8f31267644347af411b8cb6020c03b8be507a2353c7a28ae9114e0a0ca7d8f5e81a7020c7ad8ee3014e56640c481a1201e3cc47578f450c9a3d62041c05b010616c49e2849301a600d40ad811b02b6034c02d808317d610d20adc0d3014e01dc02d808327ae16c45f593c509263524079d1d71a89020e03b80a700b64f5c04180d301e6056c01a81a309360b447d5811b04233cf45ba8ea68347357c69988c11ab9056e07980d3014e016c041865b1fd2024c4ce859d02aa065c1328211087a3f6431482830dee3c6c5f08e9e81e7029c02d81810126034c01a80f309364d4477f811b84c64c143d187ad10621c0a079c0a700ee016c0c0809301a64f5c6a48d450d0e475a049c0931fd1034e053805b032a01dc9eb81a28127046c079408380ee196c98380a700b64f5c0ca8541033216d49ea85f1046e124c04187690fc6034c15c87050e2a0aec7ec828305d64c2426d856b0a5e556c2f093190d260a0419b834119de1914225879481072e8c6848dd11b22098c017888880b7024c02d808320ee196cad1848b27a6023c7d78ba5092616748fd85cb163e274430289c88107101402dc09300b6020c69f93511d95020e049805b0106196c191815b28563eac40243239abe1a3c6ae40838126016c2f8865b0106028411c8d3f1dde012c4034083812617c402d881b0f563eac04195811abe056e9a88f1c81073aeca158d3280b7024c0478077014e00fc250863102b60b341d9832300b606bc28694932431016e57f805b243214ec2898f85067a09ac04143b38126056c2f88c1907663bbc1b18e9b15de3b721d9c0a1014e17c411c807709424d5c0ad82cd18324f142ce865b0126023c40d880b08461ec40aa90a682b701dc31885030942024c5f28ed51e7a56042be8ea717de3cea049c077014e056c04983b307c7403c25781a1060a48621d9cd9d0cb6122c83b8ba51b22375449a81b517b1056e05380a10aee056c1f181890342403c11c83b31a7e3bbc01784bb15f6364a1d9c581005e098c24d86ad07663c722c0cd5f1a66352c3268d5c87c736746848dd1005e2bdc836415b80ee029c250815b1b3a37449e2859d0b02373c3f28dbb06470f8c19145819ba206ec03b8bef183236444a48dba8aef01dc05385770b0236cc76a8d491e7a06240d0900f0376012ca1584bb24323a9c3bd83690f721ef428d815d0816168485187e92712153a2c0c0770aee029cacc8d9d1a1237440178af7297e0eca2bbc15b17ca36ca21ad3511dfd092669f8d5d281a357a105c2630491024e049820b118e3bfa105c0a72b32068e68486ad1b51024e03b80931b66056e0d18bf281272c9403bc0a70142056c04984350aee3d5475785811e62196c1058d4f0d92124c03b80708d9308dc9de874a8b03024c0ad80a70142198c105945e8aef10d4049815b006a1b243b385771d6a355432d804b0b02124c8d88f168b0308dc9de85808ecf024c0ad80a70142082a364c435006a024c0ad80a70142082c2bb8eb51aaa3cdc02586c88d0f124c7d7420b847e196c983820b0d0e)) (q (ReplayFast.packedGroup 6 0x12f48e0889c8017168428e81bb001618f493943bf8f5e1f143d287b30fe6098414583191fe208c4002849316a10e4eabc828080a30c640284211880a3dc206dc497299d008610883bf01b603141c98cdd19b610cc7ba848b1ee600849c086691eee0ee639086511d3a2a4c20c9041256e23ea010c3bf0726008406d8211018a336c66e84331eea3cec89a87b90f5a031405083eb1e962dbc78d43938772008495f87ab1f5608441df80db009603141fc8ce119c610cc7bc84bd1f52227479e82a127020fcc334947712de0e4ca41443380ee196c11f87c9179211ca1fcc021257e1eac7d587b10f1a084406d83f9281206cc7d78a3b08663df435d8b5d1e9d10cea0481b300963ea47a086bb16ba1dea1fcc0db1fa10bc61fc8f3a8423111c21987ab1f56036c01082f11fa20842178c0db088e10cc3d58fab004244d47d782f0888f10cc3d787a50f563efc7d18fab077e036c01085b1277a2fac9e2864f088e3a9c89a8ebc888f01a4018847f226a082c7ba8f1f1fb631fc1438ff71ed20dfc223447f9e763cfc63f84bd28020dfc44e8f37088f0a849c282808867057c1df8021257e2ba475c8fa11e363dcc1438beb1e7510b67cb9409097a3de21dfc0db21810ee606d939285f3196c79f42f19ef23e8475e4177893a3cda06dc4930042012c06280db02ee01dc7ae898f0cde3cfc8d88f1e82ef036c249849d02ee2fac1788c091ed10bc65f58669004201a417884a9174e0b5407842f1804200c478f8f792402098447287a305421eb436e8b6f1e9d05de010804b018a02840bb81c31f861e8c3d681c11e7e3c7c1438b6f15d20ee47a741c18cb601c20bbcf1723623cda06dc493004205dc24e80db133e3cdc62d8efe81b712f43198beb0cd200840258069052208844d2869d05fa568c150889d0f761e9406d908882ef18cc249802102ee267c798866917d61d5c337948328ee3d7cad186b10ca2135a0bbc02100623e4c9a88a651e36013e3378efe8043008402781770382124c25084a31eaa4e2c42187c1111a3cc4177cbeb0cd23d540298cc3198212f405289a523720a44a4182210d62030415082b322fe02a47d382ef036616e489941c183821312139d37f04e62cfa177cf5b1ebe483c7aa425b94764e4c05281e9054e096c74c92f3256e41042088a27146228bc2168a2484b70efc51d80a5054e1324050937d04b63d7ca24865326fe046212dc655078e28b417795468383013c51d939302ee0294010866926fa08647988f5b1ebe0a9c39084471e8a070412d8a6b152e182c542425b9d324bcc8208a2714621d3c51741c194764df43349393014a188c31081c1146228cc517874f1d32289a0e0ca3b26fa4e4c05280a11ffa2c140e0421994764df43349393014a2434a2482c126fe188c310940704b6086479b8f410e42176c4428a8d15121d3c74c8a5484b751249bf80a1054e070411191f5140107060e080cd050e282c979881e838328ac5448a8b25e61cdc5464177809e02940108f5d121a5124251951f05823da49bf8f1f1476507ca038f7d152a3cfc32b82870232188c5098a1b08fe285208cc5f9151e17fc54340a5aafe01da027c433009e0a443348beb04423024a1094831abe269434e82fd1aaa0bc46b0404f814a0be40278d4b02ee10cc0188d491ac20a2404b865b0f661eac4118fab1a8a155c6ae85f1080a08dc24e85e0814b0be40278d4b02ee10cc0188d491ac6358414480970cca55643d58493238e0d6a028c23116a20012027c2f9093e13f46a584bd086607a401881771a920a2415380970f661eac4008fab111a495c052835b17f62fe46ad8051009e4d0c6a18d57019e096c0e0811889fb13f41538d4889fb0be46a584471a91127e21982f9093a28ec6a58d491ac60a9c223c653093d10ce0108d4e85f3008417c8d4e87e719a436e42f99a8a0a5417c8d4904da097c14383f30cb62ed436b8b2a87e7352401880c5014235841f58653054e057c7fa42f98cd20be4a108d5485f32fac6af86690dba0a6c21d9365290635844d2869d05e345fc9078d62851b05e486542199e62547c79e4021843200843348beb1abe0a3424984c9046e16743818d5c851b008410c8beb1abe1d5c3378d631186357210cc02104323522129ccd7092a1d8210cc4330042061eaab8d44804310cc10c818700423cec1468a3b27263d041298f3c851b124c250918912aa3cda129c1790a3a167c4738efe804302842308083030e094c31884a1160a486451d93930986134c47e85130042242a129c72b02f20be4aab8f16830f118404180c50142516c2da828d080a0fcc0c38bf70e1a1b5482082f1087a0a9c47f825310d510f679b935d1dfd0fce0af83f31e6e3d9c8ee8eb487e7057c02982f91e7a3a9c66b923523950be6a6d888c85e33d04839801d1ed50a362da8461018a1c6c0cf916b09fa15b210cc433087a118406282f90926128403d866904320fcc4ee82f128ee0a34a41421997d619a423080830e5619c437782830b72111ca1b82190f091cae7b2935d1e351bbe23080830ce24624141882f13d63efc9c586ee85f310f4230808327024df43348beb17ca08dc13982f88e0714742fdc17912b6449a17cc461010617ec17c92ff0e561bbc24a844927151bbe23080c509f23dac7b28f670ca2138c5dd443d88c20314334829128ee) (ReplayFast.packedGroup 6 0x3b8c7788021003a038ea3b8ed48173016c01085cb0116014c05c8ed5019e3bc40718ee319ae125422440e39de2128c160804101c6176c521860308f2040654486110cd20462067d3ff00ed02e601080c5019e3bc403b80b90582150432d8bc9047d033e0108b0b006213aa05cc0211dda031403b84a30cb60ac49e393cf1d361b4c777401d96160072045c05b00423ba202dc021018a016c05c80cf01160124029835b1ece35540dd94490082038c040909b08f2276c4f185ff13cd022e0a980cf0172022c02d8e510d9e357a067c111009602e4045817f097a054c166805b02d60084050884b210e3944249823902021dec0678f1c8173022c1138b8500b6022c0a9951b0b5614b40628669278e124c15d408b80b6054c04580b90cd213142518d5c817305fc045923f1ec9022e102857302fe016c0a98211043e12642b9803125161eac7d58fb105560aa47df84bd00a613f40458457061649740dc87b10f1a05ac05c811303de205c42985db090e141c41684cd0a9902e6018928b0f563efc1188979059a536405c84db058211cc2458bed2b1102e62b9803125161eac7df84bd00a613f4045845706163eac7d881b90f621fa43d787c50f6a05ac06f80d10172099414688470dbe1a8430e863b108a4a0424342659f563ec415582a91f7e12f402984fd08ae06e42b984ab0bb6121c281850725e2214c2ce881706ae07ea10fc03125161eac7d58fb105560aa47df84bd00a613f40458457061606e43da84b5193e18ec2ef88470a3e1484283884f10a6211410f88168463124c9c5421192f208142458eb4840b05fc018820504224a2c3d58f670017204c7d584bd001508467b2820582fe054c02982051ca23dca102c0312412014c25e82cd251602c43d58ebb1f563ec415094630ef651dc8d78f1d0b9608120bfc15300b600c4118817f042212dc029826505473dd40588f7884cb05ac01093ff0c8a09942ca421182fe08c402d8153004208449ff89890c8905fe118805b02a605fc7b2848b12f23ad20bfc2b702fe2a546b0423180b65404118815302d60e1c1518f711ab212ec0dd908685470e1c0298e511ef108c602d815302d600c4a8d93ff1ef20f747b4405b8462054c02d82a30062482402984b702d60084062808f1d5e3d6494580b1240e1eac7ad81b31f563ec415094630362426400f91ae854700c490480531d5e14cc7288f5b0b5626149a7423180b63d5210fc11309ca0c5c06f42119ee22dac5ad88d482a708440a980310546087c11882a51eca482475c42a580624a2c4bc87ab0efe3ad2118cf7512f23af210fc211043e3da40298e5109163de210fc2a302a6087c1188f64843f0a8c153805b00624a2c3d58fab1f623d5431f821e854708440a9802100623cfc79b8f3b07c612f402980b1047b122c79e421180ee054c0b58021018a023c108823d05462ea406282a30356196c03b80a120ee3ebc4208b5506922422151c1ab014208e40ef89b6847b01dc01080c5091608fc29d8b870256082c13694e90c89084603b83e30562122c1d94153806217c40a98f3724123a9a0a9c1530be2196c03b82111d6a06d432d90df181a146c45d8864842300c40299209080a303475d8eab051220720a9c4050422054c10f8231854e1db210fc16b00623d9cad087b90f5a025c1438f168423054c0b582111ed208c43d5821e842308440a980311ed23de47be80532412207475e82890e263d3a108c1531ed205ac0298211043e1eac7bc8231844e481210fc0311322025a108c6e9242a482a0a9c4051e6e014c7288f3c80b7054c10f8f370042118402d907f0f563efc0a98211043e014c728805319ae125458d422789264d3a10fc21120fe1ebc419802108c2016c10f8f171ed232ac249866928f64174a3b89a529063d9c7b586b111d9087e83f87af10661eac7df802108c2016c0298cd720b63c7a108c21120fe1eac7df9051043e054c7b291ed12f2172c11394771e71089ea3b848b1d49087e83f87b10f1a1eac7d581bb18a20d0a108d07f0f621e343d58fab0042118402d8211037631445b0421182a60084230805b018a08447a1948513bd0846010846100b600c424f848b24123af20a9d07f0f563eac010846100b600c423f815309c6087c1088f6d1efe48242458ec284230084230805b20fe1eac7d5847f043e135c15087b3104600c4108920924ba06cc0b58405044e3b1c20f823c844f10147948ec7050e14cc11e85490725054e23f907f0f563eac010846100b6054c10fc1bb24ba3da20a9c15302d641fc01884d7054a0a84010846100b611fc67287ab1f7e3eac10884b700a648240dc84fd1d7a101479482310479054e83f847f0f563eac010846100b6054c2b981bb24ba2daa0a9c4d708fe41fc3d58fab0042118402d8031043e49740d9920902a5087e24f8b6a82a70084230805b20fe1ebc018816b16f20a941508ce50f8a1eac7df8fab08aa0314047808b096e014c0dc84fd1d7a087c11380b30462054c11ec7231e9908c63d787c50f66208c3f98319047a08c210fc2a505463394062808b043e02cc7948153a13214e40a9421f8f16170410f44fd8d821bc226bc47f20fe1eac7d5802108c2016c7d88f68893f10142458eb712f23db223fc95f20fe1eac7d595a1111a3ad4223c48b1ecd087e3e2879301a2087c08987ea87f3))) (q (q (ReplayFast.packedGroup 6 0x33cc33483c680e300c401084bd014203fc0ad80711dda05c40c58f4a80e300a402584bd016201c20adc00f059a536425e923b210e1eac0dd8fab1dda31dc63c91bd23fa51dc14886690542125c31691af1dd21ac41128ade81ff028411c93d3210d01c616680a11dda05f40c5877a806300c4010804f1e7a007474484bd014219bc3348eef07a23d340b890870366512c11c404f897a0a9c17982871e3900c601084bd003a00c415382f3050e39b40108031097a0a9c1798287051201c4363804e80e344d43dc84bd054e0bcc14382891062257c585828300523c2438d81d90b9611a426d85b5249d013ea288eaa8063013c0d981bf037601c407f944b006101c600e8e710cde3992027c021097a421c2cc804f0ef616641418633085a1ee438d849b264d013e1458171009e3b2a018c66f1d4d008600e8021006201c47458f791eba056c1158f4f046216641458f1e846306cc0df944b1d7908ae010803100e23d740ad8f7904563af40df859912ba264479f422b804200c40388f5d02b600741998e8a82b73de425d802900963dd415195771de23af41158f4f19d60074745832107163cfc78f830d050e056a115cce919ca087e0be849b23f9056e0d9859880e300840188f7909760074745802900960edc7b4849900e23af42f882a31de23c7c24c84bb0052012c1308a8323622da4472828b03660a84115877a80e312ec01481bf16d2098478f40318052007403b815b0cb6087c0388e8919c23aec0188f7323161eac7d78077092612748e38f6680e3087c0ad865b0052007425d80711cae06fcabb8e8727aa08dc73884931b2501c611f8077043e196c014804b04620dc408c8eb5093201c413085c6846301dc023815b014208c421a8cda8463056c03b821f0cb600c475c8b750f761e9411394211ec9089e9008f1a843f056c32d930700ee007405085f1047e14ec29e821f19b63a1c06995830c52124c24e80671eca3fa422081c0843f01dc0ad865b047e14ec29e93070052028410f822701a6560c7ec862909260a0c03390950cf23fa43d781770f4a42fa113c0470645087e11f853d0a7617c432d93070052012c00e8c4308660f142498e71236239b20adc15b1f5e124c0dc83b3009646c42ca415b80ee087c11f851b0372196c02582cd02b653642ca877b01a618a437b82270f561ebc3d88fab0f4a1e34286817d0a9e16749e284931fe1089e145954116823bb210fc08f03724f4c10f80a103be08e45ef89b70b760de40d7421f83724f4c1d98faf04c6124c91241b98cb601dca108ba502ff4434089c017076900860508d611abe008469f81bb0c8a0e1c2f88d4504da35240ef825f13ad00866b08bff003a34ac6af80770062357408985b91ac605fc0cb8d45004200ccabb8d3282ff35746a58153922a3512089c0770cb64f147f4849306b635248e380938f56016e9d28d44806316d457a402180ee011c32d80bd01a60e2423b862925ce124c078835a80174a2c00587aa803b054c02d816b006212ec0dd9087006200840a9805b022600746a78d6120fe56043d58d3300162fbc6ae4031822600c40498d490042353c6af801d28ee30fc2e591ed1ab9024e0a9805b0042044c0188d4f1abe358400e895f02fd00c6010801d0062024c4c0403182a6016c088804b004200c40498f591e1e4a2c1308ab68127012c0a98b4d00b50086010815300b606e4088804b043e3de478f942b04c2024a10fc01d02a612749c2802100b606e402583f9054e0a8472891af1e79008620280208423070c13689ac840b06ac17a41ef838a142c24e82cd29b20d7c008850f0d7a2fd4334958908e24d4a010c15300b606e4088816b02260084062808f040a0b34a6c81ee840b028490881ab07d606c20f7c01d093a054c06281c506be142c2878011134a1af20dcc15302262ffc00e849d17ea016c6a281b91abe06ec90c81ef0a6614c42978d33248241643009477116d07be0a9805b0226007401080311aba092450741b982a6044c02d801d269e35744bc817faa4a34ca0a9c01d00ee046624e8fae8227007406286310942044c03b940b06c24f1426785ab1171044e089801d09424d3c08c805b02d600745f281531e7e3c7c7bc85e5038d054e00e8be500b641fc3d58fab02a63c74ad08efe82a700745f2805b0226028490c8b050a3614cc45b94672aae3a9a08cc01d06ba3d7400e835d00b612f45f28f5b1e1e3cc40dd82a7050e097c32992788227044c02d801d0c62140c250811902fe25e42be86ff02a505fe00e8f1b2aae2f9479d4119818a00741b08f59003a044c02d86310a0612844bc857d0232054e74f95251e39046600e80c52aae2f941b08f308227016c00e86310a0612840628f1f1eea15f47bc850b0dfe2e1c7ae40e38c461302045c5a30889016e0108ecb00b600740108d3f1de2555c5f28ed480b700849a88ee300b60084089801d093a07149c2808b1d363e8424e8bf529b2437c26981192b12038a08cced90cd21a7c29294828117007404592bf17de0084776408b80b612f40108113003a12749c2804b018a02843d583bf1f56227415091af07d63cb202dc0211de10076010805b01163bc4010805b1dd2007424c89e90381022e00e805b0042022c62d8eca82272c2c58140b9897a0e3c76a401d80b6008469f80b9289201dc02d80211dd2) (ReplayFast.packedGroup 6 0x118400082cd29b200747418cd11d6a002c77495330302447c1d586691f71002e00e8e83007e00d405081e9031a3d94005844680e32f94000c00108c2020c03880b11e7e033475380ff1e7a56040ad8ed481ff02c40668ea7000211840418f3f00e203fc0add3d7087903fe23080831e7e12f476a93330f563eac7d18267080a3cea066c48b0002118404180b11e7e01c401a8f3d01fe3cdc02980cd1daa518424a9164819b02c479e80ff1e6e014c000846101063cfc066920a81ff0004230808301623cfc038803527ae3b542f8800b1e7502c6038800108c2020c05880ff1d7a122c7bc8f1f050e4e943d58fab02b63da49eb84a117de3bc4a068f7482b700042308083203a49744ac8ef081ff00042308083016201c407f8f792b0206fc77893d71ed23c7c94e925c81ff00042308083016201c42028f751e3e4af43d787b110661fa407f905b1ed103fe2028f7501424f5c2508b051de24d0c7a781b501ca3df2058c001006a01c401f80b112be555c079c1e901423a7c0c6848b1e36002c78e40b18162000403893d72aae3c5c029888d019b1eec40a8cd680e300042308083003a3a2c73895571cd9000600080710146128c066951f1f5e3de2066c01d000201c4051944905821adc2e980cd1d16310c4558e88819b0b0485784ed019a1f3432d930709464f14a2485d319c222e42dd92410e4e561a066cceb19ce562c7bc40a380ee3d72043c48b1d7901c6000807129b23cf4653958b1e6101c600080712aae3c3a038d5571e3a323c649958a800300742b980011e6239c42519449058242bc26d830510d2048479b80850dca029479f82191476478c7a040018ae600040388541010e028c0668869094600740508faf14763a2c78f8f7d2aa6048448a8a0127f610bc7a740cda8920b04251801d1cca31e47788c7509da196c9e2958311721f7c86a40a38002028c058d5571d95028e051808780e21504000801d011e028403b8e7b1dc64f5c7aa87c31d5e060417b83a1087101c604380771eba3d640008ee328b63d5444687bd10c6007473d81990b6a048410d8419042606cc15384bb14da01c47af86552755021e0008573003a021c0518e65215e3bb2051c4a30432096a043d4490946021c8578f751dda21a4aac80fc810f3a1c5338e64800315cc00e81e9010e028c03b84a328920b0432d93c50ba6136c00080b1282e3a1a058d3070582512485794d109da16ec89488b90e4e4352051c01d1eba3a2c16090af09b600047ba4087803a56843dc87ad03761ef443180712752021c12f80a280e312ec00e8283050e0a2403880310145021e3298086814739b478790af1e35021ead087bf10020a9c0dd84bb24f20b9c14182870512109c038cf211e1219949e5405b8052012c00e87a30f7248ba027c669045251da018c51d18a500860108031009e3524038888d0f721eb402d4071806200840388d4f003a34ac31983b71aa9013e01880711a9e013c1ad8fd0809f00c40108d5f009e35745ff801d1a5618cc23e844b1a8a00cc005815b1a7d01c601880211abe013c6ae8035003a34ac31980a10346002c69f818100e2352417b8d4b051251f46b18a3b092603ca038c0310042357c0278d5d006a002c69f801d1a56068c5ff8216809f013c6a780870f721eb499680a30b9601c2051c28303b2352c14494771a91021e0278d4f0be234cc0df958124ae34fc3378d4880e300d43d68831012211a426d85f11a66262cac08d4b1a7e16d48b5404f98022ffc00e8d2b01424204249835b00a64e2c42187c1111a35241f28b09014500c60108031009e3c3c7ad80290c66316c1308f5517a63cc43349477134a0a44a4186b10bae030434682a111ca124c98d404f8042013ca6c8bd3191d013e0108031009e02c4014804b097a18cc00e80710926127407f8c8d1922033478b940122a6162442181bb010e1f0420140ff804200a4018804f016201c4249849d18b6299479b82610cd20a44472822105420bf2058c6331e3a316c1db8f6680e30084018804f210218cc0588b9101fe01c4649815198b6334207fc0210b2a03fc4a08c5b1ec903fe62d8ee881630084018804f0052012c31980ff18b60edc28c8eb480e3011c23a84ed2b0611dc2e9878903020542027c01d1cf6013c738866928423a0c62d8e6c809f44d43dc87ad003a4e9473640318052012c01084bd0c6600740508031009e3a2474380b12aee395c0388e71054e0bcc1f5896080e3007401495771cae14746208c4508c219a4a41891b0dee39dc0be91fd161e459a027c0310052012c0108071009e0bc425e82a705e60a1c07fcf1b0052012c2e3404f80e2008425e8633009e44d415387b905e61eb491d8155050e0a2405082f71e11013e0108071009e00c479d83b30302012c25e802901623284652863301420bdc10f877a809f013c79e407180620084319807101fe3dcc16694d902b651dc77785cb02e6126c8fd40ff8cd23dcc22a8029097a3aec07f81672316148c3d584ad139e065c118407180e200c411580210c6651dc2e581e51d722dd43dc8831133a0caa0f2d477052219a401495770462065c21d8cd306f2079410a83c71d7d08c6a3b82910cd218b4358846123922cc2115c071059a53640188021042f18cc0adc0bd030246fc148866928ee085c31689eb207a10ec19083790d8a)) (q (ReplayFast.packedGroup 6 0x15c00580010142016c6d98da90062370458084011a122c146e440318002002c6d98da904be015c1538c131822016c0188573052a021c48b8dd50e42167c05c8d0910d251246e4805311a21f246c840b980d209b4504405b8016000402d8db28163128c51d405b8002016c6ea8dbb0062015c0588d0912ce2c0a058c5b90cca000446f8a3b1b92128c6e08093880236a202dc0310a3a015c00087210b3e016c32a8dbb0df21d7c45188a121463eac409913525ba34246c888d70a962fa46c1405b801600046d940318016015c0498001010e375402d81bb00ae12f400580010062219c3e095a11b65021e33280868153195462a4093800236cc6ce89691b75021e14a93ca80af00046e9400b801600046e9807727fe181403b854100020adc16c404f8002124c24e8b69096e3722005c6692906013c388829100ae2cc411285410016362438086f728ee1ac4a6a84bd000236746098d910d26148c0da813d072a21549608dd080af19a4a41804f0e2251dc14894d5059a0004245808718261dec6e881750a3a168402b89bd0f92370457b8da900762dca02bc63329aa0a443349483009e1c4404382cd0ef605d4000848b1ba214742d089a50376015c6098701097a176c0498d09138e1ee441e886101524e2c828857f054218e42498dc1235e0bfc59393fb019a0c22049c4990b11021e005805b80023672027c00b0cd2520ca3b86b1052253543198541000237546ce8c13009e3744257848b2b121c746c895a3243a0f341eb815d0ca210443a2404f8002002c6ce8dd50b4a0a4431986690a8215cc39089170b7619445e1400b8cd2520ca3b86b105225354319854100022fac0108dd100ae002c150896f07e62472005c51d000237542cf8c13097a1504027827f003e08944688d9115be4ddc6e481b300164c3a02bc0010096014c4de8d08809f00046ea837f0dda1c741c58d91037e4b74468814110c100865f582910cd2520ca3b86b10cd6400c333401d92e61a4a000c04f003a02c402580010042015c62c947718ae562475791bb1d3d015e000848b0041013e02780930002008400e8beb026a4f4c33480b10052012c02b84bd2316481c3d581b51f5631d463c889d054251dc1489483095e09ec1ca8fc0809f024c0008021003a2fac09a93d30cd202c4014804b00ae12f466d8cdd1dda24b402787b90f763d643d687a5012e3c6c1419201284e48647b2401d816200040108057091600747538bd31d3d0076058809300ae00744968159036a1ee43d6897b15d2258c79d401d8002008425780b10052012c02b84bd003a021c2d880b902ce462c90387ab0f5a06cc7d58fa320de44d48b68ca31ce2329402d8493019a126c79840b98162024c02b8f3b134e3c6a058c00100ae02c40c38d48816300046008bff0042015c25e8beb0cd234fc11f94770522520ca1385390d6248740608d3306fe0a849d3409380021014010404f82b2013a043c057000202e469f40578002008402b8077056e015c03b80010042024c04382f9091642cca1083e2810f02c4000802100ae01dc7d78ba5092612742d5826300ae0004010848b0382021c7b240b18002024c01080571a7e35241168ba5126a196c245865713ca06d469940938002015c03b80210b6202c46a4865b278a0d6c3b18092816302c400080210b62015c03b93c50926127406d8f3b1eca098c0e040db8052000401085b100ae01dc00e852d28aa39c43b28e828163015c000802100ee122c2d893c5092612740e1808780ae48940e081671d69020e24e80cc80af020c79f866900ae3da4043804b28423d748dd8f1e8107015c7b4801d1d16020c08480a28107021c131804b01060004010849b22de489426d815502e643f47ba40578002008400e80b119ce3a2c67580a300ae56248924057803a3a2c05880a3010e00a404184f100ad033602382d12b0502c60418087092e000401080db1eea05cc8fd91570bee4892043c0011ac1020e0008d6119ca0004010801d0052020c7458ce91de2028c0e685b128aa3af47ba918b0f5a130c249849d00b612dc7b440838002008477885b11fd2020c2028f7481070004010801d1d163bc40e68ebd02ce21fc79f400ba76200c2000c001001600740678e8b007e028433494770522520c3588083215e2574382866f243a03040c6915c8107000400580cf17ca3da400e8e8b1e3e00cc01f80571de2048454a8071a8ee02c4a46912280af3dd402984b705460bec043400b80022a54038808327ae00040058f5500ae124c9c588430f820bba02bccc3059a5364090803f20aa047c9fd80570672253a041c00b0106124c25184a11dc63d542ed8589037606d47ad848b1d5d020e7e8800080e300040058633003a39ec02094490582128c5d78e8326fe176c53186031ffe0402005c035097a000400581350106482499987ab1f563e8c1338071152251ec7b240838002020c765935d17ca3ba2041c0010cde020c090800b026a118400080b18cd251dc1489483291a4bfc09c8c89032e0f0a041c001003a2f94741935d1cd9013e01a89ee8017020c0058053009e00fc01a90f501e5013e041800b003a395c00e8461000251dc02785cb115239da041c00b00a6007404190f51cd9020e0058053010643d4765408380a6020c87a8e9e81071184a3080010cde5234a3b400b80e2) (q (ReplayFast.packedGroup 6 0x47bc027409392fa084a03bc03900060284000858b0072013c03b8093009d028e01c804f00ef2ec44398076807300e402780032862357201cc04f0006028c0f4803900ee196c66d8ba11eca089c24c941c8073028c0258003014a029c0598e87022200e40f58f3a8167028c053942b0f7e2004052804f0096000c00081a106d23d2c15380b88073012c016804f222e19a40aa8038814f029405380a303d201a4027804b000600047ac8f730166124c5c48f3b06d20a743348e870256044425382991e96036c29b40b38146012c0018fd126863cec7bb825d054e44d432a822e814f028c027804b0006029c15381eb226a04443df880101723a1c0d08f4a814f013c14780031e7502960018f748147013c0c180031dd9013e051804b0006000405085c51b9e374c03b85f127aa033c3028d911b3a06e401681b5269e098402740a38096000c00080a10b8a373c6d98dd300ee196c2f880a31b7602949e28493093a128c6e48bfd1a1102960008d91000602846e7859d0b6a16ac6ce8dd104722522051c0010006373c05085c51832374a02bcef11ac23d3c7458ebd10da3cfa029c0c90205012e0258003080a3c6a025c0011b52012c02b80450146425c56b8f1d19263bfc0298ecb1e1223a45d88bbf083e39b432c85f11a8a24ec0fc8ebe8147000c78d405780ee014e001800101423c6c2c58f1e8097000c00080a11e36162c14780771e3d00e602585910222124ca2b844c8017044406840038016000c02b80392862358201cc00b00a6000c02b803903123af201cc039036a000c00580532b32015c79f8f1f04ba00b46738ceb07aa3da40528ae301450296001898700af002c0298541034208fc08d800b047e146c03b865b007207a402981890a821f54aca93c5093a561c38f80a50352015c7b340a58016014c0d080772afe00e40c495990a8216046a440578cb600e40f4800b00a6566403b80a103121f549e28493047216242ec86490542471c3fc823f0a82565424e95870e3e146c0d081a91e9a3c7479e814d0a55014e00580a500ee011402b803903d215040508bcb0cb60a3c983823f04da2f245f893471572124c4a380fd248a0ae4a88823903be082c02980a6814b015c001803900163a2c6b080a51e7e3f44147849323f2028a052c0030072238c7bc804b02223c7c12e82330f461e843e98fab0916464c75e40038a82002c0528135007207a400189711f9a445c14e8669002a51c4a418a2904fd000e01c80a5036a05742918135097a18cc0f4800b0142233c02b80031946329c6a4804b125a531c8c7840b0f7239c4059837f2146010c0d0877b01ca3d043328297166209f42a3944f044a0b2c37b870b0e020ce45c1869327de0e540768f3d09b616842a94003897a02942918039036a057446781350016495c41487b90fa631ac06e80030c9a069c08680f11926323c7368f211e3a199414b8b311fde562409c40f18072000c05281b524ae1efc40082a700ae082c2954003801600e4052815d097a148c0da88cf1052495c3dc87d318d6037409d8003001a42f41bf87ed00ae04d431981e90142352c7848f5104ba2e2433284931fde4d0c14b827d0a8e172c0ef83ad17c608d458e82db163103760d080871d19029605280dd1d4e002c0c480dd014a015c6a48039014a03747388ea711c608f206ec03903d2002c2a0959924aa0a3c09584f901e203747368d451e1e04444e589b481e3150427c803903d204ac72b8d331d5e04441b389b481bb002cacc8541051e13e492a8669053a029414c877b01b603746a794f11a550376005828f2b3200e406e86ad1299037601c804b0016566414e86690532036c88b815503d24954095924713620c642458e8881b74dac192836b060502e612e852a814b002c05280b9059a18cc01c800b014206241f594311a96122c4b48d5e817350c469940a5814a0a9c01c82cd0c66002c89a81eb04ba1efc08888010a5602e475581a11cad02e6050818907d639da052c03900163a7c0c494311cda122c6a288e31e39014e0ba816f1ced00e601c800b00a601dc049c1831de1014ea07800a807300e400581830126014c0058ee304a612547328fb30149024e005828f01263b54a188ae71f6500e6319800b0a8200e40c18c7918ea3ba45718ab4807318cc00580390ca602e458080931dd234fc06e86b28173002c7718f5516a653b4787820b1a9e26647a240398016029401c8f31159e3b8a052c1952b323b5201cc00b0a82024c7328ed51c9a00e488b866902aa131c2ce896a8127060c00540838b3e164a02dc09f04fe456c215838d2215015ea18800a806300fc498400b800200c403b865b00ae002c2d8951f277a342424e8dc90ec61e849008da8801700040188057091636440058db30cb636740da9077098a2e946ea859d126a195c4f040578062029400080311ba2147432d80770a82342402b8d9d03522c4c58a871f092603c46e440578002002c0188db31a1201dc025865b00ae4f14249849d1b92471c3d095671b51015e0008db31a12196c2dc8dd50cae19fa018c00100623744609800b1b66304402b8541095e0e5402d8d09226a2c0458187bb1b820a0c40a9589280218bc6e48083267e4d4a02dc001006237446098c1100b6562c6e0405b8002002c6d9805700b6024c6e4405b800200c45a18dd08063) (ReplayFast.packedGroup 6 0x122c060818302aa495418c805b01a206340d181a702221ad2068c05328ee172c33494830dee445c7e68015053a09fc1eb827b056628a4376814300260554869804a8183094c128811f0f9603fa029c32b01160344029848b031231740c1829726ea016c230826304da03043328579089e27d2060c26d0c6618ac31686b1178a4874060839122fa0b2c1a6833b02520c1c5598aaf0c6e2ac2068c18300a63174195808b052e4dd4329826301a219941ac89a281a3022c029848b0306069c62e81e5052e18cc227822f08421c841ac80d082c73a6c291816286bf125c5b942f7892e0cca029c2f700a50d6e1548285023d0bde195805b01160a5c3198541013602747eb8183008647d413d827f081a06b41bf838d07961a5c04385cb06b6098c30382f682c70b440b18e9a85ef0b9c42d82f686b70b4458b8e9a86b30794142814086570a5c195405b852e4dd4084805b06870a5c021809a80b7016c0e64235a70a101c247405b83060a5c02d8c5b06860a5c0c1805b18b6027c14686332432157456c405b808a45649688633046a08f40a0923f0272486424e85a7268e4e14481925f00b50006129825d043e07ac00082850466001201bc03704ba0444931800a86af53b43bd434984be09221a1c045268e0a32029c04b011e014a19cc08f0a82014a199c04d0ee90cae9ba810882c7058c46243238cb618a2190c51d0b42251218bc14118a203fa186d52d07810c2e35b92de846704443f887f30f8e1e9ca50800704650c262d0924d036e2542000c001137d0c1e00085f4860b00044704303800222fa156c00105590bfe000953c85fb00045d942fb800237d217bc0011bf10bce0008e2285e3000468a42ef8002309a173c0011bd90b8e0008de885b300046f542d18002377215dc00118390ae60008df0856f00046f942b1800237da157c001183d0aae0008dee8553000471642a780020aba152c0011bc90a8e0008c288533000468d428d800238ea13ec0011855099e0008e0c84cb000468f425b8002345a129c0011c2109460008e0e8493000468942458002385211ec0011bbd08d60008c2484630004688422f8002382a116c0011bf908ae0008e04844f0004700422580023402110c0011ae1087e0008de2843300046f342178002389a10ac0011c8907e60008e2a83d7000471441e5800237fa0ecc0011c0d07360008e308383000471c41bf800238da0ddc0011a3106e60008e1e836b000471e41a9800238920d3c0011c11068e0008d208323000471a418d800239220c3c0011c5d05760008e0282b7000471f414f800234320a6c0011c3505060008dfa827b000470e41398002384a08fc0011c2d046e0008d228213000468e4101800238ca07fc0011c3103e60008be681e7000461840f18002308a072c001186503860008c2081bb000461740db84be194c17440d1922e2dc2067c7210972168ca4d40c98cc61ff205cc0190022039a059c1d72a2e313a053c28706b1029626e84e10f3d002e015800a8147000472140a18002391a03bc00300ee022e0008e2080ef329ca6c80f9098616cc7a090c1269e3b547388f3d0972022c51b400380063cec00086da80af0184a7f888125523f5414b823f1fae0afc28a804504fe02740a285450d2e45ec61687f68013053c6d540039aba194c001804b0ca650c4004829508b62e2c84e8087047e116450e8055059a01dc02b8dc31b5609446ec825f143227b431090d92b52035a03bc04109463f1a02bc23f215618cc02b91d9258e1fdcaca8a190c5e4acc9f48a1b0be6287a02bd0ab0542015c7fc8ecc80af42ac1508a1d213a015c03b89bb028a06aa03bcff928b9015e02a82cd0c6600fc1838fc7192a124c50d85db1e32475c7ab4009809650c4329805721560a840048dab1e164cb43d9880105ca108420f8f27222a3b32004d0ab0542174412f82e30ff61fe43d687ed1f7e4cb47e980051b7a002418c8cd71b0a0c1c6e540578096194ca18823f00ee015c65b94a51e8d01de64b94a51e21015e85582a104be0b8c3fd87ad0fda015ca0292c71b86038444f405784be42748a594e700ae51246e18ee502e2227a02bd0ab0c66172c7fe80052706015c2ed8cd5294a3d5a02bca4507462732025c0011c8100e613a80248007000c6ae803905064dd46e74039850600e402a8419059a18cc14394e5192e22f4025909d2156021ca528b8b18fa09aca7f8f271e2208fc1bd836d084e11641e380d711fe2c2c38b84bf22764154343820110a239bca198aa114bd00e600082830071013e2ed8acc800700041418d5d000600e69ba8d73050e385a001c003050e0b3401c804ba13a06cc02a94ff0506539464b88bd294a2e2c0438f1123d608fc22c8f271cde146c0258ea102be1f5c8ce404ba8d644ec0a28f23029e4f6a01cd0ab00aa53fc84e8003050e0b34122823f117a09ac86c808706f611647938a5d11fe1c842c28f2280070a0c9ba8055182a529484e90ab29fe000c122823f1b860b34128899b04d64364043837b14ae294c6ec862108b2035a001c05505064dd4a7f8c15294a370c84e800313ea280c3328dd904a227fc11f86210cda11644124003a6ea097c6d54001809e00e405281912862012c051804f0072546400180a10002162c7a7900f1d160c6403b81e90256358402b89a1053a19a406d89b0814b))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc0b0951f000a122c2d893c5093a00a417d828d23164414862419197d604dc0454185826e07320b0c405009604de88a81d2826b098403480a11d1a3d7c24d85d1026a058475f81851baa0264850809d002206cc05687e11eee4ab4176826d0c4604dc565418582be054a0b0cf5f1d1a02841989139259213e47bb8dd5186e05e41c141359ebe3a340508261026a3afc89c81851baa1d2c7a841359ebe126c09a81611baa066c0ce832f1ea105860aa815389364b8209bc16129da3d4208dd23b220a441a08bc669091903d60b9851d09c6138426e84550112249c91d87b30f561ec44008823282a04dc3f4861d0ce61e7c3ce87cf1122192c37e81fb03ee321414480f5037a0e1431a83bd06ca0c7c12e811681f70184440926529fe041c07d40f99ac2194c6a44057941a174c7fe8a470bd21a1444983470f920782002c005021244540e98d5e800b042486f911516b215cc00283312592004407c811b00ae30040a9847b17fe1f2202bc33100ae44540cf913b1a95054e0e480af066213145e4846b0f1e09dc31540f98cb608fc07e862b0a7611ec49782eb0f1d00162b98109032200140c8911501f2046c02b8d4b02a6358a0cfc64f0cd2358c6b086bb0b3e247c390875f1a9106466008109255a196c08d8b59192a09c42da8191034614c4297924108f6004400a80ab0b9240dc8d0819f249e34aa0d1c9110ad1067e0d987150ad218bc28d828310ca34ca0c8c4ef0616479427f4005800a08fa07cc10901f2352415a83f281f3437c08480f90ae644544928191255a5084aca85e71ac635849078d54832303e42b99115124a03e45ac8c95222a0b346b18d611aaa1c842ed826d04162d7a0abc4930285046ea078d0881f315cc32d90df01f206440ab40f98cb64c1c2b9811b01f206469568005ab2a001207cc0f904ca1c6c5ea411b8ae61504a379595000a06445da811a83230924019865b0b3e0a5436440678cb62e94254942100ce0ed2002c65b222a0b1ca10800481c3038447f418d8cb60b1414a86491fb22f14316416d8bb62ef20b1c62d05064cb43d788330e1218a20abc0010449053e1629083015e006c02e931325ca07820a3c6652159016e39681dd00b5050e5408a6b097e2a4a094d3a90f224b0208fc49504c646641ed83328203044486e40ff893a0a32058c08b042a000411088eb021202c40e680f788020912072c4971f2503860cf9079043640049db85b681a317f43098b988027503c00940c1882a0b52009c013018208fc29e868125fe004a060c29f0e0e4bfc317401380265464a1282ce813f4a64399805b882a02ba009c23f002619ec346853b00b6000414f936126b2004400a94ff0bae1a5c13f4013847e004c029c05300b708fc14b8fd704fe0b3c0a3809c80a700049ad936126b2063c008853f0156161426180530949015e0018d6680a7015c000401387fa0002002c5eb2ab500060299431002608fc28d80c1013e122c2f880050602000412d81e51e9a0aa40f585a102de367a002c013047e027c29d85f10cb6014c062892f008a004c11f809f0a7614f432d930728622ae49a3894724810006009805b00a603440b6809f0be2122c0609431018a000413382f1060a06a417981b90222314427183fe80030344009809f0be2030432d943100a600041ad8265023e097418c82330b1a0012000c0d1083e014c0b68013013e122c18094310002092407f8253062e04442d088568003034406080130cb650c402980c501c206ec2c6800081c3222c02940d180260c04115409f8182004c11f865b00a6031404f84052ada1a3a04fc0c10026196ca188053018a027c0f480d101c2445c2e591cd01ca092415580ff04ce0944088859a81cb07a40ef80c501ca05b418c8abd01ee2a744a540f783d204aa072c1e903be3cb412d82b91e9a09740888157036e08ec07b82db157d0386009865b1fdd0346060801300a603145d881ac813f004c32d8fef0026196c43d80130cb6027c2658f9e813f004c32d8f9f0b960304009865b00a6031437b8627207a4fe40d6809f01a10306009823f0cb64c1c02980c5053e53b4441862d1fb21bdc38385cb02020304070812901a103060808013053e3f642e5865b0c5a1c5c441823f00a603040a180e50ace170c3238583098d0396157885b01c9050e08080c108c2004c14f8fd90cb6220c5cb41018026196c14f862d0e2e3f64a76823f260e122ca6f91a70b8630ea060c0130cb60a7c31687071fb2220c11f9307018203940808129ab12442c0a140c18026014c06280c117960732060c1290026196c14f862d0e0e220c11f8053221603040a1c013053e3f64a888045268e03f2094c013053e3f642e5865b0c5a1c1c37b88832a2253b411f851b260e50c4029823104ca03e40b788c503760114ac487c9180e03f2068c1d902c6089a060c2b70612064202dd25504f1004e009821480a70d0c10c401380a60a74acc92551f9a0a3c88b8669004e00540aa8183290609ec13f82b30dda0f5c0a18a290026122c0a3921900b6053c10f82d105c60b6415285a10a3a0d7a02dc053222e3f3400a829d04fe19a4a41827b056628a424583d70dda050c00986f728ee172c0aa828f00b607ac15490d31e99016e029828f28ee172c33494830dee445c7e68015053a09fc1eb827b056628a437681430026) (ReplayFast.packedGroup 6 0x38c0028307034e040e108800481c70194115407780ca08ac03b8005042a0a3491f821880ef0a3407b84050582501ca24806526fe08ac10c821501ee0ce4110816b0bb6512416084ef09d2128c20280dd014603cc920824500ee07e4196831905162db428486230ac6132203bc3390442150408b8077050e52cc0c982fa80cb0854122854103d2040c33785b501ee10140df8869093a0714002826d17ea08dc1308219014629f451d815f0142140490c80650e42038c56a855d26a506fe14690c1042a19bc0f480f70a82128c0818005037723ac04541858d96410474c88fa81ef03dc33781be827300041108be5030903de0e6808b01ee0014000822102723f741224139800208840ec8287051204e40dd821901ee08ac0ee800480cb019411a41dd8b6a0004110849b243214cc0af887d09b645ac0fc41d98002088407b8005212a1ebc4199043048903de07b81bf837608aa07bc08b0b6a2e94a2d80f68377086420280a303d2000411085f10472488c17d41b9850e036a03bc06900ee085a0dac2270372094c0df81b502e606ea0e9c08b048a0734200821483830b545ed40598b6a04dc02c8347069a066409090690426090c46581e6837b05640b882b88377097c44f87b3100231340e080db083e021c0f541a7830a0854002828d18b609120c2c669059a061424e94d9034e2fd45b28ada830b001410a8141014619a40e6849b0212056e1dc80a082830084202804a827b00840254123826e08aa028c5af0141008600280010442014401080978116073424d8190804301440028215000208840c280210ae6025c332813d052a245c136812302b623ac7a0413d812e19940288005042a06142b981c50a0209b405081238376022a04bc051000a08540008221030a0084a108087052a15cc48b862b121e0a34475920f1e8101460288541030a15cc0108669134a51dc04b849d010e0a6c48b8215051a483c05040978452048a028c0210cd208540c28087134a51dca4186b111da0282010c1f9000a00041108051005205f409e814100420c0c0de8096828308840028141037b1ebc41982452086073209ec00100a2001410a822102fa04f401481d300420c0c0de809683a708840028141037b1eac7df9401051905069469541028104f6332942080a306142b980010442085400281bd1ea204f4130954105161ecc3d587af0fe63efc3e288332802410c0ad81c1093a0edc02882e6837b00140008221030a07e42cf851d0052241a0ddc26318bd06d60dc828704a506160008221042a00140dd8185014604dca00883d0f5a4a341154185830a06d20ddc47d000a061405141b7a6a64d1c2e58011102218620d4d4ff096202b20a4c40f029207820d3c49d0981067e32985d10bb6125430d887110de1fb47df94a31fa5062e22781af15e103d62d080f482db196c5d289350a22220486a41638cb64d5c24981098e1e058a07cc72102d9014e030814f0156234c1208f83132e114c21540058212001414a818b254d001611f819f00a6001468482971fae10aa002c0051a9e04240cf82b51a920b146b080530542352c144898b006a025c3d9880101f210c46b140f99a9604240cf82b51a920a24029898b000a353c01a80970f66200415091151a7e3514295820b1a910016084819f056a352416280530542352ca0780051a1234fc9e88d45051200cc04b87b3100203e4873418b80a6042415a8d49058a358415080870026358c68486550316001469f8d45084e530414390f9113d062e14a823f1a9e062c33b86f30dd64874317418b802634240438d63052a014c6998109056a35241628d61058608fc28d872d031614d42978d5f1aba1c84494859f28de34fc4ca8add224e065c695418b810e042416282c30e5a004c6848d63052a014c15a8d491ac208fc0c5852d1abe1c846a2826d04160a1c596418b8a7e04dc69f820b0315014e08482c5047e17c429e853b034e503c02941a79a12042415a8d49058a0a846a280f91ff1067e084823f033e452c90f8280833f02bc084419d8cb643241628bb5052a333422c90eb003643c20c5c2cd01f21b8c6a581e91ac20a54043823f1ac6062c6af89170e42168c4948d330a6616ec1368b4e831700d40f48405091635746a28819050e1e6a0c3c4a12a1505360c2814d02122f94146414d830a062c0ce81871a9e0a641a4814c830f062c0cf8187054609f4ac5419f839a4e0c34284a117ea5624849419d83720bc465182ef2b15062e0008221006a06140008221026e08ac084828d09424d0c05085a524322c1428d890703f106160008221030a126c0c8808b030a00041108029026e091482185d1107206743da928d2a8207940c58818833b126c0008221005204dc23388390f6a4a3495f82d0830b06140e680690a825364146819d04ce09840a6419d893a2fd426c81ee830b073403482cd04c60a340a6c49d17ea5084136934313ee09c46029589140a182c4ff4137826e05340c24191a3ae091209bc137033a04240c881370002088424d91d7026e09120cec191026e16c49668ba501ef0a3407b8214829b04dc0a68161800208820a6d51f026e00140b08191033a23ac8cc82870299067609b828d2a3e00140c88161026e16c424e93852686130432780a1048a0a1c7fc8b670542108413d829503f105865f581370116)) (q (ReplayFast.packedGroup 6 0x167448381f9012209148eb808a80cb00cc230803108fa00041108005094a047c7e7808a80b301640188033092a0114000822100964f641154059811600c40198495000206441104045808a019426485b31f5e0164019803108fa125410a80a10bb619441398bac80cb01bc2da8045216600c423e803308c2129401580770d4e124c03280930142077c03380a304722f3410a89eb0e4219445944093808a00cc249800104421f8c03785b5008a42cc018847d00661184252802b00ee1a9c2498093050600cc000822101aa0912049c001044206f408581e480ef2a9c037c033008a124c032805921662e940374065800204241104059808a00cc230803108fa000411080590926129408486af005640045bb4059898a011601984610cd2199402285b50b56019a022c40500661994022866908c2019a022c02b008a00fc3328669026e066409080592042019438d809311ea0daca3940458cd2196c0188001044200140dd8214806700cc0e680f3008a52e4015406f830a0282022c02b09e242bc0238315061e0d1419b861f265e04c2019c04500660734025930700de0b34a6c8077012e0a6cac48fd8812f41dc9839589006211f401591250c5209348aa407780ee00041109217000a00a4018847d0056190405f829b012e449431484db0dee09348aa84a905fa21d204bc0bf05360b34a6c8031260e11f486a877301a6025c39380fc812f174c16694d9000200ac92080970e5d02fe16694d9260e00c423e8001005618b47ec824d21aa1dcc2e980d3172a49049738097a25212a405f81af127101de16694d9260e0a0c7ec958900ed01be0008221242e0014983803108fa00ac7d78ba500de0a0ca7283030c5a3f64388824d21aa11ac5ca924124be161c8da406f8062000411091991506099a019c045039a00cc51e813c80671674000822100560374079804b0042128c16080cd09b609140198a9501160a1c457958b05f6028c05e91bf126e06041154045839a19a432d80310002088402284a3000a008410a802923ce0bca022c02b0cca554c02386690cb609c4018847d0002088423b937f0c42188c07982150116028412285db050e2df45bf804b0042562c39b8917170100c602280310056038c0e6404580621184037865b012e124c24d82ff008a4d5c9e3800517ca019a04bc06f0cb600041108031012e001407893d502c61f8c04580a10eee07e2078c097000a00c42f8800104420bec115815902a6091204bc06f0cb6118401892ad051a12845f29357278e019a018c031042a025c0e680010442012c32d809700560a3412280f1000a00fc9eb8be50c62237c115808b02e6071c10e865d047d03c612280010442196c82188390f6a5504946823f03f208ac14a8137123615ba022c02b0936011417f409780de03fc7d7406f842a00c6037804b051a18cc0158021029a00c2037c06f0b6a3fa4015809701c7553c146409780de0004110828d28b6025c002406f8c6600ac14681392a9e01bc034814114f6019e0008221039a08ac04580a3014217c4033406f805618cc241800480cf24a417d4065805616d481081990242084c204813717ee41d40f390d90e5101462508004808b4f5c002402b80ca012c0718219005600140288493008a019c90b81cd231220bc41a8fa30f8e1e34361848b05f5014603384c4805708640788067008a2e4c088802b039a01442608493093a0a34026806e81e308640348045026e04ac0b7811100ce0194000848b01e206ac55140f180d2011409b812b02de04442d2873502820194000848b16aa08840d58aa50eb20402033c067008a196c0a0406784e2011409b80010cd2196c110806705a203c4116814d1616562c80a822680cf0004110865b0cd209c4022806701ee045c15d814d2b1650e410f411784e219a432d866501ee011408b82c12892122c09182ef2b11048e26d800104424afc3d987b110021e3400082210142169421387d9056206e415541178002088432d8669026e47b40da40f781ee172c02280010442512409b814d101206d207bc5cb2892087c2e8823c80cf05540b9806681c7048c022409188c22f9414d91732a1e16b203bc65b29aa5134148852701a60fea033c7a904410116032804b014601140338219039a147400082210cd217ec2ce84c680cf028c02282190002088428e8179039a022c2718245050e2084a979126808b028c032804b00ce011403b802106ba05840ae82a500420b0426d943c80ef019c0328b15008a0a32033c045051a0114033807701ee1274aac95150a3a019410c80e30116028404884d10441024632b8263005612740bc92ed0122136c8b387b310021e5c0db82450e9e4e8207bc00510d20a3203bc02115a60a32033c0650095011603b806709b6019402582190266147408b80a10b3e03dc11592ed0442011485a8119a21608fa08bc65f09b603dc9fc822a81ef01940258219287a0582071c59d0b3e4bd4050407780ce136c032804b0432008428e84a3000208840bc80770a9a0f042cf822b1476028203bc0010442091442e87b5113e2a54045406780ca0b0409e821900ce0b04002802b009a0194025822b02221264160800500df01bc3d187ad251a0582032c07700ca10145d2865b02fd01de032811901ed019610a806506720882032c0f7080a01dc1ae80650256) (q (ReplayFast.packedGroup 6 0x48e06681c281fb503c00080fd003a13143278041000a048c2e58b591f5e04f46e483131ba503f60668041000a048c6d9801d00820014091813d026604dc24e84930b96445407e8dd50cae372409c8dd2827b03342214139a5365002099d40f008200140918d9c8083128c0204123824604e423e813d026613ea09ec0cd024604e4475826300d20074778813704da445478f8ffb124a3df40848627104904e6066812308fa00a476a81331e7e070c8a94133800204dc00e84a9058e03048188cb90001048e000812302662d647b44133800204cc7748061093a4caa099c001003a04dc2548b5901f9048e066800102462d6479b412380020334034801d04c6194c5ac826d0cfe3c5c3118108823f3afc7798f77063a375208bc0cd1b65032e066844f0af22cea00ec001019a032c08f944904da00745ac8115022e145a08fc001019a5124136801d16b2045406584bf08e61994a0f826e822f18a43b895a2822b00048bb8c6f0bd9032e261801d098e1274a24866500b6045c00080cd0cca3254002826d04c627f4504843f0d5e507c800900d0db21b449f489f113f226b44fa83550d2a281c065811507621c9202dc001124a12bc02d4117898e130c0669449000a0be477f8c5b02ed042e066856a82130a1c4f6410796922d5c2ba8b4a82070df4524410183520002079c00100be0f3a078c4db0115039e066857681c703346da8f2d02ea365a070c001019a23c407088248183000447980c1015d03864269394803f0334081401d974a000411f801f0b7200740a7401f8002007400f84bf08ee11cc0088047047e155409985bb2592442a00fc001003e408c23d401f803a007c55385ba803f000400e82c905aa432200ec00107fa0074245801f008e11dc25f80010a22432200fc0cd0b5e007ca0f85ab026e512412381ab04da0bd425f8608803f03342d581372892001455c912503561984071401d891604dca24801d1572449420280f0803b41dca80800107fa03340009449026e040483394b7089e122c070846d01e600749d683c907b2039c00f91c2803b512424580f309ea040427684af000204dc083930729ba0072083c0cd000209c44268451067e0076162801c820304041418fd882030404a2480e1093a136c09b8005020e03dc6ce80cd289200146e78db30b4a109c0854107800a03dc0668029091604dc083810908be20643d8878d022e3a6c2d2842703160f9c57841178052148c45785510eaa1d445b34109891604dc9e981088217098c59a410995d21ebc3d291011ec9041e0668f3b026e04142d293390a36437a082c0cd1da90406066944904d903fe000902d015903de0668f6b1e8246646ea40f3826e004c078c2470356033400280e384da070c4dc40e1819a122c09b9449201611dc239950d04da011ca0f9501048e081206ec0cd07de1a0c1f8404180020334a54804100aa0cd41a78fc680630334018405d883e01a413180cd04da27d202cc665098d012e439804f000203340258ea718b23ad474f94a5050e4664002404f819a00046d98dc9182637446d494a504be0014136802d009e01646e985db0ca644546ea89250e422d7c64a8b6280b31b84000404f819a000460994a5000a36cc8f38dd3029e437a025c00110e624f4027805900aa012c251810511a50166066800504da01740ac80590ad626e202ec0cd00623ba45418eca809f0004a02800501ba4ab4138804f02be059402e80e11e92467c78440e18002501400280e11976324c0a88cea81c34ab41388b650c0101760668ca7297239c2027c0cd000209c4136805900ba3cdc2b595511e7e325402740dd819a001407080dd02ce0164651805c81bb033479d8f65233e3c6a02ec0cd00020e5c13681e9127a016406e8ca1194a3cdc6538f3d0ad60a8456480ad015e141402f805d20f610741aa8ac507ee10a415688270bba1fd456682a70c6617b2070c0cd01c2016479e8eff1e763cb448a91151e810376066800100b215ac13680dd057e2b02070c16702ca3d2a06ec0cd04da01642b580dd15810166066826d00b2001206ec001019a09b479b856b058a3cfc2f6804e819b29e400040bf94ea0002058cb590001028e000806111024aa446980a3020e3e0a051d17b15da02869598097ab2a08fa049c33d2335024637a8732811b23e43ae808d0eaa1d345ce408d8eba2e7c3ad8bd6811700a418640779b923d9c01485a1168901c6000805d03aa02aa037c59f1ddd018e60a8063181d019e29e823e80cb3dec6d68dd91b8e0c846c3403382fa00a40fa40218042004c6c14021800204dc04780211ce200cca3d81470cd20af474688410ca23a2a010c00100ca00140258e7b0042061c7458e83080239b2032c001026e023c0148263028e3a3432b80651d06454c745848b0cb605b42028b1f279e273a032c001026e31146208b5911022634a858e7b0366395c9e7849310fa47ec2e685cf0a52023202cc2631371011609b80450355012e00084a300820ea2022c001026e31cca5690fa806700040eb912c806328d46ce402b84e2107407040218002196c26389352139000600086690cb600c4019846103a50006022803308c200c40158059026e012c0008021007e048403280710161019610a815b01450006022804b026e028c28e8031006612540008221006a01942548ba50142) (ReplayFast.packedGroup 6 0x74c4bf80a28163094c023409f8922090490c408b83a6492490c40478026011a03ac923013d019e00c80bb0479011e0238116809f12fc07c4047808e07a40278047222a088409b80c1008201a423084a528523ebc09e811512da061202bc163127d011e0c280670a8201040238497009a041403a81b502b24ccc0f6887d23f61eac3d786a31f7e1e9491383a700ae043c42485f7090901d62f8806782720614082804100d24a343d787a50216489a02ec139251a041202bcfa30d4612cc0e5813f090216fc37384e6809f071409b8104808f061400980470082045ca588104808f011c034804108c212948608138808f011c0c2804101ca4484009814e808f04dc0e28185009e07640208497008e22d488a8220809f01040c280e5022d011e062824d02f60d5a020c00d038500b60bb9218803f55cc883401d8936475a006d40f003a003408b401da81e00340588dc9008200140b68263003a27e400f940f001a36a462d82191ba50076a078041000a098c0b6800d003a11ac4fb80b10932372200fc041000a03f426d940f001a07a4058802d009e11d4023812b0c1a007a027c041000a098c0b680fd00ae27b40f4801d08de12fc33f82db13ea013c10a94b6809f02c4020800504c605b407e940f001a26b43068c630cae013c0a38dd4805b00141318da91b9200b48a98ba51ba5015e1cb8041000a098c0b680fd03d2015c10a812b296e04c406289f506aa0df41b78427140a078c4f8405781fa0104002816d04c626b4a07800d1b521834058802d008e2f1c6e4801922a602b40d38dd2809707a411c819113e90036006804101cd003607e8041000a0034025816d03d204ac12489ac8097003407e8041000a00a4023804b25161ebc3d887a50f1a3f6c02b818500ce12bc9a381b5038a136c2d087d88097012c006813880af0034a6c8041000a00a400e8fdb030a06fc066806124ea300a025c00d29b206fc5b2801c801b003407e8041003a012c02b846b0d6e07a4095800502da174c02e811129a6311c27f405d8ba6172c5568499080a01d4109897719a213fa02bc0fd0082012c0068005011e00742e585d30baa015c1f4805d00eb07a49e780751926323c5e7407580520a1c0a6405d8222534c6238bce80af01040b680fd03d204ac0028057032201d402e8b3880af16cc02b407583d208e40c88aaa80af49f4387948e80970034a80800d01fa01040f4801d00962b44a668b64809700342788047003a223ca6b85d30baa012c27f804701fa07a400e8351067e49ac07680190479012ea6b804709e2223c07e81e9297206941a8834b01d2078400c80aa801b03f40f4801d0ba6012c0f5849d042207bc00680472a9a082c89495890826015c9a581c8801b003400e80fd008200142e58140801b0034020800501fa00a494587b10fd205cc025801d02da023c0f48c8f00ea260c09584d515363c840d586651562034c3298f1e80eb007464781eb0ba603f402080052a9a300c26d84af01163c72006c041000a03f4025849d03de08440f5801d0b960a1c4998bd10fde003410e8075008e082cac4848880eb07ac00e85d50ba603f402080050052534c01090d115be395a025c0fd0082001401480f1218a1e8c3d6928b1e3603f40208005005203c486287a30f5a1ae494587a71002479c1348047003a17542e981e9050e227c6268155112e01d42b98f4b009633744ab407581fa01d486f8087033a3e02078cf6504d2011c00e80fd00820014014808f0b964a2c3d987af10023c5c1438663189a03dc249934308ea03c47b34269803a03f402080050b9609a474180fd0082001400e85cb12663c5a134c029218a479c3d187ad25161ae413489331e4a093c78542699d1e39e4127c19d047d05360a6889e804300847444001849e0002133d56f000103ee07d8000813f027c000418d831a00020cec19d0001014e029800080af015c0004265927a0002059c0b3000105de3438000819b03340bb426187a6000212dc0cd160d094e44a800084a344ec000424d819a1852124c0cd11b5091606690d8848703343c1423d91a6000211dc6cd000108e60668422841f03341074237819a1daa11ac0cd074108ce0668ae484630334833422f97160002116c0cd1d5908ae4268000845356d40004227a5920002112d0f3000108860668f40843f0cc40004219aaa2000210bc0cd2a690856a8480008427333c0004211a9ee0002105d39b00010816a79800083f753fc00041db83b600020fcd46b000107d6a21800083df499400041eb941a00020f3d083000107968bc800083bf30dc000407580ea00020eec8930001076689c800083af4aa400041d5819a4eb20e9c881000107468648000839f033487241cda1f600020e4d0a50001071e066906480bf017c00041c5819a3cf20e1c0cd1e6106fe0668ca6837b03346da41bb819a39ca0dcc0cd1dad06de0668e70836b033475341a9857e00020d3c2c500010646066844e831703342284187858600020c2c0cd1e6d05fe066826a82f30334134405580aa00020b6c0cd04d905960668efe815f02bc00040ab81560002056c0ad0001058e0e4800082c3073c000415d83a200020adc0cd1b6d05460668d7a829f03346cb406180c200020a6c7b318da1eba0a0c58f17a23c6a09ec0cd1e7d04e60668f3a826726cc526806b13e9)))) (q (q (ReplayFast.packedGroup 6 0x12424d81230ee90076064804f003a00042e5849b024647ec17b8167005a3ad2027c1370002003402a8227172d007609b9115018200740278129012e0382027c01d0002172c09182f71eca00b6129802c803b00042e5822700c201547b2812305ed00060008137009e1cd4050801d00aa02ac11381b3018204a42e8809701c2029c0db9141036903860018f74812f196c04b9586814f013c00e81370002015411380ab0366195c05085d102521cd4060800d09f203840098e830076091c24a80a681c3138c8a08bb717723aec32d87211d790076000804f01420174009801d00750326009803a8143003427c81371e363c7473689cb0b3e028402a81df0936048c03f8b3c814302ac11381b30fb63a7a027c04f222a3c82027c001001a13e488a8e8d04423ddc09a84e300aa04a45a382271ed603cc1228ebf092a4de2000c1950076445411f804f04423ddc7908cf300023afc0b3889f0f5e20cc82180e0809f04dc11f80d3222a03040ca803b025a03dc09b823f01a604b488a80c1032a00ec02a80a901de032411381e70142038478d8f1d1e2e3c7c2cf804f241d03860778493007e015409b800d050e49c406a821d02aa009407090070fb904b60ca803b006a01740b28055007e046c07780c903ce01f42498185027a095c328883681ef126c091865700fe03dc8eb8a090cb63c743908f1e81df00fc08d800481c300fc08d807d01d603cc1b6817e81a709041124069830e057405740458dee0c8a017c03b091604dc20293d302a63b2a013c271098e09c401392ad068a16ac0178055008717c411e402f866e0d041388027255a16cc0c5867d209a16aca6c8345061e0c5434c8c7519de109c08785650ac203bc4078c42804f01a40aa800d073a09c40218027008a124c0698cdb005e21f4232803b106a131c3c6859d01c215346588523031e315a070c31114820c3c51c8399074a293c539820d0ef204c2022c2710989009e021806900aa13dc013803d007e0114070803b19b631d41868ce081c3015405584f7008601a4006839d04e208040ff84c900f20382021c14f0086015401f84f6808700340a7806902aa0e7419b8345061e0c54096869901da010c01d80d302a6323a096c14f00d206540cb81370076336c6478ce11962245488a8cee80d31a2c348812d026e01a4102814d8a7e08fa070d4d904e229bc07089f880d300341ce8337068a0c3c0a789c5029a01a40638c42829f1bec069414d80aa13dc0968227007a091a096c337068a0c54187800d073a03bc096814d1886031c48086fb02de3312063ca39018e26d20a6c337068a0c54187839d01de04b44e289a90df630f2077c0eb01de1a6401f414380be06a4056414181e6049a09fc643012104c619b83410315048624c8f54820301540908100820f0df434c40e185ba293a06dc151037a49440ad40c980a207ba054c055015900ee0068dc1022e00ec6e98da90192194c200887701523722064cda90076374c0068dc1022e04a42008dc88077093c6d4800d1b82045c01d864f0cb6374c2008dc9025221dc054c5d9013e074a01dcdbb019e373c08b80a91b3a05d420f82191ba600ec2458147035e37540c8865515e500ee0678dcf001a37046d4803b1b7602a46ce8175047e146c2628493098e16745b982191ba6045c20f80db050a019c064803980aa00fc01c80ac8153036c6dd80cf1b9e045c6098137000244542638dd1043236446ea80c11ba605a432a84210e4202a40e38b1081b736ec08b8da9019e373c0068dc11116360a064c49b0ba2032406d40cf820e033c26184c7001a3704609865b14f6077c1fa8dd31baa016c09180ab015a03840d1852d1b5201fc04f8dd10ba24acc2f1917b0e422d5a083c0cf098601446e484c700aa196c6e985db14f6016c6ea80ff080a52646e840cf8b5616cc06080cf1f5e12fc0e840cf8b5637442d98dd50b6a36746e981071b06033c2f88d90820f16cc6ea85ab1ba2374c39081170caa099c2da859d001a37046088c1300ce041c6e4813100aa00fc0978025097e114c9074131892e050a097c055007e02ac056812b810231f4002410782ae02fa070caa700c200346e08129024603846ce8137222a374490c80ab03ae2e9402d8da900fe027c1208ffd0ba2041a070c1e90252048c6098ba514f6131c02d941f1baa03842ad89108253014405f406980d204ba093c06902f101fe034816c800b01fc00240818102001203ec07d000902160428004824b049c002411d823a0012090c125000901ee03d800480f301e4002411b8242001201ec03d000900fe01f800480ab0154002405380a608fa089c1131749032e0f480ca821f1cd40e0410b84c206c2084c10900b9040e0b9812881fb097c0cf40f98236017207bc67f00b902f65b3805c80cf02f403340f18d8a040a074c8eb00b9039e880805c80ff015403f408180aa020203ec05500f903960c38ccc81c707ac64540d3801a3302066c00d198503160068cbe816300347ae40a386e6062a045c23304b605ac0dd405d819a03140588047098a131c04580a30be204e40e28047018a131c26280cd0162028c0208165020a410c1908839036e1ed40c4805d022d033606280b1008e018411392ad00590316327804703a6010404f85d910ee059204fc061013d02ee071877b02fa05c40dc40a3897e) (ReplayFast.packedGroup 6 0x60410480ab0032004403e80ec80af1cd4115822d00de009c02b820306ea08540558229039e00641a983e10792052c1944057802a04dc00680eb00ae01f6803811880df08ac1068207041e02e4055406180c2012409b87350182035c024806100de19dc33d8735026e0304802807d0db200341be8085017e010c5348a6b0e7a293203ec015026e00340ef8227029901be39a86d080c30054015873500c21aa461c4061809200ac3128735026e02841e34049802a00ac39a809100c20a4c03e804900de1894265871d0d520f1a037c07d0e6a0124037848b03b6024c02e80d7020e02342cb9005015a0b743a98a06811b035c02e8735097e401404684270265024e02a89350155023600684bf01f6185c39a900500ba29a4535873d04c62cca03ec0150e6a16ec060806f8046025a030c015012200ac39a80a700c216ec037802300fa017404f8a5080fb005439a85bb011a024c03e88f080df0054ac9806f002a564c776409f8e6a08e42108edc80c3005439a8061035e02bc04f807d00aa02ac39a8049047e161405188f0815f0054006873500ba2cec065802f046d01860e680b300c102b639a8a5b0e72012452e40a7852a00aa03ec03f00f9028e3128794811b015405481fb0119027e00a81cd0cc2027a050d3df11ba02ba04fc015001a13e44e089c5042e109c4804093802a1cd404985bb012f025c52e8a5b0e76294204bc09715321d5454040978e7a1d2453f4093802a01840e6866113aa270439e89d2812300ac39a81d504560644034804f045a0f841bb837500d6024404980150e6a16ec016805d104a095412e95931d95024e00a800d09f21cd42dd832704aa10dcac98901018e399a048c0150e6a00ac035806906ee06441f081d5039a1a2404880130cc1024639a802b009e06441f0806906ee0dd4035802d0246209203ec6d906fa0dec03e408d802a1cd42dd892527be1cbc32186770da2023202dc015208e1492015c091144600ac50887470e7a1d243a18a1d1442285c50f876f288e12fc02d402b8122288c015873500d2013c1ba837700b6287c39f8741143a12fc50b40918e6a01ae02480c080b726bc4f68a1300d60212024c05b0a222e92015c735026e00ac0608a2280571c7c0248015000204dc006802b143e1d0c5088207044a276450a857b1eb500ae0158a1d097e284c39a90051ff627b43078a1880571ce439f87470055018600a81370215014e585803a8093285c51187410e921cec015ca1f14224fb45104017801a3b8a00ac00d002e00540248043002600ec1fa934f04ca2984332865b00b629ac261802b047e17c42aa85591386057c029833d012608f44ed8019002215eca618e5b1cd1014e0a0812313ed012600a805d002a005c332802b0cb6075c0e98bef080a014c0a1829504ee027c0498625024e098c0c883af009623da015c01d002a048c024800d026e005c32d86650b6a430402d83f500fe4864504802b13f901260068015002600ec09b80170cb619942da812300b63dec789807f021228244fe86250e76281a016c03f00f9005600a801d0b6a02a400681a9047e14bc0308f45005a0122030c23f0a3602a40d48055002a02ac0d9801d00820a842da821f002e19940068137002600ec3278397051200b449580611ef63c4c73f8eb30842097c05b813b0fa20b82030c015043e00341cb8013003a24ac05480170252196c8bb813700aa07ec04880ab0cca00340208f5f1eaa02c439084210bb62e6c0ff8b0c805b046c01f819900c201f200ac129002a0a5411786010b9603940c984050e360154009803b002e196c0068665015201d4055823d1ff6024c54f8097046205fc24984bf00fa23c401f902b07da05548fd8f5e802b015400b865b080a17c433280a9022a08fc0a18075015607ec11e81912296024c54f809706a21b640bf84bf00fa005401f802d064a0e7a04bca9f01263f8c04240438936048200bcc0d080a010c00b8a7b047207a40c8800d0db213140ef80ad012e01440899177014227d4079817e8143034452b40978282296452b861313e9010e00b81e9067a131400681df0085005e00b80a1012e4ab48598a7b018206444568f7a814302842638573255a16cc0c880172b4617c40878bdb082e08ec13340a1898e16cc9568ef2812f18a400bc017098d01e600e803b23ae3b2a034c22b0315013e11580a2803b007402a80ab02c204dc00090c103f64ab4054813f0b6a087c0069115009e01ec03c9005047e14bc03480c3009200948b4821b0abe23c41114069803a00042da804f218201ec079819900c3091410d404f803a013c01f811b00f9013e000801d047e14bc0a185b500aa07ec05480ab004e003402491b3009e005413a807d024a07f4101938f07362922027c01d00aa02ac00085b5255a08fc298821f001a14bc02483c30c4a04dc860805103f602a409f80ff222a060c1418623009e15c40aa81b30926033c06a8e6d294e3c72027c55d283e013c193806127c6033a030c787064d013e7a8878707750126279916a805b009c38a86210b7a244200ec01300ba000486084930076475c11f80690286048c09b911501824ab42da8ba5004e01fc4fe8a091e3e03a407181e5067a00747bd802b8aea034c4fd401d824601fc50489fd0c9e04dc3a487210056090c05e40018002172c027801d044e)) (q (ReplayFast.packedGroup 6 0x402e869b0f5e20cc3d988010052023c17480211dd205cc02183f508ce4d0c32985cb00ee01147b44021800e017434d87b310020b7c15081dd03660ba43d887e9011e126c8eb865311b201e400381dd036619940b981f70b4207d485c8f1c803f00440068007001e000402e8ee31eaa3d7c0b9928d0f661ec440087e9024600ac05e82df0ca60a8405881dd14ee06cc92d8f5a802f0a2414380871e11000600a800d00220002007c015002200340078001a22a0002007c00f002e4a343d787a501cd005e006847d008e013430b91b11d95003e006801508fa011c7ac8fdd1e35001e00b81e9000e003c010801f0062107c00a8055015600fc0548027001a19940a38129098a019c0098731004a02ec125823f29ce1c6403d80f1158500c600a801f00aa02ac003803f0042003c006801703d210643bd86650026051c2628067047e539c38c811d020201ec605889a803f01fc0088017001e017420f866508320b4c0198031003e280c0d3827713e6051c03a8a090ca60e0200fc02100ba097400f403380ba0b5c16d8a02806341ac02e4021810e003a00fccb5002d003e0088015000e003400b81e9044208e40d0800f1baa3d7c7bb8f210d361ebc4198011001a3d7c1109043004e04bc24991d6801f00446794009802a00347ac4007802e0024020841f001a001c0438f448013004c00b8009000e017420f800f003e04440438d7c803f126c02e80211d82007c6bc4021802a021c6de400f802a005c0048013000e07a4007808710f1003e02e849b23ae260c07c4009802e07a4004802f0091002600a803300aa02ac0d98007001a005c33284c5098e124c028859d006a00c43be8217083e002401b91fb0b96003c0018f7506461c447a5400f802a0044007821709c639dc7418021188a1c4407a930d1d1500de00a8011002e085c20d8089006e4ea43d588131eb639ec7aa80c50a3a040ca0a84df09ca12cc36f857f0c961afc4484037802a3d62004c015002e07a410b877d0b5205cc8eb80088063005401a800d000e199426284f90066124c02a80ab0152009c00b80370062018c025878103e229bc4da82dd18fa27e2025c015000e005c0f48087036100c600a8017000e19942628493006a003427c8055015607a498485a9138a00c40d54037802a01040458821009d00d600a800d000e199426284f90926005c01a80370116012a027c01501b60102025c04110fa045a01bc2db14dd00d600a80070cca003400b81e9042e0b6c043845c8067051c003400b802a00440068064800f0324008801700663dec047800700aa02ac0fc81b30042005400881e9023d001e008802d002e0884019804b25c61ebc3e287a502e600d420d841f084a00842718111000e002c16b9262800f004411092e30f5e1f143d28173006a435c2719057022200dc00580df000e02d4352806d063609644018cf11019012e00a80111eed00ce008802d006a088400b8239001e00ccabd92e30b4214741868c490f561ec449384e10f1a093c0258e970dbe187405288910c9500ce0088015005a005c11c800d006606347c0403380220054748816b0066000a025c01101121154628922b1d2d00ce0088015044248ec3d787c50f4a3a447938111006e24cc2318072805b0044019400180023d7a00bc017005a00540088001006700347af402da22a005e0648017020a00b4047849b00f100b60088027020a00b40198b0b009e014c7d784c500961994641812f1cd651fc76740538022013c58580550156014402980871df23bac07e8ece80a700542498ba5126a16ec388930d0b962eaa027c011001a021c773404b802a000c77a4033805a00ec017c03d26b100b6082802d002e004c0178eef009600540168edd009e005c009859d1dda00ec1b187b30fe62c2c28e80330dee0ec433286290b96150c765404f80b2012e0088ef28093005401e8099035a0154055803d013200c60a2823e805b3b7401680150022003401384c50cca320c77b8ee7025e39ac4458ece805b3b740648023802a006c00182191de9006e00b817d092648ec3d7883319563b2a008c0130022008c141873500d618bc00d805d00fe098c02b88248037005400d802300220a0c317800d047e1fdc39a806b009201540558ffb0b0a23c401681ab0cc21a22016c069009e0dd4016401b8022008c0248735003602ac0fd803080370a0c00d805504fe017403f82630716012c029403180460044141862f09161cd4035823f00e201240068149028a487406e86ab032200c202bc7351ff5012600a8283001a04dc0008013046a08fc12887f70c5d00c606b8023802600ec0248011004608fc28d8057002a00c40b989630271015e00a803500461bdc008803100ae0a1c8308f1a80af005402e8165027204a42d2854f030a17bc42c4023802a004439a80010046012601d8041002200ae00682871e1d008e09b828303b202740cd805a803301a402783750109004600a802b001a012409b800100c200441ef820d00463d6c7ac80831e8900460158297002a003400884f900c2012400080cd00321df44e28015000200346bf8dc3004e19d40bd822700e236e402f841c80330054006804900023d6400a800d009204dc000801100563d6c73d851d0b3e20ec37c82951e890046030802b0092005439a822b045a04dc006805703fe) (q (ReplayFast.packedGroup 4 0x445408280010006032433284c5222a006c0298edc8007009402e800100aa069c001802d003a005c00c8029000a00fc007804f006a002c0b781f900ae007a007c001000a00fc0018011050e003c086808504ae0184008805b00c9000e0008003008d003e0088287005a0074007947f006d003e031806502e640e4019400580ba017c000806100c600b400e8011004e02040028021001e010c12b810d050e05cc01587ff006500a6000802f007a012404c809b000a036401c4017802601740008051034e00b4008804b098e193c01880290802005a018c011050e018400880650f6620040184065a65a00b2025c05f005a007449a804a80c706cc02f40618542017202fc0550155017600080a880ab000402a405b9fe600aa000c0010191005600a80e0804f009c0954003802a000a008c0110441015e00a81aa800f001c0fb404f80223682026c0150271012e00a85ba808f004400a8f80808b00540dc4043802a004467b4037802239aa01ac0111b0d00ce00381f28063001c172402b800e0b7a014c0111b9900360068f04804b004479040218022320a00fc0071381005e0088dda801f004460d4001802a00340008f59002a04e424d91d71e350006008805d003e000424d91d71e41000600f800f002e048c0004017802e0172000c007001a) (ReplayFast.packedGroup 2 0x9803b0002013400180630002010400280590b3a05cc00392e28003000c031800500b2167488a8009000205cc34d8007a072001a000c001002a01540f340098012018c001800500b216740b980070fce1eb444f80950512021c006400580061994262911501920014022800100a6008c76e40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33036 : (runProg 6 (evenMask 217) (s33036,get4 s33036 0) p33036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h52 h72 h82 h85 h102 h103 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z807,(R (R Z4794 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1566 27),(R (R Z6004 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2656 52),Z7072,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3854,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z4888 u8 8) u72 72),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1787,Z6345,Z1787,Z1787⟩,⟨(R u121 Z2936 121),Z7256,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4264,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1252 u72 72),Z5177,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2169 u108 108),Z6713,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u118 Z3186 118),(R Z7506 u82 82),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z698,Z4656,Z698,Z698⟩,⟨(R Z1469 u21 21),Z5502,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2409,Z6908,Z2409,Z2409⟩,⟨Z3312,Z7842,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4811 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1621,Z6110,Z1621,Z1621⟩,⟨(R u118 Z2790 118),(R (R Z7111 u44 44) u108 108),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z300,Z3887,Z300,Z300⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨(R u104 Z1851 104),(R (R Z6465 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2953 57),(R Z7314 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z602,Z4360,Z602,Z602⟩,⟨Z1345,Z5264,Z1345,Z1345⟩,⟨(R u37 Z2284 37),Z6743,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3219,(R (R (R Z7551 u44 44) u82 82) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z714,Z4720,Z714,Z714⟩,⟨Z1505,Z5749,Z1505,Z1505⟩,⟨Z2439,Z6945,Z2439,Z2439⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),(R (R Z4840 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,(R (R Z6205 u44 44) u108 108),Z1649,Z1649⟩,⟨Z2839,(R (R Z7152 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4032 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1187 85),Z5074,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R (R Z6542 u44 44) u108 108),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7383,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z644,Z4504,Z644,Z644⟩,⟨(R u91 Z1383 91),Z5377,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z6788,Z2329,Z2329⟩,⟨Z3270,(R (R Z7672 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z744,(R (R Z4757 u8 8) u72 72),Z744,Z744⟩,⟨Z1524,Z5848,Z1524,Z1524⟩,⟨(R u57 Z2497 57),(R (R Z6994 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3752,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u52 Z1005 52),(R (R Z4860 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1712,Z6285,Z1712,Z1712⟩,⟨Z2894,Z7192,Z2894,Z2894⟩⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,⟨Z1223,Z5116,Z1223,Z1223⟩,⟨Z2134,(R (R Z6634 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u57 Z3112 57),Z7444,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z677,Z4580,Z677,Z677⟩,⟨(R u27 Z1400 27),Z5412,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,(R (R Z6867 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3291,Z7758,Z3291,Z3291⟩⟩,⟨⟨Z773,(R (R Z4777 u8 8) u72 72),Z773,Z773⟩,⟨Z1541,Z5910,Z1541,Z1541⟩,⟨Z2632,Z7041,Z2632,Z2632⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3569,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z815,(R (R Z4798 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1585 91),Z6036,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2660 52),Z7077,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3863,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,(R (R Z4895 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1811,(R Z6365 u82 82),Z1811,Z1811⟩,⟨(R u121 Z2940 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4288,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5183,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2195 u44 44),(R (R Z6724 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3194,(R (R (R Z7515 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4672,Z702,Z702⟩,⟨Z1476,Z5675,Z1476,Z1476⟩,⟨Z2415,Z6917,Z2415,Z2415⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z4819 u8 8) u72 72),Z894,Z894⟩,⟨Z1627,Z6134,Z1627,Z1627⟩,⟨(R u118 (R (R Z2800 u102 102) u117 117) 118),Z7118,(R u118 (R (R Z2800 u102 102) u117 117) 118),(R u118 (R (R Z2800 u102 102) u117 117) 118)⟩⟩,⟨⟨Z326,(R (R Z3984 u8 8) u72 72),Z326,Z326⟩,⟨Z1167,Z4926,Z1167,Z1167⟩,⟨(R u37 Z1881 37),Z6469,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2973 121),Z7343,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z612,Z4412,Z612,Z612⟩,⟨Z1356,Z5309,Z1356,Z1356⟩,⟨(R u37 Z2294 37),Z6755,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3245,(R Z7559 u82 82),Z3245,Z3245⟩⟩,⟨⟨Z718,(R (R Z4733 u8 8) u72 72),Z718,Z718⟩,⟨Z1509,Z5775,Z1509,Z1509⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R (R Z6952 u44 44) u82 82) u108 108),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u91 Z971 91),(R (R Z4847 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z6231,Z1653,Z1653⟩,⟨(R (R Z2855 u103 103) u117 117),Z7158,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z472,(R (R Z4048 u8 8) u72 72),Z472,Z472⟩,⟨Z1194,Z5080,Z1194,Z1194⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6566,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7401 u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4532,Z660,Z660⟩,⟨(R u91 Z1388 91),Z5391,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R (R Z6822 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3274,(R (R Z7698 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z752,(R (R Z4761 u8 8) u72 72),Z752,Z752⟩,⟨Z1528,Z5853,Z1528,Z1528⟩,⟨(R Z2537 u117 117),(R (R Z7002 u44 44) u108 108),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R Z1036 u82 82),(R (R Z4866 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1737 u38 38),(R Z6293 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u104 Z2901 104) 118),Z7197,(R u118 (R u104 Z2901 104) 118),(R u118 (R u104 Z2901 104) 118)⟩⟩,⟨⟨Z507,Z4160,Z507,Z507⟩,⟨(R Z1227 u8 8),Z5127,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2148,(R (R Z6647 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z3132 121),(R (R Z7454 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,Z4596,Z681,Z681⟩,⟨(R u27 Z1404 27),Z5431,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2376 u102 102),Z6873,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3297,(R (R Z7780 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z777,(R (R Z4782 u8 8) u72 72),Z777,Z777⟩,⟨Z1547,Z5961,Z1547,Z1547⟩,⟨(R Z2642 u116 116),Z7047,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z824 u72 72),(R (R Z4802 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2664 52),(R Z7085 u82 82),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3873,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z4899 u8 8) u72 72),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R Z1817 u103 103),(R (R (R Z6375 u44 44) u82 82) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2944 121),Z7282,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z576,Z4304,Z576,Z576⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5189,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z6733,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u118 Z3199 118),(R Z7525 u82 82),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z706,Z4688,Z706,Z706⟩,⟨(R u85 Z1487 85),Z5734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2424,(R (R Z6925 u44 44) u108 108),Z2424,Z2424⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,(R (R Z4824 u8 8) u72 72),Z904,Z904⟩,⟨Z1636,(R (R Z6144 u44 44) u108 108),Z1636,Z1636⟩,⟨(R u118 (R Z2805 u102 102) 118),(R (R Z7130 u44 44) u108 108),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4000 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1175 85),Z4948,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R Z6506 u44 44) u108 108),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2977 121),Z7356,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4448,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1367 27),Z5361,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2310 101),Z6763,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3262,(R (R Z7645 u44 44) u108 108),Z3262,Z3262⟩⟩,⟨⟨Z723,(R (R Z4738 u8 8) u72 72),Z723,Z723⟩,⟨Z1513,Z5782,Z1513,Z1513⟩,⟨(R u104 Z2470 104),Z6973,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R (R Z4852 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z6249,Z1657,Z1657⟩,⟨(R u52 Z2864 52),Z7177,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,⟨Z1206,Z5085,Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R (R Z6576 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7424,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4548,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z5403,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6842,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3278,(R (R Z7717 u44 44) u108 108),Z3278,Z3278⟩⟩,⟨⟨Z758,(R (R Z4765 u8 8) u72 72),Z758,Z758⟩,⟨Z1533,Z5857,Z1533,Z1533⟩,⟨(R u52 Z2557 52),(R (R Z7017 u44 44) u108 108),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3441⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3794,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4873 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1758,Z6313,Z1758,Z1758⟩,⟨(R u57 Z2925 57),(R (R Z7231 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z511,Z4184,Z511,Z511⟩,⟨Z1234,Z5141,Z1234,Z1234⟩,⟨Z2161,(R (R Z6651 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u121 Z3144 121),(R (R Z7472 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z685,Z4612,Z685,Z685⟩,⟨(R u91 Z1424 91),Z5463,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u102 102),(R (R Z6894 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3302,Z7789,Z3302,Z3302⟩⟩,⟨⟨Z789,(R (R Z4786 u8 8) u72 72),Z789,Z789⟩,⟨Z1551,(R Z5973 u82 82),Z1551,Z1551⟩,⟨(R u52 Z2648 52),Z7057,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z828 u72 72),(R (R Z4807 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z6098,Z1606,Z1606⟩,⟨(R u52 Z2669 52),(R Z7090 u82 82),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3879,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1135,(R (R Z4903 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u52 Z1828 52),(R Z6381 u82 82),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2949 57),Z7296,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4332,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1324,Z5197,Z1324,Z1324⟩,⟨Z2222,Z6738,Z2222,Z2222⟩,⟨Z3203,(R Z7533 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z710,Z4704,Z710,Z710⟩,⟨Z1501,Z5744,Z1501,Z1501⟩,⟨(R Z2433 u103 103),Z6935,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R (R Z4829 u8 8) u72 72),Z909,Z909⟩,⟨Z1644,Z6185,Z1644,Z1644⟩,⟨Z2815,Z7136,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4016 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨(R u37 Z1972 37),Z6513,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2981 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4476,Z639,Z639⟩,⟨(R u91 Z1379 91),Z5370,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z6778,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3266,Z7655,Z3266,Z3266⟩⟩,⟨⟨Z729,(R (R Z4752 u8 8) u72 72),Z729,Z729⟩,⟨Z1519,Z5806,Z1519,Z1519⟩,⟨(R u104 Z2481 104),Z6982,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R (R Z4856 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6268 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u118 Z2887 118),Z7182,(R u118 Z2887 118),(R u118 Z2887 118)⟩⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,⟨Z1214,Z5090,Z1214,Z1214⟩,⟨Z2112,(R (R Z6629 u44 44) u108 108),Z2112,Z2112⟩,⟨(R (R Z3103 u108 108) u116 116),Z7429,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z673,Z4564,Z673,Z673⟩,⟨(R u27 Z1396 27),Z5408,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,Z6854,Z2359,Z2359⟩,⟨Z3282,(R (R Z7748 u44 44) u108 108),Z3282,Z3282⟩⟩,⟨⟨Z766,(R (R Z4769 u8 8) u72 72),Z766,Z766⟩,⟨Z1537,Z5870,Z1537,Z1537⟩,⟨Z2594,Z7026,Z2594,Z2594⟩,Z3447⟩⟩,⟨⟨⟨Z183,Z3833,Z183,Z183⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4882 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1762,(R (R Z6324 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u121 Z2932 121),Z7242,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4240,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1242,Z5151,Z1242,Z1242⟩,⟨(R Z2165 u108 108),Z6684,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z3174,Z7488,Z3174,Z3174⟩⟩,⟨⟨Z689,Z4632,Z689,Z689⟩,⟨(R u91 Z1428 91),Z5494,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z6903 u82 82),Z2392,Z2392⟩,⟨Z3306,(R (R Z7825 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4790 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1559 27),Z5993,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2652 52),Z7067,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,(R (R Z4795 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1570 27),Z6005,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2657 52),Z7073,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z191,Z3859,Z191,Z191⟩,⟨Z1095,(R (R Z4891 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1788,Z6348,Z1788,Z1788⟩,⟨(R u121 Z2937 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4272,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1253 u72 72),Z5178,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2170,(R Z6717 u82 82),Z2170,Z2170⟩,⟨Z3187,(R Z7507 u82 82),Z3187,Z3187⟩⟩,⟨⟨Z699,Z4660,Z699,Z699⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨Z2411,(R (R Z6910 u44 44) u108 108),Z2411,Z2411⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z872 65),(R (R Z4812 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1622,Z6112,Z1622,Z1622⟩,⟨(R u118 Z2792 118),Z7112,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R Z322 u8 8),Z3888,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1154,Z4917,Z1154,Z1154⟩,⟨(R u104 Z1857 104),(R (R Z6466 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2954 57),(R Z7319 u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z603,Z4364,Z603,Z603⟩,⟨Z1352,Z5265,Z1352,Z1352⟩,⟨(R u37 Z2285 37),Z6747,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3233,(R Z7552 u82 82),Z3233,Z3233⟩⟩,⟨⟨Z715,Z4724,Z715,Z715⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨Z2445,(R Z6947 u82 82),Z2445,Z2445⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z964 91),(R (R Z4842 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,(R (R Z6206 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2841,(R (R Z7153 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z455,(R (R Z4036 u8 8) u72 72),Z455,Z455⟩,⟨(R u85 Z1188 85),Z5076,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R (R Z6544 u44 44) u108 108),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7386,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4516,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5378,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,(R Z6797 u82 82),Z2341,Z2341⟩,⟨Z3271,Z7680,Z3271,Z3271⟩⟩,⟨⟨Z747,(R (R Z4758 u8 8) u72 72),Z747,Z747⟩,⟨Z1525,Z5849,Z1525,Z1525⟩,⟨(R u121 Z2516 121),Z6995,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3754,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u52 Z1008 52),(R (R Z4863 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1726,Z6289,Z1726,Z1726⟩,⟨(R u104 Z2895 104),Z7193,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,⟨(R Z1224 u8 8),Z5117,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2135,(R (R Z6636 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u57 Z3116 57),(R (R Z7446 u44 44) u108 108),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z678,Z4584,Z678,Z678⟩,⟨(R u27 Z1401 27),Z5414,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,(R (R Z6868 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3293,Z7768,Z3293,Z3293⟩⟩,⟨⟨Z774,(R (R Z4779 u8 8) u72 72),Z774,Z774⟩,⟨Z1543,Z5918,Z1543,Z1543⟩,⟨Z2636,Z7043,Z2636,Z2636⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z816,(R (R Z4799 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1586 91),Z6044,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2661 52),Z7081,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3864,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,(R (R Z4896 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1812 u103 103),(R Z6368 u82 82),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2941 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4292,Z560,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5184,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,Z6730,Z2207,Z2207⟩,⟨(R u118 Z3195 118),(R Z7516 u82 82),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z703,Z4676,Z703,Z703⟩,⟨(R u85 Z1481 85),Z5677,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z896,(R (R Z4821 u8 8) u72 72),Z896,Z896⟩,⟨Z1628,Z6136,Z1628,Z1628⟩,⟨(R u118 (R (R Z2802 u102 102) u117 117) 118),(R (R Z7121 u44 44) u108 108),(R u118 (R (R Z2802 u102 102) u117 117) 118),(R u118 (R (R Z2802 u102 102) u117 117) 118)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z3988 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1168,Z4941,Z1168,Z1168⟩,⟨(R u37 Z1885 37),Z6473,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2974 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4416,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1357 u82 82),Z5323,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2296 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3258,Z7633,Z3258,Z3258⟩⟩,⟨⟨Z719,(R (R Z4734 u8 8) u72 72),Z719,Z719⟩,⟨Z1510,Z5776,Z1510,Z1510⟩,⟨(R u104 Z2463 104),(R Z6953 u82 82),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R (R Z4848 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z6233,Z1654,Z1654⟩,⟨(R (R Z2856 u103 103) u117 117),Z7162,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,⟨Z1199,Z5082,Z1199,Z1199⟩,⟨(R u57 Z2067 57),Z6568,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4536,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z5397,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R (R Z6832 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3275,(R (R Z7712 u44 44) u108 108),Z3275,Z3275⟩⟩,⟨⟨Z753,(R (R Z4762 u8 8) u72 72),Z753,Z753⟩,⟨Z1529,Z5854,Z1529,Z1529⟩,⟨Z2541,Z7003,Z2541,Z2541⟩,Z3433⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4867 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1752,Z6301,Z1752,Z1752⟩,⟨(R u104 Z2905 104),Z7201,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z508,Z4164,Z508,Z508⟩,⟨Z1229,Z5135,Z1229,Z1229⟩,⟨Z2150,(R (R Z6648 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z3137 121),Z7460,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z682,Z4600,Z682,Z682⟩,⟨(R u91 Z1421 91),Z5432,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),Z6877,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3299,(R (R Z7781 u44 44) u108 108),Z3299,Z3299⟩⟩,⟨⟨Z780,(R (R Z4783 u8 8) u72 72),Z780,Z780⟩,⟨Z1548,Z5965,Z1548,Z1548⟩,⟨(R Z2644 u116 116),Z7048,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u72 72),(R (R Z4803 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6076 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2665 52),(R Z7086 u82 82),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3874,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),(R (R Z4900 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1818,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1818,Z1818⟩,⟨(R u121 Z2945 121),Z7285,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z577,Z4308,Z577,Z577⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5190,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6734 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3200,(R Z7526 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z707,Z4692,Z707,Z707⟩,⟨(R u85 Z1493 85),Z5735,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2429 u103 103),Z6926,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,(R (R Z4825 u8 8) u72 72),Z905,Z905⟩,⟨Z1640,Z6146,Z1640,Z1640⟩,⟨Z2806,Z7131,Z2806,Z2806⟩⟩,⟨⟨Z406,(R (R Z4004 u8 8) u72 72),Z406,Z406⟩,⟨(R u85 Z1176 85),Z4951,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1969 37),(R (R Z6508 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2978 121),Z7357,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4452,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1369 27),Z5363,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2311 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3263,Z7646,Z3263,Z3263⟩⟩,⟨⟨Z724,(R (R Z4740 u8 8) u72 72),Z724,Z724⟩,⟨Z1514,Z5783,Z1514,Z1514⟩,⟨(R u104 Z2475 104),(R (R Z6975 u44 44) u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R Z4853 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z6257,Z1658,Z1658⟩,⟨(R u52 Z2866 52),Z7178,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z482,Z4088,Z482,Z482⟩,⟨Z1208,Z5086,Z1208,Z1208⟩,⟨(R u121 Z2102 121),Z6577,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3100 u116 116),Z7425,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z670 u69 69),Z4552,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z5404,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),Z6847,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3279,Z7718,Z3279,Z3279⟩⟩,⟨⟨Z759,(R (R Z4766 u8 8) u72 72),Z759,Z759⟩,⟨Z1534,Z5863,Z1534,Z1534⟩,⟨(R u118 Z2573 118),(R (R Z7020 u44 44) u108 108),(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3443⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3799,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4874 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1759 u102 102),(R (R Z6321 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2929 57),Z7232,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨Z1236,Z5144,Z1236,Z1236⟩,⟨Z2162,(R (R Z6652 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z3150 121),(R (R Z7473 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z686,Z4616,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5467,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6895,Z2382,Z2382⟩,⟨Z3303,(R (R Z7818 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4787 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1552,(R Z5974 u82 82),Z1552,Z1552⟩,⟨(R u52 Z2649 52),Z7058,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z829 u72 72),(R (R Z4808 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1614,Z6100,Z1614,Z1614⟩,⟨(R u52 Z2670 52),(R Z7093 u82 82),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3880,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u118 Z1136 118),Z4905,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u52 Z1834 52),Z6449,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2950 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z592,Z4344,Z592,Z592⟩,⟨Z1329,Z5199,Z1329,Z1329⟩,⟨Z2276,Z6739,Z2276,Z2276⟩,⟨(R u118 Z3204 118),(R (R (R Z7546 u44 44) u82 82) u108 108),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z711,Z4708,Z711,Z711⟩,⟨Z1502,Z5746,Z1502,Z1502⟩,⟨(R Z2434 u103 103),Z6936,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4836 u8 8) u72 72),Z936,Z936⟩,⟨Z1646,Z6189,Z1646,Z1646⟩,⟨Z2819,(R (R Z7138 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z5057,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z6525,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2982 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,Z4480,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5372,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z6783,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3267,(R (R Z7667 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z733,(R (R Z4753 u8 8) u72 72),Z733,Z733⟩,⟨Z1520,Z5813,Z1520,Z1520⟩,⟨(R Z2484 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1000,(R (R Z4857 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6269,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z7183,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,⟨Z1216,Z5091,Z1216,Z1216⟩,⟨Z2117,(R (R Z6630 u44 44) u108 108),Z2117,Z2117⟩,⟨Z3105,Z7434,Z3105,Z3105⟩⟩,⟨⟨Z674,Z4568,Z674,Z674⟩,⟨(R u27 Z1397 27),Z5409,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,Z6855,Z2361,Z2361⟩,⟨Z3283,(R (R Z7749 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z768,(R (R Z4774 u8 8) u72 72),Z768,Z768⟩,⟨Z1538,Z5871,Z1538,Z1538⟩,⟨(R u52 Z2600 52),Z7036,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3449⟩⟩,⟨⟨⟨Z187,Z3835,Z187,Z187⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z4885 u8 8) u72 72),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z1763 u102 102),Z6325,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2933 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4244,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,Z5154,Z1245,Z1245⟩,⟨(R Z2166 u108 108),Z6686,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z3179 u54 54),(R Z7502 u82 82),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z690,Z4636,Z690,Z690⟩,⟨(R u91 Z1429 91),Z5496,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,⟨Z3308,(R (R Z7826 u44 44) u108 108),Z3308,Z3308⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4791 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5995,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2653 52),(R Z7068 u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z810,(R (R Z4796 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1580 91),Z6026,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2658 52),(R (R Z7075 u44 44) u108 108),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z192 u72 72),Z3860,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1106,(R (R Z4893 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1789,(R Z6353 u82 82),Z1789,Z1789⟩,⟨(R u121 Z2938 121),Z7259,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4276,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1254,Z5179,Z1254,Z1254⟩,⟨Z2188,Z6719,Z2188,Z2188⟩,⟨(R u118 Z3192 118),(R Z7512 u82 82),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z700,Z4664,Z700,Z700⟩,⟨(R Z1473 u21 21),Z5599,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2412,Z6911,Z2412,Z2412⟩,Z3314⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4814 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1623,(R Z6116 u82 82),Z1623,Z1623⟩,⟨(R u118 Z2794 118),Z7113,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3976 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1156,Z4918,Z1156,Z1156⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6467 u44 44) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2955 57),Z7334,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z605,Z4380,Z605,Z605⟩,⟨(R Z1354 u82 82),Z5282,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u37 Z2290 37),Z6748,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3234,(R Z7555 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z716,Z4728,Z716,Z716⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨Z2451,(R Z6949 u82 82),Z2451,Z2451⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R (R Z4844 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,(R (R Z6207 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2850,(R (R Z7156 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z459,(R (R Z4040 u8 8) u72 72),Z459,Z459⟩,⟨(R u85 Z1190 85),Z5077,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6546,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7387,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z648,Z4520,Z648,Z648⟩,⟨(R u91 Z1385 91),Z5379,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2342,Z2342⟩,⟨Z3272,(R (R Z7690 u44 44) u108 108),Z3272,Z3272⟩⟩,⟨⟨Z749,(R (R Z4759 u8 8) u72 72),Z749,Z749⟩,⟨Z1526,Z5850,Z1526,Z1526⟩,⟨(R u121 Z2523 121),Z6999,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R (R Z4864 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1734 u38 38),Z6290,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R (R Z7195 u44 44) u108 108),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨Z501,Z4152,Z501,Z501⟩,⟨(R Z1225 u8 8),Z5119,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2136,(R (R Z6645 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u57 Z3118 57),Z7447,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,Z4588,Z679,Z679⟩,⟨(R u27 Z1402 27),Z5415,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,Z6869,Z2371,Z2371⟩,⟨Z3294,(R (R Z7776 u44 44) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z775,(R (R Z4780 u8 8) u72 72),Z775,Z775⟩,⟨Z1544,(R (R Z5926 u44 44) u108 108),Z1544,Z1544⟩,⟨Z2639,Z7044,Z2639,Z2639⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z819,(R (R Z4800 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1590 91),Z6060,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2662 52),(R Z7083 u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3866,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1123 85),(R (R Z4897 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1813 u103 103),(R (R (R Z6373 u44 44) u82 82) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4296,Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5186,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2211,Z6731,Z2211,Z2211⟩,⟨Z3196,(R Z7522 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z704,Z4680,Z704,Z704⟩,⟨(R u85 Z1482 85),Z5693,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2420,Z6921,Z2420,Z2420⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,(R (R Z4822 u8 8) u72 72),Z898,Z898⟩,⟨Z1629,(R (R Z6141 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u118 (R (R Z2803 u102 102) u117 117) 118),Z7122,(R u118 (R (R Z2803 u102 102) u117 117) 118),(R u118 (R (R Z2803 u102 102) u117 117) 118)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1169 u21 21),Z4942,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6497,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2975 121),Z7347,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4432,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1358 u82 82),Z5326,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u101 Z2304 101),Z6758,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3259,(R (R Z7636 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z720,(R (R Z4735 u8 8) u72 72),Z720,Z720⟩,⟨Z1511,Z5779,Z1511,Z1511⟩,⟨Z2465,(R Z6958 u82 82),Z2465,Z2465⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),(R (R Z4849 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,(R Z6237 u82 82),Z1655,Z1655⟩,⟨(R (R Z2858 u103 103) u117 117),Z7173,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z478,Z4072,Z478,Z478⟩,⟨Z1201,Z5083,Z1201,Z1201⟩,⟨(R u57 Z2076 57),(R (R Z6573 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3052,(R Z7405 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R Z666 u69 69),Z4540,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z5401,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z6833,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3276,(R (R Z7713 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z754,(R (R Z4763 u8 8) u72 72),Z754,Z754⟩,⟨Z1530,Z5855,Z1530,Z1530⟩,⟨(R u52 Z2544 52),Z7008,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3437⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4869 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1753,Z6305,Z1753,Z1753⟩,⟨(R u57 Z2917 57),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z509,Z4168,Z509,Z509⟩,⟨Z1231,Z5138,Z1231,Z1231⟩,⟨Z2152,(R (R Z6649 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z3138 121),(R (R Z7468 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z683,Z4604,Z683,Z683⟩,⟨(R u91 Z1422 91),Z5438,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u102 102),(R Z6887 u82 82),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3300,Z7785,Z3300,Z3300⟩⟩,⟨⟨Z783,(R (R Z4784 u8 8) u72 72),Z783,Z783⟩,⟨Z1549,Z5968,Z1549,Z1549⟩,⟨(R Z2645 u116 116),Z7052,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z826,(R (R Z4805 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1597 91),Z6080,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2666 52),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3875,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R (R Z4901 u8 8) u72 72),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u52 Z1821 52),(R Z6377 u82 82),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2946,Z7286,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u44 44),Z4312,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5191,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z6736,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u118 Z3201 118),(R Z7529 u82 82),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z708,Z4696,Z708,Z708⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨(R Z2430 u103 103),Z6927,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,(R (R Z4826 u8 8) u72 72),Z906,Z906⟩,⟨Z1641,Z6168,Z1641,Z1641⟩,⟨Z2810,Z7132,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4008 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1177 85),Z4980,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1970 37),Z6509,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2979 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨(R u27 Z1377 27),Z5366,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z6773,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3264,Z7650,Z3264,Z3264⟩⟩,⟨⟨Z726,(R (R Z4742 u8 8) u72 72),Z726,Z726⟩,⟨Z1516,Z5785,Z1516,Z1516⟩,⟨(R u104 Z2476 104),Z6976,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R (R Z4854 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6265 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2868,Z7179,Z2868,Z2868⟩⟩,⟨⟨Z484,Z4100,Z484,Z484⟩,⟨Z1210,Z5087,Z1210,Z1210⟩,⟨(R u121 Z2106 121),Z6580,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3101 u108 108),(R (R Z7427 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨Z2356,(R (R Z6849 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3280,(R (R Z7734 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z761,(R (R Z4767 u8 8) u72 72),Z761,Z761⟩,⟨Z1535,Z5865,Z1535,Z1535⟩,⟨(R u118 Z2584 118),(R (R Z7021 u44 44) u108 108),(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3445⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3823,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1069 85),(R (R Z4876 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1760 u102 102),(R (R Z6322 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2930 121),Z7238,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4220,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1238,Z5145,Z1238,Z1238⟩,⟨Z2163,Z6670,Z2163,Z2163⟩,⟨(R Z3155 u117 117),Z7477,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z687,Z4620,Z687,Z687⟩,⟨(R u91 Z1426 91),Z5469,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z6901,Z2388,Z2388⟩,⟨Z3304,(R (R Z7821 u44 44) u108 108),Z3304,Z3304⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4788 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1554 27),Z5981,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2650 52),(R (R Z7061 u44 44) u108 108),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z830,(R (R Z4809 u8 8) u72 72),Z830,Z830⟩,⟨Z1617,Z6104,Z1617,Z1617⟩,⟨(R u37 Z2712 37),(R Z7094 u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3881,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u118 Z1137 118),Z4908,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u104 Z1845 104),Z6454,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z593,Z4348,Z593,Z593⟩,⟨Z1330,Z5204,Z1330,Z1330⟩,⟨(R u37 Z2278 37),(R (R Z6741 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3207,(R (R (R Z7547 u44 44) u82 82) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z712,Z4712,Z712,Z712⟩,⟨Z1503,Z5747,Z1503,Z1503⟩,⟨Z2435,(R (R Z6939 u44 44) u108 108),Z2435,Z2435⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R (R Z4838 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6194,Z1647,Z1647⟩,⟨Z2821,Z7140,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4024 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1184,Z5060,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z6536,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7381 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z642,Z4492,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5373,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z6784,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3268,(R (R Z7668 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z734,(R (R Z4755 u8 8) u72 72),Z734,Z734⟩,⟨Z1521,Z5846,Z1521,Z1521⟩,⟨(R u57 Z2490 57),Z6986,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3749,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,(R (R Z4858 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6273,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u118 Z2889 118),Z7187,(R u118 Z2889 118),(R u118 Z2889 118)⟩⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,⟨Z1219,Z5101,Z1219,Z1219⟩,⟨Z2122,(R (R Z6632 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u57 Z3106 57),(R (R Z7437 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,Z4572,Z675,Z675⟩,⟨(R u27 Z1398 27),Z5410,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,(R (R Z6863 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3284,(R (R Z7752 u44 44) u108 108),Z3284,Z3284⟩⟩,⟨⟨Z770,(R (R Z4775 u8 8) u72 72),Z770,Z770⟩,⟨Z1539,Z5874,Z1539,Z1539⟩,⟨(R u52 Z2604 52),Z7038,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3456⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3840,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z4886 u8 8) u72 72),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1765,Z6328,Z1765,Z1765⟩,⟨(R u121 Z2934 121),Z7251,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4252,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1250 u72 72),Z5175,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2167 u108 108),Z6688,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z3180 u54 54),(R Z7503 u82 82),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨(R u91 Z1430 91),Z5500,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6906,Z2404,Z2404⟩,⟨Z3309,(R (R Z7832 u44 44) u108 108),Z3309,Z3309⟩⟩,⟨⟨Z804,(R (R Z4792 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1564 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2654 52),Z7070,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,(R (R Z4797 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1584 91),Z6028,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2659 52),Z7076,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R Z193 u72 72),Z3861,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1107,(R (R Z4894 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1791,(R Z6357 u82 82),Z1791,Z1791⟩,⟨(R u121 Z2939 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4280,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5180,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z6722,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u118 Z3193 118),(R Z7513 u82 82),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z701,Z4668,Z701,Z701⟩,⟨(R u85 Z1475 85),Z5674,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2414,Z6916,Z2414,Z2414⟩,Z3315⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z892,(R (R Z4815 u8 8) u72 72),Z892,Z892⟩,⟨Z1626,Z6124,Z1626,Z1626⟩,⟨(R u118 Z2797 118),Z7116,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z3980 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z4921,Z1158,Z1158⟩,⟨(R u37 Z1879 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2956 57),(R (R Z7336 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z608,Z4408,Z608,Z608⟩,⟨(R Z1355 u82 82),Z5303,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2291 37),Z6749,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3239,(R Z7556 u82 82),Z3239,Z3239⟩⟩,⟨⟨Z717,Z4732,Z717,Z717⟩,⟨Z1508,Z5774,Z1508,Z1508⟩,⟨(R Z2458 u44 44),(R Z6950 u82 82),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z970 91),(R (R Z4846 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,(R (R Z6208 u44 44) u108 108),Z1652,Z1652⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7157 u44 44) u108 108),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z471,(R (R Z4044 u8 8) u72 72),Z471,Z471⟩,⟨Z1193,Z5078,Z1193,Z1193⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6564,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7390,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z654,Z4528,Z654,Z654⟩,⟨(R u91 Z1387 91),Z5384,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z6805 u82 82),Z2345,Z2345⟩,⟨Z3273,Z7691,Z3273,Z3273⟩⟩,⟨⟨Z751,(R (R Z4760 u8 8) u72 72),Z751,Z751⟩,⟨Z1527,Z5851,Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z7000,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩⟩,⟨⟨⟨Z139,Z3757,Z139,Z139⟩,⟨Z1032,(R (R Z4865 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1735 u38 38),Z6292,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u118 Z2900 118),Z7196,(R u118 Z2900 118),(R u118 Z2900 118)⟩⟩,⟨⟨Z506,Z4156,Z506,Z506⟩,⟨(R Z1226 u8 8),Z5122,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2140 u44 44),(R (R Z6646 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3123 57),Z7452,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z680,Z4592,Z680,Z680⟩,⟨(R u27 Z1403 27),Z5417,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z6872,Z2374,Z2374⟩,⟨Z3296,(R (R Z7777 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z776,(R (R Z4781 u8 8) u72 72),Z776,Z776⟩,⟨Z1546,Z5958,Z1546,Z1546⟩,⟨(R Z2641 u116 116),(R (R Z7046 u44 44) u108 108),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(R (R Z4801 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1591 91),Z6064,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2663 52),(R Z7084 u82 82),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u85 Z1124 85),(R (R Z4898 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1814 u103 103),(R (R (R Z6374 u44 44) u82 82) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2943 121),Z7281,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z570,Z4300,Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5187,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z6732,Z2214,Z2214⟩,⟨(R u118 Z3198 118),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z705,Z4684,Z705,Z705⟩,⟨Z1483,Z5700,Z1483,Z1483⟩,⟨Z2421,Z6922,Z2421,Z2421⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,(R (R Z4823 u8 8) u72 72),Z901,Z901⟩,⟨Z1635,(R (R Z6142 u44 44) u108 108),Z1635,Z1635⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),Z7128,(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z3996 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1172 u21 21),Z4947,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1898 101),(R (R Z6505 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2976 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4436,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1363 27),Z5354,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),Z6759,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3260,Z7643,Z3260,Z3260⟩⟩,⟨⟨Z721,(R (R Z4736 u8 8) u72 72),Z721,Z721⟩,⟨Z1512,Z5780,Z1512,Z1512⟩,⟨(R u104 Z2469 104),Z6972,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R (R Z4850 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z6245,Z1656,Z1656⟩,⟨Z2859,Z7176,Z2859,Z2859⟩⟩,⟨⟨Z480,Z4080,Z480,Z480⟩,⟨Z1202,Z5084,Z1202,Z1202⟩,⟨(R u121 Z2093 121),(R (R Z6574 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3075 u44 44),(R Z7410 u82 82),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z668 u69 69),Z4544,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z5402,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R (R Z6841 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3277,(R (R Z7716 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z755,(R (R Z4764 u8 8) u72 72),Z755,Z755⟩,⟨Z1531,Z5856,Z1531,Z1531⟩,⟨(R u52 Z2555 52),(R (R Z7016 u44 44) u108 108),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3439⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3793,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4872 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1754,Z6308,Z1754,Z1754⟩,⟨(R u57 Z2918 57),(R Z7209 u82 82),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z510,Z4180,Z510,Z510⟩,⟨Z1232,Z5139,Z1232,Z1232⟩,⟨Z2160,(R (R Z6650 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z3143 121),(R (R Z7469 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z684,Z4608,Z684,Z684⟩,⟨(R u91 Z1423 91),Z5443,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2380 u102 102),Z6892,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3301,Z7786,Z3301,Z3301⟩⟩,⟨⟨Z784,(R (R Z4785 u8 8) u72 72),Z784,Z784⟩,⟨Z1550,Z5969,Z1550,Z1550⟩,⟨Z2646,(R Z7054 u82 82),Z2646,Z2646⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u72 72),(R (R Z4806 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z6084,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2667 52),(R Z7089 u82 82),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3876,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R (R Z4902 u8 8) u72 72),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1822,(R Z6380 u82 82),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z7292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4328,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1323,Z5192,Z1323,Z1323⟩,⟨(R Z2221 u108 108),Z6737,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u118 Z3202 118),(R (R (R Z7532 u44 44) u82 82) u108 108),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z709,Z4700,Z709,Z709⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨(R Z2432 u103 103),Z6934,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4827 u8 8) u72 72),Z908,Z908⟩,⟨Z1642,(R Z6177 u82 82),Z1642,Z1642⟩,⟨Z2811,Z7135,Z2811,Z2811⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4012 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1178 85),Z4981,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1971 37),Z6512,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2980 121),Z7368,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨(R u91 Z1378 91),Z5367,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z6774,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3265,(R (R Z7653 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨Z728,(R (R Z4751 u8 8) u72 72),Z728,Z728⟩,⟨Z1517,Z5803,Z1517,Z1517⟩,⟨Z2477,Z6977,Z2477,Z2477⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R Z4855 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6266 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2877 52),(R (R Z7181 u44 44) u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z485,Z4104,Z485,Z485⟩,⟨Z1212,Z5089,Z1212,Z1212⟩,⟨(R u121 Z2109 121),Z6581,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7428,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z672,Z4560,Z672,Z672⟩,⟨(R u27 Z1395 27),Z5407,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z6851,Z2358,Z2358⟩,⟨Z3281,Z7735,Z3281,Z3281⟩⟩,⟨⟨Z765,(R (R Z4768 u8 8) u72 72),Z765,Z765⟩,⟨Z1536,Z5869,Z1536,Z1536⟩,⟨(R (R Z2591 u82 82) u116 116),Z7022,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3446⟩⟩,⟨⟨⟨Z176,Z3830,Z176,Z176⟩,⟨(R u85 Z1070 85),(R (R Z4881 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1761 u102 102),(R (R Z6323 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2931 121),(R (R Z7241 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4232,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1240,Z5148,Z1240,Z1240⟩,⟨(R Z2164 u108 108),Z6672,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z3158,Z7478,Z3158,Z3158⟩⟩,⟨⟨Z688,Z4628,Z688,Z688⟩,⟨(R u91 Z1427 91),Z5470,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z6902,Z2389,Z2389⟩,⟨Z3305,(R (R Z7822 u44 44) u108 108),Z3305,Z3305⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4789 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),Z5985,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2651 52),Z7066,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z852 u21 21),(R (R Z4810 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1620,Z6106,Z1620,Z1620⟩,⟨(R u37 Z2714 37),Z7108,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3886,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u118 Z1141 118),Z4910,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1848,Z6457,Z1848,Z1848⟩,⟨(R u57 Z2952 57),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z596,Z4352,Z596,Z596⟩,⟨Z1331,Z5258,Z1331,Z1331⟩,⟨(R u37 Z2281 37),Z6742,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3211,(R (R (R Z7550 u44 44) u82 82) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z713,Z4716,Z713,Z713⟩,⟨Z1504,Z5748,Z1504,Z1504⟩,⟨Z2438,Z6940,Z2438,Z2438⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z945 27),(R (R Z4839 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6197,Z1648,Z1648⟩,⟨Z2837,Z7144,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4028 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1186 85),Z5069,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 Z2054 104),(R (R Z6541 u44 44) u108 108),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7382 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z643,Z4500,Z643,Z643⟩,⟨(R u91 Z1382 91),Z5376,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,(R (R Z6786 u44 44) u108 108),Z2325,Z2325⟩,⟨Z3269,(R (R Z7671 u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z739,(R (R Z4756 u8 8) u72 72),Z739,Z739⟩,⟨Z1523,Z5847,Z1523,Z1523⟩,⟨(R u57 Z2493 57),Z6992,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3750,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 Z1002 52),(R (R Z4859 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6276,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u104 Z2893 104),Z7191,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,⟨(R Z1222 u8 8),Z5115,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2124,(R (R Z6633 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u57 Z3110 57),Z7438,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z676,Z4576,Z676,Z676⟩,⟨(R u27 Z1399 27),Z5411,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,(R (R Z6864 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3288,(R (R Z7753 u44 44) u108 108),Z3288,Z3288⟩⟩,⟨⟨Z772,(R (R Z4776 u8 8) u72 72),Z772,Z772⟩,⟨Z1540,Z5906,Z1540,Z1540⟩,⟨Z2606,(R Z7039 u82 82),Z2606,Z2606⟩,Z3460⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3841,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z4887 u8 8) u72 72),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1773,Z6329,Z1773,Z1773⟩,⟨(R u121 Z2935 121),Z7252,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1251 u72 72),Z5176,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2168,Z6712,Z2168,Z2168⟩,⟨Z3181,(R (R (R Z7505 u44 44) u82 82) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z694,Z4652,Z694,Z694⟩,⟨Z1447,Z5501,Z1447,Z1447⟩,⟨Z2406,Z6907,Z2406,Z2406⟩,⟨Z3310,Z7835,Z3310,Z3310⟩⟩,⟨⟨Z806,(R (R Z4793 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1565 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2655 52),Z7071,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33036 ok33036)
