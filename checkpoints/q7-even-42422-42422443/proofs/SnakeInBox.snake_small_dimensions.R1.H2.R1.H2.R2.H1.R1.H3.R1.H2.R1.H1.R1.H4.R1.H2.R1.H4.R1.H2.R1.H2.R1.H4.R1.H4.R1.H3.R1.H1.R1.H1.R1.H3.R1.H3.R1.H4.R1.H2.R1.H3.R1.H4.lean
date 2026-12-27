import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s33650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 9150548914451132366872) (lf 3825541129) (lf 3825541129)) (node (lf 16040845519) (lf 98415686189068) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574767) (lf 7305604285601620901902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1188972293469052934) (lf 3408249) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 417827) (lf 7084324430306089467934) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 98417296834592) (lf 8255168603) (lf 8255168603)) (node (lf 8389566517) (lf 8707854079378573721626) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 1035935127954047016) (lf 10671562903) (lf 10671562903)) (node (lf 2056379) (lf 9298167914032467279916) (lf 2056379) (lf 2056379)) (node (lf 1843297) (lf 1071977669606621276) (lf 1843297) (lf 1843297)) (node (lf 16980549869) (lf 8781641078763290329156) (lf 16980549869) (lf 16980549869))) (node (node (lf 18144022470681) (lf 1135023667417153620) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630403) (lf 8412724220483030745172) (lf 1630403) (lf 1630403)) (node (lf 15504023753) (lf 9445723832432693313544) (lf 15504023753) (lf 15504023753)) (lf 3162371))) (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 128655344107682) (lf 8855148809891132719132) (lf 128655344107682) (lf 128655344107682)) (node (lf 14698602707) (lf 1071933684510515212) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 8117306060842591354894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 16443154597) (lf 1144024267119116318) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057693) (lf 135805524607008) (lf 68725987057693) (lf 68725987057693)) (node (lf 974951) (lf 891820483057057824) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 878307492130979886) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123829) (lf 1144024268595511348) (lf 16980123829) (lf 16980123829)) (node (lf 7181492323) (lf 6051162634893771505672) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099734106302) (lf 9445795924111591833670) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11208532131) (lf 1144037463741677664) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 9298276037806919712880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16174882985) (lf 9445372553860781031436) (lf 16174882985) (lf 16174882985)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 6862999529118679597084) (lf 15906218125) (lf 15906218125)) (node (lf 16443416773) (lf 990869989521514510) (lf 16443416773) (lf 16443416773)) (node (lf 1974511) (lf 8781641049076476379150) (lf 1974511) (lf 1974511))) (node (node (lf 13892968591) (lf 878297595318222876) (lf 13892968591) (lf 13892968591)) (node (lf 2023615) (lf 954873083440300072) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520860) (lf 1153057305299779620) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 1071978764487606304) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521677) (lf 1026927929907249210) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592303) (lf 9298167925027583557696) (lf 4362592303) (lf 4362592303)) (node (lf 13134604253569890156580) (lf 6051225685288554807304) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 70926889590881)) (node (node (lf 88255274414894044227608580) (lf 7084252369413516525592) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646789) (lf 693629117391912968) (lf 1646789) (lf 1646789)) (node (lf 1941739) (lf 1071933684510359564) (lf 1941739) (lf 1941739)) (lf 3277089))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 7583686701) (lf 9150593952646429409308) (lf 7583686701) (lf 7583686701)) (node (lf 6510272537) (lf 806234503587856410) (lf 6510272537) (lf 6510272537)) (node (lf 2023651) (lf 7231862351899992031258) (lf 2023651) (lf 2023651))) (node (node (lf 12147957893) (lf 878307491057238046) (lf 12147957893) (lf 12147957893)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 1153029265337278532) (lf 123710025195679) (lf 123710025195679)) (node (lf 14020102025499227619420) (lf 8707854084876131860516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52229017165839) (lf 123158725681248) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 1135024767264325718) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 8117306057544056471560) (lf 134705543946405) (lf 134705543946405)) (lf 141304358969537)) (node (node (lf 6912598055) (lf 8264952076524132401176) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 1112510063367127048) (lf 1925315) (lf 1925315)) (node (lf 13429788193594314358828) (lf 8191246158425383026700) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3473717)))) (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 11342766217) (lf 9371954879332323426328) (lf 11342766217) (lf 11342766217)) (node (lf 1843407) (lf 882803942651101196) (lf 1843407) (lf 1843407)) (node (lf 110620845065368920025317422) (lf 8781343811501069385742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466531) (lf 7084333437505344225310) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 107764152565792) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 8781650062872800903194) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 1144021519011135528) (lf 14429642899) (lf 14429642899)) (node (lf 12953542837) (lf 7822284274044454305838) (lf 12953542837) (lf 12953542837)) (node (lf 8657838175) (lf 1071978764487606323) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 9445732872617296904260) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793625) (lf 1080981565829988363) (lf 53328528793625) (lf 53328528793625)) (node (lf 1459221260487139394) (lf 8855446079352376918102) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175128745) (lf 8781713103371979554824) (lf 16175128745) (lf 16175128745)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 8264898035527627112476) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 693632411363393550) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 7305793436785970806798) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9887652997285959254020) (lf 878294296514854936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 417831) (lf 8855446048566051340318) (lf 417831) (lf 417831)) (node (lf 12839492374438441861148) (lf 140749501890592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 1071964470836232224) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957988797898440714) (lf 1135014320159031342) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12148121757) (lf 963880284305670208) (lf 12148121757) (lf 12148121757)) (node (lf 15772475619) (lf 8190984947447971807240) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 9445732885811436437596) (lf 2105473) (lf 2105473))) (node (node (lf 15235080355) (lf 1135032463510175844) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044231) (lf 135800021213210) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080990369708572840) (lf 7305604284502109274124) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 9150449837458353291292) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631495) (lf 999877188910473230) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952557) (lf 9445732842930482954254) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155209) (lf 954870333855924252) (lf 1155209) (lf 1155209)) (node (lf 9076653869361316282518) (lf 8265096200508301541416) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 990899676335603763) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 1153052355081388064) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345243) (lf 109964250579008) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 9372026958916594040896) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 8707556831907562078216) (lf 15369789605) (lf 15369789605)) (lf 70926889394241)) (node (node (lf 125905692598437) (lf 6346436649659320827928) (lf 125905692598437) (lf 125905692598437)) (node (lf 647235) (lf 74774776905736) (lf 647235) (lf 647235)) (node (lf 1925347) (lf 8117306059743079727116) (lf 1925347) (lf 1925347)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 4362444841) (lf 9150666010240467468316) (lf 4362444841) (lf 4362444841)) (node (lf 8120868889) (lf 891811142845382682) (lf 8120868889) (lf 8120868889)) (node (lf 2056403) (lf 9445471640749164757018) (lf 2056403) (lf 2056403))) (node (node (lf 14295670941) (lf 1080971123556745246) (lf 14295670941) (lf 14295670941)) (node (lf 12953526425) (lf 8855301941074556616748) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 990900777659367494) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768237) (lf 8781650068370359042084) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 131954818023491) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592289) (lf 1135030264822464608) (lf 4362592289) (lf 4362592289)) (node (lf 13208400238163494748198) (lf 7305793433487435923464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 141304224751841)) (node (node (lf 15503532199) (lf 9150449835259330035736) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 1071931485487259656) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823917) (lf 8191345237617185357836) (lf 132507057823917) (lf 132507057823917)) (lf 3408183)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 12416524425) (lf 9372062965723380514840) (lf 12416524425) (lf 12416524425)) (node (lf 1974497) (lf 990868890009886732) (lf 1974497) (lf 1974497)) (node (lf 140203907735787) (lf 891790796242812942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 1387172460663054386) (lf 8265006123018195828766) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14967070875) (lf 108863664209952) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 9445804907121590779930) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 109964250415148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840493) (lf 1080973873409556526) (lf 12550840493) (lf 12550840493)) (node (lf 6510321697) (lf 1071986461069115443) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985967) (lf 8191345269503022563398) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293661) (lf 1144031966183538774) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276696404162) (lf 9298185957018279116896) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16712081637) (lf 639588115048153100) (lf 16712081637) (lf 16712081637)) (lf 3227913))) (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (node (lf 11611185293) (lf 6862963500321660567580) (lf 11611185293) (lf 11611185293)) (node (lf 7852499029) (lf 135799215751182) (lf 7852499029) (lf 7852499029)) (node (lf 7584211053) (lf 8781532962685419290638) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961448981879698046982) (lf 963877532842246168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1515687) (lf 900815594260381736) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 990882084149420068) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018101) (lf 1062958370958917664) (lf 17249018101) (lf 17249018101))) (node (node (lf 981871590655615122) (lf 1008913530995081268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864793395117523100) (lf 1117002671636545600) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 59930162520133) (lf 5682236760618164142088) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841345) (lf 8781713150650979549278) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528357437477) (lf 1117024662070427760) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 630578718045208584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 8781343810401557757964) (lf 1925227) (lf 1925227)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 12819226767) (lf 1080973872201596956) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553951382) (lf 1112519959374577678) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007715) (lf 738675003700281370) (lf 1007715) (lf 1007715))) (node (node (lf 1269907) (lf 1035935127148740636) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 9150593959243499175976) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 999906881429028932) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 8707745998485074772004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345229) (lf 1026927930309902400) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 963886881912307796) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 882780298318970888) (lf 15906676933) (lf 15906676933)) (lf 70926084087873)) (node (node (lf 8412526040113757855906) (lf 8855193843688383250456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745539) (lf 882803942382665736) (lf 745539) (lf 745539)) (node (lf 68727060930661) (lf 9445471633052583362572) (lf 68727060930661) (lf 68727060930661)) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474180087848) (lf 9372062967922403770396) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1549304248956272664) (lf 1062934181702950938) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1728691) (lf 8707745992987516633114) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250788484) (lf 878300894658461736) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622809) (lf 1008916279237279788) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 1071965570347876403) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599021) (lf 9445804912619148918820) (lf 16980599021) (lf 16980599021))) (node (node (lf 122608365592731) (lf 139651400097918) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705568800) (lf 1117024662405972080) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 8781532959386884407304) (lf 16040911047) (lf 16040911047)) (lf 141303956250817)) (node (node (lf 15503581351) (lf 1008916277895102488) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 1152996279988445192) (lf 7449731087) (lf 7449731087)) (node (lf 1080994218402152620) (lf 8707863078881247084556) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 12550774947) (lf 6641539521041959993372) (lf 12550774947) (lf 12550774947)) (node (lf 102157552558725185994768402) (lf 999897532962947084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203907735727) (lf 1071934784021987342) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515701) (lf 1008916278297755678) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 120954265763872) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 999889283538255904) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428900450345598984) (lf 1080971124496269356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980074669) (lf 9150593962542034059310) (lf 16980074669) (lf 16980074669)) (node (lf 17248821471) (lf 1153052358504087662) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 8707863110767084290118) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516225564) (lf 1080987068958376032) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276495052932) (lf 9298276029010826690656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983273) (lf 8117206980551277395980) (lf 16711983273) (lf 16711983273)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 15906218125) (lf 9297933718055750565916) (lf 15906218125) (lf 15906218125)) (node (lf 14295916741) (lf 882803942785318926) (lf 14295916741) (lf 14295916741)) (node (lf 16175194349) (lf 8781541969884674048014) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671480967) (lf 1080971123154092056) (lf 10671480967) (lf 10671480967)) (node (lf 1466535) (lf 7822284270745919422504) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 1062947929356861476) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 1062970465587003424) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 1116999922052169780) (lf 1286173) (lf 1286173)) (node (lf 1135009372759752860) (lf 8855392024062220468288) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 59930162274341) (lf 8117206978352254140424) (lf 59930162274341) (lf 59930162274341)) (lf 70927023743073)) (node (node (lf 88255274414894044227608610) (lf 1135043458626453624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 110514274869385) (lf 806222407751811080) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 891789696731185164) (lf 8255299691) (lf 8255299691)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 131404458745999) (lf 8412670146501176623132) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272597) (lf 98416625713178) (lf 6510272597) (lf 6510272597)) (node (lf 2007267) (lf 999883785980084250) (lf 2007267) (lf 2007267))) (node (node (lf 14295441555) (lf 1116999920441557020) (lf 14295441555) (lf 14295441555)) (node (lf 8120705081) (lf 9371972902526925963304) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 1071964475467087940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 8191246171619522560036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022454295) (lf 1135014321366990912) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114341567) (lf 1008923977697722454) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 1062924286098145288) (lf 15369543845) (lf 15369543845)) (lf 141304359002337)) (node (node (lf 8412526040113757855876) (lf 8264916047727113371672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695939) (lf 891811141637423112) (lf 1695939) (lf 1695939)) (node (lf 13429788193594314408036) (lf 8707745985290935238668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326257))) (node (node (node (lf 9740061028098481635332) (lf 3424627) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155863667114024) (lf 7084306415907579953182) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 6241869907) (lf 1071941381091909658) (lf 6241869907) (lf 6241869907)) (node (lf 8121131093) (lf 8191246166121964421146) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 954870334661230632) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 9298113870836938735660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194654) (lf 1153057307581481030) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653533) (lf 8781541999571487998020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999886538786652302) (lf 1026937276360065108) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 1144050658216755320) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 9445624753240890982408) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171700928)) (node (node (lf 2751782949) (lf 7896161310237346398232) (lf 2751782949) (lf 2751782949)) (node (lf 1695887) (lf 639588120886624268) (lf 1695887) (lf 1695887)) (node (lf 1957999) (lf 9445795892225754628108) (lf 1957999) (lf 1957999)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 10920724715757726105608) (lf 8855446045267516456984) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14966972559) (lf 135799081533452) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 8117261024846317568014) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1188972293469052932) (lf 3424633) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 417811) (lf 8264916051025648255006) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 90167939727392) (lf 6376087579) (lf 6376087579)) (node (lf 7852564565) (lf 8781641055673546145818) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893319) (lf 1080971124227833896) (lf 10268893319) (lf 10268893319)) (node (lf 16845856923) (lf 9371954890327439704108) (lf 16845856923) (lf 16845856923)) (node (lf 6510338141) (lf 1153042462899437660) (lf 6510338141) (lf 6510338141)) (node (lf 16980549853) (lf 9445723865418042146884) (lf 16980549853) (lf 16980549853))) (node (node (lf 35736342749213) (lf 1008923977362178134) (lf 35736342749213) (lf 35736342749213)) (node (lf 1728707) (lf 8855446078252865290324) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 8707863076682223829000) (lf 15504023721) (lf 15504023721)) (lf 3227907))) (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 128655344124066) (lf 6420223628153316507676) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430134419) (lf 1071955127001006092) (lf 14430134419) (lf 14430134419)) (node (lf 140203773255855) (lf 8191093037137563779086) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1206980094170578948) (lf 3539327) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2007221) (lf 8265105202209998159902) (lf 2007221) (lf 2007221)) (node (lf 68725718556701) (lf 130849266098208) (lf 68725718556701) (lf 68725718556701)) (node (lf 974935) (lf 990899676335603744) (lf 974935) (lf 974935))) (node (node (lf 85231410240267290920763402) (lf 109964250431534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953428125) (lf 8855446060660679245876) (lf 12953428125) (lf 12953428125)) (node (lf 15504023779) (lf 7231754255613330292744) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 9445804931310846591046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 1035953271707844708) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 9372063014101892137072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711753897) (lf 693631310576697356) (lf 16711753897) (lf 16711753897)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 900825489059872796) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 990890333842407438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248952559) (lf 9445723835731228196878) (lf 17248952559) (lf 17248952559))) (node (node (lf 927837191354310790) (lf 878300893853155356) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1368215) (lf 1008916278968844328) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 891820483057057843) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 1153043558988234784) (lf 16980599003) (lf 16980599003))) (node (node (lf 1279072873855819802) (lf 1035935129162006586) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382180388) (lf 7231817306008113594376) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 70926889590849)) (node (node (lf 95119098552483) (lf 8264843990133075312664) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490495625) (lf 1112473779482869768) (lf 13490495625) (lf 13490495625)) (node (lf 16040943843) (lf 1152998479010988044) (lf 16040943843) (lf 16040943843)) (lf 3326241))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 4362461225) (lf 9298167905236374257692) (lf 4362461225) (lf 4362461225)) (node (lf 8120885273) (lf 738675009270349850) (lf 8120885273) (lf 8120885273)) (node (lf 2023635) (lf 7305649328194964455450) (lf 2023635) (lf 2023635))) (node (node (lf 14295441541) (lf 109964250300446) (lf 14295441541) (lf 14295441541)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162959) (lf 1153057307447263300) (lf 123710025162959) (lf 123710025162959)) (node (lf 14020102025499227553884) (lf 8781641061171104284708) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 52228882915343) (lf 125357748936804) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 1144031966519083094) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 8191093033839028895752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304358904001)) (node (node (lf 11342766243) (lf 900825488791437336) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 999897532694511624) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 8707754992490189996044) (lf 139104127639781) (lf 139104127639781)) (lf 3506485)))) (node (node (node (node (lf 286727) (lf 3293509) (lf 286727) (lf 286727)) (node (lf 101716168319113) (lf 9150666008041444212760) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079625) (lf 1112496869495832588) (lf 16175079625) (lf 16175079625)) (node (lf 110621361578709332567638062) (lf 9445426598155821203470) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466515) (lf 8264925058224903012382) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 107760126033952) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 9445732849527552720922) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 878297596391964716) (lf 10671546503) (lf 10671546503)) (node (lf 12953542829) (lf 8265006131814288850990) (lf 12953542829) (lf 12953542829)) (node (lf 6510338081) (lf 1071978769118249054) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726687) (lf 8781713136357328388164) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293663) (lf 1080981571400237142) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459212463387459588) (lf 9150593984532266614870) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16711999689) (lf 9445795890026731372552) (lf 16711999689) (lf 16711999689)) (lf 3383707))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 7315234829) (lf 8855193845887406506012) (lf 7315234829) (lf 7315234829)) (node (lf 6241820755) (lf 78068748386318) (lf 6241820755) (lf 6241820755)) (node (lf 9372022478413690945710) (lf 8117450176030667472910) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11611119757) (lf 878307490654584856) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123072213014) (lf 9371954882630858309662) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 882803944261713956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 1153029265336860704) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776339) (lf 878307492533633076) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980025517) (lf 1008916280579457088) (lf 16980025517) (lf 16980025517)) (node (lf 15772442787) (lf 8707493781512778776584) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841401) (lf 8781713149551467921500) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1859747) (lf 1080990367493259366) (lf 1859747) (lf 1859747)) (node (lf 8486466157489772093634) (lf 16576307232) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117019166727536808) (lf 8117261023746805940236) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3293455))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (node (lf 11142328850567594819598) (lf 9371810766343270563868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 1062947927880466446) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105585) (lf 8781713106670514438158) (lf 2105585) (lf 2105585))) (node (node (lf 9530605704) (lf 963877533110681628) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 9298113868637915480104) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 990899682174271556) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 7305793448880598712356) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537361549) (lf 954870336271843392) (lf 10537361549) (lf 10537361549)) (node (lf 8523341883) (lf 9298276011418640646208) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 8781343808202534502408) (lf 130307497681061) (lf 130307497681061)) (lf 70926621089889)) (node (node (lf 125905424130181) (lf 6862945483724127797272) (lf 125905424130181) (lf 125905424130181)) (node (lf 745551) (lf 135798813097992) (lf 745551) (lf 745551)) (node (lf 2056427) (lf 8191093036038052151308) (lf 2056427) (lf 2056427)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 7583670313) (lf 9298239962830412316700) (lf 7583670313) (lf 7583670313)) (node (lf 8120967193) (lf 990876586591281178) (lf 8120967193) (lf 8120967193)) (node (lf 2056371) (lf 7305793443383040573466) (lf 2056371) (lf 2056371))) (node (node (lf 810733705035399300) (lf 1116999920575774750) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 1112510067527876678) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768221) (lf 9445732855025110859812) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076311) (lf 131954818703472) (lf 122606218076311) (lf 122606218076311)) (node (lf 8657575999) (lf 1144037464077221984) (lf 8657575999) (lf 8657575999)) (node (lf 16040911075) (lf 8117450172732132589576) (lf 16040911075) (lf 16040911075)) (lf 141304224751809)) (node (node (lf 11745419427) (lf 9371810764144247308312) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 1071955126732570632) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 8707854071681992327180) (lf 139104396091565) (lf 139104396091565)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 828755251310133384) (lf 9372080980121890029592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429406408) (lf 990890333708189708) (lf 131956429406408) (lf 131956429406408)) (node (lf 140203907735783) (lf 990869989521358862) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11342651529) (lf 3441021) (lf 11342651529) (lf 11342651529)) (node (lf 11363716797751741530148) (lf 8855301933377975222302) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 108859637678112) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 882795691481792544) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 1253401) (lf 1253401)) (node (lf 12550840477) (lf 1144024268192858158) (lf 12550840477) (lf 12550840477)) (node (lf 70925010313249) (lf 1071986465699643500) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985951) (lf 8707854103567829532742) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53330676293657) (lf 1026943873429831776) (lf 53330676293657) (lf 53330676293657)) (node (lf 954873085387358340) (lf 9150666047623862812768) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175112393) (lf 6051171644292049518604) (lf 16175112393) (lf 16175112393)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 3277149) (lf 2483101701) (lf 2483101701)) (node (lf 15906218149) (lf 900814493943431196) (lf 15906218149) (lf 15906218149)) (node (lf 7852433477) (lf 738668407637180430) (lf 7852433477) (lf 7852433477)) (node (lf 8657969263) (lf 9445615749340171108366) (lf 8657969263) (lf 8657969263))) (node (node (lf 9961593097067773902854) (lf 1008913529116033048) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515671) (lf 8264925063722461151272) (lf 1515671) (lf 1515671)) (node (lf 123709890977949) (lf 990890335318802468) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018041) (lf 1071965570347876384) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983952629915) (lf 1026927929504596020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1135012671697354924) (lf 1135017070146060352) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 59930162520101) (lf 639585916024897544) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808625) (lf 9445795937305731367006) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 55528894308389) (lf 1135039060579942512) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 806221308240166920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 9445426597056309575692) (lf 7449976939) (lf 7449976939)) (lf 3195163))) (node (node (node (lf 1006706695) (lf 3424615) (lf 1006706695) (lf 1006706695)) (node (lf 16040583343) (lf 1135017067730141212) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1153019920428040206) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 111830139851395718072385586) (lf 882790193923620890) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1728659) (lf 1080949679992307723) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 9298167911833444024360) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 1062957276212330564) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2072701) (lf 8781532974780047196196) (lf 2072701) (lf 2072701))) (node (node (lf 1810589) (lf 1035935129564659776) (lf 1810589) (lf 1810589)) (node (lf 12953575611) (lf 1008922878186094676) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 891787497707929608) (lf 15906676901) (lf 15906676901)) (lf 116061638501487749844697152)) (node (node (lf 8412490009117514285188) (lf 9150341748868272947224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876611) (lf 882780301741817864) (lf 876611) (lf 876611)) (node (lf 62129722662957) (lf 7305793435686459179020) (lf 62129722662957) (lf 62129722662957)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862459154472) (lf 9372080982320913285148) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1549304248956256280) (lf 1062947928685772826) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 9224480056518695862450) (lf 8781532969282489057306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954862087519223940) (lf 878304193193394216) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 9150449853405299277976) (lf 1080973873275338796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 1071965574978715718) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599005) (lf 8117459212916736180292) (lf 16980599005) (lf 16980599005))) (node (node (lf 122606218043535) (lf 963886881576763476) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559295) (lf 1135039060915486832) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 9445615746041636225032) (lf 16040911015) (lf 16040911015)) (lf 141303956119745)) (node (node (lf 15503515783) (lf 1080973871933161496) (lf 15503515783) (lf 15503515783)) (node (lf 1695943) (lf 1153057303420731400) (lf 1695943) (lf 1695943)) (node (lf 1135039063399415980) (lf 8781650055176219508748) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 102266259734690) (lf 7084261378811794538524) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430150867) (lf 1112511163147206668) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 1152999578522615822) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 12416622757) (lf 1080973872335814686) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 135804450734112) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443416757) (lf 1062939679260966944) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893321) (lf 1116999921515298860) (lf 10268893321) (lf 10268893321)) (node (lf 16980074653) (lf 9298167915131978907694) (lf 16980074653) (lf 16980074653)) (node (lf 17248821469) (lf 5239505895649074839560) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824415) (lf 8781650087062056714310) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225560) (lf 1117015865977405536) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630279) (lf 9372063005305799114848) (lf 1630279) (lf 1630279)) (node (lf 15369576617) (lf 8190993956846249820172) (lf 15369576617) (lf 15369576617)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 7084333436405832597532) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206597) (lf 882783600276701198) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 9445624756539425865742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745222791) (lf 1116999920173121560) (lf 11745222791) (lf 11745222791)) (node (lf 1466519) (lf 8265006128515753967656) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 1071946878650048548) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 1071977664975962144) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236557) (lf 1135014320561684532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1135012671294636188) (lf 8855401031261475225664) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 13134604257418382426180) (lf 8190993954647226564616) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 70927023743041)) (node (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646791) (lf 1112467182413004808) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 990868890009731084) (lf 16040960235) (lf 16040960235)) (lf 3178785))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 8855401011470265925660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 84670381555738) (lf 8120885333) (lf 8120885333)) (node (lf 2007251) (lf 1062934181702795290) (lf 2007251) (lf 2007251))) (node (node (lf 10537345157) (lf 1135014318951071772) (lf 10537345157) (lf 10537345157)) (node (lf 8120639529) (lf 9298275998224501112872) (lf 8120639529) (lf 8120639529)) (node (lf 105785658223678075989245982) (lf 1112519962998456388) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 68727329366109) (lf 8707755005684329529380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454287) (lf 1144021520621748288) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325103) (lf 1026938376207237206) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 1071931485487104008) (lf 134706081079493) (lf 134706081079493)) (lf 141304359002305)) (node (node (lf 1368103) (lf 9150359763266782461976) (lf 1368103) (lf 1368103)) (node (lf 1794255) (lf 990866690986631176) (lf 1794255) (lf 1794255)) (node (lf 13429734148749317144620) (lf 8781532961585907662860) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375413))) (node (node (node (lf 1188963496369373188) (lf 3539315) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 900812295054360606) (lf 1466419) (lf 1466419)) (node (lf 8255152219) (lf 1071955127940530202) (lf 8255152219) (lf 8255152219)) (node (lf 8121131061) (lf 8707755000186771390490) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 8412724198492798189612) (lf 1564859) (lf 1564859)) (node (lf 9371954918371161129118) (lf 1062970470351863900) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249050861) (lf 9445624786226239815748) (lf 17249050861) (lf 17249050861))) (node (node (lf 999903581552459926) (lf 1080980466318344203) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 1144052857240010876) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 8191345235418162102280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506746634698944)) (node (node (lf 2751782921) (lf 8265096191712208519192) (lf 2751782921) (lf 2751782921)) (node (lf 14966972615) (lf 1112467182681440268) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574827) (lf 9445804899425009385484) (lf 69826572574827) (lf 69826572574827)) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 9150593950447406153752) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 806234502648332300) (lf 16040714383) (lf 16040714383)) (node (lf 110621361578709332567834702) (lf 8191048001141289992206) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 1482931) (lf 8412490003615593103390) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 135800692178976) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 9445723842328297963546) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 1116999921246863400) (lf 14429659287) (lf 14429659287)) (node (lf 12819325083) (lf 9150611975841031946284) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329693) (lf 1153057309057876060) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980484317) (lf 8707863109667572662340) (lf 16980484317) (lf 16980484317))) (node (node (lf 53328528793629) (lf 1026938375871692886) (lf 53328528793629) (lf 53328528793629)) (node (lf 1859779) (lf 9150593983432754987092) (lf 1859779) (lf 1859779)) (node (lf 16712081639) (lf 8781650052977196253192) (lf 16712081639) (lf 16712081639)) (lf 3252619))) (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7084306414808068325404) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1153019920293822476) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 8707601871202370748430) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1206988890263601156) (lf 3211649) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16443154597) (lf 8855401012569777553438) (lf 16443154597) (lf 16443154597)) (node (lf 12839492374438441861204) (lf 130853897093152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 999906875724562464) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 1080971124630487086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980123821) (lf 1144024268998164538) (lf 16980123821) (lf 16980123821)) (node (lf 15772459235) (lf 7305541231908302716936) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 8707863122861712195676) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235063971) (lf 1080989267981631588) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 9372081028500401651824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664420122824) (lf 6051225687487578062860) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 3154436111) (lf 8265006121918684200988) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 990869991333789710) (lf 1761367) (lf 1761367)) (node (lf 17248952557) (lf 8707863079980758712334) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171597) (lf 878307490923020316) (lf 1171597) (lf 1171597)) (node (lf 2023591) (lf 1080973873006903336) (lf 2023591) (lf 2023591)) (node (lf 1135030266232471708) (lf 891820490371940420) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980598971) (lf 1071986461069115424) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361549) (lf 1080971125435793466) (lf 10537361549) (lf 10537361549)) (node (lf 8523358271) (lf 9150666030031676768320) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 8117261021547782684680) (lf 15906676963) (lf 15906676963)) (lf 70926889525345)) (node (node (lf 99517413531813) (lf 7084261376612771282968) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 74770213502984) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 7231862344203410636812) (lf 16846282987) (lf 16846282987)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 7583686697) (lf 9371954881531346681884) (lf 7583686697) (lf 7583686697)) (node (lf 8120967253) (lf 882803943590625306) (lf 8120967253) (lf 8120967253)) (node (lf 2023603) (lf 8117306067439661121562) (lf 2023603) (lf 2023603))) (node (node (lf 14295670937) (lf 1026927928028200990) (lf 14295670937) (lf 14295670937)) (node (lf 16711622837) (lf 8412553061706957799468) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 990900775847247923) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347548) (lf 9445723847825856102436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52228882882575) (lf 126457260564582) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325151) (lf 1080987069293920352) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455)) (lf 141304358772929)) (node (node (lf 11745435815) (lf 8265006119719660945432) (lf 11745435815) (lf 11745435815)) (node (lf 128657491869890) (lf 1062947927477813256) (lf 128657491869890) (lf 128657491869890)) (node (lf 139104127639725) (lf 8781541968785162420236) (lf 139104127639725) (lf 139104127639725)) (lf 3522869)))) (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 9298239960631389061144) (lf 12416524453) (lf 12416524453)) (node (lf 1843401) (lf 891811141905858572) (lf 1843401) (lf 1843401)) (node (lf 110621361578709332299202606) (lf 738668406630514702) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 8855220868584682405918) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 135802839924768) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 8781713113267584204826) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 12953542813) (lf 9371810776238875213870) (lf 12953542813) (lf 12953542813)) (node (lf 70925010329633) (lf 1153043562411065438) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747966) (lf 9445795923012080205892) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342732825) (lf 1117010368419266646) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459221259480481796) (lf 9298167937122211463254) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16711999657) (lf 9445804897225986129928) (lf 16711999657) (lf 16711999657)) (lf 3178761))) (node (node (node (lf 873787397950718084) (lf 3178845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59926403915789) (lf 9297915703657241051164) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933445) (lf 98415820406798) (lf 5704933445) (lf 5704933445)) (node (lf 1974385) (lf 8191237152325639897102) (lf 1974385) (lf 1974385))) (node (node (lf 94568470126724) (lf 109964250251288) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515699) (lf 8264916056523206393896) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 1112496871106445348) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2039929) (lf 990900775847247904) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 109964250480692) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980025501) (lf 1035937878343729216) (lf 16980025501) (lf 16980025501)) (node (lf 8634112179769926238370) (lf 8781280757807751200776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841393) (lf 9445795936206219739228) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351717) (lf 1117019164512288870) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 135802974158899) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664419893416) (lf 8191048000041778364428) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3326223))) (node (node (node (lf 1613957) (lf 3539301) (lf 1613957) (lf 1613957)) (node (lf 11745419407) (lf 954873082634993692) (lf 11745419407) (lf 11745419407)) (node (lf 122609976533143) (lf 1112518859862933518) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007733) (lf 9445795893325266255886) (lf 1007733) (lf 1007733))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 8412724196293774934056) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 990899678147739716) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 8117450188125295378468) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 963877535526600768) (lf 14832345243) (lf 14832345243)) (node (lf 4228243487) (lf 9372062987713613070400) (lf 4228243487) (lf 4228243487)) (node (lf 125909316706469) (lf 9445426594857286320136) (lf 125909316706469) (lf 125909316706469)) (lf 70926621089857)) (node (node (lf 125906229502117) (lf 900812294651707416) (lf 125906229502117) (lf 125906229502117)) (node (lf 876623) (lf 806234502379896840) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 8707601870102859120652) (lf 1941613) (lf 1941613)) (lf 3457321))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 7583834157) (lf 9372026939125384740892) (lf 7583834157) (lf 7583834157)) (node (lf 1549304248956272724) (lf 990890334647713818) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1859795) (lf 8117450182627737239578) (lf 1859795) (lf 1859795))) (node (node (lf 954848893111255172) (lf 1135014319085289502) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416524441) (lf 9371810775139363586092) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 999907975236206643) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249050875) (lf 8781713118765142343716) (lf 17249050875) (lf 17249050875))) (node (node (lf 105014032031887) (lf 136352865214584) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543137) (lf 1144039663100477540) (lf 4362543137) (lf 4362543137)) (node (lf 15504007367) (lf 8191237149027105013768) (lf 15504007367) (lf 15504007367)) (lf 141304224686273)) (node (node (lf 15503515811) (lf 954873082366558232) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1152996279987888136) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 8781641047976964751372) (lf 139104127590573) (lf 139104127590573)) (lf 3473719)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 11745468579) (lf 6198817663272125448220) (lf 11745468579) (lf 11745468579)) (node (lf 1728595) (lf 990868891822161932) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 999877188910317582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13490135177) (lf 3473789) (lf 13490135177) (lf 13490135177)) (node (lf 1387172460461703204) (lf 954873082769211422) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16846119067) (lf 120952453488672) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 891802890870751264) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797321) (lf 1026927928967725100) (lf 2214797321) (lf 2214797321)) (node (lf 16980074677) (lf 8265096203806836424750) (lf 16980074677) (lf 16980074677)) (node (lf 8657838113) (lf 1112519965682810988) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 8781641079862801956934) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625612834976808796184) (lf 1035951072684589152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1026930679425286276) (lf 9298240000213807661152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175112361) (lf 7231763265011608305676) (lf 16175112361) (lf 16175112361)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3293533) (lf 4630585349) (lf 4630585349)) (node (lf 1417357) (lf 7822194192156302082076) (lf 1417357) (lf 1417357)) (node (lf 121510330785989) (lf 806234502782550030) (lf 121510330785989) (lf 121510330785989)) (node (lf 8657969261) (lf 8117459183229922230286) (lf 8657969261) (lf 8657969261))) (node (node (lf 9961593105863866925062) (lf 1026927927625547800) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023609) (lf 8412553059507934543912) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 999889283538378788) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 1153030364848504864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983818403986) (lf 1035935128759353396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1135012671697354908) (lf 1144024269400817728) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 55531981545509) (lf 7231763262812585050120) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023808609) (lf 9445804944504986124382) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894341157) (lf 1144046255204073539) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 630578722608611336) (lf 13490512069) (lf 13490512069)) (node (lf 7315742819) (lf 738667307118886924) (lf 7315742819) (lf 7315742819)) (lf 3277083))) (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (node (lf 16040452239) (lf 1144024266984898588) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553853078) (lf 1153057303823384590) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023669) (lf 891797393312579610) (lf 2023669) (lf 2023669))) (node (node (lf 10537345171) (lf 1080949679992627228) (lf 10537345171) (lf 10537345171)) (node (lf 4362543145) (lf 9371954888128416448552) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 1112518863486812228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889607277) (lf 9445615761434799013924) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14832345229) (lf 1080971125838446656) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 1080980472224153684) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 990866690986475528) (lf 16443547845) (lf 16443547845)) (lf 141304359002361)) (node (node (lf 8412526037914533249156) (lf 9297915701458217795608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 1112496869227397128) (lf 876635) (lf 876635)) (node (lf 68727060930605) (lf 8117450174931155845132) (lf 68727060930605) (lf 68727060930605)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667130412) (lf 6346436652957855711262) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1794139) (lf 1062934182441615386) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 9445615755937240875034) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519273092) (lf 878307491728326696) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1531963) (lf 1144024268058640428) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 1112519963132674118) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719085) (lf 8191246189211708604484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592719) (lf 1008922871206674443) (lf 122608365592719) (lf 122608365592719)) (node (lf 17248559289) (lf 1144046260170244208) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 8117459179931387346952) (lf 15503777959) (lf 15503777959)) (lf 141303419248833)) (node (node (lf 8486285992611741450374) (lf 1117002668952191000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1827023) (lf 639588116323221516) (lf 1827023) (lf 1827023)) (node (lf 1135037413930598572) (lf 9445732841830971326476) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 128654538801314) (lf 900806797361922076) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698586323) (lf 1062947927746248716) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 7231862345302922264590) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122891) (lf 3408255) (lf 122891) (lf 122891)) (node (lf 134702591025317) (lf 1117002669354844190) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057749) (lf 122057803939872) (lf 68725987057749) (lf 68725987057749)) (node (lf 991351) (lf 1071946878649925664) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 1135014320024813612) (lf 12416393353) (lf 12416393353)) (node (lf 12953493677) (lf 9298276001523035996206) (lf 12953493677) (lf 12953493677)) (node (lf 140752589668572) (lf 5682227753418909384712) (lf 140752589668572) (lf 140752589668572)) (node (lf 140203773386943) (lf 9445732873716808532038) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756967207516209176) (lf 1135030264486920288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12027736550504854511682) (lf 9372081019704308629600) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081609) (lf 8707502790911056789516) (lf 16712081609) (lf 16712081609)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 8264925057125391384604) (lf 15906218149) (lf 15906218149)) (node (lf 14832804037) (lf 1112496869630050318) (lf 14832804037) (lf 14832804037)) (node (lf 16175194349) (lf 8191345238716696985614) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745353871) (lf 1135014318682636312) (lf 11745353871) (lf 11745353871)) (node (lf 1564839) (lf 9150449844055423057960) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520916) (lf 1071955128611618852) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833403) (lf 1153042459476590624) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521691) (lf 878307492936286266) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 8855446067257749012544) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 8707502788712033533960) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70927023611969)) (node (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512009) (lf 693629112828510216) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 999876089398689804) (lf 15906726115) (lf 15906726115)) (lf 3211553))) (node (node (node (lf 4764852231) (lf 3260781) (lf 4764852231) (lf 4764852231)) (node (lf 3154485289) (lf 8412724189696705167388) (lf 3154485289) (lf 3154485289)) (node (lf 5839167513) (lf 135800021057562) (lf 5839167513) (lf 5839167513)) (node (lf 2007219) (lf 1071941381091754010) (lf 2007219) (lf 2007219))) (node (node (lf 12147990681) (lf 1144021518205829148) (lf 12147990681) (lf 12147990681)) (node (lf 8120639513) (lf 9372062974519473537064) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 1153029265336860723) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419804) (lf 9445624768634053771300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 34636831121435) (lf 116561655914580) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325087) (lf 1080981571735781462) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 1152996279987732488) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969585)) (node (node (lf 3154452519) (lf 8264925054926368129048) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 990890333439754248) (lf 1925327) (lf 1925327)) (node (lf 13429788193594314407980) (lf 9445615748240659480588) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391797))) (node (node (node (lf 1188972292462395396) (lf 3252619) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 434227) (lf 8264898036627138740254) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 1112519960179884058) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 8781541976481743814682) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838725143) (lf 1008913530189774888) (lf 5838725143) (lf 5838725143)) (node (lf 12819325083) (lf 8855446056262632734764) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918370892693662) (lf 1112518865097424988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249050845) (lf 8191345268403510935620) (lf 17249050845) (lf 17249050845))) (node (node (lf 999903581552459918) (lf 1080980471888609364) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 8265105231896812109908) (lf 680003) (lf 680003)) (node (lf 16175128805) (lf 8707854069482969071624) (lf 16175128805) (lf 16175128805)) (lf 9482770504547611443392)) (node (node (lf 3825541157) (lf 9150539907251877609496) (lf 3825541157) (lf 3825541157)) (node (lf 16040714439) (lf 806229005090111500) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574823) (lf 693632410088325134) (lf 69826572574823) (lf 69826572574823)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 9298167903037351002136) (lf 11342766245) (lf 11342766245)) (node (lf 1695945) (lf 1112479277309526028) (lf 1695945) (lf 1695945)) (node (lf 110621361578709332567834670) (lf 8707556835206096961550) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11342520455) (lf 3539321) (lf 11342520455) (lf 11342520455)) (node (lf 1532083) (lf 8855211861385427648542) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 107756703342624) (lf 14832853203) (lf 14832853203)) (node (lf 7852433461) (lf 8707863086577828479002) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 1135014319756378152) (lf 10671546515) (lf 10671546515)) (node (lf 16845856923) (lf 900825490267832366) (lf 16845856923) (lf 16845856923)) (node (lf 53332690051105) (lf 1062971569863491678) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131228) (lf 8781650085962545086532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749209) (lf 1035945575126450262) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 9298185950421209350228) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 9445732839631948070920) (lf 16175128777) (lf 16175128777)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 7822176177757792567324) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 1153057303689166860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 9445471634152094990350) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206988891270258698) (lf 878287699444989976) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 516153) (lf 9298122870339612098590) (lf 516153) (lf 516153)) (node (lf 12839366271999406669852) (lf 135805658841120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 1062957271447273504) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 1116999921649516590) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16980123805) (lf 8855446063959214129210) (lf 16980123805) (lf 16980123805)) (node (lf 15369789603) (lf 8117197971152999383048) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 8781650099156684619868) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 1117018065000661092) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 9372081032898448162936) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664420122792) (lf 7231817308207136849932) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 8855301932278463594524) (lf 7449468967) (lf 7449468967)) (node (lf 6376054855) (lf 1112510063769780238) (lf 6376054855) (lf 6376054855)) (node (lf 1974509) (lf 8781650056275731136526) (lf 1974509) (lf 1974509))) (node (node (lf 1171593) (lf 109964250284060) (lf 1171593) (lf 1171593)) (node (lf 2023575) (lf 1144024267790204968) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 1112497972765573188) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 1153051255569743904) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286299) (lf 1116999922454822970) (lf 1286299) (lf 1286299)) (node (lf 4228341807) (lf 9298239982621621616704) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 8191047997842755108872) (lf 15369789637) (lf 15369789637)) (lf 70926889525313)) (node (node (lf 95119098552453) (lf 8264852997332330070040) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646729) (lf 98415417753608) (lf 1646729) (lf 1646729)) (node (lf 1958123) (lf 7305649320498383061004) (lf 1958123) (lf 1958123)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 7583834159) (lf 9298185919634883772444) (lf 7583834159) (lf 7583834159)) (node (lf 6510256153) (lf 891797393312735258) (lf 6510256153) (lf 6510256153)) (node (lf 2056419) (lf 8707601877799440515098) (lf 2056419) (lf 2056419))) (node (node (lf 14295474309) (lf 1035935127282958366) (lf 14295474309) (lf 14295474309)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 990900781685899334) (lf 123710025162911) (lf 123710025162911)) (node (lf 14020102025498824900700) (lf 8707863092075386617892) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86441664369572614550765582) (lf 131954818023435) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1581121) (lf 1117015866312949856) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 9445471630853560107016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304224751857)) (node (node (lf 11342766215) (lf 8855301930079440338968) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 1112518859460280328) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091621) (lf 9445624755439914237964) (lf 139104396091621) (lf 139104396091621)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 11342749833) (lf 9298275989428408090648) (lf 11342749833) (lf 11342749833)) (node (lf 1974473) (lf 1112497969007476748) (lf 1974473) (lf 1974473)) (node (lf 110621361574202983892762670) (lf 882783596853854222) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (node (lf 11363716797751741530148) (lf 900825489194090526) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846151899) (lf 108856349188128) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 9445795899922336022554) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 14429642887) (lf 14429642887)) (node (lf 16980123835) (lf 1008916279371497518) (lf 16980123835) (lf 16980123835)) (node (lf 8657838173) (lf 1153057309192093790) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634616894) (lf 9445804930211334963268) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528777241) (lf 1135024766928781398) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940565910645915652) (lf 9372026971011221946454) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503794345) (lf 5682236762817187397644) (lf 15503794345) (lf 15503794345)) (lf 3211529))) (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (node (lf 1417381) (lf 6641602571436743295004) (lf 1417381) (lf 1417381)) (node (lf 6241820741) (lf 78073311789070) (lf 6241820741) (lf 6241820741)) (node (lf 70926084202605) (lf 8707745986390446866446) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 8412490009113151242280) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 891811143516471332) (lf 123709890978005) (lf 123709890978005)) (node (lf 13872528070710259515448) (lf 999907975236206624) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 837756402579759250) (lf 963877534721294388) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16979959965) (lf 1080973874617516096) (lf 16979959965) (lf 16979959965)) (node (lf 1876069) (lf 9445363544462503018504) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 9445804943405474496604) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 29140078370853) (lf 1135033563021803622) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 135805658841139) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664285675688) (lf 8707556834106585333772) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 1008916278163537948) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 1071955127135223822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958563) (lf 9445804900524521013262) (lf 958563) (lf 958563))) (node (node (lf 1237139) (lf 1026927927893983260) (lf 1237139) (lf 1237139)) (node (lf 3825639465) (lf 8855446054063609479208) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451359) (lf 1112510067393658948) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846119099) (lf 8191237164420267802660) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286285) (lf 1008913531800387648) (lf 1286285) (lf 1286285)) (node (lf 8523341871) (lf 9372081002112122585152) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 738665108095631368) (lf 16443613413) (lf 16443613413)) (lf 70926620958785)) (node (node (lf 6641602578041397330052) (lf 8264898033328603856920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 647179) (lf 882780298319126536) (lf 647179) (lf 647179)) (node (lf 68727060930667) (lf 8781388846397831544844) (lf 68727060930667) (lf 68727060930667)) (lf 3440943))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 7583834153) (lf 9298275991627431346204) (lf 7583834153) (lf 7583834153)) (node (lf 1549291054145634328) (lf 1112510064575086618) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1859763) (lf 8191237158922709663770) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519273106) (lf 878296496611885096) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622825) (lf 954873083708735532) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 1062958375723958342) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067180253) (lf 9445795905419894161444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 138551888470140) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575969) (lf 1144040762612105318) (lf 8657575969) (lf 8657575969)) (node (lf 15504007335) (lf 8707745983091911983112) (lf 15504007335) (lf 15504007335)) (lf 141304224555201)) (node (node (lf 11745419399) (lf 963880281621315608) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 1153019920025387016) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399416036) (lf 9445723834631716569100) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791341) (lf 6346391615862070296604) (lf 12550791341) (lf 12550791341)) (node (lf 5839167571) (lf 1112510063635562508) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 1062927584633028622) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13490266249) (lf 3539325) (lf 13490266249) (lf 13490266249)) (node (lf 12416622757) (lf 963880282023968798) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675162) (lf 120958292295712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547861) (lf 990882084149297184) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825475609) (lf 1035935128222482476) (lf 3825475609) (lf 3825475609)) (node (lf 12550774941) (lf 8855446057362144362542) (lf 12550774941) (lf 12550774941)) (node (lf 15101321437) (lf 1153051258992459884) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 9445723866517553774662) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756950164884652056) (lf 1080987063388209163) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670170696942895236) (lf 9372026976508780085344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983305) (lf 7305550241306580729868) (lf 16711983305) (lf 16711983305)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3342685) (lf 2483134469) (lf 2483134469)) (node (lf 1941677) (lf 8264916049926136627228) (lf 1941677) (lf 1941677)) (node (lf 14832804051) (lf 882783596854009870) (lf 14832804051) (lf 14832804051)) (node (lf 1657395039200723052) (lf 8707754993589701623822) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9961593105864873598986) (lf 1035935126880305176) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564851) (lf 900825489865179176) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 999889285216452644) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 999920069864292384) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 1080971125033140276) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1135012671697289372) (lf 8265096213702441074752) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 64328745918533) (lf 7305550239107557474312) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808577) (lf 9445804952201567518828) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88253503491431971867082756) (lf 1144046259834699888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 1112466082901360648) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 882782497342226444) (lf 8255283307) (lf 8255283307)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 84665818152986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 990876586591125530) (lf 2056437) (lf 2056437))) (node (node (lf 12147957907) (lf 1080971123422527516) (lf 12147957907) (lf 12147957907)) (node (lf 4362543129) (lf 9150611973642008690728) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186910) (lf 1071964470836232243) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 68727732019293) (lf 8117459195324550135844) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1144030867007455316) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 999873890375434248) (lf 16443547813) (lf 16443547813)) (lf 141304359002353)) (node (node (lf 8412526040113556504708) (lf 9371702677753190219800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063621130) (lf 891787497708085256) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792429613) (lf 8191237151226128269324) (lf 68726792429613) (lf 68726792429613)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 1369155863667130408) (lf 6420223629252828135454) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6376104027) (lf 1112518860668239898) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 8117459189826991996954) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 109964250382376) (lf 1237015) (lf 1237015)) (node (lf 1414197357364863026) (lf 8265096202707324796972) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8265145767599913156766) (lf 1153030368271532102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249050869) (lf 8707755023276515573828) (lf 17249050869) (lf 17249050869))) (node (node (lf 855771350710796430) (lf 1008922877850550356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 1135043458961997944) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700960)) (node (node (lf 1384489) (lf 1144024266716463128) (lf 1384489) (lf 1384489)) (node (lf 1958095) (lf 806222408020246540) (lf 1958095) (lf 1958095)) (node (lf 1135039063399366828) (lf 8781713105571002810380) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 128655344124076) (lf 8264852999531353325596) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295916691) (lf 1112518859728715788) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 7305649321597894688782) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 1482917) (lf 1135017067864358942) (lf 1482917) (lf 1482917)) (node (lf 53332555767837) (lf 129754385448992) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040503) (lf 1153011673150554144) (lf 1040503) (lf 1040503))) (node (node (lf 101165338640520) (lf 1144021519279570988) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953493661) (lf 1008916279774150708) (lf 12953493661) (lf 12953493661)) (node (lf 6913040483) (lf 630578716770140168) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 8781713137456840015942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 1144037459110920259) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 9372081021903331885156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081577) (lf 8781289767206029213708) (lf 16712081577) (lf 16712081577)) (lf 3293453))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 8855220867485170778140) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 1112497969141694478) (lf 16443482325) (lf 16443482325)) (node (lf 17248952559) (lf 8707854072781503954958) (lf 17248952559) (lf 17248952559))) (node (node (lf 13892837519) (lf 878294296783290396) (lf 13892837519) (lf 13892837519)) (node (lf 1564823) (lf 9371810772940340330536) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329564) (lf 1153019921904435236) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114833147) (lf 1062971565098647584) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069837) (lf 109964250529850) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592315) (lf 9150593972437638709312) (lf 4362592315) (lf 4362592315)) (node (lf 13134568224772871192612) (lf 693629111553441800) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 70926889590897)) (node (node (lf 88255274414894044026257412) (lf 5829873772398985314328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512009) (lf 806229004821676040) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1062926485121400844) (lf 16846266603) (lf 16846266603)) (lf 3244321))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (node (lf 4362461229) (lf 8855446047466539712540) (lf 4362461229) (lf 4362461229)) (node (lf 8120967255) (lf 738675004706947098) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 1153006175592382490) (lf 2056439) (lf 2056439))) (node (node (lf 14295474329) (lf 878294296917508126) (lf 14295474329) (lf 14295474329)) (node (lf 12953526453) (lf 9372080988917983051816) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1153029268759904324) (lf 140202833862875) (lf 140202833862875)) (node (lf 14020102025499227619436) (lf 8191345250811324891172) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 52229017165851) (lf 117661167542358) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 1117010368754810966) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 7231862342004387381256) (lf 130307497435301) (lf 130307497435301)) (lf 141304358969569)) (node (node (lf 6912548903) (lf 9150368770466037219352) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 990866692798906376) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 8117459182130410602508) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424565))) (node (node (node (lf 9740061028098481635332) (lf 3375481) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 8855193846986918133790) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 90163376324640) (lf 6376087635) (lf 6376087635)) (node (lf 8389566549) (lf 9445624763136495632410) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 1026927928699289640) (lf 10268893331) (lf 10268893331)) (node (lf 1532059) (lf 9150593961442522431532) (lf 1532059) (lf 1532059)) (node (lf 9371950412022486253726) (lf 1071977664975962163) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527069) (lf 8707854102468317904964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552427150) (lf 1117009268907638868) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 9150548947436481200212) (lf 1614019) (lf 1614019)) (node (lf 16711999717) (lf 8781641045777941495816) (lf 16711999717) (lf 16711999717)) (lf 9482761497348356702400)) (node (node (lf 2751766537) (lf 8265105198911463276568) (lf 2751766537) (lf 2751766537)) (node (lf 13893165199) (lf 1112473779751305228) (lf 13893165199) (lf 13893165199)) (node (lf 62129856897071) (lf 7231817309306648477710) (lf 62129856897071) (lf 62129856897071)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p33650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c01650c1888e0f5c1cf881b11162042434c3db097d21064208868a17f151c2aa8672a17b1c2c3054785807208b429c8784a1771b1411050b980ca019c16450b78b66182a85ac45d00f53fae1bf8fea8f2b1fe43ca50b380b23ffa858c1150a2206727b0c05920f51fa615586531ec21fa20ecc20d059107460ec801d03a142be16f90ad85d203aa855c41d092d05a60b482c8a153121c33950a780721e12852c21105911fbe15588010fdd428e025904c8f67222c3d950378b9240da850c2c900da09340614faf89520674417cfaf105d427e2d785ad0a4615ea84ec50f09510e4e1bf8392a1371e3c3ccc88b0f3142661c183e4a12f0dfc0278394906720cc4338808a12b121425f509388ce12aa56fc6c90e452b6e56d8ad30e6a2b7a848cf8904e9423e29781d4a11b094416447178e2e0964314508b80b200c483e508988222d1a843c2551e8d421628984a8a10709542e3821c88a71aac22950818ce641141c283e4a0ff0524260507d8f32222c3c7907b822a01ea83cc5cb0ce541de0d1822090a7221442950758b8e087a3ecc7f90fb141ce20d867290ef21dc32950718046074a821c2550b8e410a1e7c3cf014d41be8258672a0db14bc2ed506b885241a628884a6a0cf14540cc506586de418e208840d165d418608a8080a0bf04ec82ec15f0a16402e08a81968f2305bc805408390fa1e44040c0830002020282dc3c1208d41662178fcc87330dfc1cc505786ca1c8a82ac1011e89414e3ce87c103390e660268398a0a31904209504f89ea1aac0868452a09b068c0ea504b870a17241f250498b96172433950478c96104a80ac25520291f0e3fc87c29f971aac7e550458b8a170c33950438446008c061504184ea06641218157018540fe0a8901aa07b123c2e283e4a077143c252503980520f92099c491026540de0d58222a06b0bd410f50338c861c5431450318d2619ca80dc047203540be1c28672a057171c815502d804e03aa815c2311f4121664458858a053068c0e7485990b21772813c505095140961b38274a047006c09a502186fe0f0c7f5501f892204da3d0c7f90f4140761b78198a03708c405650198c7e1c4431447c190ce1f0280bc88b105d40562e38628a027171c111802b07c940462e383e4a01f09542e38fa0a01b171c111500b81a240262488130a00f00c405244ff8d561a9c27f50058d561a9c27a500382ea0d8c0615001834600b27ffc03100f91ed643387b49ffb068c1114ffb80860262376c6ed0dee19ca7fcc22f0346074a7facff5014920d627e88349fef0a2c144802c9feb3d442ee4ff383fe06da7f8c37505913fbe2b883b7075d1f5e42087d69fdb084408e80989fd7013421e839290bf077c0e344fd9082217a27cc4fd07b613e27f4c3dd07c613da308c6170c220f927f3c10908a13eae353835f1f551c8e35387228c031ae434f872d0c021c323d1c7a311121e32411c82307ad3f9617280ea9fc721f43c84fe1885212f27efc7a51fbb222c42c4f658d4a3d927edc2f11ec93f661ac876306ed0be613f812105f13f5e13f82f89133226c44c4fd58906058c0924fd3857e0dda7e8cfc70149201644588049f9f1ec43cb4fcd86f23f2601c8fc901453f2e20d84529f930e2c7e3c7a10ff220327e2c2c302ed3f0e409887d0f4d1f7e44287de8fe3226c3f84fc1827e34fa7dfc5450ce53ef60be82909f771a442f387069f730d5c1bb47e586c6189a3c4c7890fc90a4613e82909f6f1a9c35f871e8f9b21cc3e64883910a220a7dac6a706b21c820bec7dd110105e60bc82bf02f93ece0cb8fb18f323ebe44587bc9f5b199c38347ff8f121ffa43ac35906ed215643988548f171e2c43a86528fbb22443ee4fab8d961c8a3f3c78b0fce0aaa427c89b109d21c643988708f5f1afc33947878f0e1eba7d4c2870d4e1b2c3394fa7868e1aec17bc27f05ed3e9635f87209f4717047d0c1a304393e7e0d081f49f3b122c0984abf8d56041420d8450957b2afc55d873515793e6e5a18b970e9a2e6a7cccb4517421cc45d14f9781a204c27cac85b100f21f44034827900a222c4134f9380920e521d7c381075d27fe4ff82bf0e493e46355861107ca108427686c908a20afc3914f8f8cae19a42214a01820a047a4ffc6a708a219a438f49fd93fe27f45008459140927fe4fc89ff08b627ea4fcc45f08ca27e27c6c037044e02947c5c2731f131e6444587d28f0b02943cd8785100e0e327c3c79d1f0b219c4194f8386f214e401d838c9f0307b40f586269eff1a443394f7d8b820f927bdc5bb07c93de60d586729eef08e42f84f7590161f2642087c89ee712343394f718c7a16ec2f84f6f849202d27b6c49107c93d3e01b8f4f014b026c0524f6b8c8e17c27b4c03b1ecf07fc02c807c9ecb1a2435a40b5813a02d27b1c2e906ed3d864488876901f22244074f5f80fa1f14445878e9ebb18c42ed4f5b85561f6c44d87e69eb3017405a4f4b86ca1afc7a54f578f2e3d5644487a28f6322243d84f538f66222c3d24f5190be21043cf4f4f83761e6c3e3c87d0f8d3d3624e867f0dc13d2e35384eb0eb21c8a06dc0d501b600b27a4c6a903d20b227a3c40501853d16174811e9e871a9c3108f4183e215ea79fc51f0a793cf6166828f84fa06d41474f3b820a114279cc0710765071e28f856683870f840e181c70059) (ReplayFast.packedGroup 6 0x474642087aaa39f111c5ae51cd88fa41a62179068a39714e47ae51c9888e13528e3c10d08a93d762d98f5c904f0e2c413846ea14b082485250f188fa46a428387b121e147162428f7ca3870fb43f551c18276120c0af84d5107620f43d98813024a00241cf51bfa2ca02a28dec141110946ee21b9160a28f068c8a3508d849a42328dcc45d032d46de0b981750591108e2118452a24b141c8924aad84c62ab28dac14901a204d286ad0d51ec146ce7b0805921e70f9c87951b1890a12f286ac78f0f3243528d7c47707da13528d6c1f70b5d46ae157817aa353057c2418124a34f01ac03682c882d305b40b451a58b620f928d1c305059141f6029907ca34311f40ad87b5024922161bd8884a33f008c0ea4f6da08a3db28cec6290afa18aa8cdd09b1ec146660cb87c10f51465e3c68f552325465603982c8a3270fbc0b080b2a32301741f5815b0276463e0598f570145463637f843f0985462e2dd8f6ca3130b8c08f5187822a40ca8c2d1650145460e2e38f6ca303087411081e506b6096a4ffc3fd13fd45fe28284a4a2fb0114056517b847e011c05647a38f4601f28bcc227014945de2d685e70b5545d62d88222a2e706ac296514d8d1e45328b8c5511fb545be8b18f58910b10bc442516d87de058c05b516b81d61a6c0765169844a086a8b3c0a522cb3f1c1c651638f4a1e6405251618b7e16f4339515f8742090c2b28626a2bb204c418515ba15219cc2df83e4a2b30afc7d2515784aa088a8aac8191075454e1bf83e4a2a301341ca50cd8b760ff431c90cca29f43b43d18078a2730fbc89c514d85ca1ad28a5c55f212d452611381ff227744ec8594fc387423f0c7ac4fff8062089c0ff90070f3e1e6c3e48fe3100e3ffc040838b0016044c21480f5836e0a34077c0f5003603ba8a3c23303a5451611381ff200e426c7ff51438bc60f928a0c4930ce544fe2f790998dfe1bbc85490990ce544f61138f692277426c803513982c602ca89bc5c10be144d67ab8f58a2671bd433951318f4a1e64053512f884213b4228503187020edc2a883e5075e0eb41c885ef0ada106c3619030a25b014c03e512b83fe42ca894c79701513efe2a78fbe90ab0f742f842ab90aa0aaa893c41b08a143b61f890ec825311f4094512588ee129a87ec47721f9448e40691218f42028a88fc39f223b0e2c88dc80f1005446606f8392a22f135488ac83f1029444e407878ca22300d440390e0a21f176c42d88070719443638a84f4a2170b24085c107021600b2884cf5501651ed63da87a90165441e36c86350bc1441634b8562a20719b42b151018ae20eaa87fc48f08a13db62008f6ca1fb140c25350fb80d200b287cc6d90c6a177287bc03303fe01f287acf6921920e32879c4470f1a203c1cf50f1905a129a877c3dd07c613ea876c0531edd43ae1f18624a087069482150e9908e2142873c42f071d439623b8822a1c700e4870c42f0715437e0d0802ca1bb11f409350db887219ca3fbc7f7114515861ea84a88a9b15342b08672874b15941d250d78f6211f486b8124a1b304fc3d8847d0252435e00a87eaa1ab00c405150d3809600b2868c0390715433e1fe90cd8ae2189a862c053016541661159006a08715242b5852ca067014c03d501987fe01bc061501580ba3fbe223839e9fdb09247ac4fd582c6219c7e6c00901653f26816900c9f2316cc124860a93ff15c41d749f980de200244dc05d073d224602987971eaa02d2447c06907024312445c85110721b82444c4052085185e30b8f90910b026c7e4487d8136416243dc09b1f991e161bc87848e2f101438b48798b8a406243bc03f1fd921ce200903290cf027c7ea485f8d42217a431c6a713fd212623589f8838f1a840e345698d4215a22b3c6a10acd0e2e1bc838a871f0de41c7438986f20e221c6c37907191abe34e86ae8e1f1a7c387470d8d3e1c321d2c37b0749048e04f81228253027c0944127813e049a1cec37b07390e8e1bd83a287430dec1d04125813e049205bc09d016d0a5613e8294852709f414940b1813a02c2059c09d01650e7e1bd839e8147026c05140a78136029a054c09b01512116202901490030ff47f747f790021fda40ec88510391e0e44287828ff3221442447cb8ff21f2a3d6c7f90f59206644588188f8b222c3e247b7908a1eda425c8731095211e448887690732244447482b9122211a3dcc89b0f7120a6433882a802f21f400b482590fa20a2409c87d1025106644484188fd722243f5478191121e02410c88910c5207e44488388ca721ec329481d90f2194a20cc82508310f5e40f83d6903720741eb481990360f5a3f6c82107ad1fae40c83d685571fb415547838fd60aaa00bc783002d1e063c080169eb30fac04e8f589fb7010c1ca46018d4a3f6a1a7c34f0c013f9e2118fe69f4b1a9c7d243b387020eca1d5c38107553ce61c08f388e3f1a9c38f47278d4e1c9a390c6a70e41109e1c184268e4b1a9c39246b58d4a1ad27a0c6a91e8115ee354857a9e7b1a1479e43b187020ec21d6c381075914b61c2852c87230dfc1c8439786fe0e5a1cac37f07293cee3558f3a889f1aac22744578d56115a228c6ab08a1115635584549f4708cc7d14f9386fe3e4a865c429097d20fe433883e8433009c10c8134a19320143c750c787fa0f92854c489215143160209000a187)) (q (ReplayFast.packedGroup 6 0x5560aa8045046a02b281acea7018a38bc0a7815b027a4314786851306de4cf40cc824304921ef478587b3046a171c81a933ea18b0314717815b26b643143d587d726af01140628e2f0c8602b4785824926ad4d6e1f886431e154d661768212a6af18b4112823b04e607fc76853558b8e18aa9a9c03f01314d2e9a580b4a6a3044c0ce534f87c200b2884d10900f54d368b5844301d941c600c9070a6971eac420860aa6930fa4988534787e60ef49a2c069075d4d0e42187ad01654d0699182ff01a20f8c09a533f88fa056c093533d82b606643de87bb0f663d5405b80b107960024092533b807e08941138ed10346083c99cc29f039d4cde1178fa0a66b01bc4ff5333828e1e42998c2050342073a997c13f02494cb611e85c126294cae2ae854b0ce54ca618a81d0a64f077c992c51f0ad14c8e17f821ea0731254181903891370fac44d5321846641da98fc553047e3dc28afc05d1eaa203c8af80b485430a8433951f1a02a01748f88816a63b01642239117073d4c6e23e813d02494c6601a838aa62f0f147ed5299876a0e428f7c477103e3d54283919302c201448f7489b901e3d5402e889b0166111494c531583464c4e17f8220a62301641d0530f84560292986c36f25c9432e09c90caa61700c40a090d490670e2c41984a4a613043422853078aa617da982c3b507254c0e0a09301895244868908836a5ff14643248412a52b4a5405452fd827e21f297dc3b70ab20e5297ccfcf01454bde0a092f5a52a029a8cac07123294bce0b78136a5e3016403d52ef80ae1f9a976c3e9073d4bae0d181d6a30f00d48c352e9812a047a973c5150a123afa972c51503391f363e68292a18f0e0486347e98a3e1fa2971c13b24e54b8603783ff075944061fe9100a5bf041422952dd857e0abc08f52db88120eb2950c3eb254140e681c8134a5b310442d752d7809603c496ac02703a94b4e22292d187d6226a041c0830f354b3e0b190c496a3111c5a852cd82a603ba965c4b70d261c1a964c4eb06ca1c92963c2bd06ed4866229921908a14b1607180d900594b0e22888489653014c884807c82072cac598845f165103fe08180ff00594b0601a807aa57f00e4052424f849e094c16452bd8dfa131295dce2f1e0a39c47eac7b11eaa0fbc7ea463b8c76494295cc52f23094ade2a290a8a30b00e48c252b5821200b2959c289035642a2958c1a300820752957c05301612d7e1b0835d201927be4f78b5f13e2117c4fa4b5f88c611845b349ef96b227bc2358b5e9e7315dc79c52ad87c618ec2f751eb8cf647aa955c7f111194aa601c8fd107154a9e1f183db1ea71aa4353862497170f8c056801d04412e1603883ae96ff012c0754b7d87c60f6c3b087710c4927f613a921d1eb1219e7a98866909327f44248b7d08c211745c24b7d96fe119c5c5484988d221242318b7ca54b42e404c52a38726158a950c3e71c894a7e3cb80a4a53b0fdc3218412a53708ac31885dca533055c27b51f9a3f21e7294bcfcd02494a567c384a6a52701741d0529184ea1f4c3e887991eaa029400080b0a3a709248e9528f827608ac053412d87c604b41114307860a0c1c390528d807248c2945c70b09b14a2611c92878b820882942c833095547061f3844723814a0e1c58833094d4a0608e829901d549fe3cf87ab014a0004059527d826a49ee0138220a4f310bc252527780b20e7a93ac13f24e700e4051527181a249be17f8134a4db1c9438f82af0cae1ad2935c02d1fee07ac16446c38d821b0c1f2526985e2047a933c0bd02fd499600c802303ad498e1df806913fd429e1bc90a6a4c31ae4386525f8cfe0b5c148525d9d461b6475347578eae0d8c30c8fa4a4b71cc41a28370a4b3195c32d84e508a20afc39152578c261c9292ac34306e1494e3088720a4a316ec2f9524f8d7e1c8a926c6470825409e23b9026a41b02740b18483241a02ca925c48508020f92924c037248f08b405250e98002028a2b3d0e90acd49162139160a48712fc26284750da61fac42b85dca4830f747f484f506ca1c8291fc5bb0bdd1f363e687e0a3c7478c7cb523d890a489291dc3e30be148e61f184bea46f01140a880aca1b7110486d5235892205147cb5233806248c60a080a2a21b10048865109a2121e32917cf85094948b635285a6a457005c3cd5229a1fa11dc8ee522782b602ca3e5c7cb10c1489620184f6a4473d44052522188fa206290fc18304e948767aa87d0a43715d4164521987f60eba90bcf5523f948560108098a42712440bf5211806a4382907c7a5100a0e2a906c7ad1045455e2e39156a41706ec904c00b00f947d601a91f4a40f1b341f252038452480a902c0332365480e2d987ed23953dd67ba81baa40300d4217906910660e2a8fad1f51ed1475624791d48fdb13f43f648878fde221a8ffc03b0a720e3a8fec05d07d602ca8fdc813103547e67c29068a3ef41a441688310f62201c0928003071547d63c78539100a0e328f9c50b02c20fbc02e844709aa210c8f8c7ad232545c61e29170a3df135422283aca3db092405b4f6f87e23dba8f5c2d30d5d47a626084bf0d261b0433951e7897e10a41c551e58d960d7c39051e386ba04d28f0c8390dbd477e4148814a3bb3e141eb51db8f4a3f747ae51d9a24a464c8ebc7ad106d47562e583e4a3a7056c1f880b70c12) (ReplayFast.packedGroup 6 0x4f340348523075a106c339906b21b33fac67f506b84fe436463c80d1092a0f94366813687a34f4c610938919fe00c4029809d05060a040268ca3246605043cb879d0f023e141bd83d119e241ac98253d981a24da29ebc22d111e32ea99cc04b26714f560a08ca2837f0a0413e8037037d432e86890cb24e54f4e7af804527a3053c05653138c9217ca97dc04901593d7e97d8231197608947af80c917d13d7e029803303fe3d7c7f952fb844a0274610931317d2014c97d879f200d4bee01882250f923fcc65d82331a224f441bc837b19ae33c402792fa9fe70a0413e8ff2a62730841129313045e32ea9e8c283050248ac9875313813a0a0c140803727a233c41bd805d26254f4601b8baf04f60a0413e838100d20fcc1de83af075a4f440218cd7014a1e7c3e481bf036e14bc29c81f71a2215b42e08647249a0f9489f85ef0b5e13743b4851ca7a30ef403483f3006e0a0413e80a50f3e1f240df81b70a5e07dc7ed809919ae14e468885c10c8e49342f785af279f1da430052c180b24b029e6c3f32689472e11491caa797122c0a684c2a793170417d821ea78f142c22383e709a94f16020820f03464f0e2a981d2a78309247c653bf8cb21a2c2bd85a8a77b0bc435a53bb87e60eb29dcc02b04390e7e85a839ea76f10bc87e53b581ae00b29d9c4b107c94446888879aa76345342d753af88ee12a223fc47f0f16223437053ad87ca40be1c1902ea0a30fdc82853ab901a4ea63ca8f60a32f014c8cb907aa74f457c3c653a580f2002c0dd509786fe40422acc3c10ab2425a9d1c37b08ee0f9c3f553a189d61c8a9cfc0590c454e761e0924ca73701349ccc3c10aa20e529cbc059272b1e5c4078622a727170410e5391809a4c129c7c3f31ef93dd67ba838ca68705841f7850708ee4d0a9c6c0d1026d4e2e21490d0a7130f047f553878836113a8e1c47723854e16214804d07254dde1e091508fef089c054470d86961af417b87f70e1905f69bb817d23d5437e068812e9fdf0e0403990de8c470f9c7f7461f8c3e188c1f253838d761b829c0c67d0d76174436f537f8d0a0a422ffc1e10bfe071a9bec6770d5d4dee3408290a6ef19ec149536f8ed60bac7b2535b8d763f5a9a5c7310e1f1ae4387533b827a4cf2997c3f12695491e01c92471f8e47fa989d22b01494aee1b1924ea43b11f49978fcf014d46961dd89fea0cf419c092515f87d6457a833c3cb016540a67f18078a0271c142f9481b900e206a7d0c38107064b7a1e7c7551ec90c1e8148d6f26ee02bc753864b1e1a0dbc1838f0502c214348098dd9079e39c409d819925761eea1e7c3cf060e3a9c7828161202637643258f0d26f60dbc31682ff1f4248741138ed1262a3ed61f193669f43090c124821f0b8e3c2a1e7c3071d4e3c140b090131bb2192c786836f0c5a0894948824926b50c1e753864b1e1a0dbc8148d6f0c5a0c1c1e78f0b07e2092490e936f019237621e7cfb51ce23a9c3258f0d06de171c8098dd902760f3c11282271da23e8412185152679404e81480c91add0f3e7da8e71060e3a9c09d83cf20263bdc02e91310165404e7538fb51ce204ec18383f50c963c341b790291ade0e0403483bd20260eb426e84ef0a2a2a0c50f832315210f3e753864b1e1a0dbc1e7879d0f82419a809c3f520213ed618383f51d4e192c786836f0c5a12447da85c723060e040158ef707d6017405987ab0fae469413a82432025469611293129f6b40a46b780c91bb20c1c753864b1e1a0dbc3168f0b07e2092499d921c860f3ed477b805d07d63a9c0ad8e710922055c1fa91a5082213ec30c8306a34b3ed477b805d07d63a9c0ad8e710922055c1fa841109f60c1c809c2ff20250c1e384864b0c5a3c2c1838249026e4d2c01491a49f6b3a9c0ad8e710922055c1fa80af0c963c341b790291ade0e0428a937d23063c2c124841123aa13ec7da8b0aa6fb0fd41de8069075e124430a937d06c6104427d537d83e2096a9bdd0291ade0fbc9bb5343a68613529bcc7ad1085487605b921d04e94dde0638e2ea39311dc8e453758282029a14bc041052e082c0e7537384e60b5413a536fa0524cec6b7535f806e45e2937c48b24dd4d5e0a984c0a06b1c0c33947a38f4643b2814c64b1e1a4dbc3208f0b206a38bc12493570c5a09dc8148274a6bb12141fa935ca053089481450d3891605347cb50358c963c349ab90351bb218b48698ed126de4daa869c1a30c963c34753836f045e4d7c1fc9357206a3764018862d21a6030c1219372a1a708bc0ab80bd0436087417a82ff07c239c409d80a30f2e1ec409180cd21a54dce8148276a6e30a7c0e8535f8c963c3400c802300d601b49af936f86de3a9a9afd357206a37643168cd319aa4dac768822f26be4db6164908d05f6086a9b5c1ff044e09e29b4c2ff025d4d9e0a39270a5df0154977502983ee07fc768829f009640a29b2c06f00594d5e9ab90351bb200c43e9879903460294112829f0096075c2ca81cea6c7130425f83e50e061bcc21b902ea6c304ec738535f852e08340e7535d8a2e13ea9abc7d30f3240d46ec803122f23b4281ad0351ce24d5c7688047047605140565357a6ae4d6e3208f0aa6af07fc75380c51c5e18b487682490f561f5c13b836f1e1a053c9ab533fa1da092486252cf87de4b3a81ad03502aa3bfa862d21d04e5))) (q (q (ReplayFast.packedGroup 6 0xf8c2f943b38d521aac03783b29963106c2214c6781523f1c1c54c4988fa11dc6a34c3382824492614c5ef07c612f25d5c3e924ed2ea624187ea9463120c0af8126883f0a14143833884f70a2c143813482d73a5c09f8e50824717042f74017846e005c13d8c2b02d63104382841f1852048c0af8c49145f145c2429356883f005c13d816b18d631020b5c01704f630ac13e841f028230a40a38ba9146228bc14f8c3302d614bc93a4ba9844e4cb4619432d8c9217da13dc3f9065a14bc633827b230915760a984c284f714bc382816b18d632c42a5855d04f62ea409d8bab215234247be830107064caa5d4c54b0aba09ec5d490a91a123df418083831a2132c601c8c7f18be04ec09180a302be1e6c65a88070a2e12147f0838e98d7122c9b34c67865a14bc6338c6b2455319e0a385c1264602f4520432d98ce0cb47f98cb1083e49c462f4ff3865a4a4c3ce8f851fe64bac0a0932d18fd32c69388cb0a5d74cb463f81470f2232d423b850709521b4c93a4ae381a2051c5714ff3a65a32c2571c04b053e03ca196c27f04fa089c9af879f0f923fcc93a92eb25fe0504518831b065a2b8a518c27f04fa28bc18a8a30a5ff031c5e252eb818e2f6a8a0c49522814a4e9968cb1251a31fa940c16f21a529062e08a40a4eb17042fa527180960a7c9754283803e00ac0e74123850609fc01c813b25f2048a934c6ab021a0b22933c6fb249d48b6354922c98d731ac8c2522b98ae107c64a4c6b828204ec63550bd87da42f290ec1412309112e084844a9eeb00ec7ba520d87de48328d0c13d2341435e04f90d6a40f04fc90e51f987ce4c728f8c3eb23e143c609e90f0a34700d483d4f918c623e427f9c0331fe505f6169817c851f19f414751798e7e4df280ac3eb202945ce01f928088330d84933437d86fa1062873c2332789436611b93c8a0d701049985043868a4d2a801c3eb25253f9e1fa92fe9f9f08bc98a4f3987fa3ce27cec10524d13d7e20190029a131704990404980920e4a676c5c922e51e060828fca8793170c82142818d563f9a094c3dd0be5005e11b85c11a1233b411b85c1025200e41bc809d05060a045ed8053002e1e041e487970f1a18e48bc8cb100fa154c99081f7265217da688c27b18be2ea49954ced846e17046768d098e0a33fe32385f282d700e40b54ced825233fc6768c9499ff04a411b85c1007202bc635931505fe4c8c6588221048607ac8bc87971eaa3d64672926304b60d840a390de99db0a0c13f813b19d933c6080817e99db056c9398fcf0245335e37c84c099770dbc13a4ca386aa096a63cc7052795319e2e083d38e0a17d20dfc6310c1105ae8bc82270f3e1f240df4129a1c620343d0927302724a3440187b102523d540b583c907e2092405b815707a5308623b84d497d3124c2284bd787024e3a5d7c141175b47e49464a4185fe49ec09747e5903e136200bc09d05060a0402990ed002e1e9a1e9d3d918ad04a609f812882d702743f28baf078e2f5c0b58fc724e505ae20f83f700720de45eb83d324e601443ce8f850c82498c6338877191e2fa49318bad028e05ac5204be9841215cc2d4852f21cd05ae068803f023630840768111085205ac5f44a41828e09ec52082c90b8615ac1e84c2181a2041408680ed1f2e10a42488be9a24a33b2520c0d1007e09ec13f827d25020b2417e81351482125424982a30ce5112e082844b26992f5e0a09263191d2ebe01c8379013a0a0c1408bae8fcb00e41bc809d05060a043f28baf80ba1e0440190e28fcb00e41bc809d0fca2f5c1dd89ff00a20f4c0a08bc48fcb0de404e82830502014c3c0880321c1107e09f92751f9e04a6141827f02510f4e1418281007248ac93943d18fca18921e4d3d318420a0c13f83c919ae0f4493987970f620f4c63c812302b6328a1e9c3c919ae0de49e98c2100720274141828107a249cc3cb878100a20174678805317d20ef41f983ad279a0e045d7827b007e034401681ed10ee0f4c0ab8ca302c23424248844d234604da1e9c3c919ae0de49e98c2100720274141828107a249cc3cb878100ba33c41f9805317d20ef402883d3007e03443ce87c11ebe051c20f8d11249a14046518197022649c4076916b0926110a20fc27f27ae0bfc51843d382920ef49e683f3175e09ec1e943d1a7a630841e48cd700720de47af809d05060a0409c8cbb0f02005c3cb87a7014a107c63c8f9d02ae02cc1f78d0919464a3467f851707a13e7620f8c7902724f6220fd3d3083e308265dc13927a630845d7827b00a201740298cf117d20fcc1de93cd27aa33fc1e98c79083f04ec65143d3875a00fc1c080d109163e7409a802d021a0d740f6887705910f4624584c10e0a344425f8baf04f608b465d93150b920bfc8f4841f02690f269e98c2107a22fa41e183c921b20f0c7ed93d5014e028c01b8cbb0456157c68843c987a22fa402183c3072610a47ed837f27a630845d7809d050609ec14087970f3a3e141e4902119fe10e41e98781006e32ec2a693d521fa34241fa91d487a7010c1e1839308724f4c61084291fb61a5c1bf8baf04f6014402e8cf107e64f3429186730b063fec06f80e51946050413f827d21fa3424247920714810f263cb8f5507a22fa402183c307263f6c34b837f27a630845d7809d04f60f241e9837b001a02cc678815707e6) (ReplayFast.packedGroup 6 0x40b6018829f00960164859807b03ee044c8169338a9df05bc06154d1a9a21e6a912c49102de4892614c6f9185153060b794c0a9db100c8e254eb902a20fc26954e9a7564842a73c0d127b9421623e813d210953961bd847723f747ec9cf54e388ee47e2a70c37f00863fdaa6fd0d71059537648681b31229536e0828454a9b32dac4318b58a9af0c2c09a54d58cb65162a69cbff17fa0b22a68c807071d52de0a094b6a99f05040b553ad82763a0a37fc4b901e11bbe37786ff0bca4eb2a66cd131a2a0b22a65cc9f19420b22a64c42108a1531e080817aa06b139c22846f38de640d2255c6a50d52195433084aaa98b10dc06980eca7fb0a7c9fe4fc19f82050409d8d44a7fb012c9fe54c3a42604d2a32c32901e1432ea3285170f2e200c865531b87d644227e6c15b1f9a4c6a9fec38d071614bc21493fca77701a41de93baa4d749ac0f782c8a57317dc68892b90981530617f8136a97f04fc7ea475388d21d4aa32c3f50a2e5192a5ec3e3098552ee0d38222a9732d943a38b2aa57304e495c50958a2e4252a5bc13b1d0152d60a0887ca9673ae409f8e5aa9630c5407954af877e0eb2a56c49126cd41ee3ca907aa9571ba433946638cc6110a7e0cfc11aa952a603e940d0f1d444e8899310a94b170407783150442009ca52528b87e2120c0b1928aa94f2b3c56a873b1575529600e80eca947116496854a1a29a1ad434581d4a93f051c7cb549d8d521a942d6549b88ea319aa4cc2850512073a937c14d24dd525e21491b0a92b146c3bd5493a89e1ad42d754919eca1ad434684c2a91f111c761548d87760fcca2751878f363f8c8c3542d850a50b2a45cfe3234552261dd8412a90f0c3407554859756520e4078796a9034d9c1f19322a8ff3ec40514f9f80da3e7aa3ec2870512088aa3dc6d318cd431e8639210a4470af42bd45e1a4461782a3cc3ef0fd551de36c94628957158c2d543d787ae3e14255547584864c52a39c6690e0d51c6385932ea8df0c54110546d8ada33b22ecc5b30c5e1762884c053221151ae14c82c8a8d3009c00e80f286630a141438330a8cf10bc78b4b7f96fe4ce2a32c4851135518e3179400a2cf14bc8b354618d4a1a9c3be52238072488a24dc09b1016200c40684fd0fd61e842ef849b0151517e3d3881320295176a2c86910b5d516e21792a8a8b316bc2d685230ac5431ea0f8802a0af1e6440290ca89130e0486386292496122482b54578a364a72a2ac14121094ca609d815f2651421636c908498cf00e425e84c1085204e4633545393e610444f8507f891641faa28c6d3093a1dfc1b3819c873f01641cf544f8a36411aa26c3b319d541e6111903720f146c628b91b0a80b14bca0240f5801603d2a08c29f2821020e0ff808326bd42d65d580592169512e1f69022a893142c55951b988b246e2a23c20f00820efc44780d70131511611590a6a88704ec0cb53af8a0e4ebaa03c1d9280d4af60a992bca883008400c80f0a87f3d74a1bc8610f424c3a97cc13b25f250daa1ec86128771e849af543986de067265dc50d06de066a2dcc635197512062dc84810fd550de09d91a88bf717ec26954358d22158a7c5cf8b261d50ce2e38626a863089c76d542f8b960872a16c2df059106960d081a50af550ae1f68ba8a853034c221542789fa3d72a12c3ed2405508e30c86210b4d20d641a85e0a84311140ab8c2097d3112c5f4541f901e4e7a8e1c5b3238550760ab90d2a8371ecc8d454198d2e110a98ec14f053e4c745bfc02716fd48262d983e90fd520662d983e910313dd601a8f830a7208a40ff880d1eea1e54904541788fa4802a0ac1f727a5504e1ac8724a82301ec03e92d7822607dc96b540f8e162dd29fdc15f0906136298cd3fb263150364029210a817054425f5409901a1e548304a01850203cc07682e31401501e35985a6a7db04549f6540588524b5aa01c263033550062d985dca7ff075401380f2a7fb03cc01381d6a7f749dc22e92c0a7f320141c693f78a5e49c29fac84710a2217a7e7c29f25ad3ed67da8fcea6ab101435386a904aa4d529f9c5b30c624faa9f8c477278d455604f9154a7af04749eb51558906455481153ef80061ec498d53ed885e209a9f5c03b0a7208a488753e9850a0a240ea53e780064c6a9f2c00321e14f8e01f811b019e03b29f0c4470739082e15e817a840b082c10282c8a7bf051c9ec53dd828e04d2559c4472045097e134825f15654f6e08082c8a7af0a6c5bf53d383464f4a9eac02d019e4232095c11b019e0442083c10702554f4e1179338a79b054c25f53c9845e403a9e2c16921a547de217847d027a47da90dc3bf10ee486c1d753a5804e073a938c22f24e14e3e14f92cc87670ffc1d9538d8e2a2112253c47d094d2e2e31a836f1716441a9bec7c9269b3f8c9d2534b84760a7c0a78338894f04f4253533184b205d47a3520386f2480a994c36f0a1a0662990c01d20194c560d19314a63b08ec99c41d9840e07623e5c03b0a72472c3e581baa62b0bfc117821a9f3f15cc7cf502382be120c26a4b8ba60a09e20a5c23505fe052c5c5902301594c167ee87d29753027c5d452ff89224e32975c5570ce54a4e29c82290bb549d68f483e482570d74095817aa4570dbc13c51b58e0642a2892c48b23693fce142828903ad3f861dd8f409f8f11f409f84a89a23)) (q (ReplayFast.packedGroup 6 0x565e353835928592e7e39a8741173d530e51c8176a76b02547a252ab8e562b5251cd4c3025d1af60f686bc946f0f8401582228d7b07cc35e43a7874e114a51aca371472127451a46bd81c24ed214ec6bd04521b7c955829cab2b4edcac9d15d0c454f760ad8fd527b9486e0b0850708ee445a182c44d060a486aac8c51920b5424e23e90931f8d409e36c9026a32700d48d951638072458c8c9540b887a502a865c485219552ae01a9165200d3f0e02e83eb1f85414e919814120a5528e0b091eca91f1b1c38f541b8a72528a0dcc64503713dee2028f7aa3d711d490451e1a91e3ad28b0c67b23d6478444041c18b82087a0dcc1b922c21bd42a785f6837317c42f9854f0a8a52aa03cc03300f100160e080050371446e80a911b1f052ace285848302be0f9c559911510760024a0d558f89ce471aa72c3e729c9563632b86670ac519b633686590885562e08084eb02f556261c083f307c90ea6140802d0752043c22a5587829e0902ac2c2bd055e084aac1c239246d216e42d8f5ca5f7053c97d514b876a452aac0c485087a54e282ec13d20b943a61f7814121d155fe09d957ea98f4b74a63557f9faa1e5c971557d82be04ec7d992e2aaf700c48d955798a2e55de1fa8412a94708b4a6853f5a9461e5a7a3c2591e8d3f5e24a8493217d1b9e35d86df25563f5a371c1b327e91936371864d0dcd55d614282e10591559e39d8b9caa930fe42094fbd8cf63ef48f54f99aa8e3e64aa48b48aa970ac4161811e9ecf00cc7b343b980860ee40348098aa8f1c24aa553d78e6e551a8f1c2d727ad3e7e1038f9e948308dc5204f9187e23e4284bc3f7212d400606891e286971a1c800429d86965482095c20d05390196032812aa2f31a3465842db85b645e220cc1010831108e086956682130424211536382a64d8a8f4c3e323d155ce36383e4a97352e45b450298f4a1e649af4f4f83fe00c49af8f4f0f36002c81453ef8a224bd2834c15b0a2210bc23e906925064fbc416534381a2478c0d051ef887242fa874d1ef26861e5c87455719eaa177aa51c80f294555be02e871508023f0e3148625048615947e150eb8e2a443420090eaa43701a490d52ff8b660fb40df520986f64822182c171060a4bfa8adc54522b51536069854c8fdb16cc3f68f5caadb18941e88adea81b43b4a0687a4aa2b08949545031aa2a00642e09030a53716cc94d5135849244d2a79c42f02824a3428894f2aad70f048285391887a4e42ab4c3bb20a147b61f891eca30f461c93952e586de0454972512787562e14893556789ce449aa18c22b286141de1179076aacb37e43188dfaaac745340755561806e0292aafc70909a555761868220aab71864aacc3630e41555e3488fad0ac55556113822b1dc1554e3388452aaa311a44f9554faa923e64aa6d5492a99552eaa78f992a92552aaa7c7330e761cb45a5554d8e8e2e9aaa4c74d0e6e5522aa5c7330e562d1aaa4c7431749551e39587351681551615d867108a1550e6e9805d1b29534601c94d10151448e01c9123071d431686280b4a917522c3d355418f36201c871553f80ee032a9e3c48b029212fa8eccc330282476441b80010f4248c297dc23525f50c0e24a8302a22b188c88a93c6a24b44949e552d3a65e1e9c384881325a613d2a9ec3bd082545f609c8241848245f2377d23702a21bbaa9dcf551edd54e628b93ccaa6f05bc27d507ba42200d4029907b101954d612086fb0c75515611593750f3e1e7427e8f8521f20f54a2a55338a324a72982d3050b7154c6018919b261d54be28b84850e0a4d5a377c6ef098152c601880a88bbf056c8fe4561814e1e7c3ce84fd1f0a15842ef512582a60344a589124a7ab068c9ea511787de111c88b92d0aa5b07b4016552b85d61a2c3b986b4a7eb1d0c0be53d7830e4952800c2d10525198e350851f27e9068606893d70cc654a47c7804121724004072811b059208140d081d5005a1a5c817500181a2198ca948f8f22d640bc80046638caa198aa94c6710cba110aa93d5272a522cfc39d8b9aaa531ce43a88b4caa4f1d343a5873316855496025829f03ad548e2de852ca33f01048cf8098aa431af417b44e989d2137c1f2551f827e028a884c05302b646840019108a873144ca1c551d8d1a1ad21ffc06f07fe0eba092c7b30249546e32e8671050a0a2c22180f2aa330a24142804b03a9545e0ff8f8ca6cb0a24145838126c9541612182492a0954562a89513876e0e52a88c289050e455aa82c289050e403468940918e4e1dda044c28905160244044802c98c35414630550f844a4a1aa86c237250f0a241439286aa0f0ab415d82850516541a4e0c2b9056e0a24143821b0442171c12d4189938206240c08a44938327940c289c0a5132f940ff8cb8a4272fac0ff8cbca1f70a241439288a03f0a1c1458c73203e341a01ec03d21f509ee15b82bb050e0a2c097921304f5485e90b8796aa171b4c25450fb85120a2c1c090faa9c3018ca705509829a5412a83c11f01d55416245827aaa0703b417180f2a2b7153c8ad51a9827646a2a80c13b1cc94f763dd8196a3531ec4a15801523510c0e068830327b953fe37694fd8efe1dec3598719059153ee89384c2a9f31a6433954f7832e3084a7ac81f0f750a7614e855703a153ce7c384aca78b4f1468e52b78a9e4adaa78c13b1cd9) (q (ReplayFast.packedGroup 6 0x161c14382e31f26484c65e8cd90a722ad420884ec816b014c1248ad3016a09d40ff8ad895f3546461a43cd846a27020e1c5b303860f3256cd0ed0f4a1eac3cc8fdd1082401c56c8cbf06de320256ccad90b663e4457c8c2520da0b8a57cc73128c52b6660e80470476526256bcad715b12bde5f58031014a1e7c3eb822f242609e2572c36f19490f365e680371fea55843cf87d7108209d43988f90816b014c15b866b0e420ae415682bb0fa61f447ee8f5521da4abc05a94cd1a32055c1e683ef21f2342c9ae8d0095b3270411a80ca95af0ae415b864104b618b4144828715ae192c323822315b2313c6258c3501922fdcab0879f09fa2b343bac7751eb92b661f18ad9268e0924143828b01922b948f68fed02ae324409b815b18d12b963d287ab0f321f5c13a8ae506de32fcab08c2495cb3204ab08c0095b34d1c15c82b7055a0aec65e8cf3299a346465280c9184600dc8c8945518f654246804ad7811e01041179498838708bc4e0408f8c8216242ca85a1011e0a140e183f3075e08bc9324ad384920fc486241c38c82023c10782b9056e096c15d807505120a1c14589c10386088a047c2b70572096c15682890516084c0478087269e51f2566cc35239630e2565c04127d120ae28f88511056150251ac05d2a7528b61698fbc8eeb14bc98b46bda61e558401c8caa8a4f54141b7929102ae056c0b0901e89db2b5c5668ad90e6a1c32171c04727d106a64008019076e44042e28393072a106c85f408b81163d12070c4ed15bd022e14f808b06e61af451a81a90d320c74184832105c60384011806700c6565c3bb863f04b6086a171c37f070a0f842b1864515c903860d482e301ae0384016852701ca022c34c95a9012a1dd432292a28eeb1af451a83210eee56742d6452380723f441c7408b853e0b8c0458a4d0352038407286990b26148c2938ad306ed148e1718309063a293410d43c58da240ba045c2e30352035c07080e501261af451a8699063a0c84142837705820d54516852301160f1401685270ee9148e2d68523254604a42094775a1b2158a35ec77508220b8c974829f01c203940d486991596148c95182e30d7a56c2572c37f0be6158a569d0d925452b2e51a85ac955f52f48094a858e5a29c2526c35506ed1dd617195a88d7b1d943ba8373146a0b8c08f80950126021435e85ac945b3e845164a3581ae0384352831d061228d48a64a33a9e23752516c37f070a49142b14a27815a032a24fc3590ec20dda0f3c6c91ee506a6072831d063e038405681a9276a0c7c19082e32b52079c5428a2c83cf0b8c070829f2b5206a49da839703ce0c7418f8321144e127c6e24a27ab66079c14f93b501c20e5c5268a3305c6035cad481a9155e2a1429c831d063e0c8451385d7159637442898b6895970c741848a3586e628d2557d5b3053e079c9da82e32b5206a418e831f0642373424fc49f150b1044ad28a84893f289c0d8849e950b10449d84a4d9b7e36dc29c8db49467307c6038539181506a6519829f01ae079c0d495b3063a0c7c1848a4d018e566486f80c91b7636646d5815b29f62a12526ca33053e079c0d495b3063a0b8c52680c52b52372469394fb03fe2aba526d5a3019528ce9da80e1072e0a7c0f381a92b660c7418f80ad1bd6375429c8dc883cf079c9da81a92b660c7418f830905c6035cad48a4d14662b4c52cd4b7296529369da80e1072e0a7c0f38a5903520c7418f830906420b8c5198a4d0b5e3f64208864b06ee0d5c86f94f1159614e4a80816a95972b945828afb173e2a140908e84949b4b6451341e794b24ed418e830905c62b2c57b80e101ae0a7c526809303cd293618f83210b5e10445264af7814206a4ad98af6959702840d495b315962bde14f94fa959706a4ad9831d063e0c2406b829f15962b4e86f94e72b320f8c05e821e95970504a67822d296529667a2868f276a0b8c35a83730ee21d8404980850d7a16a251ac1ef285928b65c08a5883df46240d381ef0435079e10981e72311289e51a8a2715f22c02513c4a309422bda24fc49f1e92128424e8a26893f2b2c569849f145953eeaaa8deb0452372293dd14129cd46260d3934f04413d26ad08a2895f3127c57c46bd8546035c070830906420a14354942d03da3d249a786d1205e1af27a4c3df0059109e2d78f490b4906a618e80e506420c7ca5e830924f656d418f83210352145c79d842129f506a6ada82e303520b0428d8376835356d4072831f064206a41ac87650a2e2b7c26141a985460c8418f80e5231252f418e830905c60a1421380e103520d5410f41a9870a0a14a1690b9035200b2213d0a9084d5616ac28376ab6b0c7c19080e5098956ce190831d0bee0b8c32495b186ee0d5486c54f1a9e23a8a373c1210dcd299e1f085f494b3299c52c849d14b90d261fa84fa85f30d2417c55af899a0d4438755ad919e00b2ad5c8c70059228603b811e90e322844388636ab53024c08f55a78e821cbc53855a58ee616ba5c8c48b09792e1e04985ae97032e0424f84a1170d2e065c084a31721568e17180c9023d568656484a315a5567e1aa81ef285929ce39a8a7294c72984531872b14c929b6529873f0e5629b2acec6bd2b2d566e2a985ae94a729ac537873314e529365268a53093a293a922c5f31a224912accc3572985109e21386d10ce5) (ReplayFast.packedGroup 6 0x394c62c8d3e8bf70eec98f80e1a66a032a024c0491cb617ec72e86390b760fdc4008e550702433493183bb0ae24cd4880862507a2032c30f953501c120062fd8e5d07ee012472d85bb0c7220048b880c9018e394c6d18dfd00762c368af929e9003012472d8c351a7d17ee0248e5b0bf607fc69f91711ca600ec5868dfd049220040248e5b0b8217ec0ff8d3f03ee0efc034864727762aacac4842109ba3cec9a94b0d8bf607fc0638d3e8bf7012472d8c4b1a7e45c4729803b018e37f412485fb100339548b788008bf7012472d8c4b1a7e031c6fe824907e2191c1e391711ca600ec1bc93bb01922aac2228da30a0202947c687970c66207c72f85c11fce562472c84750bf62c32625c0491cb600cc3238c4b1caa315c7298c59018a37f43d1c0530f4531661f983bb00ee17e46d180cb25524b842178e572af2513c72c8e5f10c61c2c3198b7498af0fcc3238c5d18b240c2625c0491cb630d66258da3227a4e6c72947fb8ae2449a282c477220e1b64282922f10b906a6318933e80931fec6d180491ca63dd40d440498092395461a8d3f0ff6368c625c05903fe00cc062807d1bfa1e341f58f55101e4c447ac90ed0aca090c72e83f70c8250ca61ac7fb100303246d140498ff6368c02481a9819234fa024c7fb1b460edc7c9804903fe06a472e8631018a4cfc6fe41a9876e0dfc62e8c5913fe06a488083fd00e20f9420d90ff217d1fee01b8c351a7e401c0ff879b1fc61fec72e8f7500fa42cc7298051100239523fdcc351a7e07fc3188f8d0486401c3cf87d726d60d0427e8f5d0a5e472c72987971eaa43b46fe929b0f363f8c01b8c5718b6020c03e90b305ae01449778e55076a0fe406187fb25324b841ff842306e2104c3a48589158530d66258c351cb9312e9318e55006e031c1fb86411bfa02946038796986b00dc61a8e5300862e7c297943e986b00dca1b91ca984708b48034c078b8e457a5f5c059274e01f25e6c20f27a52e7e1e08394970300e409f847d25052cb63788672961b0274a3c4b0580964f52580c27d06863d6c56b4af98306495257bc29f00964ffa572c36122152b661b093da95af1a041494acd8d1a4ef2565c48f09e9043e08792b48f9b212c3f042038d0a06cc3e68202957b0a7c0784ab587aa140c93c4aab87e654f24f0c2250a4714bc2914891896e110a42cc51113f51b8e2d983f110451af68af87968cdf10bca0d46038a32104a293c2870516124497944edaa8e553c5a743cd8096073a01ec03d044a4a1c3018527007a08942768229079a3012276c603007a089427646038a4e00f411582272a1e32e2293d3d30b2a49c2276cc1d079b03144e0433180623fd2073c891200d00f632380e7066233bc1e68c1d056e0aec15c82ad299600f43258d1706de13b41838039014a1e6c7f180c71ec22f92276d4e107823fac5f28cfb0a2604548294331879a039c60e82b705760ae415694cb007a18b49b2802f0c960eec68b83ff06de15f42c480a50f3e1f5c0638be526d6546465c40e78c96039a0e1d1eb0979039e20882ad056e0ddc27686410cd61c8401e862d01ce0cc465281c30f3e401c0638bc6838716cc15682b706ee197415c8287050a13f43eb929b1eba1b4c2978333045e32049498c89262e084c5e386b503850cc61448287050a0dbca2a83310f3e13f43eb85b904f2090c0fb80c728fa086c2d883e315ee17742ed85270da614bc9b590a326ae32ca198d28f2ac2029c09c8331045e31846594527a8aa13f43eb929b0b721b4c12180c728fa2f741f1935681cf00f407380c717dd039e2938ca90c8234642d982ad007a18b415d828500ee00c482c8ff50f3e1b4c27e8f5d211633dc1ff92e126ca16142c4811f2a8a04540738d030a22414c4f089cf0dc62812073c4850982039c25e45878a0e3082293c2ad0ce20aec1e383bb078216742298cdf023e4aa4214884889db190415b866b0e420f3461284ed0486190461185b3007a0fe43168411017a30042dc85270fa61f447ee882121f242f46098485183113b61e68c250c82308c15b866b0e4200f41fc82ad018e51f45d983e107c613b4208840f06ee30041b7852701723fdc2c38c0d07fe16142c48abd03fe012c602458798460adc33587210cde0ae41cd857b0b0e180c59645879802309428a8b428a4f0ae415b82ad05760a1c145813709f6534c60c815f0e16143455544ed8c82308c2d98c25056e19ac390862d055a10441bb8c0106de16e45868b0b0fa61cbc42c43cd818a00f2171c72b12b502d61da83fe807b00f456b408fa00e3d447ae403d811e0ae415b86410c5a19bc335857b0b0a15f432586470e4202d46278c53189600f45dc83cd189e16cc5fb8031200e3fd43cf87d715f2070e0ff936b0e621d0c56e403d807a2b2c98b8bf7186a50f456640b58c820ae4337857b0c8e192c2be8565011e0adc12d862d055a0aec05a803d15964c5c0e18d17183a149ca6541c38c8218b414482870386308c65e8cd90d7a14e43cf84fd22ea176a0e1c24907e216cc30488650f323f7435e8c052396302205ac6410c8e192c2be85870aca023c31680b517d62fbc5f2824907e216cc30481c310ca2ecc7ee82e31f262f348e58bd0816b19043258647011e18b405a8d1909da308c4e08ae515ed13b632582b70c8e0aec15c82ad299a19ac390857d0b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3640c880df14a9036659a846b13ee1d3c16c8371067a0d0419f8b13164a0a1c06c82ed158e085c1348af4a24f11ac4fb47df84ca2c4a1a6c0f702020d343f3428f8e521dcc3b8876b16d62dd45bd8681224e2bd42ea87df14aa0c3459286bb051e1b7a893c68106460c2c52a8b250942449c9c147df8d021284326828f91261f7c147829316da06bc2cc8ac681b325c4232846b08be2d5c4fb8b630f021aac082841b01c603648ca82c92a5a4862917c1af02f9484e2088b6a95b3076c0ee8ad9162547ae08095a8869b0d3455051a7890a13028c6c0fb0fcd46269ad81430f6e1fd28bfd57324a545d68d380c2a2170b449bd40498242061402448cf917e230c0d988ce9f93442c1ac8763063a0c2c1918f630c324c847e4510b86b21d8c7b18323063a1c8488586c70d921d8c6349412a2cf0bac35a515b85d65472443c8870d5d1b86370912791261f7c9bd510b8052007c07550ff8d5207c416450f58c4a07c4314506fa3aa41ba866c5bb0c721892840cf1d2afe39fa374c437087e4202327c6490be1150e32286e90bdd14fe29f864f0a85422e0218392a027396c7bd4bc3898652f45bfc3df21152abe2178832940308dc2f9433b80724c3a19ccbc3177e04e47e08a01053e404c6a48705047a0cec19c8353155e19241bb82e705d22dfa557c705155d404e9fb9389288a350a500d3891a862f0c5df8d41219a280429c8d490c8e1c142f78aef95de52f2500d3892026350a4ffc9ff2202006450050cd9a82350c297901380720e34a1d880c955f404c5778aaea18b2e4c5ca87431679148e2148522a14708dc9c9508f9eaa16cc3f5800d1edd422e72d85eea0db170411b9012a06342a493a502d8d561aa41d543d3846e17047be8e5b07a540ae3238f4f87e652225cec2271e9d2e6e5cd8b9d0e862d0a80fd0a9086a41148a9432d8df60cb27e8c2b3055e05fa7ded46501d93e4e026843d2249396e24383db22b518ee37d82370c7534fe1aa8222815b0dfc70783811c2202b4706803b1a7e396c6c880c921ea34ca72dcd3f06fe383c0568e0d00763e4a69fc37f1c1e02b470685391c2e191c0568e0d06fe383c29c8e170a5e0f846188c2d1caa17ba056c0ad1cb608c46c8837f1c1e00e469f4e5b815a14bc1bf8e0f1cb6364401c8f93871a20343d0816b0149396e00f93d0815b396c6c880ad04620dfc70783811c2200ac00f81d303ee083c699803500b2244403e85a3081a1e3c48d8913100a11941c540ad9cb63644015801f044a02b40eb82251e930f8401583138626088272dc16b1cb5397e72a823d14cd397611e95249cb700ac00f8e5b053e075272dc3811c2207dc107913b1a6539661188e0c9caf1a4c22146f58dd21bd48174e558de21c048174e5388ee1b648bf4e51834e09349c94dfd847217042fa917b063634223d1c1ff00661e8a6d1c0390e0a404c2f78d3f844a459a68cc4ef261120d636c8835204d345e1fa86029a1708ac7ae885710c23d543d08f6f00024c3a1dfc1490916434c800817e848301a41df8098835308a40ff81a8828b05141204d038d760be2679c2e719df07941094c6987ea0f92092c1250f49053e0b58dbf044a03146348045029e289a634c16b019236fa0b5c16b0456089c74d9271045605ac1138e9b18d232f62ac8ea698d308ac0b582271d362f340b580390a5e089c1158e9b1ab231741c69185101a1e5465e8eb1077631a265ec139044a40b2634c3ff0b064f4a62ec0a1019508169e980cf0409172e2e5830120ed29c6069804b02a60a7c21b80f282d729c4113816b0aa63172630c3f5091a0f9262ec5511d2505ae538855302d5316e1738a4c82d729c4297822702d6461262cc37718af0ba4077416b990a089494385c10c8e153c8098c3502d52cb6323854f165a17ca625c4490a3930d617f8221035649ea586c47d0a1e4c02538c2250f55292e5388a4914961cd45224a71961a29c439e8a60961b1cdc3a78a6495df0f8c8c691ba8f5717047b5461f8f560124577861f1ca12bbe3d58801829e406a3d5c049044a368c113822b1ca2396c0d185532a49187e11495871cb507ae0f5825a8bf700e4586423b87de0924385860c80e701cc2bc83ae81af18f431440498092394430f823b1a7e00d42fd8da301ae3954052879b100e0e342978fe3255210a402c8049282239422fdc5fb0092394406b8e550f561e943d388051fc6204c11d8d3f01ae39541f593188477032411d47ab9eb23fb4121902b1cb908ee0248e511b4608ec30fc5591ca508ee11d8e5d0072012472880d71caa031c6fe916f0486068c2e3822f043908ee01c80d71caa02943cb8f55018e3fb46fe40d78092394411d9263077e010410780691cba02642ac80c91ca6368c01c80a50f3e439c0d1888f09fa396c06b908f1eb908ee30f823b0bf703146fe423b8bf6396c0248e510ab2394c30f83bb008e34fc3d58e5d0c8215c488090511002397c31a823b15e520061f994570a32395c893842f15de02ac50047ab80a618c42d990ed03520fc4124932f0f4a1eac0fb8fdd0fae21047ae85dd04ea182429787310aca397c32585a88c3f17ec72d80491ca2368c2ac8e53255210bc2148e570096032c1dd8d3f20b21e7c27e933525c2397494d86d32362054c50045fb809239442a986470bf6397430f823f226d187e0248e510ab2) (ReplayFast.packedGroup 6 0x157644b8c27184a0f841ef83d926c5068644b80c71b4206846e191f11bea145c44b81a1184e30941c283830de641fa0d0c8971b8637bc288837f1bba10bc1bf88971bba04dc1f0802b003e0e0c0d084430d361a4c34b85f503ae37e46e885390452245219ecdef1b8636cc19e8ad2826f157444b87df1bde370c28887cd085e0e046f381a1026e34bc56cc03529d106864bb840d12b904de2ae88970fbe37bc6e185110f9a10bc1c08de707be0dfc00f83830052110c56c916b0226231c19e81372002055c0d08dd100760e2c4138803088e3d546fa91fd164a3682463c8cd081a231a56cc139028e36cc569d069018e36823efc153112e15741c28383184e309437983df09820e0428b844f0702225c6f385170fbe37d22aec55d15a610a41ef801f0052539c0a3831101e52b4ea8a87cc911b4afc3cd8fe300723d822aecad90f9a08942ae92a9018e10a46a68b13044a1f3495f879b1fc600e400f802915a5157611287cd257e1e6c403938b0f9a00e411292bf0f363f8c589801f00523ef408992f107be0e141c1888d16ae2fcc6c08bef0ab92d5e0638ad8911b1f34589888d02762212592c16f026d2c4e1c08cf919ee08943e683df070a0e0c954842916263c5c2aec6f30ab92c4e3e6822528b52b661c08ad9044a1f349549467044a1f34954842907022b6471d8cf919ee22341c283830de64f2c8d8908095b32b643e68237045e39343c28e2695b3223411287cd257e1e5c7aa8039232247f40ab8137046e08bc74787851cd104de1ef8136911b08943e692bf0f2e2c4c05683811d6a3d541f083d915b22232589c3811d6a08943e692bf0f363f8c01c801f00524aa421480c71aba2b4e02c807b02263ef23e6c37f15a63c3c3e688971bba0e0477d8225014e1e5c3cd8fe3045e3b548958d73164a0dfc1c08efb07c20f64320915e8f9b0dfc44b8ddd19c63aac66f83df07b2050409d8b131e0639d437487cd27952c4e1bf88971bba3aac1f083d9027204ec81c8e7495a70dfc56982371e192b4e1bf8b131ae62b4c592c0c71c652b4e318837f112e37741c08efb044a007c02e8ad31a163fb40fb852f0f4a3fe43cc935f1da92c4e1bf8eab112e37741c08efb0062466c5894b2188fa4822589c37f112e3774112900695f33efc2f74af580ba458a56cc0ad1fda19047644ac783d215ea52ac31b044124a6136826912d6166c481492785ce561244bc01f046b08d49e8488da2be3fb47644853a17640ba3fec5f10be642ec7df47e38aa6397a3efc447081a257a3e6c38506fe0e0c66f8ce30de51e1e4bb897f0ed70e0c1c0846b08be22bc96f8972874f10bc5c040138026002c3d88f55074d1b9e201903c8d1f0acc7e9467b80d252ba328d1df08dd1936242837f087610d48374137805204c418b81368bff0bfc11b927c81af16ec1fb80d6894312f407484c0893b03bca1480ea874f056c833437189960d562668b62869b123c995433d9bde36cc09e8dc2863f0e1486142d1820a0e9a154c40504aa45d2153c63104562b4c12480011f15094e12985c705f6088a0e3c51f10a6207415481c6852f068c1178296852b24a43a18926851f1244201953681f31074221408985d6022407c86b481131dcc5b5877116ea1dac5bd8729011227dc17586a506e60a3c590831f063a0c2452a8af5164a12842ea864d111a1fc46818fa715422c4c142846708c22d5c5b1841b021a43fcacf9218851f02244fb82d1051d022607c834d16d60224590808b020a2d8c22c833c8113022456380f905d61ad4167828e81130a54044828e852b03e48b3408992e20dcc14a8aa102021a9482a808921490a563b58b7b0d021ca4153859f16ea16642c68b6d16de17441aa8f3f0f9a0a521aac6810ba206d457a8323061629543738b24869b1dcc9de40f98cea1a3c3458b2116da03e41788371166a0d54563849d0bfe16145b786a103be293458981b3059e09f414982030fb601dc1a6811e8bff2dd41aa8ac701f20bc41b88b35093a29343ef453f8fba0a4a24ec68f16420d5456382cf06e20a3c59a43558d1e2c8407c8371166a0bc433a8355052a06b435880932b090d563ed8789109e225c1aa8371166a1a2c5b6868d16ae1a245bd87290ee21dcc5ba8b6b0ba21274326435586e22cd407c82f10d162db42cf858d16ea2dbc2ff837706aa2c4a1b8c68b16da1a3c59082cd26fe0dc4550868916f61a3c59082cd0d162db43f087dd0f12212c3fe88970a7e1944563859f16ea1d1c9c08af9164a0c5c52a46518fb6213c1b88aa101f21a245bd868f16420b343458b6d0cb606cc1378b750b0a2dbc350932703be0e6c58092df01fa2d8a1b8c0f90d1e2c8416682f10d162db432e86a50202047c03b865106e22b1a328cad9040503e63288b3513ee19ec550818701f119ee3468b570cb611745b1811908ce2daa08cc10d206903e63478b210d1a2d5c3448b7b24be1f743fe87e30f0e0b443458b6d01f2478c08c874716ea167c2c28ac716de06cc0fd86a1160119463478b2113ee1a343448b7b22161f843c4884b112e14fc19180ee8a7f1a2c5b6868f16421a345ab868916f619d457a85d7036a14f429f8651085e1b921b8c2ed23d503665bc80d916422dac8938b6b08ca0cf60728b5681b32de45b580d908ca2d5a06ccb79166a2dac23589f70cf60b6414887dd0ffa)) (q (ReplayFast.packedGroup 6 0x1f0c41146e5803e00a43728323063a0c2c69f90ad06ed34fe1f0802b1a7d1b961f0802b0dca0b7c17483e10056007c014948704413cfe205958d0b5533062088320997f0f849dc4b6d8c32088a485c0eb05d23f6244ac4eb1f551c964d285d713651b96526821c8c2b02b41f0802b043a08845268619061e0bac190433387c200ac11b822086430c8419989a10e562672199c7350e8226f2190c9b913761cbc4cd42e3861208820d7c64707c206bc5004261856e0dda0d7c26103ee0ccc30a86e505c60c84130837f0e4a246449b81af19562252392c26b04ca29344854333864a0b8e11b833304c20b8c05645e792ae1d04208894e85c7243c1358955007a07dc1f0837f0056185411082e312a22db40d88cac85c70e141c185910bce153c4ab89591f520b8a30ac02b003e4f0a2f8c385070218547a045eba9ba06bc0d88932866f252419b8597034117a62cb896e866f164c2c88b12866717c41b3826103ee02b41c2837f003e0e0c012836f04d209bc2f58725197e154c2a78e931f5207fc6a883330342165c9de80988667007c01285930bd2026419980dd066d32fe1bf8c8916d91c961b7837f191217fc3928f8b0b222db2533ca67137a1cf44ce4a678e921cc44d0484d8e921d3c4dc47e3998226e43a7899c8eaf007c01480f08e4b1cdc79f891e8beb0caca3745f1815a0dfc2f58e5506de32222f5c36f1919168622d898284c3299c13086890d4a0f841c2837f003e0e0c1ec80291eca453430082ad2132110c07842618bd6299c65f85cd015a0f841c2837f07060e0439282610eae3d0c1b185f1249e0cac2d0874f0e9a2664272898b08b622444be45a1934e26b449c851f059a1a144264261815a17ac39285f504c21f8c7e989050b4225b27e9c737121216844b847e387c217c479f89b08e4b17ac53385f5015a179c3f18a670bda153c1f0838500560e0c7d482208bd7299c65f85f5015a0f841c188f50bd61c947e986a70eae1afc2f892871f7d3f4e130895516c716844a445eb8bea23d453380ad0bd625545b18fd304c12d8e2fa8a6711ea17ac4aa8cbf015a0d8c9278b6312ae3f4e1778f6496c70dfc1c1874b129e13944a6845b12962246349889094cf17d40568b6314ce06842d08b129f1726ec39889b896c717d405688f5120e2d8c3a389030b3a23da79fc7430e6e26f42f589b69d0b0d947d24e69815a33043a18731259226ea72fc0ad12b2255c395874112b64b244a74a6787c2167c2cc85ee8beb17d4454823707c217cc2ca8a6691530f84015830f064a0882392c3e10b3e16642f845f586fe00ac00f85f50e4a00f42f585e711de23fc0e9832111e206d444accad1ca91c9639289090bea02b4481873326de2412392c5f50d4e395419292868dcb0ad41568e548beb02b44838e5f0c7217d4482872b0e82242447e83590e4a139447d8fd905d2118c45445f5815a397c48385cd07c216142c889010bea23fc28f867d0a76212c44a82eb06460c2c45f88f30d761b94251951d11f1397e48389030e7e1cb4482890919ff0bac24f4cc18e861d244cd484d8a7621343c48290997f0f8401582370439316e272844e96df1a9c35f902e95af0b3456b4b6d87c2395411b85f4852b0a544904b6396ae241a592cb25135d2d5e47a874312092c964d6874312a52c4e4a4896d0e8625ba569c903036624da0d0c1a1136626c43a189548ffb1ff44cd899d0e7e26623fec7fd13661d2c4dc47fd8e8a1d044d847e384c226dc39b89b084c3098439d874d137517fe2ff873b0e8e26f22ffc9b70e6226ca130c95b0e66255a0d0c1a112b21cfc4ab41a18e9a1d1c4dc41378e9a266a056c37f015a17fc7868ce319be0982056c5ff034202b409b802b0fc61ff46c5913d1dde549499c829f0b36166444bc92d145a25b23fec6470fc600e409b83e10be214bc8b287e307c204dc2f885530be64d7c65f8cc11ca91f8e2ff8137112e0f840158383184a309c6fc87fd112e17fc3238df88bff0684056889706fe1f8c6ee8dc31a5e00d42ff852f27560e322ffc8970fc606840568d2f06fe37748fa85ff1ba11f8e0d080ad06fe1f8c75595311ae51f8e1158039014a429c3c2879b0a5e3f8c3f185ff1d3d1f8e01c81a1015a17fc7b08d668bff04dc015952483430e0467c88971bce33dc0d0822704563b743f18f2083430e0467c8cf7026e0f841c2838303423c845968f6a83430e041bf8efb026e00ac0d0852f0a72549476e41a18702225c6f3837f214e3bea056c137112e0e141bf8381015a379c77d81a11dba089c2ff8f210a7224542b186990d1624364868a2d123517fe1c080ad19f233dc130c13707c2395467f41a1826e00ac1079338815b02b409b840d082224444b5826d04c209ac4a4892318b623da056c0ad15a62c4a056c37f0bfe3aac0d083df0702031c82b80ad1022432c8f092d095a70dfc2ff8eab03423af4871850310063b0c1ef83d9018e226c05645ff83420f841ef837f07b2031c589850b0a222b4c7818e431e5200e444d91910f2e3a14939930f027217fc7964b1392c204dc4898097081e23f4135899895a70f7c00f802507b20f1c2098ad30b3e0264566860109792b4e3ef8fa106791f7e4b6855d88be257a19ec8ad08d625b20d0c89706fe37740d0833d018e15746d047cd8906445a2aec8971b86157428b91f11be9) (q (ReplayFast.packedGroup 6 0x102c0d040fb81f602b407e82f9081a25ba090c01f00522b34a8e81e11fc903f607d859d12dd03ee056874902ce0a5407e812102ce091416682d7081617c44b888a72ab6195c35b86cb277a167c47b895d12c622b44af893f12ca0b540ef867f01f61a8c20b827f067e1fa216bc2cd015a1d1c1c283810bfe25f44d288a71e8619fc4b5898b1356168c35184170a3e240c8a6893704fa06cc56b87db0fc21e2c42586d50a790b3605687470d164ef42c885ff12fa22e4453903481fb04840b380ad0e8e03f4166824505ae0c4c2ff840b12e10c4e056874707c20f64453889525920c4c35b840d066a15fc2c88626866b17e44b588f712ba258c4af893f0c2619fc20b827f0cc6259216bc5a30b3e25aa166c0ad0e920b3207ec167015a1d2407e82cd815a0a5617c859d12c109161bf83830d1a078481c844281fb10440b380ad0e8e17fc49288e9114e262c35180fd048a26942cc826312050916056874712d6168c481914d05aa077449b81b3160107861bf83830972232a0b3c0ad0fc60d9c2a04121815a1d0c1b3801f005204e416b81a10fc60cdc0b380eb117645ac07688c5031a251c19f812111d60d94275925703c104861bf83830242462424c844282cf04e405682d70fc60cdc362836703421d0c1c0834111d6060c19a834301ca1e0449c835f131a09f4166937b128e1a8c07e87db0d963eac3f387b92ab6131c0b3824505290cd60c18139003e00a4079897f118a128c4a3833f0242462216bc139003e00a416b8acd229a03ca16bc139003e00a4ab141e1964a0cd43508139015a1f8c19b86c506ce06843a183850706126421f8fa9128e09fc19f835f01ca22ec16b818d231204844758e69084618644c6829501f607843c187f31f4d0d7e09c801f005224e407582cd26f61f6c3f88d0311d60d061b2958a866b1a8405683370fc60d9c0d0874306fe0e0c2218f8f0d364964aad8939131a0a5413e82cd26f60d040f087db0fce03f4475831386ca4e820d8ca6712b62564397894e835f0a344ad873912a9050e0d78143036204e400f802901e62b3407542f985f226cc3a8899c85f31d1c3a48998835f45340a1c6e5015a0c4c0d0884d12ae2564395895b06be06c409c86e5109a02b4189895912ae1d044a7872b12b61b140d7837f03420c1c36c86d507c200ac0a188e116da397a0a1c93d02720f7c1bf812105f239b43fa833509861edc0a1818101ca22aa426c0ad06260cdc37281a1109a0d7e1af86cb0c821c82426c84d062606c409c86e50669213605683130fc60cdc37281a1035e231414f8299119a2364426836303ca096c063821291b30cdc4628a36919b0f840158b6c918b0e141c182a31f511b161ef8029026a225409843379f161d0c39b89bc86270cdc36281b102721b94056801f00520e0407980eb0d261e0446284b7119a1d3c3a6831313321a9c35f803d205d23364a6845f129d23160d88139003e00a407985e98d260dfc1c18442866f06c409c86e5015a007c0148957066e17a425b80f30d8b0c541f0802b119917a61bf83831cae06c41f0802b0bd21b1446288cd86560882462c139003e00a407945e9835e06c409c801f005217a438343378272007c014831313361a9c35f8337007a40bc34985e98d2a03ca146c28d0ea21cec4d04137866e04dc4cc43378ea21d3c4d843138626268439b899a86271d3c39e89ba851b26dc39e8998836306c40a9828c839f16744a441b1851a073c1f086e5036217a44ac41b186fe02b40d78313119a1b9419b88c512a2236c47a81b30362236246dc5a312910cde1bf80ad035e0c4c46686d30dca06845b186e5015a06bc1bf86d303420c1c5ab88db066e254246dc5d703662366487832912550c4e18980ad0da61b942f3c5e70341233e205894886271b4c1f0802b119e0ca418948cf8dca02b4015801f066e25242d181d4839f073c05681af06fe0dbc92e48cd9da21b6476648a787060e0462d484f8822264a0e7c3e1039e0a342f4c32f005629520e7c1cf0bd11a6634c8562909b0dfc2f88f3f2ab517a6056884d133a1b942a0c4110341073e14688a7039e0ca42f4893b059a150449d81af118a26a434280ad06fe241c0d98ed112de0a4c2ce858b0fb626cc4d7884f0c5e217a465c68d088523161c2837f118917a62f4802b003e45340ea85418b4625ba0e7c8a70056007c48e8541039e074c2cf826d1365073e015801f0b3245340e74541851a06bc1c2837f1e921504462c68b0ac5150645389a9123a06bc1f0837f005624ec3428f3d036a1f84768884b0ba626cc10e85f1135e147c2a048a7851a06bc1f0802b0d121c1c362832f04410a3637281af015a231445388cb11b20a343a4873d11b62374461c6890d7e1c1a146c28d1186232c8a688d8851b233400f8029051a03ac46588d9114e1b9446281af015a0dfc015801f279e4ef446d868b0e8e235c183859f0db207544678ecc91971b9446280ad0e9e1d34466841111ad229e37288c5015a0e141c19039114e236439b874d11ba235c35388c8914f1b944629039015a0e141c186a5114e23343a888d7119300f437948a78dca231481c93cf114e12dc46483df07060e04a4882b308a611744655039815a0f7c00f802911b6130c3a188d9159a558a81ac45d13153f4e4d889b70e5626ca69fc735136124562e889149047) (ReplayFast.packedGroup 6 0xb8412242cfa3fe3e5494942918d222dba10bc2cf007a0a4410b82d305aa1d7436580fa85ab085c16a896085a725244b0897105a60b564b6833d12c20e04232895d0f021572169c73d015a1d9c4b782d311461ffc44e88390d7200ac00f802500523d344ae82d524b606440c995ab01be22b216ac2d50b3e23da169d0430642131c26488e308ae257a148c21707b20a4416983590eb63d8c209803d0e4a2dba169c291042e25844b882cf0eda02b439a936f12d90b3e10b83d908250a464b78089042e0a441ec876308250a464b78089042e25842a187df07b21dc4209421788221b144b68291042e0b6416e82d3129222b449680e501162574082845b12bd085e4b6896b12e21ccc056821712921dbc4b786770d721abc44088390dbe1754488831d059d085e4b6896b12e21ccc05683670ef219e443f87f1068a099c13689231222085ca90893e852310444b5834f0d8a25b43ab87290eb21d944b789490cee0b6435788810fba0a4417082ed125a442c4564291869e1e2404986c512da10444b587570eca25243b982910aa6084c0f2876a852310444b5834f0d8a25b43ab875912de1d944a4867705b21ca435788810fba1dcc148826d12210a460e6829112591e26362896d082225ac1a787570eca25243c4895d0ee61b144b6841112d60d3c3ab875912de19dc3b2894905b21ca4357888110720e141c186971f5224fc35d86df1252173448881cd059d1e26456846912d91dce4b58385070216947a1876b84ce248a3abc0ad0e9a252417388748d8b1b144b8875f01121d5c4b746c5869e0bbc362896f0ed23d92362c411069e16344b589650bfa022439685990ee6258c4a485d1068a21c4930434f882225ac47b834f12da1dac4b780890ee61b123b5c34f12da10444b583e100561da4056875712e21cec4a482eb149a0c3c111434f88221ab41a785ae8d8b09bc4a4434f869e10444b580ad01121d34399896f129225c4348835916de0ab41bb434f882225ac47b83df070600a41c087290d8a25243b7876512de25c416d887f11320d3c4918519089e257c13589110ed6238c05e81790646535a3b5c35109a21c3a362c8f7082209bc4b546798d5e19e4362895c8eaf1a241e7cb6f055a0f3a3a1c2850d2a19ca2f4c5430bd2127a146c94d08b2252a09bc137129e255c3a58954835f06bc146894e8b43119c3c38fa108ca1682392c6930d12119a372c01f005242ba36ac6d50e721ccc4cd46d59a7e2662365c68916dd1b161bf838311211a8e399874b13411a6e4ca845f130d133626384cd099223b422b898e8d330dfc1c1869b08851a2e4c085d112f907360e685fe8d0f00e48df46638c3206cc49b85d11275186648385d11205185604487290c2a17444d3817d1265185649b817d1361184e015801f004a00a4ad685d111ad17fe1c2837f0d3117c61c28383050a53e22f5c6a50d4e1de2150c3850056007c1c181d71fe60a82233c7870bd611a4233899a8bd722cc1af88ba893f17ac458849f115d17ae2f5849f08c225da2f5c98308ce25ca2f3c5e70a7a260c235898c8bcf22cc45d845f1161150e1ef838307b20e04227854188a6043427d445787060e0408684568a7f1a0433b89388a7b118c230899a893f117422c88b28913269c5168932867f266c516893085ef1aec19f82f681f703ec04489588903102c48e89151231102e39285d50ba626a2167c0890e52225a101c2cf04050f161f1924081fb0d6407e41af8a0206ba1afc4650ed5004e09d801286a716fc2a1434b870631820f3c6a703cd078639d81e086870f9ca244341890a54e219bc3f52b210cd601c838c86431cbcad7425784ae3e7a189c3c321150c262108d1880e70ff403940898da6022217cd46129f90b5e1fe8488859b0facab742958a0e53da149c2b1258d0916a4e909e83c318b4aa641cf827a41a20dac3ed090106c6034944682cf0dec40c40f784521f2a044c1b1015a022407b87fd0642059c1f0802b0c2a479411041b182ce02b404480f706421ff400f802906460c7448540f7881a02244b680ad08221cfc4b540898112103407b41218bd623fc47881b511dd03de07b897119fe059a044c16705d602b407b8089093e0482044c16701ee06c42ce808883630bac7ec416781f606c40b380fb081a25220d8c0ad01f6179a0d0c1630c3d059e4a780ad0e8a073c4aa4121936e1d144d040fd87c20f7c1608353078903de07b80ad0e1203f46608fd281fb1ccc39689b881ef02b407e80f702ce04840d8914d03c224ec343952b034225ba0f0c0ad01ee059c09081b10cfe1cb407e952b12d606862d1858b034106c64c0872d12f9068605681a1135226cc49d8907135e0b3c0d985fd10be14fc42841a18d3e1cb435c8937134a240c4d5827d059e06cc28f81a11f42262c20b878b0fb60a4a0d0c4290ead059e0b3872d0e5e26620b3c9b30e72267207bc59d12de1644056872f109e1674056872f01ee2584090895c81ef02b439780fd0d3e0e0c1c089610b0a167c4b288f703be4534496827d059e06cc0b3895f08a63e84ac780f7115a238c1a583511eb5059e0d982cf0cfa1ae420b81670f120a4a0b3c51f0d3e194c13e827f125a0c2449f40fd8e1203ec056895903621cb4467895481f702b41b380fb0e1206c420885fe81f702b41b380fb162603ec05687e306ce)))) (q (q (ReplayFast.packedGroup 6 0x169c1508217012e01240a183e10056087467980fc85430dfc0248cd5044a172c150449f81f60894171804902860e141bf8383093e132e6698cd50dd90cf685d833c893f0894015801f0452117c26581d688bf01240a1838506fe0e0c6558cad0dd90b8e024814307c2193a07dc2250092050c1f080fb26260ccc07dc0fb03ee08940d7849f0506132c22f82250092050c1f0802b05c617aa265c22507c200aca37449f835e03ec2ff826b0092050c39489b1245e24da22dc38506fe007c32e94990ac503ee0d782170b3603ec02481430e52127c2ff845a893f240c24f89070baa01241bf8cd5044a117c141449f844a159410b804907c20dfc015801f07b2164c39286910b36526448182910c4a24242fe8cdb10a503ee10b849f0b360f8411285f32a1e240c2b2804902860f841bf83d905221bd431280fb1211127e02486490285117e2e585f0869f19e43098954867f1bac817428d83aa1b54765427f8bd222f20e3cef7088e3c1207dc5fd19b5012623281c7035e02b402480fb042e168c3bf41c7809211941c0838304fe4b7c35181af051a071c3ac826f099a11644c5427f809202b40d780fb08ca1dec10b81c7069e0cfc35883e10a7e17bc2f5801f07060e041e3827f27d24a2213fd02f0e26113c24f80ad009203ec19f86b1070606bc23283e10bd60f7c1bf83d90ec1071e23280ad120e14fc47f867d038e237c02481af120603ec19f86b10e520f7c1c2837f0706085c3bd858b1f521da448088f311f61a8428f827f0d764e04449881d082e117c47c41c7869e02b402480fb067e1ac41f0853f035e17bc2f583df06fe0e0c1ec838102ae071c2328637089e1c9c26586c511f2341c3b0d36308851c9e3938465038e01244a5894f0d46118445544cb8e4e18dc0d78465038e0d3c056804901f60cfc35883e10a7e17bc1ef837f070609a426687592552110c26584c102a237c2393c04907060e0431b844f035e1c9a31bc049015a06bc07d84650ef6055c19f86b10bd60f7c1c183d9070213dc216c71308a60aec81741c78c6e1d84056804901f60cfc3af83830702071c28c844e838f10cc216842f069e0cfc0d7853f015a012407d87291316263c4c289910d3e1ae410b86dd0b16224c4c385fd038d1d8631b8429069e02b402480fb067e1ac41f0853f035e17bc2f583df07060e043bd84bd085e33ec8178713089e1c9e4c586e5929a09bc47d4637885e10a40ab8465088a0d3c05683e10a7e06bc2f783df07b20e0425e84f71e26111c792434f815a06bc1c18381069e4b7c35186e50d16085c20686370ba2262c22c89988dcb0d3c351838107064b7c232853f12f2261422c89928d4702b402480fb067e1ac41ef837f0706110c06f846509810d3e0d780ad009203ec19f86b10bd60e0c1c0834f089e114c15d902f0e261a3628c877a869f18dc1a781af0a7e01244aa85d112a10d3e34681af0a7e02b41a7468d835e14fc31b85e904de262c2308217081a266231bc1af015a0124351433f835e0cfa309c263124914fe29f8593042d14fe3a1833e899b25f4137894a867f02b402482db81f6085c07ec40d0efd022600f80290ece03aa024c1af015a03f40448465042e13343bb83590eca10a41ef801f07b200a41c087670d1a195c34b876101d61b943c080952a96415427b81310e4e1dac11292a906160b6c30983450ba226644a2804911d10b6e1ef80290262007c075811309820f842f780890eee1ca416d8213269636fc6f58df10a0e0cfa16dc5f90a7e0224394802b003e00941ec838103aa508c22d80c30eda1b5431b886f10da220c41c82db0dbe1aec4a3476d9d363b6c7708d651cce389495091088ed700ac00f802507b2075c1908a272846030a3b0c02b06460f84aae468d815a1d9423283df06fe0e0c22f44cd88ca1d9405683df06fe0e0c346845fa6ae110a07ec4650eca02b41f083df0056007c1ec899d08be26e417580fd1366085ca8e858b0b461d843b389af120e150c4de84f50c4a165c49d81d5099a17f44d481b31dd103f605687650d1a03f4175877106ed117e0568465133a0e0c1c0845f131e4b7c3b5445f88ca02b422f899c8ed711ac45e476987060e04279844e8ecf0f7c34cc0e909821a623b2c3e10056007c014875d0eca0b8c079476587c21d74015955c8ebb007c014831d064603ca2f4c8b90ba222d22d0c5970bdd02b605683cf842e10341e7869308cf0e0c1c085a10f0e119c4cd845925be26321e7c0ad042e10342078383070222a409b8b6f05760ab422983c7023e179a056d36f0d120f3c05681af881e085a056c5e9015a11940d745e98d4a0e141c183d90ed21d9c37e86ed0bd2104a3acc999129e09bc47e428d851a253a3a1c597042d0cce1998465881a085a199c4650d4e395414383328bd30f1c15682bb023e17a2232c6fb015a1d0c10b840f08c91d0e0568217081e1d0a3abc8d7117e09944604743a6de06ba392c38506fe50d236acad313491b2e1ef83d90e2613d2362c8fd11f6132c46f46a393662564137890681fb0adc07e467984ca09bc4904261855a098230cc2490abb00e48b744658daa26ec35189b6826f04dc3be80ac88b7241451688f088af0f7c1ec854309e90d3e30c88fe868b264c472804912810cf61c283830e850c86049935885b30dfc1c1941885ab3d0c10e42d38562) (ReplayFast.packedGroup 6 0x7e10b840d01f602b401282170092050c1f0837f0b2e167435885ef026a025c00f802b01fa3c1409080ad0052118422c827f01ca1a2c05540fd87c2009410b859d015a165c2f7804906fe0e0407e84471dee00a42858ea081fb01240a180250d621a9410b8597026a025c00f902f0d6e162c2ce80ad0e52262c4c78983130a261c28185d10a3e1b7429d87f91125007e07d804906fe007c1c08285198a4fa46688cab088e03f204bc135004a1a94024814307be0dfc88686cb205e025c66c4135804a1a94024814307060e04227842d0a8503ee01285a3042d00ae05680250d4a085c024814307c20dfc015801f0702165c35885ef03aa40bc36580fb1da23b2c76784470243262c4c785d1130903ee0248143004a1a94358902f0d96085c2cb83e107be0dfc1c183d901fa1d8407d40fd925e26140d988fa81f70f8405685ef00920dfc1c080ab0cc6071a055c99308b225e204bc0ad004a085c02483e106fe00ac00f8285007a168c2cb81d50bde32ac66986310da902263a18024805326644ce85d1132500961e78029004a01240a184650c921dfa014c049028600a437d802480530094024814307c200a43b185ef011200942e68097042e01240a18729070a0e0c2a785811f5226b44d7893512861aec8b0408987c20c742f94029842e01240a1840f050500960d78097042e01240a1838506fe0e0c01280290b36163c4d589171346174c6698cd50dda0a82014c025012e085c01485811356240413589168053009402483e1070a0dfc1ec83810b4e00a42408ef7011232fc7a08fc304aa38ba044c3e1070a00ac1c082d480530094916802b07c20cf4012801f0056074c090845e804b085c1e38097004a26b410b840d132a0e0c1c0869b08d64b7c45b4025812e071410b840d00920dfc015801f0d52163c2c0802501f6119c0ea8d5119123a4c0d681cc804b085c0248143081a0e141c080251e8604dc1928776804b085c2068097038a03f43548581004a03142c780ab030a1d5c01483250eb20d3c0c888f48053085c2c0804902860f642c7840d044a0f7c1bf802b003e0e0c014877f063a0c2c0ea813505b60224168905509ee0d143318e1d23e23b3a012c04902860dfc01283d91812348c06580c308ce04540d6827f20aa1dfa0c2c2170092050c2068323065e1dfa055c09700920dfc1c08dd31ad202ac7508185042e163c024838106fe3314663840d0056007c2c080fb08ce07540d68ecb039b07fc33188fe830b085c206899511a206140c7819111ce22dc82a895281fb025c0e28217081a01240a183e106fe0e0c1ec8381039a35a407e828d135a189438a844f0d350a3610b858f00920e041bf8cc5198e10340a187290056007c2c080fb08ce07540d68ecb0cc6122207ec225200e1e7c27e8217081a025c024814306fe0e0477c863125361b4c3bf831d01f9073604b81c5042e10341128049070a0dfc1c18381039a0a346b886311356163c7f0857b12060b0c1a793b508a6179a146c225012e07341bf8049052235b41468217081a354416c80a70f2e203c9f042d986fe01245ea8bd107c20f7c1ec814126c635aa148c217081a01240a183e107be0dfc1ec82cd0e2a13ec43980bd1a690a3610b840d0092050c1f083df06fe0f641f483eb07ce35c469a8d6d0e2a13ec05e8872839b085c206809700b2401c01887970f36203c7f183a30a7a01ea0e2c217081a0894024814307be0dfc1c08ef71ade01640e28dd9039a4c449a483a307ce3c2c222910d1e0907161bf838100923bdc02c80c51c5e400c40b879521ee07120e6d483200d03f610b804906fe00ac00f83811356163c2c0828c81f70a141ef8467035a1a6204bc09701fa085c206876708cd025e02481430df603f4142869516de025c07d856500920f841bf83d9060e1894785832b123217f448f40fd812e01240a1838506fe0e0c07e84cb066603f610b840f01fa073410b804902861034191877e839b03ec02481430e52243207ec097042e01240a183df06fe007c01480f301d6103404a840f01fa334c66a81ad09821dfc77f90551d4e04c42888e71027a231a07ec04902860f7c1bf838301fa335c22141c584623b4207ec3e10d261a5c2f74097842e103c04b85cd01f601240a18729038a26c448c81cd01f90a0e2068776838b025c10b859b012e0a0c0e282d90092050c1bf838307020a443ad82bb198a18c42298cd90e2a334422386e485b3085c2068325026d071604b85cd050603ec10b891b08b60a4448f85fd081a071448981ad06bd0a0e04b85cd042e0e141bf82830ac61a5c16c42db842e0b6620684668507025c07d821705b2246c141840d12261d9c1af42d9842e01240a183df081a1dfc19184c105b21d720d6c04902860dfc1c18693067e110a04bc2170092050c1c2837f0706025c37e81af035a18c40e286ed081a54a423341c580920f841bf83d91ea6336a0d6c049028603ec39489b112320cac07eca2d126d025e10b8565038a06b42078481042e01240a18097061603f204bc5a7042e025c1f0802b05b633cc11141c58aca085c1f0802b035e12040e285a7012e0b8c17083110426079411142e38092050c39482e2838b06bc24085650092050c39485a7038a0b8e30a89b902fa24ea07dc565042e089407d82e3093e0a84207840a85430894024837f060e)) (q (ReplayFast.packedGroup 6 0x4b3c3bcd379251506960d281d489db549c27687790e9e1cf45d1477989da549c5a4873516891dce5978b710e6e2dd23b8cb7116ea1cac5b945e7965e1d245b94259880a09642f345eb87b655b20f5c13d03d50b9624785ea815712140554047a1f6011a169c2e505a51dbe09d93dc884b0a1c212471b8e8a1c6a389c7470e251b9635386e48c73154c31c41c58d560712154d51105511db62a28b2c8ed70274847476980962af2154d35505510f4ea8683d2847718cc11d46e3813a1b8a3b3c6ad14d91d9632d845283a345347b2820d03a11d8e5aa955116e1166e39a8b3081b32d9c595873701b1097e12f859b1575109636784250ce51d865b58b690e562d9a3aec75b1c5a3a940ad8e6e8eb70684707815f1bfd1ce65c9873917290d36246834c8e4f1d143934759861e34223a6cadb0e5e1d0456e46bb8e9a1aec534874f148d1aee3a886ba8e9b298452f874d14891d5e5cb8b950e622cf23a1c01b27491ce63958b968e4f1d2c3a88b4a8e4b1c945238a2b04c628fa392c72504ce09945124725944609bc51d471da18a1c745cc874d16811c763a387450e7e2cfa38dc7510e722d3a389c72d0e8a2d0a388cadb25562b4237ac36502691bae53195a714e629ba373cb9b27ae2e643988b3e83af068c11981d68c530d941b086288dcb1a4c3d744edaa4e3e6c5c9873716790786aa384ed1f32078439f8b4c8dc30344025934301e50a8621782a08dbb484486490f68dab111488045878f3a3e143e08797103e05040b083ef0b0e30ca368c7bd0f761ecc7aa92968d9710ec80f4297807e0a5a362d1b91841161e8dc858688633f54788442b886210ac40e46c3a70e113c24384c2852311f409f929483d70fac02e81ea80070a447ea800322511aee3a58a488d6f205c3ca90f6834305840d0468b80ba1a2a291c5ef0a4612f2351c13f2125043e08784548d3755049af469986de144c0cc468ba8be44e20f5c15b03d51a161b7851316791a062b2867f87ce4f8233cc36f2081198e0a093ee8c9f1c6c388851c8c9b2e4c2068b708c7308f47b84143828615ea1dcc15702b6434c738429781a200b2102c43f2375044614f804b0346171c1179077052e4cdc83582fb049e0ee485c820501fe043c088454d8346172c938854d005918de11991368b7f006c96a45a18b7e168230bc421089d184e2e086128c2b0f4409a86248c2708dc99146118a5e0cd22ffc3651e8d049609291fc8bfb31ac73845f183ee09bc9a880988bd7123485f93168bd343cc7b345e78e3a18a22eac1ff16510a4602e82908ba711d416c45a1891e0b622cec40329dd166e12e8b0a8b2708f49b8458f9be245c46944581847a0cb227fc2c7058205dc27f4543880a0d3a10bc4050b7618e47a982168a7f122c171453d89160d3a29dc485069d14b62e383328a3f10dc27dc43f209113c68b88e3089d3121420182d889c3179457744cd82963982265c439060642fa250c5c708cb100418e8464893f10a4253448989f649a427a448180364852233c5c11eed11962008f531ee60b62230c6fb2625117e04f922088b7100418e445789c213c43be442da1520d3a00fc01f0dcd0f4e00f83d28817007c8a143e5803e41ba1f0c01f20610f7e00f917e87b3007c9d943cf803e31a21dcc01f15c9043e00f810e81ff007c07f43a9803e3dea1c4c01f07510e1600f918a8707007ca764381803e13a21bfc01f16090d8e00f92c486bf007c8e2434f803e40421a2c01f23050cfe00f8ff6867b007c3614333803e492a18ec01f23a90c4600f8f6c85c7007c7be42e1803e184216dc01f0c2d0b6600f83e481b7007c06d402d803e00b216ac13f0c3d0b4617d8251043d0b3611e9306842f007c31c85bb1ef6085c72d86590ad64acc29642a1a50a0e22148c86722710a367aa9138850718fc166427f891a3efa110c3611f8a096a0f5c7b521b90306110836103d5011e00f80471f4634240d18dfd018202ec7be802d0d9e10949954219806200d46db4217803e16ec2029013227d022e08d808a83e7170411141d382c60fbc09f918e839b454465841c782d64afa0c4c18914f22a241328a928313062453b826714fd0626131826f1519061e0c4818b030e060c4e141c58d2e41ca098d3bb268e4c5c1898583157e0ee2085c151246e122c00f80d1008a04c4800817f0432042a0d7c05d07d646840019190835b1a0437041858e523d920a1c01f03da07cc0164137803e0d8c9354135803e2b7cab987228243100c32640fd86f611dc86040fb82f645d204bc13b012d02b623a90968157007c1fa851707ca412c80291e8812f44c42ef408980ce07d2024c4f115bd00ae84a802987ea1932012c2230622087200fc217081e02b400f8675042e00942cb83df06fe0e0c0448443005200ac20684a08053007c33a8217004a00a42cb848100921a941f083df0cfa1a044998285205e0c443684049803e19d410b80250b2e01240a183df06fe0e0c3af87550112110c250802b0cfa1a044994089803e02244d486831301022600f867f015500ae00f89a90d0a24ea014c04902860094044875f005202b410b83e106fe00ac00f8675012d022610b840d011102ae33e8978811300a40568025042e01241f0837f08ae00ae2d08f04805302b404483e10bde0dfc1c080491dee131c00f8383089e111c4c7867d1309) (q (ReplayFast.packedGroup 6 0x474c0a68dae8ddf16cc11486310c1221944358fdd0fb24a4c2dc8ddc8c7f09241f88dcd0b6618c4304863f10d61eb4a0e91ec880f09241e385f927121bbc24283f50a2e513c3ba84071bf20dbc28a8b2b119a2c3a203c2490452101c6e98de7260a472a3bacdc711ca3732377c7750dde1de66f188e71be11bbe11484071bc2374c29c86ee880f18c411485b3049201747ac89fd265e1e941b3836f0e123f749498ddd0dfa101a3bacdc711ce372a377d1db294500a601483128a5337642948da68c7f37346d285298b66474a292c48b10a5138628b91a6836301d40d88e1310023a5c3d180c91aa906c603a8dba82cb37547ee877480eb06c403a80c9008a48dc0a893892a0e05942928d331c1e385c7ba8e5882cb0eec1f9902d0c8e138492681652b11149691b823107e603241dd8249008a0544a839237289e1494085861f0a5218fc75f8ec725ce1e0231fc2490b6618c40d4863e8a5335743bc8d568a4b4e24371822507760fcc81685172af20fec84a83e1234e18b421488eb0a4a14a43f383af06564cfc01081f701d63e742d546e39aa23a9c0d48e928c7f353c74c8e9f00a651c211fc6310ffd01d60d880751c22032469980590c7e0fd411f463f9c2a4e7c40b92370f2a43dc72c423f985a30c424281510c7e425203ac075019208fc0a893890dc6354c3d1901b1d291b8e4738fed1aae3a943d287a7006a2372203c64b292908feabc803d0a2e0fd406493890ddd01d6203840d07820324022923702a201d4377810b0c3e226c47384831aa63a8437187a31d6208fc74a489b9aae3a943d188db1d3245ec75f46ef82a2121480286ef1136354c75088db1d61226e242805d113623943c68d5921ee40fc74d47e79a9e1ffc6ac41b19b2223c40d88dbf0c8e1f9c1f9944f1b8618cc47a47e78c8e55e46de83f11b72017480a88170f5a47f4a0e80b2836323c46c893891b6e1f9c1f9944f1b8618bc0d880ca91eb370c2fc95791b7a23ce0fe940e836316cc1f893470aca09249f586091b6a2194435820f100a1eb47b78001071a14bc0d892b08fcf36e46c893891b6e0de447387e71b7a11d41fa851711c923c61e380ca91bb20147f1881311b923be1e0931702624d1c28b857d2aed23b6319827491d740b41d588e98ada0f8246bc8d709ed239ea2f8fec91cb18c42d9824900ba4b4c7f648e38f463712470c45313dd237e223850929b1236e01a90ed0f4a201446d86e291bb42d41c548db88ea479a3bcc5090ef1236682495888157425421b80aa87f70fec24282d891af3a1427a45818aa61602468c20f2b35233e1d98c0e914f097c45348cd949a0ac465148cb844e49bc73348c7860a39c2237c42f08dd19ee0a3867a885710ac44f48c582b6510a460d5250b064ce245fc8ab038922f634b83e4917705d412890189173013488c44cf9eaa133a453c8a715c120ae4159324914f2ab45734401a5ba3d8a1fec57107fa44045c2845086ff10041bf4895a5c6056c45346a182760ce234fc7db26fd03d60ff90f701ea02021adc1a3112a4f4a0ebc2331a123e8c8a381d71ca20d6caba460d8d3e1a84306463f886e10fc1f244e182a2138491b437f8e2a18fc312429b80963e8c0eb829b06fd04de353813684ff1684233827f05c522de01a93ec8257068c2e5822f02564db245ac5cb24e229c497547df96e21f7c4f948b3827639d2328d39f088e1942105c2c304150ec635583b0916319647d647b3863a436a367c7990f664f9c91846cd8d9a1b3a457c45f102122b686b87ba825704ac33946cf8d9e0b62230c2370b821182370d1cb1fbe47b233dc29f0dc10c161fd83050cf5016e02d8e3491570fec18e449b893647fa02dcf13261e1e5c7aa879f10821f5c672805b1e2522a6115884b0149229e7ab91ec91471e1476b4899a2d603e407647798ef245b2425c79f10961e5a44bcfed085e483a44ac5c1046e4602448cf8f25952206181870690ff44cc2f7405b99d2016a43ac5750ada21c6a3094fe80b7016c78a486f946a200a40cc041103121b61bd87e68fef00dc3fb48679f1209c23f4c2270c3102463f4809090bf485c0534853829205fa428c035232d213e40191fe909b0004aca43b18d520ec2425c7d710823d5402d4839845208ac6e246158b8e1852059c1a10165206610782408fff16cc167417f9f2e40049f1817e8ffb0f9c8fd407585760ae403a833e8ff310bc88e90148feb171c12a90ce8dc70de437190ec8fe30de437194a28fd31dfc1ac877681fb027402e80fd0b9e017404e83e7202a03f48ae8ab48fcf1b8c7f644cf8ed63e4426791ec8fcb4b84a1090188fbf118c5ae454d85021f7c079404f809e15323f1c1150a1611ba3f0c4770cc51f7e55f80ea81eb044c07a47dd8b4a2b1c2d747cba72e41623dcd37918411ede2858b6487c310fc21b83e08f6b160c12042aba092454a02dc22b0c6216cc12483f11a160a9c7b78f911fda47b49b9860903be4c9c02d835105551ebe0d183888dc71eb4371478b9d3a3b8c0a08dce8e271c4cab38b408f1340b467a460ba6523ec497145698906057c3f287ba86d700e498141fda91e1c7c36482d883f314245cb416587b22dfa00bc2490c660fb43858017044e4d7c9e0855d0f3e1e5c0fe81f90fae21047aa82750476182c8f6836b0d4214842b4816505551e1e84892be8f03) (ReplayFast.packedGroup 6 0x22d485f46e381a2051c17f827b24f60b1c1608a388d8b0c4c21483f10b6622a498b852f1a160c4c21c86c51b4a2ff45ff8229217e3d7445a88571b5a208426746c5a62e14bc6858547062610e422083c3015e051c181936704f642fc23a88d910da303a266c79d0f821e5c40f81410a22058436291d884770fd445e40e781ce204c11d40e784760fc40578249281a039c0d8423b8dc617e4057835b099a244c11d46e3899a244c4868db700ee200437144cd899a20043d344cd822a23343d38913121a0fc44878ecd221213323d3c913022a243447190ed0f4e3f8ca0a808092274bec03b8911815e032a487c0af11bb126446e490d80ee02bc62e490b86de2412073c16b01cd241608a851120a524060a980aa91ff02840a08a3291b30fcc816914111b123ee678889891eb23bc4f9840d140523be316840f28a5239e1fa88e6916b0fd418e48a9827a056ca6f84a688bf117c3d2922690e3448487e486f8c6627f23feccc9199a22a23d9c6470c6f154c31b41bf8b6606fa3d1cd6f282a0a9a2a4c8b50a9249c207ac03301e9133e1f884ce8edb0dec3fe40b387de02ca3b5c3e7239117ae1f185ea8e3f0fdc866449b8eda3daa116c3f10ed506a643790e282cf192c438409d867a1c1a03acfb70e3e1b2425e401780ea126c0d4809d02ce005c3d1822d08c223d2116c8ff1d41005e0d48075093602740b38037002e0fc43d984770a0623ec217822d0ff23ac40b5940d17024bd46ac861f02724d9c9dd803f17d11ece752822d1d7d059e00b8e991d2600e43fc8e9502ce3a6c3d1d02b075f118428e4167807231fc64188a8802f3a5c7518eb702ce005c0e9c4611d79059e0b38e96813b4e6c03a849b0352027409880ca813b027401b81d30f4623ba0e9d31703a623fc75841d38a5e342a0b3c037120d027674b809d27363a6a04ece991902321404e81311a9e014c01881d3072e187a04ec5b30a0611dc6408c8507e2027474a816729ca20ec6a791c9262e0c4c26581a08353126c03a814d1b6a36f423b81a91b6e00ec21787f91b720ebc6df902b0a3a36f423b842f075e11846df43af86f20fc404e85b3075d06a60d4939b1b7d06a624d814d1b6a1ecc0d48d1e8f6736f428184771802300c1f8809d22e204c498b83131b7e36e42148167241220ec41691c921fa055c0d081391fae3e5a24dc0750f66126c06589051216243432383f5078e104c280890107ea191c6468c890b820c741a582d91f7e08dc91d490d87ea3a8c0b587a30c3235544848eac921724141fa8e971d2605aca0686191a9e3a54484c5c120564eec26e82d8920b241401b88fb11e2241a40dc5191035241e64a8c9911523ae2482ce93190631fc74d8903807222a224dcdb5093636d43d98db700760534217823f1b7e23ae1fa83c7249a1404323842f1802300c2e0831d06960b647df84750bde1b4c41947b38f6623ac06548ef97922f144548d5891d70fd498b831322e214bc2a388ef006e09240b58d0b014a327c3cb831d1eaa07147ac93bb1d611ece4758db50f66347c0d48dbe8f67300460183f5262e0c4c2a387b2920310bc5c088e70c3d08b6217822c91e300e4217838b101a1e840e3449b8f46347a116c379006e16cc1168539093522ae7df8f6a9037192cabb439786060e5c9b3478184521412377c41316d20cf47dd87070d260e422adcd7d17be2f6c45443998ab611041cc43979fae0e5a1dbc3b7009a0e4c1ca88ab23dd0e5e1db804d28da436c1cb43af903647fa03ad53f00e908ee3d18e9280eb4e2403a89010dde08ec3238249044e071c2ae87971eaa3dbc8f6805102ae434c0d088f107e60eec81683af075a55e43c048f1aa5e3aba11dc03907e2092411388f1038e15746ac879f1d620f1c42083f3268e513c2b28ec7047618cc75f860907f716c41fd46ef8072353c6428c8318fe32040b588a90c323a6c74a86470ddd24069c48e93006e1dd447d48ffa0523fb247ecbcf17a622a46b748fb9916321c4548ea691f3055c86981a091ef1b4ca3148f582d6186475780171d6923c668585391916321c45448ef9a163a6a46ec15502992336019805303fe453a0b2c4850a2e502a0a6c165029a36640d885591baa204c5e68d269027014c46e4165829a36641f881b11b9205944668de902c2528c28587a70f52204c41f85c10f4640546938ddf27765624222847509a923366cc82491b9217e432387a31a4e0f1c7f38def06de18cc58888cd165d23ae8b880ca82cb37246f594fb0352349c4758de902c2528c37081650f4923ae6e48deb0352349ca7d88eb27e63752475c6310492304c19b8313262e37bc2a3836f13fa377c45f93ba91cf1244171414d829a2f3406548e583fa2dd246ed48b21d9236e6f391b31be9226e5888ab104de2c1a429c2a520991eb60b087ac902f1b4ca4b414d829a032a3ffc3c10aa20e423d6c15b1b5905360d883c7029a2fdc5fd87ad0c8e1bbc32395791b36142c2fc8d97088e1ffc6d0836f0c661c2c597941316e91ffe32395790a361be4a278b5907b64e1c25e47ad829a36746c993f3271236523c0d5450c7d05360a687758c8e41b2377c3f3268e18fe2b684078b820b8c95b913e829b101c12483f1078e0fcc9dd934711de513c81685650ada18fc3778df90c6605346f894a323a208ea0a6cc1d0a2e0fec22491e90b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b41cb41b182261da2073c15b0d9e1ef4462405b9f0e4dd200bc05b015e077c0d880a1002e17e41ad805b015e077c0d880a1002e039c2ac822d060a05ac12481bf0762071c2ae8eb11926323c42543b1991a0ec20dfc3c704920fc41f9902d268e15941d881c70f3e21040df8c9f0a910ec66448548860b3a8c01c8906845b2f145e48d591aa2212c0e341df83be561c0ef80c9045a10bc0ef805b01ce356431888010fcd08b60ef805b01ce032497d8d5083bf016c05780170bf20d6c02d80af002e039c0ef8fb50c3e4bf45e68d1e83bf016c0578017060a187c0ef847d02d604fc0538797045a32f2182c05b015e3ed400b41df8ab236da02dc05b2b0e077c0578419029a225402d85f9060a0d6c48883b10eea39dc3f48e64876308dca8685c1077a01a49dd83b107711066306851103be10bc409830517fa039c68e8bff00b6170411b8bcd1b4a00ec44b8da927760ee65eb842109350c1602d85f9018302bc0a385c1046e0bfc30980c114810a9e20886ea835308d49dd405b815e016c05088dd00b60a9c07383b90352032402d41a980b60a9c073851103be10bc409814b1a91016e0ef80af00b612640a68895054e06a47da8c7318ee15220d4c1df015e016c24c814d112a0a9c12480e703523524733822726be18643cf8e7b0fae0fcc2668e8f06de23b20d4d0d301a2055c8f687a50f32232c95f405b854e077c05781a9029a22547408fb5054e06a40ef80af029a2254740803919fa33ec26785f929f6186495f805b0f2e3d5418286c483530a9c0ef8511085e204c0d484191b5e05049fb9122835314440ef842f1026133c153824907e210646d78c7118ea399c0d494f3251a050489182271cf61e7c97a867d0a6a4d1c42083d508f611e440e85651126183c304872d0dbd106626781df007e0e1c06881470a524d9c17f84911132106486f4529828e03440ef842f099e00fc153838726ce4d0423a8491092622641128f3b0cc64eec3bc44cf854e077c0738d2b296a35f2153c0af054e028446e84cf054e077c07380c90a521b844008d608a53055c0ad81611a8a48d46bd44cf854e077c2d980e707e2144421788a9047e0324400814b1a810a9e0ef86310b6609241f880af0a5212640a680390676342c11582a71fea1864267879f0a6e06fc7c887d7264e1ae42dc888a8ab7156c206841116a9156e5c1840f16a514a60ef863104920fc42fc80af0a52156c0a6803904561864267805b037e15949a3455b8a52077c2d983f10a2210bc454823f0ab62f346d28c5f18c6240a2adc1df0ab610bc11f8529007e0e1c0a387b90cf60a7c23a84910a9a08b443693bb0f2e4a346f047b9a95a372c65b8cb51205156e23b87f08a53077c07380af0a52053401c855a8a53077c2d980e707e2144421788a90a5234745de8bc1120514a6a5681df085e08fc7da80e71a4214a46b147a7a1720a5a3d1c519208d1836a5a81de8b1f0f1c92644cd878e513a0efc1df2b0e02bc0ef85f906b6077c9cd8647015e13340a6824912220f1c2c787a30c1a55e47f38ecd1de63c0c113836f10dd1e8e05784cd029a528c3d287a90f3220fc9af8ecd1d9631ac1a18e608c1b3bd477e8ecf1fda00dc11387a50f3202a409d8c6b1cdd163e1e3939b0c8e09241f99347277640ac2b6902d088a1404306858f0a2e3f9c6658f03060a0dbc7368a332679163eaa2858e8c1b0fc40b094a30f5220fc26a847517ad163e81684071df913360ef85f9015e0d6c48881df2736144412480af078e133430695431ba63dbc3d4883f0b821e8c6eb83f51fce0b646ee84910b1d1e8e0b093f08c1b077c9cd8911099a0504294860d07ea17041a582d909221e8c3cb937526be0894a878cad09351e8e1f88f550f623fb47e68e6a8a53050428881612946476429487a90f8246e2306cecf1dea44d43fb458f9b4e0dbc99d452987e205843dc94a2899b4eec8158499075e08d626e8bd683bf077c022c04504690ee60648d7c83bf039c2c784cd03be0ee45e68d6e8773077c02580af029a09241f886310456342c15384cf0a5e07dc0df93e90aca0ee41e385a90b56192c8a6904c877335ac5ea854883bf02bc0a681df1dfe3b441dc8037044e47b43d2879918d64d8405441df815e053429482a707e209243188839099e06fc0ef856503ee342c29787a7078e16a42d58203007a192c8a68153015e31ac055875d02f24a4450c836f116514a63fe80371d99133e432886b10821e643ec927f243e029a266c0e70b1e13345e687a31a451336073858f0f4e0fc42678cd31bb23354768935f0f2e13347aa87b11e0a3fb47e688c71ded133e1e3803f0932092405786311072183426788570fa23d74a3b82730a5e37740fb864b0b5e16a435885650a5203440a3936705fe1b8c44c849121be106481b44cf9812302c1f88f550f6220842678fed1f9a375c6e983051b4d1836318824907e24dd43cf879710823d5430681bf1fda212c2b2934719851e9e6918d5f006e23f22c7c559015e163c0a6804d07822e7c9c483930a5e53ec21c8d0b19f63b8467e90bf0f4e23362658a588f4f00dc0548797116a3d54362d4a31e49163e2ac89110a221b1498b8547062610e422084290a22039c05786e30f4e307460f90bf116a04c42c7921b1bc51e9e8ec87a71027056c25391d723d91e9e6398c771d0e) (ReplayFast.packedGroup 6 0x437c12d903704461b8c00e916a84b70d84a6182c304b50c7e068814722e609ec17f86e321be19840d5903706c21e9a0bfd4ad015e05fc96e814719e24f620bfc17f06264c5c34b803f015e0344042831f0dc505fe0aa80ad02fe52b42148017157e4eec2ae868d0cf647648de8f1a8d1b3c9c3078f0115ea3c520bfd4ad15c6051c0aa80ad002e02bc248817f08ea124c79d93bb0aba18a433d8141243a10bca7991bd25ea175c78f467b802e3c1c90d8ef88c53005c7938f2b1e023c5488d8ee28c1f3cac1158dec89ff055c27f845b06de15dc2c3cb1504c62b222bbc51909ce4eec79144ff95722c2459b826508222ce2248c50b0a223c9a0aac155015a005c057815318d613fc0bc8161092215dc34780cb2042161c9dd855d0c52186c28a86350dbe287409d8e8923e239f22aec0170aba37ca2c3c03f08a2153404594c48aef02bc0a986fd0a3613041ed84cd019513fe0a983f5090a0d0427084ff086e1bf42c385770195161e242851707ea235c30791591f9515de242851707ea138437e88d7268e0ef42b6868c892331ac0a980ad002e02bc0bc816109220dbc2bb80cb2042161c30d46299d1a3c2cabf8f308327044c0c9818c8c373a4479a957f1e1d161e0a986fd0a3613041ed84cc8aef054c6f98dfb0a16146c0c680cb012a19ea248c1791436032c810860d0aee161c09d818f1522146c20884911d2118366fb813b1d19161e2bb822b02763a24739850b257e3ec40cd45779be6142c548851b082237ec248c635152505860ad81611d1110b61c084e50c360eaa17ec5150a2236020efc641173e4a9c85f40ad808a02bc06582fd0a2202bc2488313078610a4216814123b2077c93180ad0aee54cc2c3815b035e1b3c79085df8f7a1a622c3c313085231cc63b9097022211d4733822725e915de74381af1e3102b611580ad0cc510b62488313088210a41e1931705fa144421692630bbe15dc3208547066e161c5fe84a08bbf36bc6f1815b027a11f41f5921b0da237c434c95331bf1161e0ad844b094e379cab8882c8aef14443d68577027a129c4168f551faa47f46f045779b52486c6d6449185fa498c3068629078e1b1424881410456515405385870aee177c0d795331df515de0a08577035e3bd2362c511085e46f41d391d91cf639e4a2a95331cfd124677b81af092119f62e39077050e0442306d26305fa18a41e3860d0cfa369c6ec815b089654cc6ee467d8c8210bc1fb81cf17fa36bc5ff8da90b8e04448af884f1b49183636287ad23ee1832314d4ad0c8202bc01f82fd09320fdc2bcc14705fe15e486f460d9bae486c6e945dfaa6639d2248d4b51ce1112e09e9085086320bc34c4073877a01cc1fb902d277603440a3827b22e619f422582c902e2402217ec0af01960bf4810842d24c610c46f58cfd19f63a047898a590bbe1e943cc811129f63b8401b80a88863498c17e842d06264c5c34b83c32042124432083970a8e140421895330c1a31b4250443185fa4c5c8108313085a498c2488547072e08ac21c83f7015e05e4227851d00ca0bcc2188c6f18da436c127c24f10f11836115815b02764a3c04b879d1e2e1f0480e443182764a3c04b84310f2d12468108dab182e304c6ef85df0f5220fc1a18de905ca425a216c0af03bf0c4c0ef931685fb02bc06582fd085a37ac77f803924c63c4c8f891911e4a52b4740442d82a60ee421684910c1a3bdc6698e710bbe1ea441f834301563c12306c3b907ee14ec01c860d2afe464478c460d9d0e47c473d44919bc647c43048df085fb124417e92630c5208ac306849105fa498c314822b07ee0cec3cb86410ef2056c04b8ce70dd51de66038e768dd70cec3cb8f5523fa33ac08888a28c5337546d58c171826377c2ef87a5100a3e0c0888dc88c1b39b404b8ef285fb1244a56814701a245cc057827b007e0fdc320860d21be527c17e83e3254e226485c811b052e3e04164460d815e00fc2bcc14701a2171c9b3862911f5112e01f934727761aa42bc844b08a20b2424990008bd714041cb44918a5a10b405783b907ee05e42f5822b0f5a0f1c32084cd092117ae21680af077205e42f583f7078e1904266860d02b604ec248ca9b0c6a1242306c0af02f21b143758635153605843ae860d1cf11bae73f91f11d151b7e206840f155117ae1dc815307ee17ac115853b015e05e43d683c7143917ae21683b902a60fdc29d83f7015e05e41e38641099a1b7c05781790d8a029c1a78a1d0f2e17ac0b0880f0aca400c73c46e1889e536ca6246df82b62872362cdad23e236a22bbc0af0eba217c735442d82a600fc1fb934727760ef43548577085a1a362708449119255e2216c1530a9a5514151842c893f127c7de467d807e046c9f1916b19610bce08e86b304220a641ba82f28cf7293c54c8183165506364e38a91031a287a30cc58726e9183e28b8485209e4d72306c5c70bf5182628b83968abb47c46f2453d806a4c6a29ac15314e21bcc27045298776133c4ff44919bea379c2488db2899f0fdc1dd87fa8923120c8f9447b94e21bca22dd19923f90fc602683c107e110666b78be517ce0f04026845b07e32e7c8f7839287730fdc29e43b19e4e06bc78d40a3827600c483e80a2872f0f1c82843058c861c5434642499f66029a116c42908ea198a0efc4410a8e1b8a0dfc3f30776)) (q (ReplayFast.packedGroup 6 0xf5429281a109a9022e8108ea88027004c48840878d163a82009d0210025021624582d88027000c05783b90c3e0fdc043858f0c12498c2808085002618f42dd8da2810f0ee41fb80030c3e02bc32083c70c12498c266839702f202140438ea71d4a1d747508eab0b8e0d3c223863507b212cc3618aa4810f02bc0bc800302d6171c2fd8eaf1d623ad40d08635153502160018dbd0d1636e2009cea50eba1f34750400380264e6c0099587010a021c001808b024a005c04a8ddb014635c204ac0870116021400b80b1000602dc8c380c0800703240018087010a004c00b83f50c8e0f1c2c78fe72af214040588095012e39cc7808f0f02b61b3c2ef4097802e025c7418bad0b82174a04bd2730f3a1f0400b815b074e06641b78f2e812b005c0588db11bda37ec0ad84310129022e009952f0007004cac3800308ea0f6c0098085010e02bc0bc80170c8e24441e3858f0a02025c058808b015a39cc783817f1e021dbc8ec845d21d102b600b9273175a1e5c7938fd51d05025e1e383db099a0512001c013010a021c00b8161000603245eb80cd02fe045429e80ac8007004c04280870c8e005c0b080af02f2000c48883c7012e493481588550aba05fc11292bf25522a6428593f51e35025e00b80870026021432380af02f20f1c0aa855d02fe051428d80b110fa025a0a2c01702c2059c0a2417f802e05847398ef91e0e47f49bc834282cf2a6c20481fd15421ccc396873b153a2a7c9b78a8e82ab2f5c009408b802e02c40458dec8007004c0428087002e14bc2a9815520561574001801702c200e41c69185100604ec7aa91fd1cf9000e7398ef91e0e3b4c09d822700050556009840905c5051630d8dfa81ab0fdc1a740878026561c05780cb0192004c8b8808701aa004c05780df028a04dc2a2854f0c7a16eca868464828b0f1c01f863d0b7605147b885ef0e020cac24e93bd170d051601f951b0c7a15142a784a0810f004c06a8087072d04de31e85bb1ee20cbc2f740d581aa004a092c0171d0639cc83d8d4a81cf061c4df81931435037e1fb85190b1e032a06ac63d20d9033600b8d8523e235da060d4b51afd02de00b8ded20f634b2056c0171aee214478d4097802e025a042c013010a030204bcf2723e23c52042c013028a0212043c63b0a390216009939b122200fc00985bb07ee0b6424583850c7a02bc2bc404f82a202aa009c04502fe05540568017015e02c404280cb0026144404b80d502b61b3c23e80e7074e06bc3de883b0d3206641b3804f019a021c06f84290cc608ac79b80b71e3d037e1898ef9016e3c3a066c51101ce0fbc8ec845d2045021e1d881311e0d013e28883a7007e05e41108577019a097c1158227010e34546898f0b009e3bb2066c47d0a22481c33180cd085211a47de8aff114e168c57840d5802e31ec7468c7d0456515430c8e911d120fd406a8e7d110a39cc98b8313087208b445e40d5877a206a04bc017015a05540bf8085015e032c0098511016237dc6d8815b089637ec0458097016e37948fe87a5202e02542538429062502de28c83bd1531025e00b80ad02aa05fc04280af0196004c6d8847d02b6144401f80b10442025c6f2837b07d601740f591fd024a117c17a87a5019a16c480b849f043d025e00b80ad02aa05fc04280af0196004c6d8803f077a4d1c03480990b064c5c0e78dda8117005c6d88df324363f546f2882d02620252009c03f1e5637b43078e8301164a3c1de934700d21e7c3cb80990f92004c0fb8583262e3c0493880391dc614e40dd408b9bda183c74180971e290216056815502fe005c05880af0226022c065811b016e021428085150a223cbc7958d011bda183c741928f02b6217c3ce8f150f824eec9a3819508920d9c3258874810b047408d8093011a044c00b80b102ce021406f80d50626060c3de9439032e06740ad836718f636c47398e91085e53cc28c85870da6192c09b877a8307005c3cc9017012a039c9398e72812b36c48e68dda810b024c0428095011a044c00b818302b63a346d8822b28aa4dd4748879d0a321f0451485f10c96297a0c1c197143e28543de84110f322884135826504de4dd499e8db082cf02c46f6860f1d06056c12440b7815e032c08d808b015a05540bf80170162055c1108177056e0af41ab835d016e140428a85111e5e37b4307885f1e2a4eec224903702cd02de0ab80930226005c058819704b61ef406f8799062613fc05b842f1bb6039c73940b79e5637b419d8f00816302c409e81411b6102c69d68dec811702bc0658017015a0554248817f02c202bc0bc8113007e046c08e808b0272035422d81970162090c04a8093016e0c3419181ef043e27041ee878905920dcc28e8a8304ba29f205bc243031210441b040b18f763d543de8799016e02c41f780011d123c9ca8f8df28117005c0568155092205fc0b080af02f2021404993d30116060c2a682690c1a1e2c1148a7515062a04208826f150d09a650b8a1b04d228522a6c03f002e12440898225042a0d8c016831305024eec2ae862902820922045c03f002e1244089836703361ef43dd87991eaa47f4045854d27763c546f2943126e9060e0c4825b0822060c1b0ca9104c629f20bfc14b02fd060e54581831615096e3928411148a28f41318a2882ff051c06880ad015e05fc9b382ff07c6) (q (ReplayFast.packedGroup 6 0x13e2e08bdd17c24afc3fb8d6b1f820e6402741658006011c6b08d39018a349c01b83f90b820b6423a82370c264e4c0e08d451f82008c17a80a901861e5c0ab87b1024d011e0018bdd17c234e40238fa302ca349c12187871ad5096e2308d8106de3552127c24f04be000c12d8d7d1a72031469384611b020dbc0b5425f818e000c2fc825e849f000c2fc824f018e097e0648d990456089c71f835b1c41093e127826904ee07dc137825f1a4d09be11393d31ac109a6001825b1afa34e45ee8be10fa61e6412f8d27044e358499681651a8a35ac971816a84bf000c0628d38849f000c12d8d7d1a72090c7d18d61044e093a12dc0031a7208ac127c0c51a4d08b611682d8847350047ca838a84631d245b5422d878a087c27a42218cd2123c10f854109e9087e24786c705b107be1bc837b1d4106be2d981ae81db03b407780cf28d507ae0538f512535075e579840d15f9062e53d8ac303162ada0e7c5b50b6e159a0d7c62f21790686285815f24e61e5c3ce881f0f82408c8dc887a833b1e840aa419589061db20c9c511201506262ce889d048618c413a9043216d060eaa5832082ff0454041416783fe00cc7f187c7241505962af816380960a6c03581d680cb0c7c1798179092e0194335824e82c3403418082ff2155056e93180ca82ab4a340e34151814228cc47f82d4828b050416a413f8d222202092c56b2281043e1bc90e482173e0c6e540fd8db218d48448b40811315cc04440cda0920212060c47725e902de34980f881671ccc59840b187ee18f42dd862507a2499a057c7550b161c7a056c65b28e5028e18490de812b02142e186ca80a70fdc29d8d6a805308949fe40178cb6440a009c6d92075000e001939b0129000e00b8003005202540098ebb015e3aa40568d5b00a64844406879521ee0d6c74e40958052000c00b80a31b82025497d8ea88147000c01480170146356c02980951d52156474e8ec518461e5c7aa80b301623aca059c017000600a465280951d52329c1f880a31ab6156474e8ec518461e5c407939f116a3b02058cca5194e0fc433386570cd20f041db88d901663b02051c017000600a40518003002e00a476280951d52156474e801304520c4c98b852f194a329c75d8037261e1e7c3cb84fd220e3b2419b8ec1297e132c30f40958006004c00b80291d763b1404a8dc1015a356c01a9211101a1e548968f75206607dc74e8113263902b600b800300520254051c0c91b8102560018013002e00a404a8eba809f08dc61a402980524bec0274087878241441fb804d07e22e7c2e2864f233901762e38097212d013e488802900864e64064801300520c4c98b909724c611d42e3842907ee000c057804f010e01740b58641072e3d4c28092f5027204fc30f827b1fad01760018029262e425c189841d24c6010c1fb80af180630046df8db906f6017432082e503be3f5c9c381791b7a0cf430f844702c6483455385cf1549021e64d8c971b763ae474b8ead24920b947eb805d0f2e3adc146861e809f1564014c003009e00a46a885c707ee1904043834f10023a4c0ff8033012e2fac75040978c820fdc2b883bb075618945c2912e810f2444014c0770006013c2e383f7005219049318db71d42021c74986bd26bd021e0278003191a19f2027c3f7009e18f41a78475010e08e423392510a5e1b4c04b917d0541025e31e84670472494434880c921f60fdc1a785c71ea6004c0018d55006a09fc98f85451d6e3a5c8a083ef03421752043c0af0196013c001808724c623c487380031b6a36e401d87f911d636f204ac00311e1022e01f92a4810f171c045404f809e021c04a880107ee0d3c2e380130006028c02980352422200c40686dd0f2a44b432081f722be025c74a40a3885e0fdc0018d591a9e190429c91ff0452202c40184fd220e35748af8d530ae20eec5c283ab06fe532204bc571077655a431285ad085a1d7c28e40958026000c6aa8eb91eea200474b40879222013e06485c70006022c043804f24c623c421780031b6a36e429c91ff0452446c4058dbd09fa0a0c8838dc2809f000c02081a30b8e022c1e3926311e2190421785c70026000c6dc804f000636e41f58dbd021e03f48e7408b87ee004c0018dbb02d6190493185fb1d59021e0018dbf029e516a027c2831b86143c36c863516e62d944488b548027004c0278165009e005c0018087002602bc760810b2722187c3458eb2809f005c0018087194a004c754804f002e000c04380131d820fbc91b88f90192356c01a8b2903fe08c474e40878a5a4e240099583011601dc0098003015e02547528151021614a4043861e812b022c03b8013000602bc0a8810b0a52025475f8f75207e3a6204ac0030c3e004c01a83ef03421a2c59481ff207e3a52045c013000602bc0a8810b0192187c6ab868b0a52354a014c0c91aa1004e48880170006004c6528ca7011602540148ea8812b022c00b80030026370404a90cb1d6502566e083c72af218b428b83f50b1e071c3cf84fd02d63b1428b848518ce1b4c1fd85dc8117005c00180130116005c00180131b823b046528ca7038e1e5c40790151d660fcc9a3856d012a3b143238406812b004c00180171d8237040e38797101e405475983f3099a3b2428493bb0502111440f879f09fa0fbc0578635111e3a7492392930852) (ReplayFast.packedGroup 6 0x1adc5d5406586fa135403085b507de01942a080590bd10196030837d06a213d41ce90970c2e55ac1fb83c10a5a0c4c7ed851d0d2e1074032439d86a24e2427a437d86a213d41fa82a10a5a0c7618e83f086a3195c1f780610b6a0d4427193f30a723dd41148f830a9a1504405880307ee19041e384fd103e171c1be84d500be0d0c30780850ba90df6abc860f220e14f428c869886a3195c1f7803b00c216d41a8854d029a017c217851121c213544048f85094e239c2ea43518cae16d416e860f00be10bc28890e109aa20241c28f85094e175216ec5bb07ee16d432b80850baa0a9426a81790a16120c0af844723f215041e3803f02a61b8454b42a58c12032a0c0c22917150056908842f022a20344138795088a468c02883ac801f005400791c28263417409e815f1159018606583ef00c212641de83f3268a15c42a6813109ea10bc11f84e30b1e0ebc1f983ef026213d41de93450ae21534030842f047e24242714131854214b41db813080c30534931854c80bf10bc2818477054a199c22386ab000e0e2c00086570c46445440a8181105211ba003c44707ce10bc281847710062024407881f10523e14311839d0ed6134c236846f094a001c004805f00c20d4435c867705ba4e8c1be87ef0a42194a355c477109a4a0a346c68d0d561502346c6570932498c2da8641070e10bc223868d16a22d7406a83e301f202dc34b8b610bde2d6c2e884e28d1b131c8e393870c2e2a540af868c8d5710bc01a90c7022a16d436a88268d334a7429e468da6ce1752345c6d90a2618d43428a5f064e2e5233ec363013119ee36981c089cf139c96d44f18a2a18d433c4003800613c233ac003189919a60018c3c8ccf000c5fc465780063642327c0031c1518ae0018d3c8c53000c71f46258006380a125c0030495186e0018e368c33000c71746138006385a307c0031b3118360018c448bf7000c61d45f3800630e22f8c0031c71177e0018dfe8bab000c6c745d3800638222e1c0031a6116fe0018e008b6f000c70245b58006365a2cec0031a6d161e0018e348af3000c61f4577800634e22b9c003177515ae0018e1c8acf000c699455f8006386a2aec0031c1d15360018d9e8a83000c68d453d80063682296c00317f5148e0018e0689ff000c72144f580063652271c0031b3913560018d9a8997000c72344bd8006393a25cc0031c3112ce0018e40893f000c709449d800638ca24bc0031c6112460018d3488d3000c70a4467800634ea22fc0031c59116e0018e3c889f000c722444b80063922218c0031c5110b60018e108857000c71d43fb8006392a1f7c0031b250fae0018e2487cb000c70643dd8006389a1ecc0031c3d0f460018e208763000c72643ab800638aa1d2c0031c450e660018bb886ff000c6234361800630ba1aec00318a10c060018c4085e7000c62142e5800630aa16ac003186d0a960018bf48543000c5fb429b8006313a146c2a50b7d05a69aa951102d20aa20c9d2330f3a1f040c942838aa6058a075c021003203aa137c09b04de02a213fc2550b8e0f9c2238503080a11dc407881f0ed6134c0ab8709018618ac02883a484df0f9c223850308ee1e5c3ce881f27463e143b584d30b6a16dc87e902709520d44215926084bf1d8c3ef9387098e3f2c0868b7113e62a6c16e846b16ca13945ba835104be19d4349877116e61c3c44f88830d5d097e9c384e309ba3f2c15d938708361aac1f2420588aa536c22793870566196c35a876283d707f45c741298252126403b81490f6d04a600180c92af2126403b81491b3604a436987051c8a16cc1158ff5007240847164129800655e40648d9b082607ac722812904dd07ae001841307b6130409c84bd085255e40648d9b0456029c3cf84fd1eba14bc7ed887b1c59070611581ea8293000c021862d0c6618c40e0841307b6052426087050dfa39320a4c043000618b40e0841307b6032455595790c6218cc0a6820504be09bc13d8149270e0c4c25e86f91c6509ee00191711c1d09be00191711c5905263168aab04d2111c0a44269800645c471441498a1640840a481790eb62a8a12fc003204238ba102c003040a093c7228e371c2e000c09c92730f2e207c1a181491c0d093e37c8128840b000c726870502510706001862d2af218c4319851b1c9a39241f681c1019205320e0c0030a3645c471995791c92386c0e08139097212ec0d093cb1c150706001851b22e238cc62a8c5303821c145e141c18006146c62a8c53085212dc10285ef13c217ca094c3dd07b604a41128522808f111ca7586228087011c0218631049e013e0638003009e01040648d99041e156471592bf0f3e13f47ae852f1ff1013e06480c7000618c42d98e211b324d7c3cf84fd1eba4a4c29793171c55010e0018047009e093c021825f1c7e38ac32380c90b82366495f879f0fae09bc121823704d207042f9830f15d109be13a826980061184721836f1c25097e0638046809f031c0018e3f000618cc2308e428087000c02180c7273238fa023c0031a72031469380470c6235f431984611b01011e0238d7d0b66093c0278d6124921e7c27e8f5d252614bc9bb8d6a809f011c6be824f009e1e7c27e825ba7ee3d720b2c64b0d6616ba027c33b0ab235aa023c24f04b6000c69c80471ac20314693804f0f3e1f5c13a824302c9)))) (q (q (ReplayFast.packedGroup 6 0x2e0c3478fcb276a2e24501846322b61932090d2b9044a4afc633879b07c6201c30885ee820f561c06540d7978e159c5e580d71ab602d408380c5081a103c68f819d02d6355409086f9078235449548c6708524adc61441218ace041c207840d0056355c06b8d5b07f235740fe870b0c6607e2083c1210056355c06b8d5b025a3574385810711be354a090c12d08220482096c0b501ae356c2b383f90c9203142098d1f0a3606746aa412181ae356c6ae86330056355c385856707f22392083c0b50056355c06b8d5b0ace40ac32380c51a3e06746aa851b1aba1c2c1f740b581ae356c01580b51ab100ae06b8d5b0ace031468f816b033a355427485b10056354401c81211ab218c47fa86d3020d04862b380d71ab6031468f819d07063552015c0d71ab6159c0628d1f033a355424283f900560b8c6ac402b81ae356c2b380c51a3e06746aa8bcb178e048401591b1027219ea092c44706a1041e242851718cd02c61c28701024a02c206bc5670b8e09540838d5710e604b431e83a901ae09640249087004608dc841412d8b8e159c0838d57066635540628d1f02d611bc053879d1f0a1e7c27e825510e635746ac86d921f20f5484e41078ace031468f81070346353c01b8023210e055c263812d0c3e120c1ca8d59261e1e5c40f8641234a21146a9870907ce111c26d439584aa0fe406b84610de904b61dc8d550ace031468f816b020e068c6a78037014a1e5c01191a504fe354a083c567018a347c26382550b8e088c841843b210e2d7c083802d08860ee40968d55212e0e546a8444382ae088c17a8567018a347c263861f02f6120c080804b009a353c6a881c70f2e1ec40938fc1046e00949668d590852491a21dc56700de354c0289083018a347c9e482371a9e356401b9395261d0e562b3819d1ab60e546a9843580de46921cacbc5179206be00390e2833b0e540d780b503390e564788d50835f0cdc6ae8443033b4e6c6ac40b58ace031468f819d016a35520cec19d1aa2159c1fc81af1aba0aae28d905a835f06746a88567018a347c6ab83ed0e1605ac31885b30ace0fe45e58bc70ab20f046a792490f3e13f442085db0c0a14bc2b2839119da10ec21a90a9055506762b380c51a3e05ac04d86311aae0fb42d98379007202d419d8ff51aaa1e7c3cb86d309fa21045d487eb2396187c23a8d4f033a3574a3a81ae833b146c63340b59aae0fb42d9809b016a35440ce810e816b355c318816b08ee0fb404d80b50fda14bc9bb40b586f6354c1da8567016a01341ca857d12d111be09c87910289110e2b393330db205140e04425846a4b821f7c56707f2104c6ad86330e522f2c5e384c70a3a07ac6a9863f07fd07ae263839b088e08140f543cd87f207f21ded3751f0e4eba1d6d09b02a90e96a8c8cae873b0fe41fa85030a2211a2150c6332a2d011e1f380468467100c2d041c9808635fa0b8c23f074903b611480ec82cf3f744029401102e0e2a0adc50b0a2a112a0a6c139261903b60b3885a80e30284032c04500bd0186288804280bf0184076805f00e2150202fc14d0c1e017c2da8059242220343ca91a30cad017e03080ed00be11141dd83f300e2150411984d500ca1e8c29e4071979a018200ac0350a220052032c14d0c1e00d4217850f00ca209a02fc3bb07e6017c2a6814d0c1e07242718061054214b49dd83ad0a820084038803502b614f431786d90466135421792110a1e08e440588091066089427e8f8508fa176425685d50a5e04e4804907102e207620add3bb0a82056c26a8233829a183c1bc81c909c6017c2a685b300c24844401942b1f6a17520adc64b07e60eec301413f9f1e45e40e285ae80bf018402f80ed8ab213d203fc4a7105e417202fc23300fe146426a85010cae0534307805f0b6a0eec346407f873a07240a6823300c20a84296804b00fe453409f80ad1eca1a249e782b1055e083422180ed01e20cbc3a1413f8392138c0a6860f0a7a1b6432083bd027d01fe0e484e3029a183c29e86d90c820ef403f813f8c6a2dca03fc39d029a08cc28084f50392138c307853d0db2195c0ad85b50c8210bc1de80ad079a150401a811524220164419880d08fa1e542ea807f027e46b21e6c39d09ea0724271814d0c1e14f4320842f077a018410785af0aae18d42218b54877b1034119439d8ab20182119c1c9046613d41ce929d07ee138c0a6860f0a7a1b6432b85130ddd0e7611984f50786032a119c2330a82195c0e484e3029a183c32083c70a221a641adc63516c908ce0a6860f0cae08cc56c85b4846700d432b83f7029a183c1dd86990a2600520e5c693013907261ad854d00c2072431e81a3046634241668315079907261ad854d07ee0184150852d039208cc684834f067a3dc418a831b0e02072c2a5932b084a107407941c98b7618f492881c90bdd0d6e2fc835b00c10df6207841116cd0d465ae840d17110b7631e923e829b0d440308499029a15341fb82dd03ee0a8429683c9069e42a42ab885286a3012c03042ddaa7e15041e38061041e12640a6854d24c61904a2b82dd0a7a138c31a8ac480cb045432b406186a213d41ce854122e2138c1e08fdb0a5e01841be8313270e10a426a80650a9a053423b85b5088e0f9c1bd83ef045218c43f685051312192c29e439d86fa1354032854d00c216d422383ef00b2) (ReplayFast.packedGroup 6 0x35a01dc647008a017c6928bb517620fe406b87751a4e14440968d2908ee10ec9ce8053085e001c01d90e10da60004ac984a4887704b43ba864727360114692843b00a5118e3ef93870ec504b6022877500be035c5d98bb70c8e08cc096840d0a3234bc1b784631a5a18cc247868f1e8a11bc166825f033a249ca9582eb0b7a16a49118376891f191c597446f8d1e3d149b7825e88c7011402f82331a4e035c5d98bb70c8e16ec1c2834b033a34744558fbf027a112e1928137148504b6022805f0466035c3ba8d270a220fe45d98bb70c8e4e74029842f025a34b42dd83a9070a0d2c0ce80b71a3a3efc09e813714ad04b602287751a4e017c1fc939d00a610bc9268647025907ae38581ea8887011409c813d0f22347221dc0451a4e34a428e86fb0075105623a8bae87df18f442282550c7608dc86c80492106008c84343d5a81248421dacda70a2222da1cac40d09cd055688881548707561ca5a805e829700e4018814a86d712141fa9005212a106c8f4434d845651ec7fa4339806a447a194c1ff10550c3ea429058861b1a2438342ab84aa171c4228fab1ff9096e225830d04b63c741558f33061e37d401890590f363f8c7b08ec2861f0314225430d818e361a12dc44b018e361c0628df504b63ca49c88f0905563ccc82c879f09fa0eec99a92e107fe3cd48e58eeb0613012c3d742ab889603146fa8ec31a1a343c0638d87022a020c1418eea84b7112c03791a50896031c6c380c51bea3b0c919879f02823cd41848eeb04b6452c15543099e6a112c0638d87018a37d476192330f3e13f411383091e663d748e5852f061d0c262258ec3018a37d42e08bd708ea0c24186830f9e120134a89430d8c8e40ac2f785010da60daa184c44b1d8603146fa80c71b0e14bc168c1151739096e27e844b018a37d4799822b04b50aae43e8f0884b3484440687a120b107e69e48d20839b0b641a5848f217d06ce0d98d1d018a170a0d9c339039a014c939879d0f8206cc2e183f910f610a40fc8d45289e3534986811304b235243c2938f1a8109662e183f9289e35345df8217249a191c6a585170c6623cc6a341f9839a10bc02941b3839a014c2e181b31a8a031468e842f067221ea0d9c1cd00a6170c0d98d49018a10342078d1d067221ec1158429257a35341b786350a2a2cf452f832315f906ce2e181b3039a014c323840d02431c1409041cd8782170c0628d1d039a35340fc8feb1a8a1474a2a95490c8e35220fcc1f92b0235120fcc5c3018a34740e68d4d28aa4e6c6a441cd8ab2170c1fc8d41039a35141e0905b066e03142808c491a3a089c9c292f6839b170c1fc82aa8367031468e40bb876a15448a840618bde1a4c0e6405381ae052c0308d7109220ea45ea8bd100a6124c05d405380c235c4248814b2b0e348c0d98d6b075216ec0298d6d1a86057c367883b012e0d0c6b441b384b2052e24880c501ae35bc691822b00a635b40a58d43036601846b8849107f22f545e8815f027607e40a9928f0f2e1e7440f87c1265235cc37e851b257a13041f083e30a160d0c38b8a1f1ad205ec1848f3883f335ac69180531ada141c0a58d430276057c24181b300c235c4248884527921c246af803701521e5c40f84d907ce1fd46b4414b8366014c6b680611ae212442e38255108a052c9e483b905fe1c246918d5f1ad62224111847702ae008c06b850726be1e5c40f91a509ae111c6b441b380c219046b8405380c235c40298491036635bc0628d2301ae01846b894551ae6190c9c641b380c235c42dd834b17aa2f4405dc5bb046e126a030c38300862f4c5e7849117aa2f4406280d71a4605041688061017635bc31881c128aa08ac36d86d71ae64dd43cf84fd1eba07e457e822f1abe14cc0d941f98922035c0628d230706010c05d8d6f04564dd43cb94551ae618c4168809b028214640fc8d6d05ef470c0a388d4836708bc3698a5f06460ca418b8b3d0efe2c8c59386b30d6206cc17b8acf0fe6084c67781e3103a105483c40bb817611846b940bb8922035c0628d230706010c18693750f3a1f043cf87d700c205041fc86330cf2008c05d90a2861b0b4424880c51a46035c1c18043044e357c2e08461265a41dc1668d7303f20c3c319868480c3035c1c1806085a3192c208840f0706010c24880c51a46035c0a085f907f22f545e88d7328aa0dbc2898d6f0b8208dc16c82d1061a35b42d08721072a2b9c1138d5f069a49c21cacd7306ee0bac3b08327149d0c3624880d70706010c0628d231ae651546b782370b82144c1b78411028217e41fc84c70e1607f45328b4316060c3411390771abd0e0e2488383018a348a1c1c2591ade16cc06b8c6b1a864a3c3cb8383235235b21c1c0d704b235bc6358d43027607043698a2e84b312441fc8bd507a507e612c8d23082207e212cc0c5092107e66a1850101ae07e402185170a3635b46b983ed26521c2c2b441f99a86035c09d850109220fe423e81f91ada14646b9863306de51546b785c105b21374199825928723ebc3de86d30f320b343fb8d5e86672cec52d8323064e344212cc1130932140422e906325ea08946888327016e52920fcc13b0a020fb40af86cf0f7a20ec81191b927ca21c20cec34b15f1041eaa48106825b1184096403b976a2ec400390e100760b34690412d81ae144469786330d0a)) (q (ReplayFast.packedGroup 6 0x1c214811f012a1f845ee80f8812b001c08f842901c2035c1fb8429000e047c00d84670fc215dc1cc8573012a0cca0b0c007023e10a4070411f80760894115862b201e089c6b24107803600ec6c187e11af9011e31a922a8057006c01d8d830c16362a003c01b008a00ac003805300be2ecc0238d2f01f30fe484b8255083a21e40b0801d03bd011e022803b1a5600ac693801b1a52017c2148e53105a09fc2678d2480570d4c003c04500be0fe400d8d2917662edc01d8d2b06f2001c31686351a5e0004693851b099e035c69293870a160f9c223843f086e411404280af1a3a12d48aa85cf1719001e02284290056349c07c86430003006c0228d290a0611dc5d88bb500be1fd44228d250e12001c8708001008d03e6022803b1a56006c02f8d2f01f214e46908641055503e6022801b1a5200ec695805f0f0207e2015c045003634a406b850b008a017c1fc801b1a522ecc5db8641099e34949c38447171212bc37485c5015d006e022801b0056349c5d9890081d3027c23e91dd094d00ae0d881d9008a006c02f82352666347401585110382129c418880703121464394810709320fd4325833714be014c07491ff164605f45c986b122f203e408f84f683b300ac28881c10362156a0e0c189085e0cdc02941b18312006c022805f046a18b4318938d1a59062611a8045003634bc36c802b06de14440c481b1081e1044595832716d106c60c48235008a006c69786d90c6a00ac1b781070d161034597832716e5062611a8045003634bc36c863500560dbc288810707ea00ec0c4868b14d6291c206833d0d1e3d149b792cb0ec506262078411149d047e0ab91f6819f068c0368207049a07d200dc23504560114065801b0782014c95480cf021310a41a040cf8056006c1e08053255210a40c4823506761e743e0879f0fae429c2978785296a00ac1dd823507ea07245ee8be11ac219040d88d810a321c540678769021204147ce811f05d21df2084c715221a43ac27c858b20aa115a067c3c90042033c069810926622b2c0ec828d0ce506c6278930d004206c20c4c02b0272050435090950f2215da00dc3f50f46011406581c1003600ac320803d0c5a08d41fa94550392145c24284e9045a0b8c2d881890f3e1e7427e87d70f82177436991b1234e3f2c09c806f09e106260158235251e0d7c0d9401b838208d4015801b031221843d0928f250206ca0c4c3f5038200f424285170c8208b42748bf31b1a08d494d86d32362106c27d401b805619046c6823505fa07249ba81890f3e014c27e85591eba359c2978037173e0e4400d84290cc60a4423a94c10365070611a802b07ea104cabc8501063a07249ba879f09fa0ea46c68f5d0a5e06249bb8052831308d4015814103821b5c36d93750f3e13f47ae8bf117da21043eb84c7237a0e9c5d785311af206cc1e58479108e01bc0c4431d803e4cd41fa84132af20c741d78053257e1e7c3eb802b2af208d431a836f2552429c3c28af320c609e4214852f06d60c8c0fb8af6875f0ea45ee8be107e10ea611a945500550c7600f802b1b022fcc5f78d79237a0c721bec6351fe90dae11a802b1ace51546b0435f805608d419d937500a63e4c0e4431d87e2014a171c2b3057e0b0c1ef8488846b00ec11a8d7d05c600ec11a8d7d090a18ac1af802b0a2e0fd41be822d09d236246c5863306de01146958be520ae1ef4452904b06d604e443d842923621b4c28a8753261908d601d802b008a34ac11a803b17ce2f941fa831c86fb011401d8d2b00560cdc02985190c5652d46be92810d4221ec21492bc86bf00ec01580451a560d7c28b8d7d296a10621afc03b0056011469583f52ad6014ca5a853b1af90d4e21e80528667170c233804500be035c3508ab327221672171d58100a508d6a5a80528467103c909421786fa19320e2c14101ad041e022805f088600aa070d2a900a5016e0a0805b095102ee19e8f7e81630114065403b808a00ec1dd80e1038a02c4323803b0776041c1f9804501ae032c97083ff017655142b68053080e2f5c20a81c8838b00ec81583bb008a109406540b1807640ac1dd804500be4b8411a804500760eec02f83ff0ada191c815810707e61184058412d86a621fa030c3bb07fe15b497086471f1e07142e08060816301145d984070a3902be1fc82d8807700ec05780d70162145c0968bdd17b246f49cd8052825b191c057840d020e02c402280cb046604847df81238b820d2a090c2370f55041e16382b505820b1433286a5293a109c2a982128163011401d80af0196103420486470162146c08380530ffe154425b8122820f035c0909273020e1e745f18d870f82085c43d836f261a361422e863305c6081419941218a7e1a82083c0d7020e49cc3cd88070f2e207c01c80d706860e2c0d9842918f1041e0968d7881630ebc057c03b0c8e011406b80cb020e0fe41e08053016202bca5a835f1ae902be02280cb0c8e041c1e0805307f2035c1af81210b760e140d986a1230a14bc7b885ef026e0c9405783a906de0bf41d38d808753291417e80af8e2a02bc3be4121a37a0722058c647020e0f040298045019600ec09080b0825b182c29f81b281630f0402980d7016252d46ba40b18782014c06b8647025a07245f08bdd1af616ec1d4850b2382351424a84931f7e02c42f7412da37a) (q (ReplayFast.packedGroup 6 0x10a42d485ab0822192c7b2914d06ee2e448d8817702b6062c1018b1e8077026c0209347056200ec216816b078e082495492bf08521e5c3cd8807066a14bc2d485ab0c821044323864b1eca12e40e18612809f12fc8da84c480770e1c01d849e808307a40f68067078e013c020808b00760d8c7fd408b86260104027803a8113052c265403b819200ec02f4041809e15d40f681f103d202241e382c300ee01c4020957908aa022a020c08d062607b40f881e90112013c2ba85850afa10b425c81ef0081023603b81ed03e207a40448071009e15d4214808d0afa4c5c05a414b82e2113a05ac6470c5a032402f842d0972184c2ae841102d600e405a408d858615d47e5807703da07c40f4808900e2013c1e39579011711a421684b9088e05245ae404f80ce0f1c0f4804f03da00fc33e404f83d20f1c03380c900be15d40f681f101120c4c045808d009e10c424b83e90296345c064805f0282117c2238297007e1d7404c81130529052e0f881ed2146034a027c08b0192017c2ba804e81a71274a2a8618811b022c18980c900be15d4323864b009e0c1ca2a849c811707a403385750ade07b40f8808905720b1403b8071011602340a5841101b6050c26280d30de5052e03381ed01160a5c03b81f103d2022403883c70296104c06d886882970f1c03b81ed03e207a404480712af2032402f8575057a0ac4280851b06ee052c2f884cb2382174a0a5c0770292226c83180e584c62b1206ec07700e255e4218849708be12740a481ea811707a41e382bd05620ae4162808a80e3010c259404f8a2207b403391bd074e0a5c2df4041878e0fa498b855d03d207b403385af0c5a191c30980710b664fcc02f83e5013605ac020809903aa104407280dd28b6490c027411f8b660d32087c55f066e1572083c141032503a612381fb04e5035e3f0842901c1021e113856a80a714041ce924c807723c42ae4025a616000200dc6cd20f1003e29c85e0800300040584007a8aa141c0af928f0fc21b3c90382490f2e20ec3d8800f14621c3422e84d68003001c022802501ae2edc5d98d27003604e40438d2101c2014c022803b1a5610bc11f8d2d0c820002043c1a3045e4f4c14f804b041a081c07780ff26d9006e022803b01ae34ac0128d27003634a40438d2d0b6618c41f680e9003601146948d270a06001c2ac805306f210bc914897b12ea192c28e40e9800e041c00d80451a520fb401d8d2b0c6211dc6908229240614e404f88351a3a34bc0a3864b11a5021e21a80d7008a09540128d27003634a45d98bb71a4a09fc41693b7010e014a06bc02501ae03a4029811f0456043c6b085390d0e009408781c904aa171c00381391f820bfc0b0410f8076043c06b811f045603a4029803b0296006c054879d1f0a05a49db8d6282d3035c074866f00a505860689157111252ec00e950302da05a208fd2710a5e4f2408f80e9230a014a08fc025038a072206bc03b004a35f400380d7020f038402940d7803600ec6c18477175e035a074c00701c301341e083928057420c18c9156804b001c066815318d64e2402983f90036011406b81b3013e00ac0708bb71a5234bc241815f0a1a18d40748107023e130ca5e848702c24e3c9668d2105464acc0128255284a34b20b0c01b1e76531c36f92e0823f011400d8d2917662edc258834f209634b423d83ed24063482083c0d718d606cc00380cd01c2006c0228d291a5e14345db836f02be054c2629239097e1c0c95985f5259a531c96e8f63152103a600d80451a5234941f3805306f2111c1a19155107616cc4028d2d1f0607e2070d38900a6001c06680d718d606cc0158153027603a4070801b230a1e140be40e981ae06cc09d938900a600ac1fc801b00de03a46c3822b251e1e7c3ce87d70f8213c2074c0d7036604ec9c480530036182c0d083ed0a523632070c50b2382182c6bc402b807601140158d2a819b146c95e40b5a1a2200c04d823924121b4ca4d4007807603a405a8053000e0384214887b18d61a82003c03b016a01140038d2d003634a41f680e1007634ac2d9805f07f22ecc5db850b01d2014c1bc81071a4a111c8aa843f086e033468e4107808a10a401d8d2b000e34b40748053047e34841bc801b1a52142c1f685b300be038421b810707764b82083c04b003601146948bb3176e017c222828108a245547f782b3278903a621e80e1800e10a400d80450392038402980e9176e2ecc69480d70a0e047c41684a7020d047e074804501c2014c0038d2d0852072401d8d2b01ae006c6948bb3176e003c87881079a3a0c0c1f840e981d208ac00381c901ae006c214866308ea4d9c62440e981ae038402984290076041c11385591ac9038600381c90852006c01d804501c236246c28d2d04561f8405a40e1800e072401d804501c234ac087801b007603846c18007039201146958039085221c2070c5b3085208fc00381c9007601140708d21016a006c0228d2907da0de428380e9023d03860b08429047e001c0e4801b04560384a68817da7ee358a0b0c007039210a411f804501ae050409e8d21023f3ed468e410f828202d2070c47707da16cc04d83790072043c8e183d70f42200c05485d7071d001e0b0843d000d025615a82c504265272003c161012a006cab5851d000e2f8c07c40078036058406b956b0a3a) (ReplayFast.packedGroup 6 0x16ec3238f5305b2124c24a81b91f7e089495686d307790146021803b088e0f9c00380b100060e5c28085bb07ee4e6c1d58051102220ec33f82d90aca11d4aaf871e8087001c0588003078e4e6c01d958700be515c1dc80430aba12742ef834329ea4ca2021c0b1078e000ca2b84c7000e0fdc323803b00a2185440886808007001c323906d016201dc0388003078e001c9cd803b0736561c02f80431fce46f40454043816201dc0388003078e00fc003864700760e6c0218553041e23442d4914d0349010e003958700be010c34d83e480870e0c003400381620f1c00386472736561c02f86690be6000c22f855d07ea55e4abb83ab0a02170431b88b505b2021c0ce84750085000e003939b0162000c1e380770c8e00ec1cd855d00ca01c405a812908120372032c00727361574ac3805f0c8e05040328087077a1b4c039c5c1140101963d9800680a3001cac3805f0f32201495f8335044a14bc7b840438da6016a01dc0072b0e017c01d80430b0e10b40a080b1078e014c13483a7175a11d40c34043800e561c815804301964d1c2b6800707763f9c9dd9545007e0fcc81686470b822f5c2108f3b0f6a04b2021c03b000e14740d480b080771dd4003c03b2712019401d800706fe0bcc314804308b6014403883f700e6161c2ac83f1093e0f449248797103e0d0c1a784950c4901ce00380510002498c03840698456023a028c0770161010e0588007093e019431482f306fe0c04306803b00ee0f0c1898071008654cc21c844109fe0c4428a863506de1894115928f02761e7c3ce87d70f8209e413a8199261a07740ac815d022e029a01dc0650076186402880a1019619a42f985490aba0f1c2b592490f3a1f04034849707721824a2b85df08be4ca424e40698ad649243cb855d0be616cc63589010bbe46a422f403b81620144084803b078e0ee4032807328ae19049318069257e1e5c40f8089011a01d4227863504b5023630986350abd022629186350c9d01d61a1808c80d3515c1dc83f7082601a423485b704b60dbc09d8af320c60c8c528406987ee104c2809457077205e4034807502be04ec0a98a2080eb498c1028125085901a60a59263088e08141a8403b821202c4028806500ea036c08783c700760fec25c84cb097a05b431a811080770f1c08780db00ea01dc03280070292044401d86130a460ec4305844e807701d406d810f078e0194039803b0112453403480990422547404992cc813300fc9df93bd0132120437f80ea80d300fc9dd8069268e21dc2c686b50482196c79d40898112024c95f85af0f3e14bca1340898b6601dc00381490ec6118c3ef84291032218c167808916ea1c2c1ee4111a1a614941df8fd10846547408d87de821f036c03a8065078e043c1fd84b9097a056c1ad410f88260f6c03b8039000e0524094810e81b701d403b806500e600e4003851b155613341e383db257e1e5c40f8c6b01b602d40a4810f823e184a06dc4b90be2174c1a184ca8193036c1b184be80eb0194039864b007e01d49dd93470b1209042088abf1e76121c9e6407588220f1c01e809b257e1e7c3cb84fd01924aa4087842908ea122c30b807502f204442238b5906aa2a5a088c44f2412132a064c5790191043e954842927990426028806500e6034e08492a88193186c2f891cb0a920f62039c225045605dc4e086750a91014605880070c520eac03b83c700e20324320926300be161c115849f06764aa43c290a70f2e1e6c3ce842907a214bc40788250f82083c2d785a90d5a159433f845b00a2117422c8073233e27c428c914c80e701dc038803f023a54cc27f94a1229a4c3409c946880a3083c1e3803f0746014404c81130bd611c2033c1ff07a9001e032800700ce01cc115945b0ab901ce003861280cf001c3098c5d000e0c4c98b8429088214bc03986d90a1e05ac883885d1f0a019c2564073870e001c08784690a0611a423b816b0626110421492f500cf0c7c0a240078142032c08894b50282026c033861901a615ac0439455006e1fdc3cf87970f3a13f47c28169029a0f1c325816108be11dc9d7800700e6174417b85de829b14440a08561029a1b4c24b864300e6117c38a85190ef62bec1918a5c80e7125c16a85fb0282126423b800704de177c039843082d315ac3fb879f09fa00dc30c82d50bf614bc00b83c7029a058424b83fd08be09bc218406782220c4c98b84290882019c0bb8663063e05a2033c52f087210a4288814104564dd4331879f08ea13f484b814d00ce0a6c1ae823a822352d405885590c3208ac9ba879f09fa17cc3349271022214bc0a68496830f4d9c2df417d83ee044c29784291f9d05de11383ea82e316442c28cec82db12f424b860b0ba5039e0738187031a063c0c889c482d311f4291416187ea1e8c24e414d84563d720a5d2630b7d02d61e3851b0c9604a2053c7830f9e092a045c2e506c210b42ae81af08d1019e05392f50f3e11dc27e844f1eba132a020c13503c100ee02082b1078e082401d86470b5216b42a786b5289e146c127403b841200ec1e3804100ce0ac415c82c5011600fc04c8113016a089c2a483ea816b4afc954879b0f3a10a440387c1066a14bc2d485ab0822192c7b283b1029a1312045c22b01150236305842a8117082401d83c700820af415881db058601dc85392a90a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x403c0014129a47a000a092c8450005047e44480028187030c001406d80da000a035c06b0005046e20280028223093400140f984aa000a076c2510005018e031800281c305bc00140bf82ea000a05ec173000502e605c8002815302f40014095817e000a037c403000501361fc8002806701bc00140058006007c24c93770a8e0f041fc800500660ffc970857d0826147402680e126ca22fa019c003000a02a402293770aa2155400380010a5e0fe401980e1087202546fc8c27184a073407690451bf50256001801f0932001c01980e108724ddc2aa83f90aa2001404e801b000202a40ff80450ab20f0429780f9012a060460e9049039903e620893770b2a164401e801f01c2006c288854702221a9c388403380064ddc2aa83f9003e12642a88005013a006c2888007000202a40ff8033008a0f0428e88db2a9255ac2c8859503fa1c42002c003003e006c0038001015201149bb8551078214bc394833701f20ffc07084290a2204540ff803320c21e3c3c687930f8a203c4148473145a00140de8229001637c43118de281f3001c00081ff0236000c9bb85830782001c19b801b0002045400f84990a8e013407089cd2a9622e42bd950701f1046e00193770b0615fc1e08559000e192c04a833707f2416c394801b000204540ff85550a8e4b84aa2804d01c210e41f8838908462afc05d90490d9a40644e989d5015e272c10a86770d92272414e89d68153000c00f804526ee15442ac801b000e00046e68c050a2202a46e883371b96046c4fc8dcf0b660fb409881bf1b49046e02285591b96006c0038001022a371c07084290ca102a6001801f003615640228511000e000408a93770aa2373424c855507820fe4394836f0c6a1b6404e80a908221bba054c007141a10045a3401f808a15641e0801f01523fac6e440a98006007c02283c10036001c00093770a5e07fc054822901c24e2408a811f008e37bc32583371bd248146ef89f907fe4b846f68583157e046a08fc0330fa61f543e2934c8153007c02293770aa20f047f58dea803f01149bb85510ab2006c00380010a5e00c400f80e1271253ec7708cfb19fa07fc08a811d119a02a208ec79f26fa1e6a062cedb2af63b9a00fc00307821564003801f266a000482c879b1fc600c49bb801b0a5e4e2416880c19ec23b5a00fc00700024ddc29780690ab2006c9c482d11dc5006e1e08003003e001c000801b018a30049bb85590a8e155432093351b6a36e402c90f70f1a203c9cf84a11b79007e00180c5000e000400d8dc126ee14bc2ac85511b6a03b46df401b80364ddc2a885591d36007c8a48eb0803f006c0b5800307820fe49bb83ff0afa104c28092e10aa2328464f85550a8e03849c483b70852106c75c8ebf11b20514060401b800605ac01893770a5e4164034879f0f361f247f185590782006c6528ca71d3a07fc0dd90b3033e3acc02683ff25c20edc1c4401b80060f042ac90590f2e203c03b93350c82025400d8c811d2a4e7c00f8e988037000c1e0855900ee190404a933526ee151c82c879b1fc61e7c3e4816b006214bc1fc81ff037642cc0cf8c9104aa006c070401f803e0fc208dc63113a1045e84680028223000c1fc8110803710e4220801b21b5044611090da821f420c00141098dce04243a087350e9e2d3a084c1090e7a1d245d3410996961cbc5a640fb800602f49b440eb82d636da06fd0d51de503761f6870b0a1a4fea06dc76714a62a1453440d39b76431c6db40c79bc236a46dc815f018d033e04f81948197235c0568452818f031c6d44075898e36dc0af850700e9031e6dc8ddf23ee374a05ac0fb000502c615991aa814f1dc40538b7b0e662dda053c72d0e7e2de204cc71d0e4e02643a48741168902663938b470e9e2e82047c7130ead023628a85091d6d022e08a8eb081133a9c7828ef72af63762043c1150a2a147450140759bae538c6e940718062051488880a880cb0dcc7f8405f898e1264a97805080b71c1432382cc80a300ec022805102d63004480405180a20eec0698003000e000401a84e90b62100c2428517200a37046df8c011b7218c40b393f3221e01641f488111b6a14bc97683a1088a159491e822d019e05d40b9864b280e46da028c0030a2e552401e89008077000c01d8043090a150a021c0030086150c2e380c70002025c75793c9227a3a62021c003018a36f201dc003007603146dd403b800600ec02180c70001010e0018eb91eea071c1158e970f36429c9548fe30a5e10a414f8043086a3ab2021d13b25ae4b0201dc16b000e0004a55852f026e001c000816b295614bc7b88fff047a3a5a003c0c70007001cac3805f0162000c021803b04f611a40b5860928b6127a01dc043000e000c9cd803b2b0e017c02883b9070a117c8de845a80a3010c00380b100060f1c2dd86472b0e017c028805b00ca116c31280df027613fc8c2836f0a5e3dc422585ee80cb014402d8007000616ec32395871b46017a02dc043000e000c9cd958707560a9422f40518086001c0588003072e14042dd8647273600ecac3805f237a17cc22f85df08fa18e4043805b0da617bc2a2854f08c9010e2638007273600ec1cd958700be014404591bd0086177c3ae83430d9e20ea021c0072736014401d958700be02c400184c70736022c8de85f302820e5c021851d07ee) (ReplayFast.packedGroup 6 0x2461448287181233146328f6102761e3c3cc91692961010601e8211000206840b68045000a010404885a30b2e0eec0d9818f0426087a0c7c22502a6063a10fccd1181255ec6624213806a084c60c91b31819084e01a8115257e020c3cd8fe31ec20e920d9cc89193a300464883e7033b05ac0ce418f8dfa107a048c005007a08440008045034201043358289050e1bf40c7809080830ab415d88a1007a19ac32e82b70ce21c8c35a837709da084c654825b184a4b0c08a850b0852280c4f2826d255100060d0803d0422146c15b8517055a0aec1bb865d0d6a0a14145804d036632a402084bb096e00020d9c0050422146c15b85170cd61c8c1098035055a0aec45083770cba1ad4aa281150366096c8d98cf7081a056a0d9c40d0365084e15682bb11420adc1bb865d0d6a00f46448cdf022a0dbc4f589e70e6627a2108c0052a52084409c80450342084c110821f045a30246658c89006221c44828cd106de146466f422d855a0aec450887b13da0454600421f84260684022821102720014a94821f10f60ab415d88a12a52332c644811510b1088610982ad03420aec4508045042204e40029529081a087c43d8c89044208b210fc2ad0576228410f8c01045b04544fd4213834201140028213077608b401e816c845b001402281a104260ab415c82bb11420a2ca94828501e2012c01f803d0cba10340ad95450a321ad4a86945884270ab415d88a1051654a414280f10096084c2178c0919124c2c6624221843e21ec66585111911087e60985111801084e6098cb302fe325a108c0052a520ab415d82850516000607780f311420002107c63520c9083674a8e931d2e431c74c4201867a0c320cdcebf218e3ac2095c47d027a04aa082c10501f70bc44504015809a0052040c0812166022a063c0c7297103968598ea081a3226c06880e5165d03461328267156d031e2f387510e8a2cca03fc40f081a13b202bcaed15d61cd4573405580aa015c03ac3bb02b5015602a81a1022a001403a8007242220343ca92c11f6a031a03ac20d034204540028dd700ea374c0de86510852084202bc055041a068408a800500ae536c30b91c7270e01fc20689fb085e01d410881bc80ff01540d08115000a27b4217949f037a01d202bc0550342001402683bb002a01d405181bc80ab068410680051baa304460a8de9006a46cc6ef81af1bda0eec0ad844500aa028c6d54055822a057ca25883d10863f8c41287c3234641843f18471033632ec02a8057040210cc1b4888680eb00146eb8dd5034201fc6d3807501f606bc1f68dda80ff01fc21480051bae37540d08115042206bc6ed80d107da083a108cdd71ba648145718dc4841f0eec0a5815b02ae111414a40fb822a001403a815f07760a54222815a81a302a49ef407f800a375c6ea820d0342045402686511ba600cc87e807f106e369c3e180d1032e055c0a380fb01850836288850b1bd108262d5840f0b4d05ee17488a0825748040d0410d834608bc054810d04364c5409582fb089205ea103c3bb02ce01de11781a3118100fe03b8212800300fc000406380c60002065c06f019508162519450827f19b409f412d8c8a04b2020c729008101fe281807e839f16cc0e74203809a524a0fcd3bf048907d6037848881b70a9c06d418385ae052a049c0930305025e1f1809683e31d5446140b7896a02da0f7c11b21e907ae026944e83bf013492641db80da07d20ecc11b0c4d0756037821e839b01bc80241c981f241d2099c0e1026507160a68cf8838700140a68cc683830a4c3478136821f043c185818e800f001c0008035008a01340339211101a1e547b08dc707760052097c225000e000402281c303820bfc0688147290202a409741c1838253ec03394171b49070e6df82291b690706a7d813d00ce36920dfcdbf047e36d20decda71b6e04f451941bb9bee376c7ba8dce83730afc05f8fcb1fd1028e17f814701464d9a0d9c9e313ee1cdc4fa41b1828e03ea0d7c3bb0289009600380248353170405741a5800e011400081a9034a00146e98ddf00ce36e20d4c005034a01146e98193009a001c0008f7507a6378a0d2c0830343001c000419d806a401c95487970f36203c7f1839e823b057427c40d78576554a00dc031044e006a02ec4850c2d011e0ce80d4803f41647c48046803704743fb4005a6ee15442ac83c10036001c000852f003e0014018814124621e5c3ce881f0f820454985851125ca2e7406b8cb91db63bbc02e815b066e3bb42228ee7289606fc73340d7800e00049bb852f000a007c00d8115173a00c4918879d0f820504972855900d2035c0d0805d1de20cdc77441a1800e00049bb852f000a007c00d8115173a00c4918879d0f820504972930b0ab23b7419b8ed881af0014115801f01ae006a001c3cd000501860308002815f02bc001419f89d2000a0cec3ef000500ae015800283330a0c001416382c6000a0cac8bb0005064e4678002825704ac00141918fca000a0c7d157000506362ff800283174f240014189851e000a0c3d0a1000505e6154800282ef421c00141759ca2000a0b9d175000505be293800282db55240014169a44a000a0b3c3ff0005058612b800282bb46dc001415ba5c2000a0acd44d000505361d980028297406400141499ebe000a0a2d335000504de9b680028263)) (q (ReplayFast.packedGroup 6 0x2d616182c505620af408880b48173104428d8001000a01343ba83e30b8e172405c82c50562524405d40b98b92171c2088001000a01343ba80b9056a033417780bb8fba441400b80bb297903362bd81f90ac616a205cc5c707c6104428d81a1007e5244122409788220534000804d012e147c25782d8812f059c2b68575000a06843ba92cd05320a8c01f85630405007e0d08003006a011400080050eea01dc08a801f0172140428d8411081a033406991b3012e056c0d788630376035c47a89f70e16559206bc00503421dd40498f3b020a5352066c1a10006011403b80350002035c2a440b98342000c02280b902da01dc08a801f019a23bc07b8001000a01343ba864103d607f45b585490376034c3858df91eea3742069c1a10eea37c47ba8dca819b145428581eb04b502e61dd801f0342011403b8115000600d40008775012e3d848d9878f183620142a4810b1be1025e0c9854901a5022637a8fab023d007e00080aa800700040558003000a01146eb801f18d6369a00fc0450006068403b850b000a007c6ed811502be120c8fc8dd3291a377465d94f501b9007e0d08045000601dc00285c701aa0ee40cf84751b4e375c0af850b23f2025c6e94003800202ac0018089034200143ba80b91e0a08ac00f81f703fe4f4c76740b9800602240d08031000a1dd405c80cd20b217f2066c003011200140d087750f3e1e743eb87c1022a55ec65d815721a639c4735822b0b72090c0a540b9827651fc994400381121ca40228005009a06843ba80eb1d4e401c3cf879709fa31ac30f800301723aa42d994630da6138475281fd0a121c2c4cf942a8173011400280eb0342401c3cb880f0b8e03540cf8ea5273e025c7504003901e1dd40028ea70e52068428b84111d4a4e7c750800301f2171c0c14003800a3a9431a87291d52000c2d9870b136a50aa044c045000a02240758001017202ac75240b9834200148038797101e3aac9cf948d1d4102260228001000a06843ba80ab01720c1c78680890a363d3a05cc001015606840188005009a08ac80387970f361e743d88fe30f8231ac08081450a361bf406683e10982147c09481ab08ea055c05480b9041602c41b18223266e00fc17a81271cde0454285817c824f04ec093417d939e500c4ee41459cea417c12d4129834200c411590070f363f8c080879d0f8231ac00080ab000a013421f851f05b212bc9599531022a04a40b780f90316052c0a2416f9ce6417c78341298456401c3cf87d7000a013403486310a5e49c40948033028b0694765412981860d8c121902501cd03269e390d301720134042848b0002068407b80c90a560f8206bc045034219840c980d72366306a080cf61038503de16382b51141035e00084850a2e073429a40d3834a371a067c1011141017e208805f04660dc455040918212096a03ec6b5007e07e203bc005005e36da021c1a10142004c0e38797101e010c038cebb1d6e06bc030d39f1d59010e0d080a10026071c3cd8fe30f2e05ac3c2851b00e242cc0fd806100863b02030c80f214e4aa4341809b06f201841f3927726221fac20b81ce80e307ac1dd8eb303163a52030d2a90852120c9e3861e80b700bc0b5805a80bf017c54b84c91531017e268837116b1016e954802e807b4afca2d87971e4e507c78a403b86360cbc10d402f805e36fc01d8c03009a0f4a017c0131b7a00446dc800501a600bc6e080111b724fcc6da85b3002636f41f38059088e033c19c861f0852012c892402f802236e40178dbf23ea062c6da403b802636f4002801101a636e2017c0111b72004c31e85bb1b7a0f9c02c863901f236d40ec90f70aca444a008cc0300260004002804d002206a41dd864702ce056c31b85750ada10846da840703fe36ec2288061085e0acc01f8ac0802306bc6df80131b7a0de46e083ed0c6216cc1dd81670aca00bc6da81ff252603dc42b80111042470c3028dbb0e1607ac6e1402f8776059c0ad83090027131c01a802f0a2e004c0e3816b0f3e1e5c3cd87d7101e3f8c02092a9295610a4297803d1d5a42d401d8eba807b145c28c8ebd02d610342088501009a00cc0b3815b072a139426e80c3015e090c30e8ebb0c660a840eb8b7504e609d474b81f70e622bdc1978b72802700bc20685190a2e10442808dbb295a370c21792110c3e2024406847d10523e143ca84a500261b4c6df803d02b636e47b482cd1b6900f6280844509ca11b435680a6805f00bc02d8db90776051481581671b8200f42178077037d016ea56861f005e00d402c805f00b636d436e952f1b75016e323858100b60b346e18dbb0da6143c23e8aae80bf52b430f802f1b7e3dd46da803d00be062c6e0405f88fa3dd46da8059013e00d4904878d100601f4960838b02fa0e32028c1f70226501201ec4c700a236ea017d4ad005e103c01e4041a222071a01ec16b00be071c3cf84fd0c82077c01e81670afa01c475d8eb9239649c474b403d8c8205ac02f81c70f363f8c3cb880f006a4aa42178ebb216a3ab2017c16d02d64aa402f81c70f363f8c3cb880f098e00d4217803b1d7642d41dd8eac8003001410880410002017c6444001808205bc1088485007a00040d0816d008a00141dd80d7025202a405c833f005e02440c7804b2a5e30147ba8c1c831f00bc08a905701061e3c7b0804b195d) (q (ReplayFast.packedGroup 6 0x15a014c003008a001400b86d300ee05ac10c837d14b1007e39482e7052600fc0d040178e52007c0218293002e0b9c34782610342023c01f401f80e6011400f81a1000a02140148dd9006a005c0fb80491bc60164a54402980b60dbc014408580b60dbc00f851301f901ce00f81a11216016e0d08049008a001400b81f700ee05ac803879b1fc6039400f81a1008a016a00fc00303420124022801703ee007c03b816b22763ab2024c04d002e1ca40198073009206bc040c1fd0292022a039c58d0b46059a00fc01706de01cc00f85a3000606841b780730052011400280c7165e083c3198f2b012e089409894fa80e7005c208840f16562ccc3a0859f166100a632381a1009a005c394801f05de16642fb82dd047a00fc15e85a301160234597401f813210348318b330e7e2cc200bc1a10006007c01480490e52005c28e840d0822137c0ea80d52ab2034200bc01f005201243948099009a00142078089116a556c039808b23ca0afc1578195029240dc45080210032008c0a181f3044606e41e285ab08a61da400b40738e520134044840f008a18f416d834500ba0dbc0814049821210440f04029809200a40398081081a0d2424684f90e521a3c1dd8452810301cc040801f014d01ce3948359009a00a403940818052103c208801f010202ac3b04081809a1ca41ac8073810a022a024c01f0e520244a09808100e60122048c029010901260148049010b05dc011810e8093000c3949413008a001400f80490c6a18cc7988ec51e1637dc795860b02823a340a380da80931ca4a09801f00920206208840f00ea1d82024c0030e52504c00f851d00ea1ce2014c029082200a4024801f081a029a024c0950e5213ac37a40298e523ee4174801f0102021404980910e520d5c04a80a90e8a1cbc3a08ba3009200a2054c0a908d62c741328ba081230d5c04a8729081e02ac0248090815702ac397874116f102ae5bb873516f5024e054809316d22c6c20782651729024e05480931632099410b40938e561cfc04982330e71024e39f869d0e523ee416f82e9010a0b2c1ab8095015201240488b23162e09f412e81dd15fa0c2c5938135068e4dec27987db231a2e22048c72907bd02160548085140e2774502825d0e561cfc4ec8a091f92280a042c357012a02a43948085141e1d2c39a8a0d142601241ef40858e8a1cbc3a08a0b13be28447e4825d13b502063948357003e024c0404029815e171c045401f8e5201340d0914d010a007c34782eb149a05eca8e94410185007e394801f010a02ac048802881573eac08f926c810b007c048804d0e52021437a8028810b0bac7dc401f81221ca4042801f016a00a60558028816b02fc39480938092035402687290115007e394809103420134049801f01161ca404280450342171c07c8345023e05dc0bc802305e2087418b823701ce017200fc72901220214014840f003d024e02682af01da547406180210032024a042c68f05d633fc0428fb90d6a13e40ca8764803f024400f40ab881e007a047c1a3045e04da044c08903f900a604780288123000c208840d009a1ca428e80b9010a02d405580910e8e1cec5bd40b9857a0abc07680bf032a1ad406181f90046094a05ac08b0b8e0e02058c18d0092030a055c029081a02445b9873116e9025e0018f131dfe37ac4468eb881270afc8a680fb01e1023e316871b011d007e0498b33003e2cd2049c09316d21cf45bd40938e6208c2048c40d20c60236599872d1669022e09a81d50e41021617583768107000ca7d8141027a36bc1148da481031d34388407d8006395a03ac50f0006023202dc42f00b501760018005002601dc10c861f1d4649740a88b0c809f00140098ea88097000c32a865f0e0d010e15a82c106ed00a6014808f0e921cf45d24029811e2d243978b46803f1cbc595400382a6000a004c005008a3762001c0090052007c00181a1045600b69fb94aa805300240d18001005200cc055804b005a0a0403a40298342002400f877500521e3ca0a808080530024001801f034200d43cc880500524afa004c003003e06843ba804f07760024021913d0116020a021c009009e0eec00f800103421dd474d80ab018900260d0804f081e103400f8003009a126411590070f0a4aa43cf842909fa425426286d32536002463f8c831d3a010c05d4009809e103400f800303420eec11592a9085212fc2459095200e1e6c7f18785006a468c7b080091db24be4731404f80fa0004002804d010a425425f848b016a0244027807d02da017c0b8805c80bf15b40b3405d80be021403e84bf00ba2122048c1a10eea0ad401f84aa810b007c0018429255201f400f8001009a02ac042814d11d2059a042c1a10eea05ac11582270189017e0f5807d02da1904000804d034203dc06480ab03fa021404b80930a3e10fc0718abf05b24acc25a80ff02f6017c0484093834201f406480010156024c04bc0b1019d024e0d08001015601f425f84871e76056c26286d302da19040f5804d03fa044c001801f006a1dd4041805f1d32031412d8ee9045616cc1be40858c022b34262407d800201340d085170a36104405d80970126035c0ad80b9010a02d403e82f10489025e02685170a36104405d80010342025c05c82d9010a12bc05a807d05a603ba05dc089024901f601f807d0489) (ReplayFast.packedGroup 6 0x7600181a102d64afc3cb880f0142004c00e804100e100760b592bf0f36201c3cf84fd0f2e02840098379013600742d98069253614dc29892110006003c64a8c991d6e0fb40da847f0fd50076007800300823af42308eb88033003c00284611d55005e001800500263a8a007c01724e2003a00bc0030032003c00b87290d22172c3834019801e005c3ac800f047a005c38086f10e5218e42a9804d0c8e3dac2de801903a21f7403f80810046397200cc14d0091003e00c800f0c82049200cc00f01f2005c007811b0e52006417080b1004600aa00cc003002e1ca401d80ad000201cc37286bf0e0e1a5401081f10032003c08d801f003a005c35d80ef1e960c8403680c28043005c394832706b2316200fc725003b0cbc18d81c880330014007801701aa02dc00f800f003a00a400b85ed0e0216ec19583250002006401081ef0272005c39480ef0642180403f85ae8043035409c811b002e1ca405892bb0c42079ca349522803304e4010801901e50076001801f002e00a419581390002003c39480ad00e600ac0928027003a00fa00fc003002e00a419587290272003c08d863d0396007a014c003001e046c00b8729007a18f401981cb0d2a00a201ec0030002003c00b8729007602b403981c9024a0c5437280288077011c00740338006046c00b87290c7a0272014c139003f51a4015400f8342000c39480330052003c28e81de801f000c00b80330e021bc4007801f0086011400280290e521034207804900ea00ec0ff820d06de015401e8b3d0d1e4ed4043403d800607fc319826b007a3b4a01dc40f081a005c56794a715aa4dbc3998ad08067000c0398729000a005caab804d003e003c04e8689041200cc03f83bb052615ea019c003001e007c01480570e52001400b95570096013404e8689041200cc03987290af60a4c02d4033806600ec02dc07501b100ee026803a80af000c3948005002e555c026809d0d12082403980ad05660ac42bd845102b5012e001804d002e1ca4206805c8053000c00f800f002e1ca40378005008600a4025955700ae0eec02d805d882208042d7405b8006001400b8729009602b4007801f008600a4aab805700fa0eec022818900ba0dbc001801700de1ca404e86950a2a2cac1938c5680af000c03982b100de005c394857b04020822025c00f003e010c000806f002e1bc409085ed0816178c24688aa809300041dd805b2055010e00b87290d521a94021804b00fe45da014c0170e523d9400b804906320cbc09983250002007c007807f00ce08dc0318117044616c40358411149600a41b7805680d701fc002945d002d019e024800100de008c0d3815d042a030a024c0030002001400f800f002e1ca402480672aae018c03580730106082201dc7290075020e00e8027028607b40ca82c880e7000c00b8729116101ae0c2801680cf012400b86f10e0200040918f788093000400f800f0092018c0d485c1091a126a031c0170e523d940018729000a005caab868f000201fc031800300de02f403580c30e520b0c00b811d013a11342d586591e81018e002801708225172024c0010e52070400180630092005c394806721760c32033c063000a005c024801f001e01fca2e80030e52005c20883cf00fe02b400088a100de27bc22984ef032a061a031c0030092000400f800f002e1ca41f186c1061a04dc0e0811703b6000c03f8005002e1ca4a2e85750822032a024c5c100020d2c24d403b9f722934061401f802e1ca435f91e52ab240dc00186a7002e1ca47db8fa5056e052400c80210d7e007c195832f007602b401fc6e501e500ee38085e5069619ca00fc729002e3e9415e8fb702921a9c15f82b7055e008c09b400f802e1ca40078fb71f4a052415e82af007e018a007c03b05da0bbc0fb801f001e1ca415a82ad00fe005c37887010c8e05b402d804900ce18cc12f4067808a001400b86d300ce3acc77c94f31bc9019e03f80450342019c03b836f165e02cc59a4067800a0684033930b1d51019e1d690b28093000c39482b5055a01fc00b86f10e02191c0b6805b008a00140d080491dc637b4780913d1e29016e001805f02b6312c33940498c8e01fc3198772801f000c022800503ee0124121805b29f6003c31982730fa61e647ee80671dfe4afc6f5406791ee005a007c003008a53ec00280170da63cac7718ded1e0218d4007405b808a068402d80670c6a01cc03b8f8d1d3901ce022800528aa376c6e785390301019e0d08ec51bee3bb41b79233044e219a02dc045000a18cc02d807306de09dc3e98799246637340338dd880e7011403b82a11d35016e0228005002e1b4c2d9805b00ee05ac10c837c80b7000c00280450c66005c369836f28aa09dc3e98fdd28c604bc41c40498006005c39480ad003e00ec177807f009a0bb415882b300921624276809d0cb215ec0ad8119029501260018729000a005caab80ad00fe059c2d2841111c100ee0d0801f007e078c0f481e500060b1415e82b9009a05cc02280050586005c3698729007601241128237063202b4aab907904461a242d8807f02ce109c2088a4b00b60dbc03b821900520df40708eb903360c1a02dc41100fe015e59a859b165501260018017057a0ae401d8045000a0b0c394817526820874a1795570b620c3403f84270822292c014836f0106)))) (q (q (ReplayFast.packedGroup 6 0x1ac3cf85750c621f5c0398051000200a200bc045001a011c03c800700da4164115879f077606bc02f87d702ce056c03385750c6201cc02880370003090c000814a801b001c006804500b654c4036400d8736005c0228019006a00347b04019800e3dd401a85cd00fa00f495f879b1fc6022200bc01700c601140094017808a005c1f38019033a00ba00cd193002f001c02287cb00d9001e00c80172b0e015400e808b242220343ca906103ee001c2a985928117118400f4055ab0e01da004c00920c5000e0018054800300040864005800600140de408980060302043c0091f5d021600081f4810700141da40818012241203fc005043101f600194fa80f3000c0ac4075800249a2039c00926d501c600490b080df000c75d406d800600146ea400f8006003c6f7406b801e000c7974067800600147804065800a3a92031c0031d6d0186002800f1d55017600780051df5016e00180051d45015e0028ea880a700146d34051801209d2026c00904f1012e0078eb48093001475040478006001477940438006377a020c00f00063c5a01fc0031d5900f60018dc88077000c7714039800a3a4a01bc00500063b32019c0031dad00c60028dc4805700140078ed48053000c0078ee4804f00146eb4025800a374a011c0051bb5007e002800f1bb900760078003008a11846f740178032005c00e801f001e00140018022803f007c007800303a5007e0078003022a0564323817f0c6e3b5c77283bb00be40ac7f3801f0a023b7cabe8e64803f00040d485c12282124c2a7812c803b055400c8017001e0024002890502d63a8475590070c921e7c3eb801d02ae052c121827103fe18dc749401d801e0024002890502d6401c3cb881f1d560eec0d78fe700a6056c7548ea5088a46ba00bc01726160004002801700b200648a28041191a06647494017800a000c1cd80a1003a3a8c00b81c72906007a00ec019001e0014001801d00471184781401d800a003c001800100623d843c788050f32028489e92bf071a0894297832d004e058c772401b8002113403280228033000c00e801b003246142979271004a21f475c40258012000c00c890502fe3b8200ec0030036006452c81390062007405292a90f3e1e6c21487c91fc62b8c07a8e9b02823b8200ec00314b202840a781411f6a53ea00dc0051d4e000c00280090032241477f4019808a006400280031bb201540174019800600140228dd9005e37aca56812b1b5d002e95f879b100e3f8c01892c122760e2c02894aa801300640d08009001600d493893d30a5e07dca04838c801b4fe43c7400b8012006400594b5000d002e00181a1001200d400c800b001a05fc76b80c12af61e3c76f8799295a4b8c732400d800606840048045001a006a005c00303420024022801b001600366e48f7508c237aa005c003029a0d9c0d080090032045400d864b00460eec0ad816d0a0205fc76f957d01463992004c0030032068408a8045003600141b680091baa007477e957b1de600942308003001e001476681ff1baa089c018809b1dfe49243cf87970f3613f43e48fe3035e01e4780800b001a4a6c0db81b5035900960018005001200640228dd50342007477e957b040e3bca00ec0030012001400c80451baa52b40a881a10062333c00d83670046037a004c003008a068400d800500320d9c288801d00aa302ca568da7037a027c23e80231ba601640128dc521ee1e3c3c690172a160c146ed920908c20022012c0030036011400c801d00aa146432583670342001460580231ba605b4a568da708fa027c0de8511022a00042c08dd9004a1bdca85882d106e48243e18ddb032e0f2438a846502ae43ba012c64b0a321dfc2cb9270803b00640d092330f3a3e143e0879f10821f5c08381572616070c0188511022a006c0008005009a0d9c3258025034a3b2c2c08ef7045600a477a8519295a39ac7e382910da61b6c102877b0d661c2438a871902e63be41218631003a01a2014c14110e2057c2148ae31cd5009600d864b00320684919879d0f821e7c42087d7020e055c98581c30a22000400283670046052c0d783bb0486059c0ad8565050211840128029036205ba014c003045618c403492ff04e614bc0fb81ff027e16bc76781051f9d009622292330f2e207c7828f0b2896028c73840238776059c2ba815b00be000422486ed0045006e001800f003200140228025003637740038dee8037000c0078019000a00941b4836d00523c0c6708cdd1daa0504113935f006e1e7c3cd87c91fc6068408a81ff00f2006c00592ef0d3e06da014c00f000652d4772817f0341009e0078003184e071467191bd1a0900963d98fb50032081c001800f008a001401080271e06009477d4027801e000c01c94b51e5a3c5c987879b1fc63d840d040218006003c0028ddd1bde04ac6d9401d81d216cc85b860704e60fa419440198342006402280768033003c0d0800506ce05ac00e8eab200e1e7c3cb84fd1082203c40f80210c960064750939f1a2e3a9200cc003001e00147558ea302b6059c2b281af0aea3aa400c8ea725361b4c0118ea50a060fb497f82430321008e32580010a32113417c402182d60684002801d200e1e6c7f180211d2607fc85983bb1d41008600e800502d60684803879b1fc60eec75094152165007e00180611d6d) (ReplayFast.packedGroup 4 0x21c3df86d31fc60c143bb90f706e60dd42c58b7d00620584042400f8c96003c0228015002e000c01740178012001c0008027004a008c23b85030c6216cc3b68997081a259a00ac0090002001c115808128b601240008081000e41643cb880f273e0192007c0450a32003c0b480150012001c82c87970456026c000808128b6013c30f8b21009100560048007000201dc0098053004a0014011809f08fa0dec1f480710b66208a009c009000200d4908812b101a4ea46d4400f888a003c0098445006a000428893ec8027003c004800700020034a5680250046020c1bd8bab07d216cc457400f8012001c009804f00ee0c3c02440098002001c00781af008a01dc82c822b0f36201c00a800904b2018200ac0012422015a008c02f003d003e0008081008a0eec0a68001001e005400f400d810200060008045000e005c0068019007e00440d7822b001201ba00cc001008a005c0068079000e173400c807d003606bc00780091eea00ea00dc045001a00cc0bf80428033081c0038045001a010c115802d002d003e1dd81670aea056c00d80028013001c2d986310776059c2ba815b0c96416403483310f3e14bc36987d7009a01440fb824302ca052c03a836506ae00243bd4001808a003403c80070082003c1dd805f035e4164115816702b6)) (q (ReplayFast.packedGroup 2 0x82002c005000e003c022864b0012000403b807f20b208ac3cb879b0f3a516c4078fe31f0a01249cf90b300b201940ff807b068a1464a9987150072187c0b086a30da60c143bb837306ea162c5be8084800b003c022864b0012000408a80810a22000c1a285192a661c54009802500a6001402c847d00e2) (q (ReplayFast.packedGroup 1 0x41643cd8fe300020174895802a8003001c00182590001002e002829f001a01840048007000608ac002800b009500360068003800a01140088003295a) (ReplayFast.packedGroup 0 0x1a1000e0024002800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33650 : (runProg 6 (evenMask 217) (s33650,get4 s33650 0) p33650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h80 h85 h94 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),Z5033,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1998 101),(R Z6042 u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2815,Z7059,Z2815,Z2815⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3859,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5211,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6294 u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2953 57),Z7385,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4296,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5492,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2435,Z6666,Z2435,Z2435⟩,⟨(R u94 Z3202 94),Z7757,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z778,Z4616,Z778,Z778⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5796,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2676 116),Z6873,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5069,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z6093,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,Z7089,Z2850,Z2850⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u94 Z1351 94),(R Z5276 u36 36),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2345,(R Z6340 u80 80),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7444 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z621,Z4380,Z621,Z621⟩,⟨(R u94 Z1539 94),(R Z5616 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2499 57),Z6717,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3259,Z7795,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z859 65),Z4672,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1788 u36 36),Z5869,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2692 116),Z6900,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1141 94),Z5115,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u74 Z2163 74),Z6145,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z7161,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u72 Z336 72),Z4136,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1389 91),(R Z5373 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u102 102),Z6400,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3136 121),(R Z7481 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z686,Z4492,Z686,Z686⟩,⟨(R u27 Z1558 27),Z5736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2565 u52 52),Z6765,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3276⟩,⟨⟨Z909,Z4910,Z909,Z909⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5967,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6944 u80 80),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1205 24),Z5175,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2230 44),Z6238,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2936 121),Z7310,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4212,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1422 91),Z5424,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z6567,Z2412,Z2412⟩,⟨(R Z3181 u30 30),Z7554,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z733,(R Z4564 u36 36),Z733,Z733⟩,⟨(R u91 Z1596 91),(R Z5766 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,Z6800,Z2587,Z2587⟩,Z3297⟩,⟨⟨(R u27 Z954 27),Z4984,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z6008,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2779 u38 38),Z7004,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1025 116),Z5041,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6062,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2829,Z7066,Z2829,Z2829⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5224,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6310 u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z7390,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4312,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1527 94),Z5533,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u44 Z2441 44),Z6681,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3211,Z7762,Z3211,Z3211⟩⟩,⟨⟨Z784,Z4633,Z784,Z784⟩,⟨(R (R Z1733 u36 36) u38 38),Z5819,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2680 116),Z6881,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),Z5081,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2117,Z6105,Z2117,Z2117⟩,⟨Z2856,Z7128,Z2856,Z2856⟩⟩,⟨⟨(R Z272 u38 38),Z4060,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1368 27),Z5294,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2353 u38 38),(R Z6346 u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7451 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z643,Z4416,Z643,Z643⟩,⟨(R u94 Z1543 94),(R Z5709 u36 36),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u121 Z2525 121),Z6726,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,Z7836,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z872 65),Z4688,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1811,Z5890,Z1811,Z1811⟩,⟨(R u116 Z2696 116),Z6923,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),Z5145,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2207,Z6149,Z2207,Z2207⟩,⟨(R u104 Z2899 104),Z7166,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4156,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1393 91),Z5383,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,Z6545,Z2388,Z2388⟩,⟨(R u121 Z3143 121),(R Z7488 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4516 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1565 27),Z5749,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),Z6776,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3280⟩,⟨⟨Z922,Z4937,Z922,Z922⟩,⟨(R u37 Z1878 37),(R Z5971 u80 80),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6953,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1212 24),Z5187,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2239 44),Z6258,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2940 121),Z7319,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4240,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1426 91),Z5460,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2416,Z6579,Z2416,Z2416⟩,⟨Z3186,Z7559,Z3186,Z3186⟩⟩,⟨⟨Z761,(R Z4575 u36 36),Z761,Z761⟩,⟨(R u24 Z1614 24),(R Z5772 u36 36),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2618 u52 52),Z6839,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3302⟩,⟨⟨(R u91 Z971 91),Z5009,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z6021,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2792,Z7022,Z2792,Z2792⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1035 116),Z5055,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6077,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2834,(R Z7073 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨(R (R Z1330 u10 10) u30 30),Z5261,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u101 Z2317 101),(R Z6314 u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),Z7397,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,(R Z4332 u36 36),Z560,Z560⟩,⟨(R u94 Z1531 94),(R Z5547 u36 36),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u44 Z2448 44),Z6701,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3239,Z7782,Z3239,Z3239⟩⟩,⟨⟨Z793,Z4648,Z793,Z793⟩,⟨(R Z1759 u102 102),Z5841,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2684 116),(R Z6886 u80 80),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1127 85),Z5090,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2129 44),(R Z6112 u80 80),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u24 Z2863 24),Z7135,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z321 u8 8),Z4092,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1380 91),(R Z5330 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,Z6377,Z2358,Z2358⟩,⟨(R u116 Z3089 116),(R Z7458 u80 80),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4444,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1547 94),(R Z5714 u36 36),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2547,Z6732,Z2547,Z2547⟩,⟨Z3268,Z7846,Z3268,Z3268⟩⟩,⟨⟨Z896,Z4712,Z896,Z896⟩,⟨Z1815,Z5953,Z1815,Z1815⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u85 Z1188 85),(R Z5153 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2219 u108 108),Z6164,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2923 57),(R Z7293 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4172,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1397 27),Z5400,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,⟨Z3155,Z7528,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z715 74),Z4532,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1572 27),(R Z5753 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2579 116),(R Z6783 u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3284⟩,⟨⟨Z931,Z4948,Z931,Z931⟩,⟨(R u37 Z1882 37),Z5990,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2764,Z6958,Z2764,Z2764⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5191,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6281,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z7359,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4264,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1430 91),(R Z5466 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z6593,Z2424,Z2424⟩,⟨(R u94 Z3193 94),Z7566,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z766,(R Z4588 u36 36),Z766,Z766⟩,⟨(R Z1629 u30 30),(R Z5783 u36 36),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2626 116),Z6846,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3308⟩,⟨⟨(R u91 Z980 91),(R Z5014 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z6027,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2802 u102 102),Z7028,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1073 85),Z5060,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2086,Z6082,Z2086,Z2086⟩,⟨Z2841,(R Z7080 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5270 u36 36),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2329,(R Z6327 u80 80),Z2329,Z2329⟩,⟨(R u121 Z2981 121),(R Z7406 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4356,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u94 Z1535 94),Z5569,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u104 Z2469 104),Z6710,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3247,Z7788,Z3247,Z3247⟩⟩,⟨⟨(R Z801 u8 8),Z4660,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1763 u102 102),Z5850,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2688 116),Z6895,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1131 85),Z5100,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u74 Z2152 74),Z6130,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u116 Z2886 116),Z7143,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u72 Z331 72),Z4108,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1384 91),Z5364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,Z6390,Z2368,Z2368⟩,⟨(R u57 Z3106 57),(R Z7476 u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨(R u94 Z1551 94),Z5721,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2560,Z6742,Z2560,Z2560⟩,Z3272⟩,⟨⟨Z905,Z4724,Z905,Z905⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R u37 Z2714 37),(R Z6937 u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1194,Z5159,Z1194,Z1194⟩,⟨(R u44 Z2224 44),(R Z6234 u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2932 121),(R Z7302 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4180,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1401 27),Z5407,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,Z6562,Z2406,Z2406⟩,⟨Z3172,Z7534,Z3172,Z3172⟩⟩,⟨⟨Z725,Z4548,Z725,Z725⟩,⟨(R u91 Z1586 91),(R Z5761 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2583 116),(R Z6790 u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3293⟩,⟨⟨Z935,Z4959,Z935,Z935⟩,⟨(R u101 Z1894 101),Z5994,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2774 u38 38),Z6998,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3551⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3837,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5197,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u37 Z2281 37),Z6285,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2949 57),Z7365,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4280,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1470 u30 30),Z5479,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,Z6600,Z2431,Z2431⟩,⟨Z3198,Z7739,Z3198,Z3198⟩⟩,⟨⟨(R Z772 u80 80),Z4600,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5787 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,Z6855,Z2639,Z2639⟩,Z3312⟩,⟨⟨(R u24 Z990 24),Z5021,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6031,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2806,Z7035,Z2806,Z2806⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1013 u52 52),Z5038,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1999 101),(R Z6044 u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,Z7062,Z2824,Z2824⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3860,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5215,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6295 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2954 57),Z7386,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4300,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1483 94),Z5493,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u44 Z2436 44),Z6670,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u94 Z3203 94),Z7758,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z780,Z4624,Z780,Z780⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5798,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),Z6875,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5074,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2106 121),Z6094,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2852,Z7090,Z2852,Z2852⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3886,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z5285,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2348,(R Z6341 u80 80),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7447 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z639,(R Z4384 u36 36),Z639,Z639⟩,⟨(R u94 Z1540 94),Z5634,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2516 121),Z6721,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,Z7796,Z3260,Z3260⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4676,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1789 u36 36),Z5870,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2693 116),(R Z6917 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z5138 u36 36),Z1148,Z1148⟩,⟨(R Z2164 u108 108),Z6146,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u104 Z2893 104),Z7162,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z352 u69 69),Z4140,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1390 91),(R Z5375 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),Z6533,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3137 121),(R Z7482 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4496,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u27 Z1559 27),Z5737,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2567 u52 52),Z6769,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3277⟩,⟨⟨Z910,Z4914,Z910,Z910⟩,⟨(R u104 Z1857 104),Z5968,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u101 Z2738 101),(R Z6945 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1206 24),Z5176,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2233 44),Z6239,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2937 121),Z7311,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4216 u36 36),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2413,Z6568,Z2413,Z2413⟩,⟨(R Z3182 u30 30),Z7555,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z739,(R Z4568 u36 36),Z739,Z739⟩,⟨(R u91 Z1597 91),(R Z5767 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z6801,Z2592,Z2592⟩,Z3299⟩,⟨⟨(R u91 Z964 91),(R Z5002 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),Z6010,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z7006,Z2784,Z2784⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1029,Z5051,Z1029,Z1029⟩,⟨(R u104 Z2054 104),Z6064,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2830,Z7067,Z2830,Z2830⟩⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5228,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6311 u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z7391,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1528 94),Z5535,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u44 Z2442 44),Z6682,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3219,Z7766,Z3219,Z3219⟩⟩,⟨⟨Z787,Z4636,Z787,Z787⟩,⟨(R (R Z1734 u36 36) u38 38),Z5820,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2681 116),Z6882,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1111 24),Z5084,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2118 44),(R Z6109 u80 80),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2858,Z7131,Z2858,Z2858⟩⟩,⟨⟨(R u72 Z287 72),Z4080,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1377 27),Z5297,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),Z6362,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7452 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z656,Z4428,Z656,Z656⟩,⟨(R u94 Z1544 94),(R Z5710 u36 36),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2532 121),Z6728,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3265,Z7840,Z3265,Z3265⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4696,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1812,(R Z5894 u80 80),Z1812,Z1812⟩,⟨(R u116 Z2697 116),Z6926,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3388⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3780,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1174 u21 21),Z5147,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2211,Z6158,Z2211,Z2211⟩,⟨(R u116 (R u104 Z2902 104) 116),Z7170,(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4160,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨Z2389,Z6546,Z2389,Z2389⟩,⟨(R u121 Z3144 121),Z7522,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4520,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1566 27),Z5750,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,Z6777,Z2574,Z2574⟩,Z3281⟩,⟨⟨Z925,Z4940,Z925,Z925⟩,⟨(R u37 Z1879 37),(R Z5972 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6954,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1214 24),Z5188,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2242 44),Z6269,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2941 121),Z7353,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4244,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1427 91),Z5461,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,Z6580,Z2418,Z2418⟩,⟨Z3187,Z7560,Z3187,Z3187⟩⟩,⟨⟨Z763,(R Z4576 u36 36),Z763,Z763⟩,⟨(R u24 Z1615 24),(R Z5773 u36 36),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2621 116),Z6842,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3303⟩,⟨⟨(R u91 Z973 91),Z5011,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z6022,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2794,Z7024,Z2794,Z2794⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1036 u88 88),Z5056,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6078,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2837,(R Z7076 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z184 72),Z3876,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1331 u10 10),Z5264,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),(R Z6315 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),(R Z7401 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,Z4344,Z565,Z565⟩,⟨(R u94 Z1532 94),(R Z5550 u36 36),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2451,Z6702,Z2451,Z2451⟩,⟨Z3240,Z7784,Z3240,Z3240⟩⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨(R Z1760 u102 102),Z5847,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2685 116),Z6887,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1128 85),(R Z5092 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2131 44),Z6113,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u24 Z2868 24),Z7136,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R Z322 u8 8),Z4096,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,Z6378,Z2359,Z2359⟩,⟨(R u116 Z3096 116),(R Z7459 u80 80),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R Z668 u69 69),Z4448,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1548 94),(R Z5715 u36 36),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2548,(R Z6733 u80 80),Z2548,Z2548⟩,⟨Z3269,Z7847,Z3269,Z3269⟩⟩,⟨⟨Z898,Z4716,Z898,Z898⟩,⟨Z1817,Z5954,Z1817,Z1817⟩,⟨(R u37 Z2703 37),Z6931,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3787,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1189 85),(R Z5155 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2220 u108 108),Z6166,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2929 57),(R Z7297 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4173,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1398 27),Z5401,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,Z6558,Z2403,Z2403⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4536,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u91 Z1580 91),(R Z5754 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2580 116),(R Z6784 u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3290⟩,⟨⟨Z932,Z4949,Z932,Z932⟩,⟨(R u37 Z1883 37),Z5991,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2766,Z6992,Z2766,Z2766⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5192,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6282,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z7360,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4268,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1446,(R Z5469 u36 36),Z1446,Z1446⟩,⟨Z2427,Z6594,Z2427,Z2427⟩,⟨(R u94 Z3194 94),Z7735,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z768,Z4592,Z768,Z768⟩,⟨(R u94 Z1636 94),(R Z5784 u36 36),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u116 Z2627 116),Z6847,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3309⟩,⟨⟨(R u91 Z982 91),(R Z5017 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6028,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2803 u102 102),Z7029,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5062,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2093 121),Z6084,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2843,(R Z7081 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u74 Z1347 74),(R Z5273 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2339,(R Z6328 u80 80),Z2339,Z2339⟩,⟨(R u121 Z2982 121),(R Z7408 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4360,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u94 Z1536 94),Z5570,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u104 Z2475 104),Z6713,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3251,Z7789,Z3251,Z3251⟩⟩,⟨⟨(R Z802 u8 8),Z4664,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1765,Z5851,Z1765,Z1765⟩,⟨(R u116 Z2689 116),Z6896,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1138 94),Z5104,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2160,Z6131,Z2160,Z2160⟩,⟨Z2887,Z7144,Z2887,Z2887⟩⟩,⟨⟨(R u72 Z332 72),Z4112,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1385 91),Z5366,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,Z6393,Z2371,Z2371⟩,⟨(R u57 Z3112 57),(R Z7477 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z673,Z4464,Z673,Z673⟩,⟨(R u94 Z1552 94),Z5728,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2562 u52 52),Z6743,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3273⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5960,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u101 Z2729 101),(R Z6940 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5168,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2226 44),(R Z6235 u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2933 121),(R Z7304 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4184,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1403 27),Z5415,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2408,Z6564,Z2408,Z2408⟩,⟨Z3175,Z7536,Z3175,Z3175⟩⟩,⟨⟨Z726,Z4552,Z726,Z726⟩,⟨(R u91 Z1590 91),(R Z5762 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R Z6791 u80 80),Z2584,Z2584⟩,Z3294⟩,⟨⟨Z936,Z4963,Z936,Z936⟩,⟨(R u101 Z1895 101),Z6005,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2776 u38 38),Z6999,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3841,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1254,(R Z5198 u36 36),Z1254,Z1254⟩,⟨(R u37 Z2284 37),Z6286,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2950 57),Z7367,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4284,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5488,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2432,Z6662,Z2432,Z2432⟩,⟨(R u94 Z3199 94),Z7740,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R Z773 u80 80),Z4605,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5788 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,Z6869,Z2646,Z2646⟩,Z3314⟩,⟨⟨(R u24 Z995 24),Z5022,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1995 101),Z6032,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2808,Z7036,Z2808,Z2808⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,Z5039,Z1018,Z1018⟩,⟨(R u101 Z2000 101),Z6046,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2827,Z7063,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z172 72),Z3861,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5216,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6296 u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z7387,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4304,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1487 85),Z5496,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2438,Z6672,Z2438,Z2438⟩,⟨(R u94 Z3204 94),Z7760,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z781,Z4628,Z781,Z781⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5799,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2678 116),Z6876,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5077,Z1095,Z1095⟩,⟨(R u121 Z2109 121),Z6098,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2853,Z7092,Z2853,Z2853⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3888,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u74 Z1353 74),Z5288,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2350 u38 38),(R Z6342 u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7448 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z640,Z4408,Z640,Z640⟩,⟨(R u94 Z1541 94),(R Z5671 u36 36),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u121 Z2519 121),Z6722,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,Z7834,Z3262,Z3262⟩⟩,⟨⟨(R u65 Z866 65),Z4680,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1791,Z5871,Z1791,Z1791⟩,⟨(R u116 Z2694 116),Z6918,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u24 Z1154 24),Z5141,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,Z6147,Z2170,Z2170⟩,⟨(R u116 Z2896 116),Z7164,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4148,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1391 91),(R Z5378 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2381 u102 102),Z6534,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3138 121),(R Z7486 u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4500,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1560 27),Z5747,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2568 116),Z6773,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3278⟩,⟨⟨Z920,Z4926,Z920,Z920⟩,⟨(R u116 Z1860 116),(R Z5969 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u101 Z2740 101),Z6949,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1208 24),Z5177,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2235 44),Z6254,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2938 121),Z7314,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4232,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1424 91),Z5448,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z6577,Z2414,Z2414⟩,⟨(R Z3183 u30 30),Z7556,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z742,(R Z4572 u36 36),Z742,Z742⟩,⟨(R u91 Z1598 91),(R Z5770 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6803,Z2594,Z2594⟩,Z3300⟩,⟨⟨(R u91 Z967 91),Z5005,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6018,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2788,Z7007,Z2788,Z2788⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1030 116),Z5052,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6066,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2831,(R Z7068 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z178 72),Z3873,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,Z5231,Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R Z6312 u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),Z7395,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1529 94),Z5541,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2445,Z6686,Z2445,Z2445⟩,⟨Z3233,Z7767,Z3233,Z3233⟩⟩,⟨⟨Z789,Z4640,Z789,Z789⟩,⟨(R (R Z1735 u36 36) u38 38),Z5821,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2682 116),Z6883,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3351⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3742,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1114,Z5086,Z1114,Z1114⟩,⟨(R u44 Z2119 44),(R Z6110 u80 80),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2859,Z7132,Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4084 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1378 91),Z5320,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),Z6364,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3052,(R Z7455 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z660,(R Z4432 u36 36),Z660,Z660⟩,⟨(R u94 Z1545 94),(R Z5712 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2537,Z6729,Z2537,Z2537⟩,⟨Z3266,Z7841,Z3266,Z3266⟩⟩,⟨⟨Z883,Z4700,Z883,Z883⟩,⟨Z1813,Z5918,Z1813,Z1813⟩,⟨(R u116 Z2698 116),Z6927,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3783,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1186 85),(R Z5148 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2214,Z6160,Z2214,Z2214⟩,⟨(R u57 Z2915 57),Z7171,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,⟨(R u27 Z1395 27),Z5397,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,Z6547,Z2392,Z2392⟩,⟨(R u121 Z3149 121),Z7525,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4524,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1570 27),Z5751,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2577,Z6778,Z2577,Z2577⟩,Z3282⟩,⟨⟨Z927,(R Z4942 u36 36),Z927,Z927⟩,⟨(R u37 Z1880 37),Z5974,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6956,Z2753,Z2753⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1216 24),Z5189,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6270,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z7356,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4248,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1428 91),Z5463,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z6581,Z2420,Z2420⟩,⟨(R u94 Z3188 94),Z7564,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z764,(R Z4580 u36 36),Z764,Z764⟩,⟨(R u24 Z1623 24),(R Z5778 u36 36),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 Z2623 116),Z6843,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3305⟩,⟨⟨(R u91 Z977 91),(R Z5012 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z6025,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2797,Z7025,Z2797,Z2797⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1069 85),Z5057,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2064,Z6079,Z2064,Z2064⟩,⟨Z2839,(R Z7077 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z185 72),Z3877,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1332 u10 10) u30 30),(R Z5268 u36 36),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u101 Z2322 101),(R Z6325 u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),(R Z7402 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4348,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u94 Z1533 94),Z5552,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u44 Z2454 44),Z6704,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,Z7785,Z3245,Z3245⟩⟩,⟨⟨(R Z798 u8 8),Z4656,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1761 u102 102),Z5848,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2686 116),Z6891,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3747,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5093,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2148,Z6114,Z2148,Z2148⟩,⟨(R u24 Z2874 24),Z7139,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z323 u8 8),Z4100,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1382 91),Z5357,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6381,Z2361,Z2361⟩,⟨(R Z3101 u108 108),(R Z7460 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z669 u69 69),Z4452,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1549 94),(R Z5716 u36 36),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2551,Z6738,Z2551,Z2551⟩,⟨Z3270,Z7848,Z3270,Z3270⟩⟩,⟨⟨Z901,Z4719,Z901,Z901⟩,⟨(R u104 Z1845 104),Z5955,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u37 Z2706 37),(R Z6932 u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1190 85),(R Z5156 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2221 u108 108),Z6168,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7298 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4175,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1399 27),Z5402,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,Z6560,Z2404,Z2404⟩,⟨Z3160,Z7530,Z3160,Z3160⟩⟩,⟨⟨(R u94 Z717 94),Z4540,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1584 91),(R Z5757 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2581 116),(R Z6787 u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3291⟩,⟨⟨Z933,Z4950,Z933,Z933⟩,⟨(R u37 Z1885 37),Z5992,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2768,Z6995,Z2768,Z2768⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5193,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2276,Z6283,Z2276,Z2276⟩,⟨Z2946,Z7361,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z511 74),Z4272,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1447,(R Z5472 u36 36),Z1447,Z1447⟩,⟨Z2429,Z6596,Z2429,Z2429⟩,⟨Z3195,Z7736,Z3195,Z3195⟩⟩,⟨⟨Z770,Z4593,Z770,Z770⟩,⟨(R u94 Z1645 94),(R Z5785 u36 36),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u116 Z2630 116),Z6850,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3310⟩,⟨⟨Z985,(R Z5018 u36 36),Z985,Z985⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6029,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2804 u102 102),Z7030,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5063 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2096 121),Z6090,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2845,Z7085,Z2845,Z2845⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3882,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1348,(R Z5274 u36 36),Z1348,Z1348⟩,⟨Z2341,(R Z6330 u80 80),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7409 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4364,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1537 94),Z5584,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6715,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3257,Z7790,Z3257,Z3257⟩⟩,⟨⟨(R Z803 u8 8),Z4668,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1786 u36 36),Z5852,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2690 116),Z6898,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1139 94),Z5108,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u74 Z2161 74),Z6132,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u104 Z2888 104),Z7158,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u72 Z334 72),Z4116,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1387 91),Z5370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2376 u102 102),Z6394,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3118 57),(R Z7478 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z675,Z4472,Z675,Z675⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨(R Z2563 u52 52),Z6745,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3274⟩,⟨⟨Z907,Z4732,Z907,Z907⟩,⟨(R u104 Z1851 104),Z5965,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2732 101),(R Z6941 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3814,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1202 24),Z5172,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2227 44),(R Z6236 u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2934 121),(R Z7305 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4188,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1404 27),Z5416,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,Z6565,Z2409,Z2409⟩,⟨Z3179,Z7538,Z3179,Z3179⟩⟩,⟨⟨Z727,(R Z4556 u36 36),Z727,Z727⟩,⟨(R u91 Z1591 91),(R Z5764 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,(R Z6792 u80 80),Z2585,Z2585⟩,Z3295⟩,⟨⟨(R u27 Z941 27),Z4972,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z6006,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2777 u38 38),Z7000,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3854,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5201,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),Z6288,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),Z7368,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4288,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1476 94),Z5490,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2433,Z6664,Z2433,Z2433⟩,⟨(R u94 Z3200 94),Z7754,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R Z774 u80 80),Z4608,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5789,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2674 116),Z6871,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3315⟩,⟨⟨(R u24 Z1000 24),Z5026,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1996 101),Z6038,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2811,(R Z7053 u80 80),Z2811,Z2811⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1019 116),Z5040,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6048,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2828,Z7065,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z173 72),Z3864,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5218,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6309 u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2956 57),Z7389,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4308,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1493 85),(R Z5532 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2439,Z6678,Z2439,Z2439⟩,⟨Z3205,Z7761,Z3205,Z3205⟩⟩,⟨⟨Z783,Z4632,Z783,Z783⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,⟨(R u116 Z2679 116),Z6877,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),Z5079,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2112,Z6100,Z2112,Z2112⟩,⟨Z2855,Z7094,Z2855,Z2855⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4052,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1363 27),Z5290,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2351 u38 38),(R Z6344 u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7450 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z642,Z4412,Z642,Z642⟩,⟨(R u94 Z1542 94),Z5689,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u121 Z2523 121),Z6725,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,Z7835,Z3263,Z3263⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4684,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨(R u116 Z2695 116),Z6922,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),Z5144,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u44 Z2175 44),Z6148,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u116 (R u104 Z2897 104) 116),Z7165,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4152 u36 36),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1392 91),(R Z5381 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6536,Z2382,Z2382⟩,⟨(R u121 Z3142 121),(R Z7487 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4504,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1564 27),Z5748,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),Z6774,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3279⟩,⟨⟨Z921,Z4930,Z921,Z921⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5970 u80 80),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6950,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1210 24),Z5181,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2236 44),Z6257,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2939 121),Z7317,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z503 74),Z4236,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1425 91),Z5457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z6578,Z2415,Z2415⟩,⟨(R Z3184 u30 30),Z7558,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z749,(R Z4573 u36 36),Z749,Z749⟩,⟨Z1606,(R Z5771 u36 36),Z1606,Z1606⟩,⟨(R Z2616 u52 52),Z6805,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3301⟩,⟨⟨(R u91 Z970 91),Z5008,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),Z6020,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2790,Z7008,Z2790,Z2790⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1031 116),Z5054,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6068,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2832,(R Z7072 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u72 Z179 72),Z3874,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1329 u30 30),(R Z5258 u36 36),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2316 101),(R Z6313 u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),Z7396,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4328,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1530 94),(R Z5544 u36 36),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u44 Z2447 44),Z6688,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3234,Z7768,Z3234,Z3234⟩⟩,⟨⟨Z790,Z4644,Z790,Z790⟩,⟨(R Z1737 u38 38),Z5834,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2683 116),Z6885,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3352⟩⟩,⟨⟨⟨Z35,Z3743,Z35,Z35⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5089,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u44 Z2128 44),(R Z6111 u80 80),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2861,Z7134,Z2861,Z2861⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R u91 Z1379 91),Z5321,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,Z6366,Z2356,Z2356⟩,⟨(R Z3074 u52 52),(R Z7456 u80 80),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4440,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1546 94),(R Z5713 u36 36),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2541,Z6730,Z2541,Z2541⟩,⟨Z3267,Z7842,Z3267,Z3267⟩⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨Z1814,Z5946,Z1814,Z1814⟩,⟨(R u116 Z2699 116),Z6929,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1187 85),(R Z5150 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2217 u108 108),Z6162,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2916 57),Z7172,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4168,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1396 27),Z5399,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2398,Z6548,Z2398,Z2398⟩,⟨(R u121 Z3150 121),Z7526,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4528,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u27 Z1571 27),Z5752,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2578 116),(R Z6779 u80 80),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3283⟩,⟨⟨Z930,Z4945,Z930,Z930⟩,⟨(R u37 Z1881 37),Z5989,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2755,Z6957,Z2755,Z2755⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1219 24),Z5190,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6272,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2943 121),Z7357,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4256,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1429 91),(R Z5464 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z6590,Z2421,Z2421⟩,⟨Z3192,Z7565,Z3192,Z3192⟩⟩,⟨⟨Z765,(R Z4584 u36 36),Z765,Z765⟩,⟨(R u24 Z1626 24),(R Z5782 u36 36),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u116 Z2624 116),Z6845,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3306⟩,⟨⟨(R u91 Z979 91),(R Z5013 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z6026,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2800 u102 102),Z7026,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1070 85),Z5058,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2067 57),Z6080,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2840,(R Z7079 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z186 72),Z3879,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u94 Z1344 94),(R Z5269 u36 36),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2325,(R Z6326 u80 80),Z2325,Z2325⟩,⟨(R u121 Z2980 121),(R Z7405 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 Z584 44),Z4352,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u94 Z1534 94),Z5568,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u104 Z2463 104),Z6706,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3246,Z7786,Z3246,Z3246⟩⟩,⟨⟨(R Z799 u8 8),Z4657,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1762,Z5849,Z1762,Z1762⟩,⟨(R u116 Z2687 116),Z6892,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5095,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u74 Z2150 74),Z6129,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7142,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R Z324 u8 8),Z4104,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1383 91),(R Z5363 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z6383,Z2367,Z2367⟩,⟨Z3105,(R Z7474 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),Z4456,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1550 94),Z5718,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2558,Z6739,Z2558,Z2558⟩,⟨Z3271,Z7852,Z3271,Z3271⟩⟩,⟨⟨Z904,Z4720,Z904,Z904⟩,⟨(R u116 Z1847 116),Z5956,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2708 37),(R Z6936 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z5158,Z1193,Z1193⟩,⟨Z2222,(R Z6233 u80 80),Z2222,Z2222⟩,⟨(R u121 Z2931 121),(R Z7301 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4176,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1400 27),Z5405,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2405,Z6561,Z2405,Z2405⟩,⟨Z3166,Z7533,Z3166,Z3166⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R u91 Z1585 91),(R Z5760 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2582 116),(R Z6788 u80 80),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3292⟩,⟨⟨Z934,Z4951,Z934,Z934⟩,⟨(R (R u37 Z1888 37) u38 38),Z5993,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2771,Z6996,Z2771,Z2771⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5194,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u37 Z2278 37),Z6284,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),Z7364,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R Z4276 u36 36),Z512,Z512⟩,⟨(R (R Z1469 u21 21) u30 30),Z5474,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2430,Z6598,Z2430,Z2430⟩,⟨(R u94 Z3197 94),Z7738,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R Z771 u80 80),Z4596,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5786 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2632,Z6854,Z2632,Z2632⟩,Z3311⟩,⟨⟨Z989,(R Z5020 u36 36),Z989,Z989⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6030,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2805 u102 102),Z7034,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5066,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2100 121),Z6092,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2847,Z7086,Z2847,Z2847⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3883,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z5275 u36 36),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2342,(R Z6338 u80 80),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7410 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4368,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u94 Z1538 94),(R Z5610 u36 36),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u57 Z2490 57),(R Z6716 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,Z7794,Z3258,Z3258⟩⟩,⟨⟨Z830,Z4671,Z830,Z830⟩,⟨(R Z1787 u36 36),Z5862,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2691 116),Z6899,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3754,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1140,Z5111,Z1140,Z1140⟩,⟨(R u74 Z2162 74),Z6136,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u116 Z2890 116),Z7160,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u72 Z335 72),Z4128,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1388 91),Z5372,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u102 102),Z6398,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3132 121),(R Z7480 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z680,(R Z4476 u36 36),Z680,Z680⟩,⟨(R u27 Z1554 27),Z5735,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2564 u52 52),(R Z6764 u80 80),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3275⟩,⟨⟨Z908,Z4904,Z908,Z908⟩,⟨(R u116 Z1854 116),Z5966,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),(R Z6943 u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1203 24),Z5174,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2229 44),Z6237,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2935 121),(R Z7306 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4192,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1421 91),Z5417,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,Z6566,Z2411,Z2411⟩,⟨(R Z3180 u30 30),Z7552,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z728,(R Z4560 u36 36),Z728,Z728⟩,⟨(R u91 Z1592 91),(R Z5765 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z6796,Z2586,Z2586⟩,Z3296⟩,⟨⟨(R u27 Z945 27),Z4976,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z6007,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2778 u38 38),Z7003,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3858,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5204,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),(R Z6293 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2952 57),Z7369,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4292,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5491,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2434,Z6665,Z2434,Z2434⟩,⟨Z3201,Z7756,Z3201,Z3201⟩⟩,⟨⟨(R Z775 u80 80),Z4612,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5793,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2675 116),Z6872,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3316⟩,⟨⟨(R u24 Z1001 24),Z5029,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1997 101),Z6040,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2813,Z7058,Z2813,Z2813⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33650 ok33650)
