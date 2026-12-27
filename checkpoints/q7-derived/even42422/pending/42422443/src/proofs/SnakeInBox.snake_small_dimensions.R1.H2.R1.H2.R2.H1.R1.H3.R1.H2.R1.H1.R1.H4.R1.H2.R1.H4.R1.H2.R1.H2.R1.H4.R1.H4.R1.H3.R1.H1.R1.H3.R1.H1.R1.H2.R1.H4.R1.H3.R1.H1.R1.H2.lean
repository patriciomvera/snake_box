import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s36734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 9445525689442251440164) (lf 57349)) (node (lf 15637815465) (lf 6862945485923151052828) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 131955624050772) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 6493974567954688507918) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 8781713125362212110384) (lf 82814444134824463330082835)) (node (lf 864788446912544936) (lf 1144046257217454108) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810525) (lf 1062947927880466446) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 792714901499101204) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946378261) (lf 109964250415148) (lf 8781713149551467921500) (lf 1946378261)) (node (lf 12752216242) (lf 9298194933431208296488) (lf 12752216242) (lf 12752216242)) (node (lf 6510223393) (lf 1112519960582537248) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824415) (lf 8707908119275567382548) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 9297996781644673400884) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 1112511167039520838) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326229) (lf 1153051255569743898) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106663500726406) (lf 3244381) (lf 1044925280483409956) (lf 106663500726406)) (node (lf 3288703013) (lf 9150368772665060474908) (lf 3288703013) (lf 3288703013)) (node (lf 51132995510293) (lf 9150548947436481200212) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339658901) (lf 131954482806808) (lf 1044956066809086020) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 1080987066475216926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218653) (lf 990890334245060628) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284712) (lf 8707583860102396117012) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165839) (lf 1135014320159031342) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140533) (lf 7084387488397454164012) (lf 8389140533) (lf 8389140533)) (node (lf 15504007331) (lf 1044933530847346724) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 1153009474127265818) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 95119098552483) (lf 1035953271707844708) (lf 95119098552483) (lf 95119098552483)) (node (lf 118210990497927) (lf 1135039059573309492) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388457) (lf 135805658841168) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 8191147090228696973344) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13490135175) (lf 3424615) (lf 9445795905419894161444) (lf 13490135175)) (node (lf 97318524477583) (lf 8486367050803601473564) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 1080989269927690336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 999877188910612494) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 131954482839580) (lf 1071965570347958342) (lf 10671562903)) (node (lf 1564851) (lf 9150395800859894513704) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 16576446490) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816699) (lf 8560081965106489327636) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581619609742) (lf 963877535123947578) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 999897535378866224) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224555201) (lf 1044931877552914458) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6912548903) (lf 6420178589958019465240) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 8486511182484352008250) (lf 1679555) (lf 1679555)) (node (lf 876643) (lf 1153057309192093790) (lf 876643) (lf 876643)) (node (lf 3440943) (lf 8560181050895361425440) (lf 3440943) (lf 3440943)))) (node (node (node (lf 25840603750407) (lf 3482023) (lf 990888681219424304) (lf 25840603750407)) (node (lf 3288719401) (lf 8265105201110486532124) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248956272664) (lf 806225706689396750) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8121131093) (lf 1152999578523009038) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715631349909) (lf 878300894658461736) (lf 1044957166320730192) (lf 101715631349909)) (node (lf 3825541145) (lf 1144024267790204968) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 792721498770374688) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 8781541973183208931348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357631641) (lf 1116999922857476160) (lf 88521357631641) (lf 88521357631641)) (node (lf 8657575969) (lf 1080969475362652206) (lf 8657575969) (lf 8657575969)) (node (lf 131407277777123) (lf 135804450734148) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326211) (lf 122052099571738) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999397) (lf 1080987066072563736) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449747535) (lf 9298122889031309770816) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 8707529813608332689422) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 8707863089876363362336) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286727) (lf 3211601) (lf 999889283538518052) (lf 286727)) (node (lf 1342104577880981538) (lf 8264898035527627112476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14430150867) (lf 1144031966519083094) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 8117288046444081840142) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3441023) (lf 999907975236206660) (lf 1220629)) (node (lf 434227) (lf 6862963501421172195358) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 81367283220500) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040503) (lf 999880487445151764) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521685) (lf 131954482970668) (lf 8781695136252470034526) (lf 51129505521685)) (node (lf 4362559541) (lf 9372080988917983051816) (lf 4362559541) (lf 4362559541)) (node (lf 123710025212065) (lf 792723697793630244) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099733975230) (lf 9445795896623801139220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15235063971) (lf 1035945575126450262) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 9298023803242437673012) (lf 1728707) (lf 1728707)) (node (lf 132506789404901) (lf 120958292295760) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244315) (lf 7305649331493499338784) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3162463) (lf 8191345250811324891172) (lf 1105927)) (node (lf 11879686309) (lf 7822230220953321111580) (lf 11879686309) (lf 11879686309)) (node (lf 120960574963860) (lf 1080989269122383956) (lf 120960574963860) (lf 120960574963860)) (node (lf 132507057856689) (lf 792711604306575374) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810733705035423890) (lf 878288799225069596) (lf 1044957166320730180) (lf 810733705035423890)) (node (lf 1098979476296319140) (lf 6420241649148895789096) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344028) (lf 1062930883906732052) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315186360) (lf 738671708118220820) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86440483642843358226989070) (lf 954870335466537012) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389042205) (lf 9150422824656682041388) (lf 8389042205) (lf 8389042205)) (node (lf 59930162520133) (lf 1071955128611618852) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304359002337) (lf 90165322481690) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436579) (lf 1135032463510175844) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 1144024268998164538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 1112511168515915868) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375401) (lf 9445525687243228184608) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13423018118) (lf 3228009) (lf 990888681219326000) (lf 13423018118)) (node (lf 131403519221903) (lf 954873082634993692) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 1117024664016584800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 1152999578522910734) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 8781641079862801956934) (lf 14429642899)) (node (lf 1564823) (lf 8264979106917989695528) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 120958292295706) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615725) (lf 891794094777991188) (lf 8389615725) (lf 8389615725))) (node (node (lf 2214846493) (lf 131954483085370) (lf 2214846493) (lf 2214846493)) (node (lf 12953575599) (lf 9298185928430976794668) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611234) (lf 1062947930162167856) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141303419248833) (lf 108856349327386) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745435815) (lf 7084360455804573614104) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 9371954898024021098554) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 1112519965682810988) (lf 16846266603) (lf 16846266603)) (node (lf 3473717) (lf 990879885126402080) (lf 3473717) (lf 3473717)))) (node (node (node (lf 113260302033030) (lf 3473779) (lf 1071953475720052784) (lf 113260302033030)) (node (lf 4362477609) (lf 8412724189696705167388) (lf 4362477609) (lf 4362477609)) (node (lf 6241869851) (lf 720654013691068430) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 8781641049076476379150) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 963877533915988008) (lf 1062977062656868432) (lf 32437673631771)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 98417028661280) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609606910172) (lf 1044916484390387732) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 123705863954585) (lf 117661167542358) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 8412670156396781273134) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 135805256138820) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162383) (lf 140746078945306) (lf 3162383) (lf 3162383))) (node (node (lf 10920940896786848227366) (lf 1135039057694261272) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5302181903) (lf 9298167925027583557696) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167116) (lf 738668406630465550) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195205) (lf 9445777888822361391136) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 1153011673150816292) (lf 548899)) (node (lf 1342130966965370914) (lf 9297915703657241051164) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698569875) (lf 131956832010342) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 8781370833098833657870) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840616371656237074) (lf 878294296514854936) (lf 1153030364848504900) (lf 83418980840616371656237074)) (node (lf 1482931) (lf 6862999530218191224862) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 806241100255068180) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 6051252713483388846100) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682645) (lf 878304193596047406) (lf 121506840682645) (lf 121506840682645)) (node (lf 3959857197) (lf 9150368781461153497132) (lf 3959857197) (lf 3959857197)) (node (lf 123709958095008) (lf 891811143516471332) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023841377) (lf 87965493887002) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528357437477) (lf 1144031966183538774) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 8412670159695316156468) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803303) (lf 135804584968272) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 8560027928508030550048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1237127) (lf 3318163) (lf 9445723847825856102436) (lf 1237127)) (node (lf 129754184655012) (lf 900822190524940316) (lf 129754184655012) (lf 129754184655012)) (node (lf 134155184283796) (lf 1135039061720793172) (lf 134155184283796) (lf 134155184283796)) (node (lf 1085498367919587504) (lf 8191147080333092323342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087519273109) (lf 878304192388087836) (lf 1062977062656868420) (lf 954862087519273109)) (node (lf 466983) (lf 7822203205952626606120) (lf 466983) (lf 466983)) (node (lf 1826911) (lf 98417028366362) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 8707601874500905631764) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282383) (lf 1035935128759353396) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126092673052) (lf 9298023798844391161900) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 59930430971941) (lf 98418102403120) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358904033) (lf 1062939679260966938) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125906229502117) (lf 1144040762276560998) (lf 125906229502117) (lf 125906229502117)) (node (lf 647235) (lf 1080980471284400186) (lf 647235) (lf 647235)) (node (lf 9150666052579048063144) (lf 1112518865097424988) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506473) (lf 999887084515262496) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1671324) (lf 3244397) (lf 1071953475719954480) (lf 1671324)) (node (lf 1071961176731410598) (lf 1135017067730141212) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 9372063005305799114848) (lf 8120967255) (lf 8120967255)) (node (lf 2056371) (lf 8707754993589701623822) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 8781650087062056714310) (lf 7895918115861830975622)) (node (lf 2023575) (lf 9297996775047603634216) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 122053777408026) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389501021) (lf 1044916484390289428) (lf 8389501021) (lf 8389501021))) (node (node (lf 6509830175) (lf 109964250579008) (lf 6509830175) (lf 6509830175)) (node (lf 12819325087) (lf 7822230230848925761582) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 108863664209988) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506746634698944) (lf 127550328700954) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15503515811) (lf 9298023787849274884120) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 1117024661466447930) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 6051198666989325418510) (lf 68726792478821) (lf 68726792478821)) (node (lf 3473719) (lf 1071944679627030560) (lf 3473719) (lf 3473719)))) (node (node (node (lf 3288604687) (lf 3375481) (lf 8707854091473201627184) (lf 3288604687)) (node (lf 132503030849709) (lf 9371954881531346681884) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586587) (lf 806241099852414990) (lf 6107586587) (lf 6107586587)) (node (lf 16712114405) (lf 8781650056275731136526) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368998033204142098) (lf 131954482937896) (lf 1153051255569743952) (lf 10404368998033204142098)) (node (lf 12953526425) (lf 1080981569588084776) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 87968916832288) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023726687) (lf 8191345242015231868948) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123708011454621) (lf 16107765955) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 1080989266572247086) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 135805658841156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440913) (lf 1071977664975962138) (lf 3440913) (lf 3440913))) (node (node (lf 128104984289447) (lf 7822131141761518780444) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972615) (lf 1080990367291850816) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007367613317292) (lf 78070694494222) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3162439) (lf 792723698934480932) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 8707755005684329529380) (lf 1597575)) (node (lf 7315267629) (lf 9150359765465805717532) (lf 7315267629) (lf 7315267629)) (node (lf 6241820741) (lf 139654084493438) (lf 6241820741) (lf 6241820741)) (node (lf 9372022478413690945710) (lf 7305649321597894688782) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86321931657363) (lf 954870333587488792) (lf 129749620490308) (lf 86321931657363)) (node (lf 1482805) (lf 1144024267119116318) (lf 1482805) (lf 1482805)) (node (lf 123709890978005) (lf 81369229582356) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034793) (lf 720657309608706068) (lf 8658034793) (lf 8658034793))) (node (node (lf 1302559) (lf 1008913530592428078) (lf 1302559) (lf 1302559)) (node (lf 8389091373) (lf 7084360466799689891884) (lf 8389091373) (lf 8389091373)) (node (lf 7181475939) (lf 990890335318802468) (lf 7181475939) (lf 7181475939)) (node (lf 70927023611969) (lf 999887084514967578) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88255274414894044227608610) (lf 131956429316192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504854511682) (lf 1080987067951611956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915945) (lf 129754385449040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277089) (lf 792721499911225376) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208351879) (lf 3391845) (lf 8707908128071660404772) (lf 11208351879)) (node (lf 61026184060943) (lf 9150422815860589019164) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839052823) (lf 1080987070233313366) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 9445525677347623534606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 963877533110681628) (lf 1153051255569743940) (lf 5838659603)) (node (lf 1564857) (lf 9150368779262130241576) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 135800692178970) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 7305703368091958116372) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592719) (lf 1144021519816441908) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 9298113870836938735660) (lf 8523358271) (lf 8523358271)) (node (lf 64328208785445) (lf 98418102501424) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224751841) (lf 891809487940616218) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1026919682631049378) (lf 1135043458626453624) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 876611) (lf 8265105217603160948794) (lf 876611) (lf 876611)) (node (lf 7449976939) (lf 1153057309057876060) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 1153009474127560736) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171471) (lf 3211631) (lf 8191246178216592326704) (lf 1171471)) (node (lf 1071961176664227982) (lf 1080980469271134236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510256153) (lf 1117024664419237990) (lf 6510256153) (lf 6510256153)) (node (lf 9224480056518695862450) (lf 999877188910710798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 131954482855966) (lf 1044956066809086032) (lf 88520954929301)) (node (lf 3825639449) (lf 8486367057400671240232) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 738678303241830432) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 891794095449096212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346521) (lf 1008913531800387648) (lf 4362346521) (lf 4362346521)) (node (lf 17114325151) (lf 1080966176827719726) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 16576544836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227907) (lf 108857020432410) (lf 3227907) (lf 3227907))) (node (node (lf 8486285992611741450374) (lf 9150539907251877609496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1941709) (lf 1144024269400817728) (lf 1941709) (lf 1941709)) (node (lf 1639378441399517228) (lf 666610815545278478) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3277117) (lf 8707854082677108604960) (lf 3277117) (lf 3277117)))) (node (node (node (lf 149536802865166) (lf 3539321) (lf 8707863098672456384560) (lf 149536802865166)) (node (lf 106114751766697) (lf 9298185919634883772444) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 135799216144398) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 9445795893325266255886) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 878297596391964716) (lf 8781650099156684619868) (lf 1286173)) (node (lf 16711622809) (lf 9150593959243499175976) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 1044933530578911264) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985967) (lf 9445723839029763080212) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1008911880453079196) (lf 963886881576763476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119008) (lf 1144046258425413678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 135802974240838) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 1153043558988234778) (lf 3195157) (lf 3195157))) (node (node (lf 12416524453) (lf 9150296715071022415900) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 9298276011418640646208) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 1062927584632979470) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3293511) (lf 8191147092427720228900) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 891802890871013412) (lf 155653)) (node (lf 15637881001) (lf 7084306414808068325404) (lf 15637881001) (lf 15637881001)) (node (lf 6107603027) (lf 1117009269243183188) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 720654010268516366) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 3359103) (lf 9445795912016963928112) (lf 10134659219)) (node (lf 1080961229026328744) (lf 9298275991627431346204) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332555817045) (lf 1071955127135223822) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298276040562678857908) (lf 81368424071188) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237069845) (lf 1008913530458210348) (lf 9445795936206219739228) (lf 51129237069845)) (node (lf 137451705688242) (lf 1117024660258488360) (lf 137451705688242) (lf 137451705688242)) (node (lf 8657838113) (lf 1153009474127421472) (lf 8657838113) (lf 8657838113)) (node (lf 140203773386943) (lf 8781695095570539806740) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 1621353597059760168) (lf 1062958375723958342) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490073) (lf 1153052355081388058) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 1062939679261327396) (lf 2483200005)) (node (lf 59926672416805) (lf 9297942725255005323292) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 1080987070099095636) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192074417) (lf 8707601871202370748430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525703317) (lf 1116999920173121560) (lf 1062970465587003460) (lf 117108525703317)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 1044933529773604884) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 8781370836397368541204) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 17044242358287) (lf 878304193998700596) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389140525) (lf 8264979109117012951084) (lf 8389140525) (lf 8389140525)) (node (lf 15772442787) (lf 1112516662316040228) (lf 15772442787) (lf 15772442787)) (node (lf 14167680482238421270592) (lf 792723697592205338) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 99517145063587) (lf 131956696973379) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007083520135) (lf 8265006138411358617658) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 140749501890640) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 8560081971703559094304) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490266247) (lf 3457383) (lf 9445804912619148918820) (lf 13490266247)) (node (lf 131403519221927) (lf 1080969474154692636) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 9298185957018279116896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 1044913185855406094) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 1116999920441557020) (lf 1153030364848586822) (lf 10268893319)) (node (lf 1466535) (lf 9297969753449839362088) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 108863664209946) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846250171) (lf 8707655917696434176020) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843072142) (lf 1008913531397734458) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 1112511165563125808) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956250849) (lf 1062946276330831898) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 6912598055) (lf 6641584554839210524696) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 1080987068354265146) (lf 1794253) (lf 1794253)) (node (lf 1007723) (lf 1062977067421630568) (lf 1007723) (lf 1007723)) (node (lf 3178801) (lf 8707755003485306273824) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9961593105864873598982) (lf 3359091) (lf 999895880608383024) (lf 9961593105864873598982)) (node (lf 4362477615) (lf 9150548916650155622428) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248956256280) (lf 98415820357646) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131061) (lf 8191345238716696985614) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 878304193193394216) (lf 1062971565098647632) (lf 12416393365)) (node (lf 8120639529) (lf 7896161319033439420456) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 806241101060374560) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 9445624759837960749076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 106113677910173) (lf 1135014321366990912) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 9298023799943902789678) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608643271) (lf 122057803939908) (lf 128108608643271) (lf 128108608643271)) (node (lf 3514795) (lf 127550328799258) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678582308) (lf 9150593950447406153752) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 8412724209487914467392) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823917) (lf 8781316789903305113614) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522881) (lf 8781650066171335786528) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 1044925280483311652) (lf 548871)) (node (lf 1342130966160048162) (lf 8412471988117571960860) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14295916691) (lf 1144037464077221984) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 8191075022739054264334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 3506559) (lf 1044943972181000260) (lf 46732801155093)) (node (lf 483379) (lf 7895981169550786134046) (lf 483379) (lf 483379)) (node (lf 53332555767837) (lf 98416223010836) (lf 53332555767837) (lf 53332555767837)) (node (lf 974951) (lf 1044916484389945364) (lf 974951) (lf 974951))) (node (node (lf 6241394717) (lf 1116999921515298860) (lf 8781713150650979549278) (lf 6241394717)) (node (lf 4362559533) (lf 6641611587432091074604) (lf 4362559533) (lf 4362559533)) (node (lf 141302345490593) (lf 806241101328810020) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881518900173848766) (lf 9445804903823055896596) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1017911383462019235) (lf 131955758227542) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 954873084245606452) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 120954265763920) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277083) (lf 738678305187987488) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764852231) (lf 3211615) (lf 8560280132286187012132) (lf 4764852231)) (node (lf 130304007577765) (lf 1080962877084827676) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653364884) (lf 9298185950421209350228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 7305703364793423233038) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 954848893111279762) (lf 878294296783290396) (lf 1062971565098647620) (lf 954848893111279762)) (node (lf 1098979476296319124) (lf 8412490009113151242280) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976811278492) (lf 1112518860265586708) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056315) (lf 8117306064141126238228) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 963877534721294388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8388976669) (lf 9297996777246626889772) (lf 8388976669) (lf 8388976669)) (node (lf 55531981545509) (lf 1112519960850972708) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358969585) (lf 990882084149297178) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 99517413531813) (lf 131956831969382) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 8265096210403906191418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 1044956071842349148) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408169) (lf 891800691847757856) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13423149190) (lf 3309929) (lf 999895880608284720) (lf 13423149190)) (node (lf 131403384938639) (lf 1008916278163537948) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 1135039062526099552) (lf 6510272597) (lf 6510272597)) (node (lf 2023603) (lf 891790796914212878) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 878297595452440606) (lf 9445723866517553774662) (lf 10671546503)) (node (lf 2023615) (lf 8486340035802906968104) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 135804450734106) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 81369229721620) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214846489) (lf 1116999922454822970) (lf 2214846489) (lf 2214846489)) (node (lf 12953575583) (lf 1135039059036438572) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 1112518862144634928) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9482770506747171700960) (lf 5369266202) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11342766215) (lf 7084387477402337886232) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 1080989267377553466) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 1153051258992459884) (lf 16040943843) (lf 16040943843)) (node (lf 3359031) (lf 999887084515360800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113261375774854) (lf 3506547) (lf 1153018270220681264) (lf 113261375774854)) (node (lf 11215908654132681343016) (lf 1080987066340999196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087635) (lf 1112477078420455438) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 9445723835731228196878) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738724379) (lf 1008913530189774888) (lf 1071984262045827152) (lf 50031738724379)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 135800424005664) (lf 8657838175) (lf 8657838175)) (node (lf 1139548161054703836) (lf 1062930883168305172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123708011454623) (lf 123158725681248) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1080980470479093806) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526599) (lf 129754385449028) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211535) (lf 999920069864292378) (lf 3211535) (lf 3211535))) (node (node (lf 10920940896786848227364) (lf 6198817663272125448220) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167084) (lf 792711602964217870) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227973) (lf 8781713116566119088160) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178841) (lf 891802891542118436) (lf 9518817198302440767492)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 1144040762612105318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 9445453619753585475598) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 878297595049787416) (lf 120952453726276) (lf 83418980840614172431630340)) (node (lf 1532083) (lf 7822257243650597011486) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 98416223354900) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 6493974571253223391252) (lf 2023655) (lf 2023655))) (node (node (lf 14832378013) (lf 878307492130979886) (lf 14832378013) (lf 14832378013)) (node (lf 3959857181) (lf 9297942734051098345516) (lf 3959857181) (lf 3959857181)) (node (lf 140752589668512) (lf 1112497970618089508) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023841345) (lf 891800691847462938) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528894308389) (lf 1026943873429831776) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 1080980470881746996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404873) (lf 127555362160720) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440927) (lf 8707601881097975398432) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1368199) (lf 3490145) (lf 8560289139485441769508) (lf 1368199)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9298276022413756923988) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837104) (lf 8560081961807954444302) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1071984262045827140) (lf 1237015)) (node (lf 516135) (lf 7895990182247599030312) (lf 516135) (lf 516135)) (node (lf 69825498701915) (lf 87968916439066) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523833435) (lf 8781388850795878055956) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606352326799) (lf 131954483036212) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 1035937877001551916) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 135801497747504) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358904001) (lf 1071946878649925658) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 810742502202319010) (lf 136355549569144) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 745551) (lf 9150539925943575281722) (lf 745551) (lf 745551)) (node (lf 9150666052579047833768) (lf 1071977669606621276) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522857) (lf 1044923081460056096) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1671340) (lf 3260781) (lf 1153018270220582960) (lf 1671340)) (node (lf 1071953480082833550) (lf 1144024266984898588) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510272537) (lf 9372081019704308629600) (lf 6510272537) (lf 6510272537)) (node (lf 1859795) (lf 8781541969884674048014) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 109964250300446) (lf 8781713137456840015942) (lf 1253401)) (node (lf 9076653869361316282518) (lf 7822284270745919422504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 135804584968218) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419804) (lf 1062930883168206868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830105) (lf 954870336271843392) (lf 2214830105) (lf 2214830105)) (node (lf 17114325179) (lf 9297969756748374245422) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611172) (lf 135802974158916) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482770504547611443392) (lf 129749620391962) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11745419399) (lf 1144024266716463128) (lf 11745419399) (lf 11745419399)) (node (lf 1053962173398220994) (lf 1135039059975962682) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68726792429613) (lf 6493920524759159963662) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 1153009474127659040) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5436088335) (lf 3424633) (lf 8781641067768174051376) (lf 5436088335)) (node (lf 106114751783081) (lf 8486529180390187106332) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255135771) (lf 98415820701710) (lf 8255135771) (lf 8255135771)) (node (lf 16712114389) (lf 8707908115977032499214) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501156891) (lf 1116999921246863400) (lf 1153052355081388112) (lf 10404369013426501156891)) (node (lf 16711688377) (lf 9150548923247225389096) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 135800424103968) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634747998) (lf 8560280123490093989908) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 123708011454617) (lf 136352865214584) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 9298185929530488422446) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 140749501890628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490065) (lf 1044957166320730138) (lf 3490065) (lf 3490065))) (node (node (lf 15637749927) (lf 7895918118056491204636) (lf 15637749927) (lf 15637749927)) (node (lf 16040714439) (lf 9298194946625347829824) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 990869989521309710) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 7305703376888051138596) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 8781541981979301953572) (lf 1335443)) (node (lf 368677) (lf 7822203199355556839452) (lf 368677) (lf 368677)) (node (lf 6241820693) (lf 1144050658216755320) (lf 6241820693) (lf 6241820693)) (node (lf 132507192107241) (lf 738668409583337486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190675) (lf 963877532842246168) (lf 130849266335812) (lf 99516071190675)) (node (lf 3825639461) (lf 8265096195010743402526) (lf 3825639461) (lf 3825639461)) (node (lf 123709890977949) (lf 98416223453204) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445950943288) (lf 8117288049742616723476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18144022454287) (lf 1035935128356700206) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389091357) (lf 8412526040109193527340) (lf 8389091357) (lf 8389091357)) (node (lf 15504023779) (lf 1112510065246175268) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 1044923081459761178) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 9298167918430513791028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608430249) (lf 129750358917200) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326241) (lf 7305703374689027883040) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355835527) (lf 3457381) (lf 8781695104366632828964) (lf 13355835527)) (node (lf 4228243471) (lf 9297996768450533867548) (lf 4228243471) (lf 4228243471)) (node (lf 52232641470535) (lf 9150593984532266614870) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 891790796243107854) (lf 2023669) (lf 2023669))) (node (node (lf 2080563207) (lf 1008913529384468508) (lf 990900775847329862) (lf 2080563207)) (node (lf 1515687) (lf 6862999535715749363752) (lf 1515687) (lf 1515687)) (node (lf 69825364451415) (lf 98418102239258) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599003) (lf 792714903646765076) (lf 16980599003) (lf 16980599003))) (node (node (lf 855771900802154638) (lf 878307492936286266) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228341807) (lf 8265105209906579554348) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 135801497845808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751809) (lf 96762392346650) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1026919682631073957) (lf 1144050657881211000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 876635) (lf 1080981570796044346) (lf 876635) (lf 876635)) (node (lf 893035) (lf 1044957171353976926) (lf 893035) (lf 893035)) (node (lf 3260715) (lf 891800692518862880) (lf 3260715) (lf 3260715)))) (node (node (node (lf 3154239495) (lf 3285391) (lf 8560181059691454447664) (lf 3154239495)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 1144046262183510118) (lf 8120868889) (lf 8120868889)) (node (lf 2007157) (lf 1044913185855504398) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 1135014319085289502) (lf 1062970465587003472) (lf 10268893333)) (node (lf 8120639541) (lf 9150449844055423057960) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 806234503990509600) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719085) (lf 8117459186528457113620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830169) (lf 1026927930309902400) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 9150422825756193669166) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 120952453627955) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260675) (lf 999907975236206618) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 9298113859841822457880) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 8412670166292385923136) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 8117234003248553295886) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309885) (lf 8781641058972081029152) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1204243) (lf 3187075) (lf 8781650074967428808752) (lf 1204243)) (node (lf 132503030833321) (lf 9150620974244193681436) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 990890333842407438) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 9445804900524521013262) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236565) (lf 878300894926897196) (lf 9445732885811436437596) (lf 18143888236565)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 1112516662047604768) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887647) (lf 8560289130689348747284) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1008911880453079192) (lf 1008922877850550356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231053472) (lf 7084387492795500675124) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500755045) (lf 990900781685899334) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 1062977062656868378) (lf 3227925) (lf 3227925))) (node (node (lf 15637749925) (lf 9371657643955939688476) (lf 15637749925) (lf 15637749925)) (node (lf 16040714383) (lf 963886881912307796) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 1071934784021938190) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162443) (lf 8560081973902582349860) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 90165322743844) (lf 286725)) (node (lf 8560118009301034123428) (lf 900812294920142876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107619411) (lf 1135023667752697940) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 7305631307199385174030) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3383707) (lf 108857020432452) (lf 14161191059)) (node (lf 1080969475564880040) (lf 9372062967922403770396) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057755) (lf 1153019920428040206) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023543) (lf 81369229377556) (lf 2023543) (lf 2023543))) (node (node (lf 6241361947) (lf 1026927928967725100) (lf 9445804943405474496604) (lf 6241361947)) (node (lf 137451705688242) (lf 1135039058768003112) (lf 137451705688242) (lf 137451705688242)) (node (lf 106390194929471084095471648) (lf 1153009474127978528) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445881521099734106334) (lf 9445777882225291624468) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 811043) (lf 1144030866671910996) (lf 811043) (lf 811043)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 1621361843598311464) (lf 1112518863621029958) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3162395) (lf 6493992592248802672672) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 1071946878650286116) (lf 4630683653)) (node (lf 7315267629) (lf 6862999529118679597084) (lf 7315267629) (lf 7315267629)) (node (lf 134705007206549) (lf 9150593983432754987092) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363505) (lf 8781388847497343172622) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 1071977664975962180) (lf 117110136316053)) (node (lf 134702322458773) (lf 1080990365010149406) (lf 134702322458773) (lf 134702322458773)) (node (lf 9298167940976811344076) (lf 1062930883168067604) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284664) (lf 6493992585651732906004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636696870927) (lf 878307492533633076) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389140509) (lf 8412553061706957799468) (lf 8389140509) (lf 8389140509)) (node (lf 1876069) (lf 1062947929356861476) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 90164517175322) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517413499043) (lf 131956697751652) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 9150449853951027707962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 140754065293392) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 8707655924293503942688) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490266265) (lf 3539303) (lf 891809487940780080) (lf 13490266265)) (node (lf 105015240155279) (lf 9150449837458353291292) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108003719927611542) (lf 1080990369439334496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 1062927584633323534) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 8191345269503022563398) (lf 14429659287)) (node (lf 1466519) (lf 7084387486198430908456) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 12013142042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9372081034554964132026) (lf 8781442893991406600212) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581552427150) (lf 1026927929907249210) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341855) (lf 8486529189186280128556) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 1044933531652653104) (lf 134705812644005) (lf 134705812644005)) (node (lf 141303956250817) (lf 1071953475719790618) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 88859811084653856798556166) (lf 6862945483724127797272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925325) (lf 9150593969139103825978) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 1112518865902731368) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 8781541979780278698016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 113811198697607) (lf 3391859) (lf 1044931877553176624) (lf 113811198697607)) (node (lf 3288703017) (lf 9298122869240100470812) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 720654009127665678) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 8560280120191559106574) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 878307491728326696) (lf 1071978764487606352) (lf 12416458905)) (node (lf 8120639513) (lf 8265096200508301541416) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 792721503333777440) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609606975724) (lf 990873288056635412) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123705863954589) (lf 1144021520621748288) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 954873083842953262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407277777095) (lf 135804584968260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 129749620490266) (lf 3547567) (lf 3547567))) (node (node (lf 10920940892388331929636) (lf 1080989265095852056) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 1080987068756918336) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091565) (lf 9445399576558056931342) (lf 139104396091565) (lf 139104396091565)) (node (lf 3547567) (lf 8707908125872637149216) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 1062939679261229092) (lf 286739)) (node (lf 1342130966965370924) (lf 8486258964412544385052) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698602707) (lf 131956697792612) (lf 14698602707) (lf 14698602707)) (node (lf 140203773255855) (lf 8560009904213916385294) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83417800140907063963435012) (lf 3178881) (lf 1062958370958917700) (lf 83417800140907063963435012)) (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 81371846623252) (lf 68725718556701) (lf 68725718556701)) (node (lf 974935) (lf 1062930883167862804) (lf 974935) (lf 974935))) (node (node (lf 6241361941) (lf 1135014320024813612) (lf 8781713156148537688168) (lf 6241361941)) (node (lf 4362559517) (lf 7822203208151649861676) (lf 4362559517) (lf 4362559517)) (node (lf 141302345474209) (lf 98417297096740) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 738678302235164698) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139394) (lf 1026930678283665460) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608659657) (lf 135804450734160) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293467) (lf 8117306070738196004896) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4765048839) (lf 3244383) (lf 8707854084876131860516) (lf 4765048839)) (node (lf 15906250925) (lf 9297969746852769595420) (lf 15906250925) (lf 15906250925)) (node (lf 134154714497172) (lf 9298194957620464107604) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303419314353) (lf 792711605111881742) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 954862087250813074) (lf 878296495806578716) (lf 1071978764487606340) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 8486276985408123666472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298154428528259072156) (lf 1071955127537877012) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523849851) (lf 8191093040436098662420) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 1008913530995081268) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658630516849915559964) (lf 8412580083304722071596) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 64328745951333) (lf 1153019921904435236) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358969569) (lf 999889283538255898) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125905692598437) (lf 1117019164512288870) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 8412670162993851039802) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 1112516666074136668) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424553) (lf 87966299488288) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13423149208) (lf 3178861) (lf 1044931877553078320) (lf 13423149208)) (node (lf 131404458745999) (lf 1026930676673052700) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885333) (lf 1144046261780856928) (lf 8120885333) (lf 8120885333)) (node (lf 2056419) (lf 8117459183229922230286) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 878300893987373086) (lf 8560289158177139441734) (lf 14429708439)) (node (lf 1368215) (lf 1080966176425066536) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 122052099334170) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067565) (lf 990873288056537108) (lf 8658067565) (lf 8658067565))) (node (node (lf 35736342749209) (lf 1135014320964337722) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 9298276000423524368428) (lf 17114341567) (lf 17114341567)) (node (lf 1062977070778040484) (lf 1071955129416925232) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9482770506747171700928) (lf 120952453627930) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503532199) (lf 1080966175351324696) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 9298185936127558189114) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 666610811921399822) (lf 16846282987) (lf 16846282987)) (node (lf 3408183) (lf 1044923081460154400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 113261375897743) (lf 3539315) (lf 8191345257408394657840) (lf 113261375897743)) (node (lf 97318524526761) (lf 9150593952646429409308) (lf 97318524526761) (lf 97318524526761)) (node (lf 8255168603) (lf 806234502782550030) (lf 8255168603) (lf 8255168603)) (node (lf 7852433461) (lf 8560289127390813863950) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707987) (lf 1026927928699289640) (lf 1153049056546455632) (lf 50031738707987)) (node (lf 16711622837) (lf 8265105207707556298792) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 87966299349024) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609204256988) (lf 1071938082557263892) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 106113677893785) (lf 125357748936804) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 9150539919346505515054) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 135805524607044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244303) (lf 1044956066809085978) (lf 3244303) (lf 3244303))) (node (node (lf 11342766245) (lf 6862900449926877265948) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 1080989267780206656) (lf 6375989263) (lf 6375989263)) (node (lf 8855504637150434525356) (lf 78069889187854) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260741) (lf 9445795903220870905888) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 8117459195324550135844) (lf 1204359)) (node (lf 3288703013) (lf 8264916049926136627228) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 136355549610104) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 6493992582353198022670) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371454885892) (lf 878307490654584856) (lf 122052099571780) (lf 83418980840616371454885892)) (node (lf 1466531) (lf 8264979101420431556638) (lf 1466531) (lf 1466531)) (node (lf 12839492372788973043740) (lf 135799618699284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 720657308803399700) (lf 2023639) (lf 2023639))) (node (node (lf 14832345237) (lf 109964250431534) (lf 14832345237) (lf 14832345237)) (node (lf 8389091381) (lf 9371729710346070769708) (lf 8389091381) (lf 8389091381)) (node (lf 140752589652128) (lf 98417297195044) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023808609) (lf 87966299193370) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894341157) (lf 1035951072684589152) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 135805256138832) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178785) (lf 8781388857392947822624) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3514795) (lf 8707863092075386617892) (lf 1630343)) (node (lf 3288719375) (lf 8264979100320919928860) (lf 3288719375) (lf 3288719375)) (node (lf 5839151175) (lf 9372081013107238862932) (lf 5839151175) (lf 5839151175)) (node (lf 1153054011731804336) (lf 8707655914397899292686) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2080579607) (lf 109964250284060) (lf 1153049056546455620) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 8412499016312405999656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 135800423710746) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 9445471637450629873684) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365609119) (lf 1116999922052169780) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 131954818514988) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 891811144321777712) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358772929) (lf 1153011673150554138) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1026915284316102818) (lf 138554572824700) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 876623) (lf 9298113878533520130106) (lf 876623) (lf 876623)) (node (lf 9150666052578913616040) (lf 1112519964609069148) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162411) (lf 1062937480237973536) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13691617436) (lf 3309933) (lf 891809488611885104) (lf 13691617436)) (node (lf 1071961176731410574) (lf 8265096193911231774748) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120885273) (lf 1080990369707769956) (lf 8120885273) (lf 8120885273)) (node (lf 1859763) (lf 9445624756539425865742) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1008913529518686238) (lf 9445795924111591833670) (lf 2214797333)) (node (lf 1515577) (lf 8265006128515753967656) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 129754385448986) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 1071938082557165588) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4362346525) (lf 963877535526600768) (lf 4362346525) (lf 4362346525)) (node (lf 12819226783) (lf 7896044228741662457902) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 5369266227) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 130849266237466) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15503581351) (lf 7896161310237346398232) (lf 15503581351) (lf 15503581351)) (node (lf 15906611405) (lf 1144046259230720058) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517284) (lf 666610814739972110) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178813) (lf 8191345248612301635616) (lf 3178813) (lf 3178813)))) (node (node (node (lf 5436219407) (lf 3449251) (lf 9445723854422925869104) (lf 5436219407)) (node (lf 132503030849705) (lf 1080989265364287516) (lf 132503030849705) (lf 132503030849705)) (node (lf 104576584825608357357961242) (lf 891811142040076302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114357) (lf 8781695092272004923406) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426366930962) (lf 1135014319756378152) (lf 8560289170271767347292) (lf 10404369013426366930962)) (node (lf 12416524441) (lf 8412724196293774934056) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 990879885126164512) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 8707854076080038838292) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 864779649745649816) (lf 138551888470140) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 869299194036617376) (lf 1080990366083891246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266164902) (lf 140754065293380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391763) (lf 1062971565098647578) (lf 3391763) (lf 3391763))) (node (node (lf 11879653541) (lf 8264852999531353325596) (lf 11879653541) (lf 11879653541)) (node (lf 13893165199) (lf 1135039060378615872) (lf 13893165199) (lf 13893165199)) (node (lf 69826438324327) (lf 999877188910268430) (lf 69826438324327) (lf 69826438324327)) (node (lf 3227975) (lf 792723699739787300) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597587) (lf 3178845) (lf 990882084149657636) (lf 1597587)) (node (lf 7315234853) (lf 8264925057125391384604) (lf 7315234853) (lf 7315234853)) (node (lf 5704818709) (lf 1144052857240010876) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363565) (lf 8117306060842591354894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339626131) (lf 1008913529116033048) (lf 140746078945348) (lf 99516339626131)) (node (lf 3557072917) (lf 1080980469405351966) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218709) (lf 81371847065620) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 8191075026037589147668) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52229017165851) (lf 131954482987054) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362510381) (lf 1080962878158569516) (lf 4362510381) (lf 4362510381)) (node (lf 15369789603) (lf 999897534573559844) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590849) (lf 1062937480237678618) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736546106338197510) (lf 1080989266974900276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 135805524607056) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 792721500716531744) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3359079) (lf 9445777891021384646692) (lf 13356032135)) (node (lf 7449468943) (lf 7822284264148849655836) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631495) (lf 9298167937122211463254) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 78070694838286) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 1026927927893983260) (lf 999907975236288582) (lf 5838725143)) (node (lf 1515671) (lf 7084360464600666636328) (lf 1515671) (lf 1515671)) (node (lf 69825364451359) (lf 135801497583642) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980598971) (lf 8117360107336654782484) (lf 16980598971) (lf 16980598971))) (node (node (lf 999887088878010510) (lf 109964250529850) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228341791) (lf 9371909854331165917228) (lf 4228341791) (lf 4228341791)) (node (lf 107598678058756990325784612) (lf 990890336124108848) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224686305) (lf 990888681219162138) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 1486246157188972610) (lf 9150548933142830039098) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8255299691) (lf 1112518865231642718) (lf 8255299691) (lf 8255299691)) (node (lf 3309867) (lf 8117459193125526880288) (lf 3309867) (lf 3309867)))) (node (node (node (lf 3154370575) (lf 3309935) (lf 8707755012281399296048) (lf 3154370575)) (node (lf 3288719405) (lf 9298113862040845713436) (lf 3288719405) (lf 3288719405)) (node (lf 8120967193) (lf 1135043461646352504) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 1062927584633421838) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 878296496611885096) (lf 1071977664975962192) (lf 10805780631)) (node (lf 4362543145) (lf 9298023796645367906344) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 738678307805233184) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 8191246162823429537812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092321) (lf 1035935129564659776) (lf 6510092321) (lf 6510092321)) (node (lf 4362477601) (lf 9297996778346138517550) (lf 4362477601) (lf 4362477601)) (node (lf 108203214782563847118798886) (lf 120958292295748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293443) (lf 1153030364848504858) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 8265105198911463276568) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1080980471687053376) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399468076) (lf 8191020979543525720078) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3326269) (lf 9445723845626832846880) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1812111379) (lf 3219847) (lf 8707908134668730171440) (lf 1812111379)) (node (lf 132504104607917) (lf 1117024659453181980) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 1112510063769780238) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 720657306387431444) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830107) (lf 878304193461829676) (lf 8707908158857985982556) (lf 2214830107)) (node (lf 516155) (lf 1080989266169593896) (lf 516155) (lf 516155)) (node (lf 70925010313249) (lf 1062947929088426016) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887615) (lf 8707863083279293595668) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008911880453062808) (lf 1026937276360065108) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 7822257255745224917044) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498665) (lf 1112510067527876678) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277077) (lf 1153049056546455578) (lf 3277077) (lf 3277077))) (node (node (lf 12416589993) (lf 6420223628153316507676) (lf 12416589993) (lf 12416589993)) (node (lf 6510223439) (lf 1008922878186094676) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090855) (lf 1152999578522566670) (lf 132507192090855) (lf 132507192090855)) (node (lf 3195211) (lf 8707655926492527198244) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 990882084149559332) (lf 155655)) (node (lf 3959808045) (lf 7822176177757792567324) (lf 3959808045) (lf 3959808045)) (node (lf 5839151123) (lf 1144030867007455316) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994799) (lf 720654011073822734) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 945853788350218387) (lf 3408255) (lf 990900775847247940) (lf 945853788350218387)) (node (lf 1080969475564863656) (lf 9297915704756752678942) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725718605909) (lf 1153057303823384590) (lf 68725718605909) (lf 68725718605909)) (node (lf 991351) (lf 990873288056193044) (lf 991351) (lf 991351))) (node (node (lf 2214830101) (lf 1035935128222482476) (lf 8707908159957497610334) (lf 2214830101)) (node (lf 16778748082) (lf 9298275998224501112872) (lf 16778748082) (lf 16778748082)) (node (lf 141302345490653) (lf 1153057305031344160) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 8781713109969049321492) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11208532131) (lf 1008923977362178134) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 8412580087702768582708) (lf 1630403) (lf 1630403)) (node (lf 1621361843598295080) (lf 120952453726259) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195163) (lf 738678304382681120) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3342685) (lf 1153011673150914596) (lf 4630814725)) (node (lf 7315234853) (lf 7084360458003596869660) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283858) (lf 9298167936022699835476) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347177) (lf 9445471634152094990350) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136348821) (lf 1144021517937393688) (lf 1153042459476590660) (lf 117110136348821)) (node (lf 828761849185206420) (lf 9298275992726942973982) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265136760400524181660) (lf 1062947928283119636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1121531563521933496) (lf 738671707312914452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915343) (lf 109964250480692) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389042221) (lf 1080966176693501996) (lf 8389042221) (lf 8389042221)) (node (lf 59930430972003) (lf 1112518861339328548) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304359002353) (lf 891802890870751258) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125905692565667) (lf 1117018065000661092) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 9298023806540972556346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 999920075568562268) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227943) (lf 8781442900588476366880) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11275534470) (lf 3178857) (lf 96762392510512) (lf 11275534470)) (node (lf 131404458762415) (lf 9298023790048298139676) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553853078) (lf 9298194964217533874272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 1071934784022282254) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 1144021518205829148) (lf 8707854103567829532742) (lf 10671546515)) (node (lf 1564839) (lf 7822257249148155150376) (lf 1564839) (lf 1564839)) (node (lf 123710025195679) (lf 16576544794) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 9445525680646158417940) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1035935129162006586) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 9150611975841031946284) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 1112516663121346608) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956119745) (lf 1153018270220419098) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11342766243) (lf 6862972505321892069400) (lf 11342766243) (lf 11342766243)) (node (lf 1695939) (lf 9298167921729048674362) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 1071986465699643500) (lf 15906726115) (lf 15906726115)) (node (lf 3375413) (lf 9445624766435030515744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 95668115988614) (lf 3424627) (lf 1062946276331094064) (lf 95668115988614)) (node (lf 4362477613) (lf 9371909845535072895004) (lf 4362477613) (lf 4362477613)) (node (lf 6376104027) (lf 806232303759261710) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 8707854072781503954958) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278484) (lf 109964250382376) (lf 1153043558988234832) (lf 828750302635278484)) (node (lf 12953526453) (lf 8412670153098246389800) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 1112485875721568288) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975708) (lf 999880487445594132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 106113677910169) (lf 116561655914580) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 1144024268192858158) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 127555362160708) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 130849266335770) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786378440740) (lf 1080990364607496216) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590573) (lf 720654007852548110) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178821) (lf 8781695102167609573408) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3293521) (lf 1071946878650187812) (lf 548883)) (node (lf 1342130966965354530) (lf 9150341751067296202780) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430134419) (lf 1144039663100477540) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017742) (lf 8707583856803861233678) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980732527781374738436) (lf 878287699444989976) (lf 1071965570347876420) (lf 83418980732527781374738436)) (node (lf 417811) (lf 9371720695450234617886) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 806234503185203220) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 1071938082556821524) (lf 2040055) (lf 2040055))) (node (node (lf 10805813397) (lf 878300895061114926) (lf 9445795942803289505896) (lf 10805813397)) (node (lf 8389140539) (lf 8412499018511429255212) (lf 8389140539) (lf 8389140539)) (node (lf 140752589668572) (lf 135800692441124) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841401) (lf 792721498568917018) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 29140078370853) (lf 1135024766928781398) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463387459588) (lf 1144024268595511348) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608659625) (lf 122057803939920) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326235) (lf 8191093047033168429088) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1171591) (lf 3277151) (lf 8781641061171104284708) (lf 1171591)) (node (lf 15906218149) (lf 7084387479601361141788) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653364884) (lf 1117024663211278420) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464107210014896) (lf 8117360104038119899150) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 954862087519248530) (lf 878297595318222876) (lf 1153043558988234820) (lf 954862087519248530)) (node (lf 1098977826827436180) (lf 7084333443002902364200) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976408625308) (lf 87964353036314) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615723) (lf 8560027921910960783380) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606352326807) (lf 1026927929504596020) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126495326236) (lf 1080969475228434476) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 59930430971973) (lf 1153057305299779620) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358969537) (lf 1044925280483049498) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229469349) (lf 1135033563021803622) (lf 125906229469349) (lf 125906229469349)) (node (lf 15570903238) (lf 8486457139288823463994) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 1062970470351863900) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457321) (lf 990879885126303776) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409180) (lf 3195245) (lf 1062946276330995760) (lf 1409180)) (node (lf 855780697969049742) (lf 1117002669220626460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167513) (lf 9298276029010826690656) (lf 5839167513) (lf 5839167513)) (node (lf 2056403) (lf 8191246159524894654478) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 878304192522305566) (lf 8707863110767084290118) (lf 14429642887)) (node (lf 2023591) (lf 9150422822457658785832) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 122057803939866) (lf 122610245099679) (lf 122610245099679)) (node (lf 8658067549) (lf 999880487445495828) (lf 8658067549) (lf 8658067549))) (node (node (lf 4362346527) (lf 1144021520219095098) (lf 4362346527) (lf 4362346527)) (node (lf 12819325103) (lf 900818893197967406) (lf 12819325103) (lf 12819325103)) (node (lf 1099005867797004452) (lf 1153019922709741616) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9482770506747171569856) (lf 122052099473434) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11745419427) (lf 1080969473886257176) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 9298194943326812946490) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 5903624714399380570126) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 1062937480238071840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 927837191354310790) (lf 3252619) (lf 8560280138883256778800) (lf 927837191354310790)) (node (lf 106114751783085) (lf 9298167905236374257692) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087579) (lf 792711603165724686) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 8707863079980758712334) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286226) (lf 1035935127954047016) (lf 1071986461069115472) (lf 10404224882845128286226)) (node (lf 12953526441) (lf 8412679160297501147176) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 98417028759584) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 1153002877057892372) (lf 2089087) (lf 2089087))) (node (node (lf 123705863938201) (lf 126457260564582) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695665) (lf 9298113871936450363438) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 130853897093188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375377) (lf 1062970465587003418) (lf 3375377) (lf 3375377))) (node (node (lf 11879653543) (lf 900806797361922076) (lf 11879653543) (lf 11879653543)) (node (lf 7449731087) (lf 9298185939426093072448) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368015970476) (lf 891790796242763790) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293509) (lf 9445804910420125663264) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 8191246171619522560036) (lf 1335431)) (node (lf 401453) (lf 8412490002516081475612) (lf 401453) (lf 401453)) (node (lf 5704933445) (lf 138554572865660) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762097385646) (lf 738668408778031118) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840616371656237060) (lf 109964250251288) (lf 127550328799300) (lf 83418980840616371656237060)) (node (lf 1466515) (lf 9298023791147809767454) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 891811142442729492) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2039929) (lf 7305631310497920057364) (lf 2039929) (lf 2039929))) (node (node (lf 120957017759892) (lf 963877534318641198) (lf 120957017759892) (lf 120957017759892)) (node (lf 3959791645) (lf 6862999537914772619308) (lf 3959791645) (lf 3959791645)) (node (lf 6913040483) (lf 135800692539428) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 990879885126008858) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88253503491431971867082756) (lf 131956428505155) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 8265105214304626065460) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 129749620490291) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211553) (lf 9445471644047699640352) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134610055) (lf 3375461) (lf 8781650068370359042084) (lf 10134610055)) (node (lf 7449485359) (lf 8412553052910864777244) (lf 7449485359) (lf 7449485359)) (node (lf 6376054855) (lf 8412724221582542372950) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011597586608) (lf 8781442890692871716878) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5838675991) (lf 954870333855924252) (lf 1071986461069115460) (lf 5838675991)) (node (lf 1515699) (lf 8486285992607378423848) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 98417296834586) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 792714902841458708) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 1135014320561684532) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 8412670155297269645356) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 1112497971423395888) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751857) (lf 96761587040282) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1026919682362613922) (lf 139654084452478) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 745539) (lf 9371900854828492554298) (lf 745539) (lf 745539)) (node (lf 1925227) (lf 1153042462899437660) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 1071944679626932256) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13691617436) (lf 3342701) (lf 8117459201921619902512) (lf 13691617436)) (node (lf 8781505959783715618958) (lf 8412670146501176623132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967253) (lf 1117024664285020260) (lf 8120967253) (lf 8120967253)) (node (lf 1728691) (lf 990869989521752078) (lf 1728691) (lf 1728691))) (node (node (lf 10330428900450345598996) (lf 1035935127282958366) (lf 999920069864292432) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 8412580081105698816040) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 135805524607002) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 1153002877057794068) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6509830173) (lf 1008911876090257472) (lf 6509830173) (lf 6509830173)) (node (lf 17114325167) (lf 8264979110216524578862) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 12013142084) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 140746078847002) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 8265096191712208519192) (lf 15503515783) (lf 15503515783)) (node (lf 1810637) (lf 9298276008120105762874) (lf 1810637) (lf 1810637)) (node (lf 1639370194860933164) (lf 7305577264003856629774) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3244349) (lf 8560280130087163756576) (lf 3244349) (lf 3244349)))) (node (node (node (lf 5436219425) (lf 3473785) (lf 8560289146082511536176) (lf 5436219425)) (node (lf 132504104607919) (lf 9150611967044938924060) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 98415820800014) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 8781713106670514438158) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501148690) (lf 1144021519011135528) (lf 8707863122861712195676) (lf 10404369013426501148690)) (node (lf 16711622825) (lf 1080987067146305576) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 1112510064977739808) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634616894) (lf 8781641052375011262484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1008894837821505688) (lf 139651400097918) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027620231119024) (lf 1135039059170656302) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870067985174806694) (lf 108863664291910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178773) (lf 1071978764487606298) (lf 3178773) (lf 3178773))) (node (node (lf 128104984289445) (lf 8412426952121298173980) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040845519) (lf 1144046259633373248) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 1044913185855062030) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260743) (lf 8117360116132747804708) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597603) (lf 3195229) (lf 999889283538616356) (lf 1597603)) (node (lf 892973) (lf 8412499009715336232988) (lf 892973) (lf 892973)) (node (lf 7852433429) (lf 8265105231896812109908) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107185) (lf 8191093037137563779086) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670547) (lf 1026927927625547800) (lf 999920069864292420) (lf 117108525670547)) (node (lf 7852171301) (lf 9298113863140357341214) (lf 7852171301) (lf 7852171301)) (node (lf 123709890928797) (lf 135799618797588) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 8560009907512451268628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 34636831121423) (lf 1116999921649516590) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362510365) (lf 9297969755648862617644) (lf 4362510365) (lf 4362510365)) (node (lf 15772475619) (lf 1112511164757819428) (lf 15772475619) (lf 15772475619)) (node (lf 70926889394241) (lf 1071944679626637338) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274414894044227608580) (lf 1144037463741677664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 9298185932829023305780) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 130853897093200) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 8117360113933724549152) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11342651527) (lf 3408231) (lf 8781713118765142343716) (lf 11342651527)) (node (lf 91277957943850287122137102) (lf 7896071240443822080028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976533143) (lf 9371954913417183887446) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 990869989521653774) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 1035935127148740636) (lf 1062958370958999622) (lf 10268893331)) (node (lf 2023609) (lf 8264952085320225423400) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 12013043738) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 8191147083631627206676) (lf 17114816731) (lf 17114816731))) (node (node (lf 999903581619609750) (lf 954870335869190202) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341883) (lf 1080987067414741036) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 1112510066051481648) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224686273) (lf 999895880608120858) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3154452519) (lf 7084252369413516525592) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 8412724206189379584058) (lf 1695949) (lf 1695949)) (node (lf 909419) (lf 1071978769118249054) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 8191246169420499304480) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5301854223) (lf 3342703) (lf 8781541988576371720240) (lf 5301854223)) (node (lf 35737416622121) (lf 9371900838335818137628) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054145634328) (lf 16576446515) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121131109) (lf 1071934784022380558) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 878297596123529256) (lf 1153042459476590672) (lf 10805780629)) (node (lf 8120705081) (lf 131954818482216) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 1112479278651703328) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 8707754996888236507156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87046201075363972919820312) (lf 131954483134528) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8657575985) (lf 7896071250339426730030) (lf 8657575985) (lf 8657575985)) (node (lf 108203214755541699262988326) (lf 120954265763908) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 120952453726234) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128485) (lf 9150548914451132366872) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 9298113881832055013440) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 8559955861018387841038) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 8560289137286418513952) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5570256915) (lf 3416479) (lf 8781695110963702595632) (lf 5570256915)) (node (lf 132504104607913) (lf 1135039057962696732) (lf 132504104607913) (lf 132504104607913)) (node (lf 1126021967399051474) (lf 1044933529370951694) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16443547829) (lf 738671705165348884) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521691) (lf 878307491996762156) (lf 9445777921807710224476) (lf 51129505521691)) (node (lf 483355) (lf 1080990365681238056) (lf 483355) (lf 483355)) (node (lf 8657838161) (lf 1112518861070893088) (lf 8657838161) (lf 8657838161)) (node (lf 141304358756543) (lf 8781650059574266019860) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 131955624009812) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 8264979113515059462196) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500754985) (lf 999907980940656710) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 1071986461069115418) (lf 3293461) (lf 3293461))) (node (node (lf 128105521225897) (lf 6641584557038233780252) (lf 128105521225897) (lf 128105521225897)) (node (lf 184724396580942) (lf 1026937276695609428) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090799) (lf 6051252710184853962766) (lf 132507192090799) (lf 132507192090799)) (node (lf 3244363) (lf 8781442902787499622436) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p36734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ec85d8f59076604148d880f1092a3b6403d8415021e479a8f1c50b23c548e638184d8a46f17fc1e952358df61852919c66f0dd548c635e8302a45f0e2c32c522ba43e0ff491580711c95488617f832ea43f0ff4910921ea45b2b441848ac2a4570ff47dd521f87fa47f490f920aa4530bc41ba521f8232487a272c4e50925489e1da920ea44b455c426522381c60b4a910cf59020a040485d8af31db146c61d991b0a43f0ed41d990bf1eb248762ec884d10f61e1417f80f2a403037c02451fd844a42fa8fcc853065e3b7642d87d887fb0ed41f182172402046476e8e510bb22134429887b10b61e1441183fd1bde47e407c810500a20f5c72651f9876603c4249807d1c9a2bcc6eb51e781be02aa76ed20102320f7c8f3813323fa3d6c426887b0f0a0ecc17f80f3020a04048628af31db9479e900821707be0f6c03b91f91f7e479c426802f10f601ac3da9210a4331bec23b83d7022a141c253921909a5486e31086f90c291e6642d8798903f21f440f521988461112900c3e307c2085c1ef83db076a0ecc900920b1ca639447278e55241a1764726885310b6208c6f7810507fa124a90bc1db008d48564299213a2a2124a908c3b50466483e17f820ca41b11dc37d850709b1480638683df07c20f8c1ed83b5076648042ec885310b6208c1fe80772412482c7298e4f240e393424981051bdd482e1ed91fea41347fc70252078a120f5c089847709b2129c2558701240b19e437252038216124a900c3e307b639448ffc02f00d147f61da91f7219d47ee1eb811300a147e61da8fc323ef08942ec51f58d2a1a4426e51f387860efc8f8c6950d22134a8f7c52f0a6640fa8f6c2c30caa15c28f5c84b072147a614c81b6a3cf04cc789478b90b61e2a8f2c6250c29478e37d84d8a3c317648efc4db104947761b5837105a5476e1e091d9852e0a5401051d789e614047ea51d581ca01228e9c6c70bb113ae27591d309d213cc87d51d389d6437c27090e689d713ac27f84f521ad4746025804905ea039a8e7c12d02620b4a8e6c1c12225136e418885489af136c1e484d6a3970324221517d8d220d4c8be47098d221c228e4c29101420bac155430185260c028e3c5090955201640283bca38b1fa4404430186a20c02352c68f0d4910c63478430a3870d341bb51c18d3238ca8dfc68f0b522052354c68f0d5146f61778046a37721f4427513f8d1e44fa8dcc2f9227d46de2d591b69107221444151b78d1e0bdc35151b588de049c07851b382e20dea8d8c07d01e11fa643e87e8886316bc21851af819a46b62048444a35720a443d8806a35316548d3c1cd0ae546961a481c904e6093a8d1c68f0b4a1a8a8d0c68f05ee19bc2d586a2a33f193c373519d86ae184a8cdc2ef069a09fc1bb5199814a129a897c2b5225e1ea28cbc3532239465634886b70e09464e14882e70cf60aaa8c8d18903d11ebe43087aea23b0a4c88e518f849e0aec1bb518d8bca1ba2439c87510e50abe14882aea31718141295181852646028c4c7af10c221da8c3c29105ce0aaa8c2c5e3036d460e2f286e48fc703040a0c34b027504f609e82c902811d963b287e2a3030d1c180484390c2210a8bfc68f0ce245fc15d86a290c71a3c33a82ed0d451d9e3b388630c7145fe28d8572a2fb1b0438447cb8ece1f2c15a517b8fc21eb643a87ac907b221441e51798d6e19623c1c6b70dcd1d8e3b18782a2ef0a4c34886c10cb10aa614882a8855b0a4415651758d160704170911303d2095641e88850f51094e12982c704a945ce088817ca2e31df4047516f830e07623bec7ed0ddb216c3be42a785220a9a374c6ed0c7a1ba2501ca03157a0c4c562516d85261af4183516b8d1e19c44ec516985260c0256ac6790dd52b4e56d8ad308ae2b52571c68f15c5154e34981d10a4215c22a6c54d0c7e154a1bfc419083a376a1bdc37f05720dea8b3c735069a1c228b2c10f00a1458e051805086df0dbc1b482d290971fbc2c1875f8ebe212a8b0c22f22bf0f64029515d90a2456e43787ea95f30b1c1bb4af387ae0454028481585e61aa23e0c7e910fa205211fc23f056a1f0443a87ce874f0e1c1d34aed8d1e10c617b86a8885310a4320843093c718f4327842693bf08a40294575839a15d24ecc2f70d4d275e4eb89d913be112c4f14ae9814a10b2572c2f90d512b8e17c86a693bb27745798af908962ba24eec9dd15da113457249dd88a2115c57149d793aa277422689d693ab114422b89d4a2b3075428d8570a23f01a4035804b009203341aa82f5223d455e43d87b4a2ab14bc2eb515385ce0de28a8c85b1045453e1c18537004e0e428a6c75f0f79452e2e283d2a29320c43f7514781be02a28a2c02707060e440ce91438fde1e8e41887a28f6f21f43db5125a24a1eda8a0c5bf046e082a89fc66f0d4944f601381df0a66066a89dc201009544e617a8204a26f0bc41be513590fe21923f8c87b0fe144ce00b804aa26316ec2eb47c7856a1f1c897c8850f9544b60fa804aa25707ec025476990f61da2894c0dd05a5449e43d8784a24b21f43b5479f90de1e7a891c5310bad20ce41a8832a2430264010511f8d260734169511d8d820c1288dc3fb00dd4466178816d01cd182e348860b222f07542bb4c5998b22c0e2be8b02a22b031422141f183fe07c416951138a2e1572888c1a10041) (ReplayFast.packedGroup 6 0xed41d990c30f861764429885b0fb2208c1978d8f14811f0e1ae822504b60f6c1d986c70d9a1b4486f8f5f148203cc3c2887b109a1f0c3ca90e721b2188491d84df02be034c0179209008e08cc0ed826aa1cf0ed48aa9092a18708941f383dd076a0ecc86190dca18b08941f483dd076a0ecc5f9920b1cae430e3688d918bb2214c42d88231b1f13dc2494bf381fa042c7af4a4585fe3da2520c2ff1ebd28fe00b81b48f2f08941cb805f07ba0ed47e486d10bb2213443d87850f6a017c1ee83971f921e5c0828f148f2f017c1ee8f150a070ed41d982ff0933363c07a43978a061264289849900be140c26f83dd148a0d741cb879701fa3d923cbc3e907ba39741ed91ff02322bcc7b290c31dd50e5e02f8499148a0d741f483dd076a08941cb8e610d9a1764429885b0fb21e5a427caf31bb11e5e8738796872f017c24c8a45072e017c1ee9236872f017c281849904b60dec522835d08ee0f5c1f383dd07b6213c8ff811909962fcc4598a43147e0f4c1cb85fd14812fce1eb84df07ba0f6c08a84a11b221b345fa896317c20f4c1cb85fd17e5364677790c31ed129161f483dd07b60ed41d98fcf1fa6381c11286cd0bb2213443d87850f6a29148ff81191e2a03dc6c7c00d041d291617f8f148933017c28183e507ba141c7e58499020e2bcc773449987ba0f942838fcb06ba36441f390e504b6431408c922b1b1e11e424d84990882290c51e8a3f0e861134522522b8a0e0d2c1ba82bd027d363e2838d911b1e137c1ed9241022a48ac39e8a42a4833f2c77390c31ec148ae1eb9240a18746c406a87852186057a862c3e507ba0fa49058e58909f43cc31986cd148612845fa450380be0fa41ee83b5218a140c72e8e071cc208941ae86cd0bb2214c42d87d9109e439e07e8df0909f0f741f48797865e0bfc6f8450387ca0f741da850321ce438c7e586cd06be08942ec885310b61f6492883e507ba0cbc17f8f608a07096c1bd83dd0a063f3c1ae821707ba0f9c877847707ae0f6c1d9879702323d9407e884f0d8e0bfc908c32f01e63efe89387d4909f03f41ee83d707b612ac08a8eeb23621e3441887bd242248223cbc4d900da1814304895f07a5140e23b83dd07b60ed4112922b1f7e1764427885310fa216c3cb87c50fb247fc08c8503246f2bcc92b450386ba0f741ed832f05fe3da40179209046609ac0ed804701a6140c0af4fbf87ae0f741ed86c70d9a12ac07c81151dde3efc7b4522b844a0f9c1ee83db076a3f4c7e886cd0bb2213443d87852456046478a8af3248948ae23b83d709b201b403486092491431602f83e707d20f941ee83db218a36748718e5d21de3f3c906835d023204dc7b280fd07ae48649158eeb0d8e46c43c2887b0faa085c91050c580be0f9c1f483e507ba0f6c1da8225218a1764426887b0f0a48dc63c8e591cbe381c23b86fb241a134c08c80cd2432376408391b11be148de1da82250bb2213443d8785246e0f741f28fcb07b649445798ee723fe04648d88f60a46f0f5c1da82250bb2214c42d87d9109e21f43e2884d10f61e141f383dd07b611dc927835d24aa1bec90684d3027204dc34a921924ae0cbc17f8cc5005e4824119824b04d60b4c0ed804705f20bc42228753071248da92bc0fd020e3a1292ac3db15e63bb48ff8107023246c47b3524f87ce0f741ed8cf31fa2483408c81371e2a4864922ce99020246c2862c05f07ce0fa41f283dd07b61b1c1eb924507ae1b1c02f83e507ba096c1ed924f1f960d7401791ff2412014c1aa8231027e45a48628f60a4a714942eb525181fa3d82927c3d7044a0f9c1ee83db08ee48ac25580f9022a3bb47df8f66a48b31e472c8e5f08ee491291dc6fb2475493627b8490a49703048e8524980320f4a921c81f101148fe427887d101148ee3a8874b05e60dd409c824d09b20f4430a522ba41a04dc91f47eb876a0ec48aa852f109a214443d886f0f6a1fac105800507211de643e8778a44f1a0c32c521f839209428d7c695235d452634a80cd0889435604a877b90de1dea4e4c9c9062a272a864c7851afb21ec3f34d7981ce0aec1284855a2aa14bc42a91490719017e02f86c704b60f6c6be90bf2456089436683d71af242f41f68e4b23f63eec1ae802f23fe48240298355027e45a41188f59218b0af406080c705fe0dd4023893b2221430e43d87949af3430c1eb83db08ee141c25284ab01f2045476c8f591af23efe8ff9209023208cc8d8878d10621ef49134d798a0e11dc6bc83db1c960fbc860920d0df6490a6bec05f07b60f8c1f083df1f7e487c8628d7d00ee49226bed23b0d8e04cc0368069007200dc6be86d11b0a360c869924b21a935f60998d7b1afa4324865924ba3ba093428586fb0e9e05ec17c82d2a18b431436890cea4933f0c3688fbca41300bc0354fbfa3f63efa8e3c477238d3efe1eb83df07c20f8c02f86c707b601dc7e18e051f8a3efc90486cd026e48fc7e35247805e012a3cdc7df0f35491690686fb094a490e8d784d2a483045425688b3084a108c91e83d2a47f11dc28386fb094a134c8d6c695235948f62e685cb0cb148ee36686cf218d48ae85f86d12175487e72886d11c9947f691382ff23cf1eec3c580f2a1a30ff486083eb21790ff61f083df21a1017e1fe922b23fa487c1da90bf1c96176402f884d10a621ec42d87851046)) (q (ReplayFast.packedGroup 6 0x188443386fb24f94aae37d84d2a55301f408180f0a54f0b4c952c0c701960082951c063224a082a950c11307ae015294fc6cb0bb94a7600a8048a537060410552998fce11a43d3529789c2124294ac03500414a4e0438020a5231b2c2ec49d58f6e16ec11a89d50f9d1d862dd81810ec22012947c7f107354a361df8050a5171e9c4265281a502082a944c7a7250f20742485285a492011a941c5d722ba49aa940c7bf100949fe3ef8888a4fb0f44307527b8f2e20fa93cc201050949de11e820aa4eb10641c75273830e0082938c46901e549be1b98625050949b62b6916ea4d710841c952558df61d4291cc85d0bf1486e8938469243603c2918d12708d203d490dc00f0f4d483623491eb80fa03d28f1c55707391fe61ce85f910ba1fe28e6c1f5050d447e0fa8046a2270d9c92a50d18b3e0a1a581c0df008d2ba6124806a93ab004410540d981b20384169488587ea00ec03745678ace076243fc5bb10fb08d4106487b8b7208e42fd45658aca0e9a43ac1ef03fa0b4a437c3f5007601a2436c38323d521ae017911e90d3173490d486787ee478a430c3f72471216e34591cc90931a04574483b88ba275241cc68b2225157e345855e8abb1a2c2ae438f87060e3a1c9c38307250e361c1838c87230e0c1c8469b8d0e1a6a37bc6890ded1bce34486f28deb1a2437a4399870a0e621cec385073920d62bd8b0285430a24150439b870a0e6a418c29324611ff686883fd87ba0ff23f2c3f724191ece3f287b28fbf21d43fe477590ea1dd23b0c7df0ec11f763ef87dc8f7f1f7c3df47a58fbe1e923c7c7df0f1d1e063ef87808f9f21f43e74475906a11d23b9c8350ee520a6430883a8f2f21fc3cb408190fe020240dc87f10711e4644287908fb720c43ed481990b620620e2c86f03891d664378758902f21bc424480390de205a3fac86f0fe91e9e43d87a68eaf21ec3ab480190f620a231cc86d0c711ffe43586388ffb219c31c47fb90d218e223ac81b08e90ef640083bc8fa31ffc1de47cf8ffa0ef23e6c80307791e9e3fd83bc856b1f4415a47758f9e0ad23adc7cd056907163d381c481031dd404040138eb6004a3b0c76100251d763ae80128eb31d6400947578eae004a8dcc68f237146fe3a291bea34f1a4c8d351a98d2646a28e5c40f2395468e17b91a2a2ff162c8bf519b8e66466a8b3c69122cd2056347881493b31a3c4ec51598d2645622bac6930ae90eae1c383aa8e0b1a44382430785260c1a383c6910e0d104e1c484128d4f1a3c35346a38d1e1a8a350c68f0d411c2e348870a810f0a5c04342ab85220aaa2b9c6930ae5445e34991168aef1a4c2bb456f8d2615ba2b8c6930ae10ea61c383a8874b0e1c1d2418b852a062a88ac6952229110634a844088931a5422444438d2a110a223c695088d48ae1fd922aa3db192c8f651a18e6e46828b5c5a522d520be42d882ea4d31a642c3526785a60384151c2a3015149961f983d2a43b11ec90e526381ca07f4023525981be1e140fe81ef239e49640ba5261886e0ef41cd87fd10fa1fca92fc24122dd497612082d290bb20c442e525b8de217ea92cd1cf06ce09cc169803700cd490606f9240a4ab0db49245251823205da924c0312491493e1b382470509492601982d2a483490405552458b7217ea920c015008d48ee1c89237a2ba175a919c6d1092544d615a8639226a1f328fec3b323f948ae01c824b00d5488617480a8a43b11e432c50d1a1a20f941f390e4a433080c169521585f21d4a908c20d241745343c65207853a02523e9c2b50fca1f4a8d8c75124661d4a3c3c87d0f0d439e873810502163c52873cfc901fa3d7a2d9c5b50b66146c2bb50c587120f4a7eec21322a935f66be8105021a37326becddb020237ca572c95912ca1c544b043b1804a0ecc1d88421092a0e3c411c82310b61fb242ac6d10bb11ed66be87b4909f0ae412847d98a4a06da3e1c6cd0da243ea3c2c02f008d0c16149835106091c061da83b30da21f0a222c68f15c90c0e1498302872f1b343688fdc82f30ed41d8885480bf0e5c02f83e707d20f941ee83db21ce31e472c8e5f1cba05e40978df10f0a03e408081051bb2395c90c83d70a1211dc25384ab0cf2108c37284450e02134a3c2c3dd07d237c408c8225076a0ecc3c290c51cad1e161ee83e907ca39646f88119044a0ed41eb8113238e1b1c2ec884d10f61e148d8884e82f3017c1f383e907ba439c72f83e51cb20e5c1ed8179240e395c0828df082f3017c1f483dd21ce397411283e71cbe0f9472c839707b60ed41d992071cae1b442ec885310b61f644118493092a137c6f8817906b648820bcc179021e106c6ec5207a41a481a873c39700be0f941ee90e7241604cc7b091fb020a435a873c39700be0f941ee83b50766482c08c813321c63d848fd821721ae4316368921ca1871a54222484190ea21026c8c2f1008d363e0ae849297e74824119820a948307e4432c0e3008d1f0e90a85d88f2f219431c439780be0f941ee83b507660e5c3cb90d721c63f2c368810b044a36423dec3b324211e5e02f83dd0f2e0fa472e83970f863d9408c82171f9e436c08583db076a0ecc17f80f30f1a20c43de9209046608323e1c3dd07d2482c72e4797872e017c1f483dd076a0ecc11287970f86395c368810b1b211f0e1ee8bf3218a04641ae822507ba) (q (ReplayFast.packedGroup 6 0x4f4c71092fd2066119c81084e327e60efc8ff900b02321084797849127da4aa29f9d3d31c424bf4819902107be47ec815805327e63cba9e9d3d320414fd64118494a7a747ec81583e31e5e1b449f993d300a54fce23493d11d5e4f7c10982ff0b7648343c6878b229a0ef400893daa7a32bcc81593f31f22043c9e893dd0da240e29f9d3f31c4201cc81053f3a7e640cc6918d21005e0fe49ae8069026e4cdc97dcffb00ee40826c7c11902364bec71047dd8fba209a3edc78d224e1f6c40e8d8f065d4f468b2810f27be4f4479753f395e640ac23384e120420f7c579902b27be402c20c93f189224fbe8a8880d07fd4fb63c7882681c303841b6817ca7d710649f4c38f27c3208c24853dfa7c24f7a9f3c4e307be119c9f2c3ff27c74d8440453e195e640ac0828f2ea5b3037c1b3836d25ea492404192d8a7bf3abc9ef81071f214f7e75791fb021a40aa9eec3d900a14f6e2dd820ea7b347141c753d78092012c0608874a7ab11bc9a8537d9a463484946900b0492091481d804f00a216ec1f083bf07ae47fc9be902b1d5e046496887e724363cba946d28d241145ee16e917aa7a340849ea8e2107c60f5c815846920160e0c1ec903909e64f4424953d587ae40ac234902107b240e41df91ff26be482402793d50926138c27d903302663e429eac233023211a46918d21104a20748a69127255203c4757800d26fa4d6c7fd53d3809e03e41eb902b2016043c7578f2f084211a424a881d224e0bfc90653d1a6ce20729a1c3d926854f3e1fd9208a79b00bc57453cb838215f40f349d9836606d42ce88628e0b1c2c38282b90c7a1a922f8c5af13b117ae2f583c50be14f2630181d50ae1459e2649166a78f00848ec81cf05a545ee0f4917b06c91ae635c86bb07a50d0e1a186f4a78b15ec41c53c3849a04c403653c1846e08322b2c3ad006a15929dfc3d70226129a9dec17106f14b7601d92dca7771ab437a53b98c7a1904264844305921c229dbc67b23914ed62e285eea7671adc38444e588ce13929d8c47707ee0f4a9b2c38526c94ebe27183fea75b13e41ff4485890a17529d5c7a7109a17623e4c7af0f914ea61a88830a74f04cc0bd53a587a2129a9d1c50725554e8608a8056a73f10cc955539d82260152955c3f725554e6e1de9399a2a2123a9cbc68f0b614e561cd933f08a6023a9c9c3f9026601a28f4c23300d9024e8f48092a7230dcc143538fa436201a9c6c7a7100d1d8603e84690ec14e2e10e85bb0a62175c0cd87a58f4a215a9b2d1e30b724d929c4c80707fd0206040875a833706040cd53878fea202a9c2c4690f9d4b0603e92c0a7070fc41d3523b870648ea9b1c67f26c54e060fc81ed22224dfe04182d2a6fb4cdc13680c10f0948e691c87cca6f74b0c07a5379a5da130a95ec41925794dde1119376a27b009c89e53778b724a2c99d53518b7620143c787bf26a14dd68a1819aa65b08649965373a49a208c1c752eb87ce4baa9b8d25d26df04dc0345351a6a203c29b6c5bb04324a2c2eb536b87f201a29b4c0270a6e0e4a9b3c5bb0f4d4cbe95e8003265d4d963fa87d0a6c706c415453618b761f3a9afd1ff06aa48229aec3f9027247fa9adc5bb0432082a9acc23526af16ec1055355822e01429a9c1fb036d4af695e838e90d70fd401a886aa6a30034105534f88424b4495ec82325794d3616d869aa27b4b4c8a1913ca47714bc91d534b8f6a0e429a4c07d264b009499244ab8956129c33c86b90cb14d1e03e931aa68b1b041a98706a5a300949685343845a014a9a0d1510779492e9258048a67f112c1cd533d8f16004a926c41924994cee29b930aa66f00bc92e8875266d4ce6169933781c61e1299ac0cd088d4cce21b87c1871e1f0422f521983e64862998c62b0bdd4cbe234931b09ce4a1e8939286a65b16ec8aa532b88de4ca61f587a690d70e9443583a6a4bb01a492e806aa64f0bac1555325883a4c343be838e8f031e04413442388461722991c02f223d4c8609b813905a549761aa925ca63f00bc89652bd89ce4af20d4c1a900414c7615c813ea637047498cc46f01e14c5e2df820aa62b0fec03451e387ce478a989c0e324914c4600b81b6a61b1074986530f80fa023a986c0d5011d4c2e2dc85d6a6130f543708425095915961f98564a60f45343ae530587b208bc02b405587b208b402a53038ef61e22974c67525d14c0621b92f6a5ff0bbc10252fd82664bee1fc91fea5f30fec91591cf23fd2ba61fd8ae8a5ef0f9c2ab83988b9317242e38658a5eb02a405592f38d020aa2978c7f510414bbe21b839aa4ef16fc0c09276a43b487432c85c907a54bb63e7882aa5d716fc3e752b987ce4ae2974c2ed0d494b9e1ea85e9218b1b8436c921d218a1962972c34f10614b8e2df87a6a5c3046496fc3fb23fd4b761fa806aa5b700bc0b08131025a4b6643a8046a5af1b6c32c52d587aa1b7c2f452d38a660e42968c421071d4b3e29d88290ff51b9e39286e6a59b0efc1e585eca59701a401b82d2a59318a42a752c78fda4b163768094a5871e2c1de52c188de20143c780f0a57f11a407a52bd88ce1242894c0e522514a5e2339296a57314cc95c52bb8fe21f9a95cc3910aae1f9c95bc7f107394ad631485430bd94ace26187f7905e1fda958c229009d4abe01a92ad83f6011a941c0252505102e2058086a4fb) (ReplayFast.packedGroup 6 0x42641248631209e5124a3cc0751c8951268468249209e00bc03b8fb525fa47eca3b90ab2146034c06f84e31da6106c21b93d32892117aa3bc0490b5a011aa3ac181228151ce01d8020a47b196491e838b276147a623482ff288600348f45471879e1862197c35f065d4f062df93c0a8df0fd401d886f074a046421984c2a8c31cfc0be545985d60a9a9d3d2dd10de0d5401d83f5070e09246b58d6d274e0eb484c86312456180c1d580cd05a65164a30546d80ee3ed2a30c249209e01dc7da80e5008d5166124904f1ada07e403b8fb525fa110c8e5865328a7062c01053a79ad621aa9c1c0350095485e0398fb4849342649d38809103e4e0c1248e4500e63ed48fd90a3242e03e40878f531da611a4a26c41b092109269c193a71016200c407885d10121edca2c9099289a4f3485b85bf0492428c1eb89df00a6403410981811ea60bfc1074249805e011c1248d6b1ada16fca29908d25ba0fd443783ad0466091406090b10bf24cdca308ed2a8a70e1497584691ea54e0e84c93830a023ed29c1d45327063912a29d09900e6514aa35c02b23c54e9e84c8249274e39140398fb523f6428ca34c4f307fd4e9e84c8249274e51947da53a7a13209241ff93839ad635b426f93a72706519e017928d02c2019aa32c50107fd09261f083e307ba42dc7228249211948c617f85bf2461518e077814d065951862aa8557211a00d41d580470866034c20d845ea8bf490c2495217a3f6485aa2dc59f0a99092612492dca8b3513484c945b1f6a516402680df23f63b4c21490a309e6106c5fe545da71a0ffaa2dc073248e3912a24c80310154e9e84c93a7215613bca2490b921460dcc089817ca74f04cc9d383f904ee01b2a2cd099289a01349238e4500e63ed48fd816f242f485c8515457802e154c1d354558bf2217e3df885ea8a300d41d3451b8a3615baa26d0991ada35aca268fb504ea09ec9378e4507c607f40fa827f23f6013c85180f9021e0a9c7a98ed328a25134a29cfb523f613cc851545188d20ffc404881f0f0e124c90686c705f60c6458b544f81a6137c0bd544da13209ec13a80731c8a4824a25c3bf00a551262719098a4df00bc0fe81ef239e019a197c6cf065d485e2408051009e4ac41df83c504264034a25926f28923b4c14e921701ca0a9c214841b1451485e8068ed304263d4c011829d030201f423494430f1a1e243d18759032e00a490b526fa89640340c08d6b1ada037c96c925902ea05f4722811909be3d4c23482ff01e61e34893914d103a082493b8493092208cc85b86cf082a42e4055926f0c4a020c43a83590c29512e0828f52a89306047a983b7876e003c1dc944305fe511e3c69445a29a083aa21c2ff020a03d2a20c2e9054d50fe0f68187036550f604180db015950ee0b2886ea8730f841ef90aca86f0f8496891c527591f4e145833d0fa550d60e0855f8a2e157aa19c8890ded50c62dd821f05fe0ef43e6878b229a03d400693daa85f11a407f80f0a85b042c273923388ce48ca8f4d12722ae03cc104811923d150ae91f85d697e72fcc776542981fe0ecc20c9427a49a2074410912722b603c4001838ea84b0e3c411848ea83f0d241284f03819a110a770c13310dd2fce5f98ec507ba3b841f18de307be507c437813300ee3a8a5f9c3e31bc650941ee8ee1195a21ac1d693431e063b545f98f06a84b0f8c6f183dd1dc20f7ca0f83b3195a084c43781331daa3a8c43583ad2686013c0298f031e0e03e41eb852f1dee493420c9423904250868ad838c97e70f6c1da852f22aa2134428915722b60e44002942107c20f8c5f98de2a8430f6c1da8eed07de2fcc6ec541f9dce0f8477f541d87ce0e6aa0dc01b015950663e482a0a4cb0e1c93251358a2e44d2a0bc2f106f14fee06290c2a707090412291289c43006c0db4b3187d24fea595c4cd06b21c2a590cb211c2e38842978e2296432c8429985371ce52c8672285311c852c7e861938308852c66648829d1a152c5e58b8b31163e0c245954b17962e2c8418a8b18962f0c3c1908b16a82b070c11f5413818602fc01054118f162032a07c1df053a067aa06c29d1ba9502e2978390a76b18749da5409a19203c2a03c79f0f1150161c89143033d500e06480208ad715ac1d55401818e00829efc02b07d2018a9e9c3df09d20ffa9e8d095024e38f29a6c025071d481e331934c98770f8c7154c258d261a443074c2180fa481a60ac7e90f89275e29785311a1920ee4eb883b182a114c2278c24982b308422c8c3a9077116c41d8455183d2b7e56f8c0d0b0230529bec5b907c21e9a8f2c6fb23c91f3e23383df0f9d12be015839c895312a41e184ae8197032c0608048a5f7012402581c92271363e9e98f9125f64f4c7c8902100e638849ef934320724df46c793d1022d402e8a884969b1f40849e98f9127a23abc9ef807300ee38847fd83d700a64d0c10990391e5e16ec03e82ff201640cc1fc8d8f241203bc1199210a0174f4c7c880771ff64d0c81c85bb27a23abc9ef83df268e11bc80592c2a7ff04d40978874a7fb10dc9fdc02b0735402e1c1900aa7f3483404a831509294fde3688494a55311a495453d3a7a23abc9ef91fb20564f4c81c93431ff63cbc17f920d224e20749fb8e2100ea40829fbd3d11d5e4f7c97e903327e7106c94b53d3a3f640ac9e88eaf27be)))) (q (q (ReplayFast.packedGroup 6 0x4dbc9af802f2ada2bcc03b8fe11fb213a49e9841908ce202440f849101f2013c9c0956fa9d604faab6c0771d423f84ab5d4ed238a4f4aab1c3f5241208cc1c3936f2a6a0eb48ff935f2ac655ac5798a41057607b40c39273250a026c0db852500ee55b4aacd5590fdd55b61c68391000a55a420c8fd6aad70fd49048233070e4dbca9a83ad00ee55ac3f784db229a4cb478d85bb0432483aab5d4ed1d3e55a4002940aaad34cb4912935aaac70fd41c3936f2a6a0eb4ab1807710972bcc1fa935f23fe0e1c9b79535075a00bc1c1813f019a031ca7583ab0042076c9c081a30aaa013ca1e80f9082a55a4297884b071955a67eb8fdf1e36119c1ef9430aacf0fd401786310c060eac066813eaacb13c48eb556380ee558c3f7915b09b6202c9e9932d1fbd558ea768e9d1d3e4f4c91f932caac320243f494ec910b22141c3936f10de48ac520555f8b76087c8aa555d87be13c41ff4a41805e04dc52055378b7e54daaadc3ad10d5006e00d81b294832904169488582720934442552f87ea54baaacc4db2261555e1128854aaab0bfc0775131843244c2aa7c4692a9d554e3d285daa75716e49d551f9844a1b348fc85d8aaa31e740ce554f81fe1242aa6c05f2a7950b69a0942ca237093409c911aaa8b088c2dd9544a6ef0e0c9bb554b8c222074a165549a6fa201aaa2d5452a75551ea868806a67708dc10c933aaa8b489494d5543842e03f417f93c124165422aa0c4db0bb554fe08e846f09854b0e23792c3268d4786a1686d123c154f607e9430a6f3119c2739378a6774c5c912933aaa7714dc11185d6a99721bca6592dcaa7348948a05537846e17e2a9ac02f23fe52049045533883a3aa29b7c02f23b100de01b936eaa634074084901eaa5f1a4c34a803b075507c611586290a8607dc9cb81bb052207c29f0d3e125a154b62048426aa570f84a94c4ff07fd549e122813100cd549696890c925514b361f083df21f1370696e824504823b841fa803b28020eb41d383a5009a1a4c88a865722510db627184f91b8107c696681f10482091496581ff86da07fc14341f180d601b41418037026207c2a91c419083a3282a90c0df0f09547e1f083dd1f893a6e2798e9aaa3b3fbc2778fe2aa373f6c2718fe2aa3306049ba54f3a8024b74122824110de0fd41c3802f29d61e148ec80e3266e53cca8bc693075550060fe820125ba0914120886f07ea0e1c9e6802f23b253cc1d586930aa65002a8ac02f2a270ebc025531783024c5a90ec3d5243954461f083feaa1f0f7ca86c46f0f4d4ca623385bf2651542e23484671ec14dc61fc802f26e15426237811d01e544ee017913a97e70f845f95507818e0304054550583f2011aa81c02f2401540634c8462a9ff1efc40854fd87f204cc03654fb803e06caa7cc347106153de33f82a8a9eb18f4326854ea597473c96554f38d2a033416953978d264e5aa78c80f07fd496e1f5925aa80300bca008874a9df1a3c41d54ed883a4d32a75c0db0f0953a6060925ca9cf03040735375804e4dd2918c1052461503e011940e93ab08644ea547b842e51eaa72c3e127594ae601392b8a61b0094986527d87ee49f2a71c0fb2691510e2349442a8fb142ca3e43b780220eda9fec3e927f94ef617393bca93b009c96952b584564ad243fc21910fd49ae012926a8c2f0d2c30b549786725272257c3e9095d0cfe19f9496a86b15f4a1a456b87e615aa9e1c3fb27854836081920c90b715f442d5237a46e0e429d0c3d7274146e639c91b8a9c303148d651cb8d2a472a8d1c6712345537e2df820ea9bb03040a154db8692095a243c4870ba9536623384c2a9af19fc2a4519da33a183aa6ac0f900a14cee111933aa9a70f84969934fa38a0ffa084c109269d03ae03e87ef0fce1fb48a687a70dda0844075808ea9a313b421b83e50985533e06f911ea99b10749b454cb86aa0942a64c2f90d49531e0989218a98b155c43654c381be1e140fc92f8a98320241ff54bf84260f5c02954bda8224d1aa5dc79f0f714a5e20c9296a973026c01054b787a648be1c4922ea68f03ec9a354b581f64c3a350c6730d4118461c2846707ca1e9a2e6c6130c220d642e68709899a1c229bad37507214dee23393288c2f059ca0b46118c2e0f2c30852ef85fe16fc9bd523389c64df440e9232a4e70e1c01e92728c1b0f9497746098c1218341e940a58d02029499354b38cbe1604a58c2e30d3552be2f986f4a92b0cfca4a45f18ce617c2a56d4770c692bb62d58aeca9570b9ca54c67b055144fe39d82f3227d529e2508514a94b0bfc6f354a383ea06d2a50c4a10dd1527e1ab870aa93b1c4ca4dc6ad0ded52661a786148f0719bc3c1476180461d8207ad157224e083410483bb001a03d29ffd3ff008d525e35a86f6a92b1ad425c86f6a92319d4a48549385da0aaaa48c2ed0d4d523e1768675055152361d583aea91706048a254898cf60aaaa43d15b0fa152161c3838927f50e8606783a12359520e1df8068a9030d54024804b0196492c07181c905a551fe02580cb243151f637f813509b111162228aed009951ee23482ff2886482c9e05479859a0942a24c2f505a54e9e2188445008d0926124904f1ad635b484c944900ea01dc7228fb5274e0fec017922b278644a4a3b83af00911c8e1af86cf0e45512684c8249209e51249d39478a893) (ReplayFast.packedGroup 6 0x4844077559d83f6491c2cf959d2b0256361fc920923fe00dc9ae802f1af256345204d7987f2482401b935d1af156760fd92470b3e0fe49048233006e48ac2809547222220241ff83dd2b273ce4a718eb8a2231edc888554787f248248ff803726ba00bc52095892a8d444607382eb037606dc7fdc21302fe4d5a5f8c02f075e2fc4065854d25f63fec9e786311819032e92382f5005e032c1df83c700a2014c8888099017e039a065d35f23fe032c09f4bf1a48e0bd401783f9006e482407392fb15e62fc20adc077005e01240ad83ae93cb476c4f3415b805e012402385a728ee4ab4ac9959525d656748a7853722b62794405815b07fd56769758ff91fe63c8cacdc4f12aba10dc40388012a7d56669af9597877e279aacac3f926ba00dc90c5593a3b2342c29b89a4ab23462434d558f84a2019aac6d589039e06daac5c0270a6e088c91b558981c6028404d805107824f1aac0c2912a8f0a540db5537870654dc8a780270a6e456c91b880b0b72557483d55379ff23ffc791955d0b72551aa60c5510a6e25b2975c3dd07be41627fdc5370a5e3fea962d209097a072415e8204a51f0ffcaae90cd89f641b244fc02f008e0f5c02981ad03f24d7c8ff84bd06ea031c888889f02b2256a5f8c02f2b06190c328865523b2351469e85490dd614bc36889a88fd70f6c1ee83df24121fac86647c18356510225ed35f027e47fa0a9c587005e12f40a98fc307ba2fc47f084e90f82034c9568f93004e2a947ec9171883241769a7838e90271fb414e807d25891f0621b92f71d422bcc7ec84190f82117c000881318b71fc43064bf187ba33f4017838307f24d7401b91ff24123c7490c8119008e034c5f88fd92a4a13cc2348ea101c60b4c1258feb25d653025f8c3d715e6014475080f9004a53b420e807d22e1054e2c384bd17e201dc82e907907ba13c494781fb1ffa009c21b8c5b02a603547618af3257a41c262dd2f718b61f02947c02f008e034c21b92f71d862bcc838841908be1f044098001251d4bde012841d0f81316e761841915e641c25f8c4bd005e0e0c1fc935d006e482403b905d1a923d0c1ee9219008e1404a718ec315e6038c83882d3083211a407f824b092242042df934096eb0f841ee90d2954b0f5c4f3c23100a512f625e87e722b6449c3f8880b2b023f947e183dd07fe56347f084e31fb20f5c57980511d4203e478e846f00fa03c408c84b725be4bdc7f544bd805e0e0c5ba91ff25be019c1ed83f90c6208cc4f38fe51f863fac7f085572a2a15d40e48aa504a216fc1ab9239097a316a4f3d2df0c6254542ba807720ba41f4840855718222a94022814b13cd2dd601781192b0233f47d28fe51f8652741ee8f932b163fac31885572b1a3f84a8a857518223c740229537018e55fc1a5835517e2098c5ba55378346562442c9536ab1b33f41fc927aab1733f41fd927aab1311bc40f87872b123a8457980a9015a3f6407c841509c61242ac4d2d100fa3f64ac3c0f12b0b0f5ca6a5581ab0201dc82e558387f24d7401b957eab035604318807720fa42042ab83af248e15d4608558187f601dc6a4927b875e54d20d1c1a303560084335c3c100a5105e14882950c8619542a481b68107036c04180aa87370e641cd8001005a0e441c788390cd6105c93d557f83f207b4169557da79e55ee1199570a4a7061ca1f81b70426494aab7c213246d55a6520956ea61f10dca9f4009801218328f1c0c105a53f76a87880697c71fc48f1484b81b6020c06847eb8466558a2c3c02f070e0fd43f5920923b221ac1d68fdd0b0e3ff483e8fa5004e14cc42583911d861fb48ad8af322a2202c838850107fe0ecc92680ff1e85161e1fa920923fe00bc1c391d910d60eb47ee854d00ee3e4c7f2802703be14cc43683910aaa1fbc3f6915b075645343af86ed1016161c9e98fe109963c745f184f308ba115c7ec83d715e6014475080f9261d2f8e7f28f9303be08cc57a83ff0392081417783b517c6099c94d4fdd846655a47ee95791f093f76119957b2af21404297957d0fde1fb48ad84db22a2202c1ff83b32afe0ed47ee557f809e014c07c83d7249a3fdaabed4ed071a3a9420c8af31fed55ee1198ffb2af3453cabbc7ef229a55c62dd821d253555a603b82332ad2558e2979562aad308ccaa28f90aac716ec10c9569000a48daaacd14f2aab14dcaac54278b7248da3f5c3f523fe0464aaa87eb1f4a212c7618af320e23d0c442c41908d203fca13484ba9c63d0a3f5d55507ea4824119838726de54d41d691ff26be00bc1c1956315e6212c4428a410c620aec0f681d524e64a141d5809906ea132c02782132ae23e8c7878f9f0fd655d62349573820a50c2ab8c50117ca0554535556788d254f2425c3f523fe4824aaa956315e60e1c9b79535075a4d7cab38511027e0af406d8375109655944f0815917c9558e1fa920923fe04641c3936f2a6a0eb4ab18fa31d263c3c2dd852f004a549491b94bf1f3d558e11995631d823a0429795711d7a106423480ff071a208c92655718b760f5c028805301f2084c17f91552adb03d44265563a9da538c3f78f4109b6557aaaac3f523fe04641c3936f26be558cab6955515e62214520927300f601dc78e8fd928f63faaaaac0771d423c74a76807d2a4a1f9c7ec912707ae014407c9554aadb558c1fa91ff070e)) (q (ReplayFast.packedGroup 6 0x3624234954c993308cc97b8a41174b5514ab1902087374f3c119839b0aca1e64a7195631ec51e66ab18ee887374f3c119927b07361e64abc8ea88f33009420e94e3071e5554794439b8af24b7c09b8119279e08cc1fd935f0be600bc0fd92ad01a6039c17582f905e250bc76c8c99193a3a1410c9131043216ec1c185250a5206dc0bf820b00be45a4aa687b90f760d7407e82ff08e6456c3fa879902be2e94228839aa85f009420e838f0fde1fb42dd8219229a1bb4105800d020e4c329adc02f2a6a190c32a91d92982345293dd3cf04660fec93d92f7aac6364a151c0e305454bb6002838ea51311bc976953ea2b3035497b4c5b8002316a5ccc003224e50ba303c52f004a0e440adc7ef09b64cb20a9c0cb1f9e2e640ad83f526be4b744378fcf02a6181c5f8d4790979181e6cc886b075a18c41fa935f25ba21bc1c38fcf005e00dcac18f65008e56341e58d7922b24f1c57983ab0132436c26584f701fe29aa0a9cd99005e181c02395832afe438c0638f650346538c0a98eea82b73f3c0ad8b99a046009c7b294e31dd62bcc86d841908d203fc9b9415ba17e3f3c017958f0c0e43bc1f38b9902b6438a5ccd0ef1f9e0e0c6bc8f6515e6436c27b841908d203fc2df92888c0f36641fd92df24564d7c06082d301c63bac2c3d4e31ec9056eaa18f6482a72bcca1e950721b6105407c932e819700bc1c1858702a6032c3038f9b17323e14ac780d302b62fc40fd935b1f4213a49e9843710164bdc4018e9308be2bcc20c8f9ea6b73e9c1fc935d006e35e49048f0f15e61a0cacf8f9e9fc711a49be415b805e2e647c2958f1f360f7467183fb25be48ac9af953501820ebc02282d32ad20be41788e9329da456c40583ff27a613cc27f8fa11f3e3ea4310815a9733453c01385370fde4534abe8fa70b721f6611392368c0f032c1c186071732547c9ad87d92b0e565c8a7958b22b616e440593d31fc5561e11980d307060fe48ff81192b0e2bccaa28f951e1a3e3427984692a9355241ff5587ab32453cac587e7077616e48938f1f1d46549403e95871fb556667868e91004a53b420e952500fa1fb47c686ed07ae535404747d9aa3e00bc1c1928d2412019c07c83f901821f640738af32b2e453cac587ed0b7245447f192971fb5565e7c78f951e1a50662dc950d100e4f4a9adc02f008e01241d781f31732181c98e959904a14c76acb92089733181c06583fb279e4b7c915935f046604645cc80c1263a0b4c0719418a63b551466d4b99954a4b7c08c83fb26be2e64915802f008e080c98e935b027e031cac4818b004256ae1e089e6ab13194c31f84272a8f0aa4a1e535ba5be0464a0c531d805e011c552959528320a5c14886570c86109c0564607819600bc1c1958f0c0e547c98e951b079608cc017947901ce2bcc25e83bf078e01440299121042605fc2dd935aa8f30b24a3c551b846600bc1fc935d006e35e490f958904a250fc16182132b56563298ed51f005e0e0c946920900ce03e41df83c707f2030402982130fb2039c579912102fe16ec98e935ba6b64a048a687b7101e21641ff951b23ae12cc2fd531d846e3f8c78f8fdb1d37119ca1847d981824c72303c02f2b1e0fec96f80c1097a2e640fd92df005e563c06093cf046648ac30380e72a8e149410c91308c0f07ec9e783fb005e563c07182eb05f2017c119860700a606cc1eb817f1d364d6a303c23304261f641eb84770c0e56ae2929130ab4f1fbc26d85dca26316ec8989237109a00148ab935a8c0f06dc00f83d30c0e17fc2d847d98b763a6c9ad800502fe1f6491b4e9b8f7245348ad880f29da3a6c1ff4b99a79e08cc1fd83af173254d2ac7c049255a0ebaa9bc53726e9506655285bb2b163a4478695251f194a3e1a58374a4a714dc2978f90a4674d3c8a74ffb88ce48ca622c46f25dd2dc65b8826317d92e66ab18cf895ef0fec25e49e588d24a02427c41912f9056e37d85070ea5032e0ad807707062fc44f292eb019656644278af7251e202440387e9229e3fe47fb8fff08ce4df257bc3d700a6084ca9b484fa2224b7a065c02f2b4e032c16482cd0182563a065d2eb2b4e07ec01780cb04660f2c0738af3251e20248dd87b70d064d7c1df83c700a2014c7fd91208d0700bcac482510b76494a1e5c2bb109d032e22392eb2b4e032c0fd818d0af2034c017928d2412019c07c83bf078e0f241e5811900a6476410985bb2b52022457980a10132028c89095650a224a3c09f8413034e061c0c4880910220d441ac857723761e6c2eb85d902be14d436386c50cb21a0c2d48af71732311416e81c1283207a2ad4d31d01cd569e1fd92df2b274d7c888c0c1027d279603b815b17e200bc1fc935d006e47fc904811922222794ac98af3046609442dd81cf2b4e084c027805307824482ad3c3832b4e009c29b9236ab4f3fcc7918ff707ba569623480ff26a1567629b942693cb00bc915959301c6279416955938a02564c1ee83ff10121fa48a794ed1d4944461fc9209046600dc9ae802f03f656748888d792b120944161943f2b1a084c29285bb24a648dcad1c84d2b4300148ab9356ab3f11a49be884ca2230fe4904823323fe00dc9ae802f245644445798a411a7a195c32191d90832109c4bf51118a02564c1ee83ff101246ec3f4911129da14941c685bb0832175ca5f8ebca423) (q (ReplayFast.packedGroup 6 0x44a4026554d88de4d82a9cd487229d54d63658b5eaa631b44082849294831064279838327a6202452087ceaa374f4c23793e2a75f0f7c9d7550989e64d3c9685507814a0aac33d84a8aa0b262c4bf844d136553061c383f525ba21bc09891cf278e0754a5ad1cb075550be01793d52b1e011c1c383f52a5e21bc0f6936f02624b2a9eac0e52a094e7e0e48204a6b748fc2ee532f88d250c298ec34906ed4c6e40593d2a5ef00bca9080df03da07e4ac791cf10dd4b161c8927ba2ba176a91ec6d1091d48e63c3931aa41f040404751f98b720f9c3d351f7883a52d28f4d3290fcd474e3a4837aa2232074875d1272885402e11286d127551ffe1a6870a8fb316e43ec447588ea1ffa3ecc5370fb1369636b86dd247935e608291e89a6f11949cf4ce7886e4562308c5bb0c2132f680587ec8d871b0c1834c9d8ada0eaa64cc0fd183f0bfca844c15a76216dc5f8d3a10796084c8e94ba5a2ba2d7e2dd91f695ef0d7c8fc4ab38b721762243c487071929061dd87e9103e227e1c685d1091d1a0e434865887970f5c08a84ac834f14941c641098f2e20fc42d4009801204246ce8d3b034e556468b41a7879634ec6ce86490c760afc168802f07f64f3c11995631b2a07ec95680e715e6363421384190d0618846129397079e0f140288053034e4482341cd8d19e634ec6ce86450c760b2c15f8da506fa1b8c1b186cb17bd0426004810907960e0c6a593cf04664b7c1fd952f1a6e0f7410f8ce70d220b2c1688695197a04fc07e82ff2a7a03d4232880709a6054e26f83fe821304240a983cb859e0b2c168802f04a2482403383f9027d054e32486450c760afc168802f279e08cc03b82192a8a558c8988cdf19f614940fd92ad272e039c3108af30dc6341c67b8515084e13fc3658419184d042603b8cfe81971bac3a640098706032c0049067021241a42dc81531fea453c3f383cb20c60faca868f3a8797453c3f7914d07f255ec9044153821241a42dc8f9d07060f2c83183eb02a641940fd924709da0eb482a843725123cea0a9cf9d021241a41e590630d0608cc1f585b9070614bc0a9906108ce48e42ab8bf107ea4152341c3eb0b7200bc1c192dd00ce415408c84ed086e45649bc8ebb15e641821e5c10920d234e47ce802f07060fe4ac195351e76011c1e59065075a35e482a8af307ce559c83043cb87f247fc08c802f1a72560c0238f3b241200dc9ae90690b7214bc0a9906108d2549407f8ebb0d06214c8a8924c82a70f5c57980531d76084c012923682134f3c11981092af23fd2084d3cf25be046411983fb1f3a00bc084906315ee030479d8153255a4184832852f113d054e237838301fe087c8fe953c826f04fc96f410987f64d7c91592df1a72290479d94e31d7500260658153026e00240848aa5263a08cc25e85b92b163e2c25e85b92b16086480e83830796407c1f5846726f64a043f3800524e90f2e10c83f923fe4d6c08c83ad079512f6aac902487970e0c1e585b92b1640748098f2907ce56921e5d5452049042609b8009005e0e0c0fd92ad248e0eb455994790796039c57981091f763f2420c951b088e12f42888fcb077e10dc2708a43a2c6307a084d479005e4ab40fd83cb01ce2bcc1199247075a04243fe84bd077e0f1c028805301f24484109817f148616e41059157109a176436890d72a863d7a084d479005e4ab40fd83cb01ce2bcc923935d04a20b0c0e7958d0b3e0dd4084835d12be4482559c13703f6491c1d6802f255a0024904806707f203042238ba51fa23f2c7dd8437046e2acc1348b5f05e24a3a5d2d209026e00bc956806707f24a341ed80f900120e0c1ae8ba522220d2c521823716c12e9690483bf00a6084c09b802f255a019c06081fb248e0fe494683c707b603e400483830c6616a488882b906960d640738af3224214440bf874f0d8e290c5b8c5b92a721762521cf6721ca279e2379430826f00244f38137263a08cc5d249e79fa23f340d1c2372ac504de09b800913ce08ccab181a293cf48241df802f00a6019c31889e703f206b494781a30a5e2dc24f3d2dd2a29068e87590e12a863d8a09bc3f9241208cc09b81a287370e1c1d7413787f2482401b935d001218c40178251057607240e7804701ce2bcca8a8387224204261ba835d21ce290a004d3cf046604dc084856513ce0e6c7e58fbb1d3216ec10c8025083a0e3c3f787e7229a1fc4004820a93cf0fec9af922b25be00bc5798c1513ce0f0409f82bd018e5624a294c15805e2bdc06d92ac873704242b28137279e08cc96f83fb005e0e6c552935b0a2210a460a844719323b9c76c8ee509da10dc20c8c1e993353b4abb9530982b030406680470b5e20ea1cdc02f2b264ab2084d3cf046604240d1d5631f9904269e78233026e4b7c1fd810903460e6a432c231009d0e6e25e92c529d5068e57993cf04664bdc1fd935f24564b7c0178af72ad2031c0ed81a3287a541c20a80f9044a0d741cd852f071a3054135439ba1c243649978f6282131e6408c83830432558c870810921b20f5c0288f6301f247f49ea4137a79e08cc1cd8cef1e2a16ec10c95631f9a04dc74c8025083a0e3c3f7914d241d0e6e9e783fb26be48ac96f83830736326464e81372ab2345209bd2df026e0fec9af922b005e0b4caca8864993b159457983fb26be48ac96f8a41198a) (ReplayFast.packedGroup 6 0x212e42584410c821024aa352f7805e4f5497e83872a5e4dbca6052eda042159480952e38b7648ea954c2ff01e944c601793d525f136fe2dc9154993f327c3f34dbd8842119c9fb4c9f87ca54323ccc181227917e6017912a83130e2c0c480208b7b14dc297902088db16f423687a6897b0f842fc43b185ce0b4a099c53326e904c601d83f5074e024e96e81d5299500260498009026204cc7b28f3b198e33147b385b92b163ca48fd8f5f20ba4bdc74241338262024c0048f651e7604ccaac8f2882670ec48fd8f5f08ce4bf47b04131801204c4437913123f6024c1c18133097a41848349055083211a408286d123f2207424a44bd8266024c004813110de44c48fd838300be12f4234810525d912f61c190dd0b72089417f8237278245348ab87b70f9a213442c846508de2d7c2fd90d70d9a1bbc1fc8dbd21bd04ce96f8131a26200248fd8093023204cc95481311b7e4cec234952526ee043c0278213097904c69548009026644c48fd8093026241847fa90632832453a098c119012600248fd9131255204c4971952524560fec096802f241208cc118804f00a6043c8ed8c9f139e1e62971d55920394aa600480932552024c004812d0266046489891fb07064b8c2349525020a1b449c5916526f600eca9794cb23b60aeca6052a9a4560fec098811923f600bca1793d501be058402891db25963634a928c9ea26300240499067271a47ec86d9275046621bc1c1805f25be43bc9548eeb021e44c4a43c213009d4e368fd90db08320464099952521c63bac9c69023004e0e3ca0cc7ed22a2041494b538d9b3a366497b4085810a109a99dd01d21ba4cec830537ba5da41a482a83e728614bb602f9430876347ec7af8cc5198e16ec36883b129863a121d8c38325a204341d894869b7f0e0c8318ff520d20fac6df44bd88d20e0c25e85b92b16407c1f5937b046e4eac3f393512502123497653779dce3aa477683eb26ed4e2e75d8ee71dda08941f593aaa5c70e0c83090d721ba11bc2dc83eb0f9a20148a6878f25c63b94087804f04264e2617f93c0a5c701f408080f0a55311a41c192d125c61f9a93ac02f00cd44c6234947b0b7e44260069280a0bb16e4968915d2aad40e607b93ed255117e62dc85f89fbb477c2ee4dbf88de16e4a9c4dbd8a1613626ddc4e31b5b4b4441180f69b5316ec91b4da7a29e14dc11395969a7f043c0be4ccf8b76543a07bc4690842040c2484093801203dc0498d3e82f313cc9c4409387064bf48fd809302f229046674d8589c6119c6a04ccf9e7e41ec2798fe3199505e683692cd1e7a5064839409382f2024a665c3e1271105e697e8a41083213cc2dd82192b16332c1f087fd02f236fcaad91089997290497e83831b7a0ffc6a0880908d21fa47968ccf25a24bdc7444093a3f6024c97e92cd0706332c9e988090fd2453ca76954d1e56332497b8e86812747ec97e92cd070643e46d48da71ed616e4ac59029285e4bdc069958f1de207ec10c8237004a1074a76807d226203ac3f6852502fe1bb40494d3f81ee47ec69f4d4b804e417269fd2fd070634fc6a584e307be0ffc1c18809100e1fa499494ed1b8e3724783841925ee0e3c013903e9a973dd4885846907c213cc2df945c9a7f43dc8808f6f259a11bc2df938d27a503de07b8d3f1a95350e11995789a830e0c9f24d3fa78648ac01792df025a35048fd8a411a7e34f489489cf2b5a011a6a0d2fd005e350c6a09129139e50bc02390771ff2076c9c54d4ba4564f0c6a58d49005e4b7c894812d285e011c4e78ffd03b641f43f5c1810a66086c9ba40f78fd603da6c0cfdd27a535fe91f83fe8fd748ac9e18383005e47ec96f812d0fd60f7c5208d7f1996273ca8d8cc899970f7ca8d8cca9aff4f3c11991fb1afe558c6d54d7fa3f64f3c1198dad24564f0c894942f2b111fae96f812d279e08cc01792fd24564f0c6c283dd0fd615946c08d7f139d1fae1da958b25fa00bc3f58dbb2a5e53049ea9563206536169e1922b005e4bf48fd93cf04664b7c0968d8502320e0c81c8dbd139e476c667821900a211a407c93509b7b36f46695039a78648ac01792fd23f64f3c11992df025a36141c195871b7b11a427993e49b0b36a46d39583139f44a4432d219008d03de01791fb279e4b7c08c812d2aee03da2c2c10f10c903dead88dbd09c60f7c9e183ff1012201c3f4880129da536421b80f70aca361476f92192a4103de6de83df2b62138c1ff88090fd253b4403880129b210dc219880f0ebe1e1c40f8467005e4bf491593c307f656cc1c3952f29820eac2b5912927aa1554301818b008e00840ed82ef00f603dc013927481ef40e4798858501ee106422a848f061e273aad9c02f1dbe0ebc9004dbd805e4bf491593c31b7a44a4169942f008e40d40ed82032a32441aad8c02f24564f0c6d8912905a650bc023902d03b6080ca8c90fcab5f41bc82b855720e5211e4238582ab5b076c69f8d3d20de55fc9c58ff6ab4b1a5434884d6ab3f089436885dcab33453c29b82232b2f1b44ad35595877e47faac9c00126c9563e87c82372b0556360d580b09b5b558c6d65589aac655148155587aac63dca6ddd5631b754e2e013938aab07558c87a557d846e16fcabdc181250155de66a8daf23b654948b28ca6aa3314cc10a9518aad30fd41d3886f0ad204c40969555a432))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae065838301d6069c2dc8d43194e3a447578e7f0a025444404880723763f8c8aa94bf1d55329e6558ca69e5f482401781db03fa09b40298d8f23b655dc92e886d0aae344a655c0251956502c8ad880b2c1132aea718f2e994f0094929821f284d0db69298f89298a3e420d3c0cb268600bc1b68eb11d4232ac65389df264607d411483bf07ae47fc77a80c109f64974a8882eb101206ecac787e9034d0db6065836d1a874ac44ef83d7022d0db69a18d4281d70f840658f7f06da03ac748850107fe202440387870f6e434475683f923fe39fc08c80fd238b087cae050d18b720e0c9958e7e81d70db47bf8201005e011c1f080cb21a20fe401b920901ce08cc17c82f101d5441e90580ee81d70f84a7695610fde456c42e880b248a0ffc37784df0a0203ac7cb50d1a9da456c40583ff27a614047c7436d9efe032c9a1836d1d613dfe1009247005e011c95889df077e47fc06094e722320bac783436d8402491c017804701964d0c1b683f9006e039c17582f11a863c1e11490d10375350e7c994e31e610db60128201248e00bc023938301964d0ca76841d0fda1bb41b692b113be08a407c83bf289e47fc2cf80c122320a1a1b6cf93203257ec81a40eb8c5a1d4a065d343279a009c07592fd23f6032c1b68537043a36a21b6d0ef1e0e44048858dbb1efd032e3ec80eb23f64bf49a1838301963bac87190db1eca04041f5846700fa4bba065cd43005e03aca9391070482032c1c3952f2802506402340cb848247ec017952725fa009c9a1951303fa09d4139826d00a60efc8ed92cb0d1e37146d880cb06da534a883c0eb23f600bca93802726864a3403592dd00ce03e40b183c72a2604b48ec81fd03de49bc6528db101ee335a6a1c0eb005e549c9a18201008e039406e946704660904b028ca59956329c16940eb81d6350c2dd8ca481d703ac9a193cd1fd63c1c9a193cd29c63dfa075c7d901d53c061fc80368b0f441cafe90f681d700bc2c38ca91e12492c1d79401046606349a193cd01d6086caf740eb805e011c069934301d63c047508f818a024712075c1810b7e0f84013838329da10748ad80eb1016519478e4f09805e01a443783bf075e014c136804a9dbf32a4122802f249604fc1d780c12802011a654c02f25ba019c1d7924a8b0f161c2dc8d43194b14dc017802700d60efcab780528b0f4d0cad48233048a329477585871f9d32960178201008e034c2bc934307c23b7c1fc803723fe039c08c82d505f20bc47c08ea11d1a16fc2808ca50426013c02980f907ae0ffc9c78ef4994b06042df8e8d195232941f08383262e4d2c940914d0a7214ac234847308e2203c3b38ef52a5621c4784869b22d2141c17f8bc49f0306042df83e1004e0e0ca76841d2ac21fbc0758f81229a18b4b074edf87c208049c193430706581477e8edf1d42140421b85bf25123a32b02d60529d956a60178201008e01ac03383f9018256a2b08c41d071e1fb4376829d012d583e1438213262d58369ed91452c170c54962559d804e56723ecc0270fb158262809510a1ab43543dc56078fce5272b02c7ef229a086c98b56038a6653129a5c02726964c5ab00c5bf086e4de2affc43725111e8637687a0833b0a740ce4ccba652332aafec4fb29a5339e2768ce6abf714046734b47a8b201325a2c02f048a019c1a5828495572d14555857f168d52de24f80ac8db31b6437085df296d57e6069845eabef0a748a2519f8c82467aafac02f00ce059c1425339a9d64ce2a45c29d291557ce7c985331fd653147e155f181b60122adbd5b7293957be87790232b6e408ca4e90e88f6b1ed4a7655ed805e019c14280c105e2039aaf5d10d220e4ca487e40f381de03cc00695e98776083aaf3c4192059579602e9270ab1f107420c8ef485f708cc17d8208aa0313d4a80552580564ae2a27c1f5147e06ec88f82992b1d03de96887ed22a21bb4210952500fa03dc08c944f011d578e119915725355786003860cabbf4f1c0e982d28107020c057829705a5577636784e4987f1bc461f55db87a212b2ac4c0df2b124b62aecc3470509575e119929aabab1b3c24b55d3875a0e929e0c0df009a4f0402355d18daa1962ae7c649084d4c4e02593130099573616995c5050a572e1a68614ab9308049c155c584865712a8ad4f32a29571e14882950365571612382d2a9d353a4034451f8716147c1e943b185220ec2ae1c8830ded570617f93db001a03baadfc73925d156f6a5d819aa4f30dcc3169278819718ec3228691019556ee23f83d2ab7355dc91b55b78f6a4c5aadac53725895586ab0952aa07b14dc297903cab6714dc297903aab6314dc94155ad87da1e9aad3c6cb1565565e3f686ed012d4c9e33f9326877b0ef48a88494875300d41d45299a5324b42ac7c0d3012d5626889911eab0f16e42ea558388ce123aabbc5370a5e363aaadc11901dd55362eb83b507fd551e1dd848eaa731fbc8a69276aa67543c754551b871e453ca99550f8a6e569c8a7550d87ba0ffaa61c6cd25895306a95880923761b34559542f8d1e1a443a95419a3b244a29fbc52f284d4f0601a83aea4db090c936538d85fe49c2242c5b92a2212149be538b886e5362418c831232e1d429c1c3ad27054dee2dd92c4a2e7037c8b95377a2524a129bac1d3278d4716a4e91c52a214cee437812d25ed) (ReplayFast.packedGroup 6 0x4e0c923804728b2121c1f080d30132111c3bc86491d2a3b24acd8e828ef30f842dc8201013240247d8850129820ffc85788090c5a1edcaeb95ec8c9316e410093830c920f5c02880f90ef23eac7a48795a97a4f4a3bcc38527a6202440387790fe24cac3068f250002001c371c29d01191926288842927a620243228fab23c2421a322c3850c8a18b42cf85a90f9e401c2c1c4eb086e160c61b464589d210dc61c4447818a111a243c5b901323eb48028ecb210a0e141f381070c8a02641fc91ff090e3d2c08c87bb00fa0bfc3c580ee8c8b3b2c7d6909525863d2a2ded4e7008d161e0c094de890f575c904448588de04041b6c2ff02bf06042df821b288e47aa065c3852585026601793cd2686032c04c815f090a0db431d86450c92372457982290dd6109c6da84190da2087c59c4485a3b6277a1b6c09901960d4699180e301b600bc92e83bf13bd057e0658099263e53cc1d780cb01324c8c07180db01a600bca6781f5263e4d0c1c18af32562277c11480f901420efc8ed8f07037647fc9af925d06b6149408c813f23e6137c1a8815f1b1a331c6798469285250c20afc3e107fe202440887e90f360e340af841919ed0d4667f8d9d19ae36c40af83e124621e5204cc0cb29e64d0c9e68af301e202641a884851f2a40fc6958d29203640bc2dd836d03fa4dc4aa59036890b009c1a880cb01e202649a193cd06da076c24295b3229e1fbc3d1821d033512163f5910c86a3032c078809915e653cc01793cd04021e14a7580e306a240947ca8d2b1a52406c81784fb26e2497420c8817206d0d461a880cb01e202645799343005e4f3429b914f0fde456c26d880b090e12146d08d011b6a13ec10e954c890f195c32186551b6647642138551109d12161a88537004e032c100878501c653ac017925d077e014c1098da886a3032c100878501c6034c078809915e653cc9a193cd1fd643bc6e38dc9220240fc86984fb26e2009c20c9333221503c6a90810f251a09b40274099819653cc9a1802f279a0d4404c854d0fb203c42438d170909121e8f68d211a22476429789dc890b03c41a880990fb2032c57994f306da076c0fe9371070616f4810901d2026407c2ab9329108d0db6a8a80ca81e30d4404c87d901962bcca798383005e0f84a8a81db03fa03c41fc80371e5e00041b6925d1972348c6898d1b08d24d921b6caf3196e336cab38d1881e303c41f085b907061214297836d09f60ffc40491bb0fd2121c9b0436d9f123e3c1b684672b2512168198f910f9e2024aae40f1a0563e3480a90290a5e155c078409986a2032c5799343005e08042c3848501321a4c31d86450c8e19243478d1719be346c21385510b6213ec20c862d0a2a1b8c69786cb184d121657986570c8619448ec8d19084e1b4420c86eb130502662c380cb04021e1407180d329d60d442dc8af3005e49749b883db077e0f1c028805301f202648908213090a05fc0338119027e2d14316882d203e40748f08f8a905b16e4416956507fe202440891bb0f6e1e6c2ec93db061e057a416d4c11f2d161e3ec835181962bcc9a1838306a254540fe85871a4e34948168f9320464dc427d8ccb2069161e1a880cb29e64f34a8a857503fa4d0c2a68af3070600bc52185871b3a436c8749371293a47a48714587805e4d0c06594f306a215349e695150aea290c01381db15e620b42c38dc52bfa36c2521cdc31b06476429989dd8aae26822c3c1fd26e2009c0658af32686161c2df81fd26e20f8401381db01962bcc9a18383279a13c4a6990fd2bd6119c3ce87e7100a0e3c3c7841513ba21d4122928d01f2307c7bd49dd830250f414c821b032d20b6af98fe486a3032c57994f3268600bc100878529d6038c1a88d271a4a4064af3902d1f26408c9b8925d09f640d440bc4470a220efc21b8a4286a3032c100878501c6034c57994f32686009c1a890bf1b3236747e790db26e2106427b933321c50d4601380cb15e64d0c1f0881706a233fc6d884fb22e1205e1f08af31b5e10641c78cd524621f9a1a8c027019608043c280e329d62bcca799343005e4dc492e8511077e0f1c028916301f20264050848500ce0d448678fc3257a431a242c245278d0d46065820129d653cc223913b15e64d0c09f8b4506a216a424290f723ae3dd420c82ff1755121601384852aba13c440487e90722160e21b89dd03262e5a242cfd909c6119c9f540f18b06557440b880a81d710dc08e953f08de03f4415882d0f0e1fd4af080f08197032c99192b113be0efc6a1816123fd032e9e680cb01d64d0c81f8eb3043e16ec0128d291a5600bc91d903b040212140238f9501ba519ca938241139d12169e680cb01d63acca718f3281d700bc07584852562277c99181612905121607591fb25fa032c9a18383279a329c2428ea917e63ab473f8eab08de55ca242d343019603ac97e91fb194e327c2424d1d82063a6a655c1ef03fa00bca9382c505a249bc965826d289512160128383090a546c80e91e9203d12161c194ed2ad61fbc3f3915b206640a426d880b0a5e121264fc0252686032c07592fd23f6329c2dc802f2a4e0e0c1008dc1008e519c1208cab2ad6404ca8d8c9f1e5132ae68e8d1f2251329e8118eb1206a3cc46dd902c834f07d4991931f005e497c12085932be903ae06580eb1a863e2c75494e31e51)) (q (ReplayFast.packedGroup 6 0x34f427d810b0d0a1b1c37583d900a6084c65d846905fe2e8c3ed814f24e11dde16082b706ea338c1488647005e4764698800922c22c64496815d12491b8e01786468d0b0a4c14886850dc62f1c1848b9a8dc70a4c148830f06422dfa342c29305222e145d1831517d1192616182c1052a0a5c0178021078e0944904464798e201cc67145bd8a824872281d127043e140c9184037821600da2c1c7550ea21a7c37f82d28aeb4fdc6df800117c621322a9c5750a36154c0da45718f9e20249d7446d8a66522a1a8c18106a111aeacb838e88bf0baca83441fa9ca48fcad3435180fa0bfc3ac87b90b0d07c610d81f0848b0a7403e82ff0b0e09063dc87bb0ef61e2c76e94630dc507c617f8586834f0b8c0f14099821a00de3688496805b4f3404c802d1ae2069a016c099034e54bc6a9802d0482069ca97803703ea0264017951303e235b2016c24507ce0e1401b9323048200bca6792fd034e54bc342931f03ea063404c825b18be359464a951309d24f4c404880710164d84401802c848b069c04c8d588483069c04c8241268635b2120c1a7013254bc6a983e7070a33ac01b8d5913be0f5c6b084fb07fe201c7f18cc0834f00dc9918099048a037497b81a71aa200dc991824525fa037497b844703ea4c7c04c81a72b024dbc1208d630b3e10dc4c541a7806e4c8c06e92f7005e549c0fa9129034e544a122c03703ea09141a88d43006d091611495c6805b1fc42bc8385072a034c258843708da11ac30684470732117c016855b083e1fec41487af0a7a0794577859f15e10906ae3822b082d03c62bc83ae806f02649e680371ae200dca9780991aa60e146ac824125fa35949a180f123f635b464a8d611982040c7fd4241806e0264a978d5307ce0e1468786470c760afc01793431ada15442dc821d030209046b283f9241201a466082330fd64a042ab84691ad235841008af30b79090604c8d59268635b4675952f1aa60f9c278824103fa35a2120c0991ab233ac27884b12a5e354c348869504024e5c31684370a2630fc6ba403781324f341228d6f048a00dc2b88099005e4f34807908f07ea4b74a00934326be08cc1208047216e4e0c10e91292ae242cc7db914d22ae14c4280880f109a55322b8c099279a426a0fec21d03f9147e07a877683fb16ec298942b07fd00de1c2824501324f3401b8ed5102e07f48568fb707ca2bcc9a190a5216e121e23384618b7650b201bd3cd013209148078385268642dc84d83dd006e3edc97e91fb215a429468e8f54806f4f3404c9343216e00bc23090ad07f200dc9ae920910ea3d54119804700fa55c406987b90ef61b8a230c3dd0b760e149618f54848b0264017824508c235441c391d888c302640178d0d070a0f9c23091d923b60f1c90482330b7e060457980531aba084c4f28cbe88c30a4404c802f1a1a324c8ec91db078e014c9048271053a24ca122c09908c253cc40b81fd15e64d0c1228fab2112400c843908d043a16e48f0424587ce11849a18af303fa205ca798099005e4f34122851f090e4a340358067077e046499a805304261de4324913b04021e145a280a1014618b42cf85a9049215c4a6090ae8ae314442c1857083fb205ca79802f2a4e548492c887503fa4b6c425481787f200dc9b882b9266d1de62bc8557075e205a2b8cf872b363c92243c3e7212a42642dc84868a3f00bc122806b07f2019ca7993d7027e0ebc10094ea890f0e147d68f4b09da57fa122d4f3005e09041229339040221d41d795f088c300bc2309527090e147c0234487805e549c655887488c315c49a18099201a1de42b89343090e026401790050a9a211c6548f871d4e0f841fa886f280208cc28080d507fe203c405885d100612f42aa83ab086611842bd857f109e132c57a47798ae2121c6c74649a1163ecc85490a1070a0f9cb0045718ae2121c3bc9343013200bc2a6884719524264769824910de500411983e1008e539c17582f105f20a1c10987eb106a0a745ce4571890e1de49a1802f279a15344238ca9070e21bca008241048a011ca7380c105d60bc417c89dd0ae2087432445718ae2154c329929293bb14c41389169173a2fb41848bca909f3b7c4374779a68602648588099212e0f842dc80991f6632a40c0821d046614043bc820a908f00bc1d78ca929023c22416d21b1039205e0258575182209ec599479b8f364c02408c0470576539a3f5c5bf28aa4c5a3cdc7f5263519262988aaa8c8b23ec0c98904890f00bc1008047090e549c28fd1290482519a243c201248e00bc023938326860264243821300a60efc1e083c307ae47fc904842929ce08cc12082f105d60a1c124862d0a2a19241f0851f07fe203c42e92450dde191426993fb0ca6103ca2946458c9216e4223879b27a62024407864510ba496c848479b843a4022324c21d2009121e100802f008e034c9a18099090e3b4c80682491f6a57b42df81810466082c3dc877b0c921b8e01181070dc5192603e8f528a3f14042798fae890f08040178047270602649e684870c920fe401b937124120aec17882f9046608049c1851f022e013c028827107821e6c8dd930b0a4a16c42bb86530a424a4a28fc23307ae11dc02982710f3646ec98585250b62147c2bb479b87c2202442c83ff2a56491426f85010dde1d4c7dc4779a9fe0ffa324c02f0402) (q (ReplayFast.packedGroup 6 0xbfc00293da8bd71fa4a768dd323760e1c2b28e330a5e0e3420a84191c5e11dc1eb8c148b930fec8a540f7820603da29fc3c52749067e0cf85c90db615042f5419f8bda17bc2a0853f2ba106660cf80050331370e29b85312141370617f8c990302482c9ed4db5a7fa4aec8a74db1a7be449410440eb87ca03aa003c46f023a0f9498787f71056001c91c4d7185fe3d4254bca9700ba2d8a5f4cd711f652e6e5cd830917d136be26593348c9b194c326847e9b5316ec0c085db244a083a6d0c2ff1e21366617f8f1c9b07494c6b88fe4892f1064a1184969aeb3dec5cc90fc9ad7453c62a87ed0776484a62ac0272b692bfe31e8d6a8a47007c0c586530c9a148cadd4afd98aa2bf42bd8afe98ab16042bf8c549ae335c47c985331f6935c629785311f0d35ae32685509ad316648d34d53a2a21eea6a1c2ff1ef934968b4834f2bb114860e88521031534860c98d8e9a27049c11a8d1e904f12644134b97a0d6414c6908e3900123d1c6899075172e3492690cd211d8e350c0398fa91aa604147a34d5387c60e0c6908ec71e8e11a48b283d92862420a6a7c177025f04bc09a957e9a2734846894d4395e641d2697c34b06ed348669090529a574bc49f94d2787ae0142690cd211f52538c7a34d219a4247ec83a4d25a2c24002690cd2120d5348e01587609a4313cc6d68f46972f2e5c71c807320a63ea44098ec722ca043c1ec804f2106084c68ec6d12a1d204e082802725a210844094b97972e3ea427d80ff1a3a414a68fd2712416082268ec4691a2f009c9f54b97a0a6002401389e5172e3b1a689caf31d8d34060df826103d133fe17494a89703443c81e90b496f70bfc7904b4385220ba41694b3d869605ac0a14b3b8356523a547c32706322dea546c4b109d52a2e5458b3b151a12fc5a14a8b967a2a2c25a8a8e967b12dc25c8b3c86170c2c191831d17012fbe38b8bee93bb058c947486b93ba21aa43dc3ef10f5337e2848cde99fb0854a3a408b8cda022a677c08319dd33e65778d9889570f442554b99823613dc20c8469249a4fa45cc881c99d313cca264ce3824e11bc27482d899bf11dc9df49d5846a0fb409389d526a21dac005806299b7013494e92f5035602a266bc38523f133561fb91e4999704d40ba4247848e0d9c1404cc9805e475497c4cc783f64e0a65cc035225532ae8b0884e8b7b14fc2de4ca9821e4ac2653c10f009d03de01280f6994b11a4270812705b1327e79b904b024e38a2640c60506ae1c1a5fdcbfd17f611446014c639706094262fc275243d30fe1a4835502f52fbe387871517d12e7e13982ef26392e1e5c38bef063a2e7a5c3c323064e2e1a61bc275273d1fde30687f729a11abe9c393fc8ba3142c92a45198a32174435792ce983f0bfc07a87d5065930460e885210ae52f8e10a957c85b30fb421b92b316610a8617986710e8e1a92045c2d901160a82084c68b0a2e0422540c63b2b9d102e5408a7d0e2a29aa061c0c1018601a2063c0c7013e102a5cec477255646bc3f24b8380d60d54034440f88363b4a064c40f0192021a3c7c6730d4912663c787bf09312df60418d56966700ec1fa83a695e32bd43f34aef95de020c599807523f6291c328864305860b0415b8657058a0a4c148842f15e232946a48daf0dc6108469286eb053a2e545be86cf061e372c1b98b8295e32bc49a18c9095e300948b083d9026e4d0c0298d351a16084c015818115e12cce0418a4715de190c32b8b3322c22d142178b9d17c60a446318cb7199200bc14e8421125247625f1c29305fe2f8c68c8c6d084200bc49f91d897c70a541498291052e0a7417f8b7d12461084010802f18f52e761498c61191600bc17f91d92a4624fa5cbc07d053a040421092c725a12d168fd808296672bbc4278c80948f2bcc0878a4695e334f465d82ff15e12c6603e81810eb21e24a214af5a24e579407a4af180fa0edc99e920c95df020c14982911ad64d0c698807518e645840178d0d197e476457782ff12452bbe4f2829d1925291e321865705220a5c21380ae94870fdc91a4a2f83be54624f2c3d922c9277614a8297070e51ca4e5c5c507aa4ec24e4c6430cae037c2164543852a0a442a19352937f0814023484f805a0022425c03f0041020e041825b05860b0415b829300ee01d46748c67005e00248ed91d922c2014c1e38cdb06ea084c9048181227a094467c861b108e24ec17f8cb0908f0a4c14888359266205e18489488f9f0c7c55d4083902e1f3c0398ce9102e1f3c03980830dc6336c9a1877919f9205e01680828ff71e7c0cb47dba60e4f6a3bbd1450fde45343bb47cf81064d0c3718c8118da31cc3bcd14f0fde453410e8537004e16ec0c0960c8eef0c549ed46e38452191a342c181033b008c0ce464783ea571a09bc387052a0a5c94a408381060b041628647026e1922041c0831a7a0b0415b868506ea1ddc14986e323b234c420c893f0612254a342c0830c86195c21340838d0a338c16082b705220a5c283837d1a9e020c06980d5192252dc05440838eee1a1467182b7058a0a4c3bc80e719760d8407e8083022a192e5238315145d020e16182c1056e192c14884a1093a020a3bcc29305220d844e489cb13a20c4c25089be8eef0a541498291052e191c017802112460bfc65d468599c6194432182c1056e0a4c1ba877715e6) (ReplayFast.packedGroup 6 0x1d47e64a9b9cb601dc7064a6989ce138c7ce4a4d9f4638cc039906494733f2c7d080751c1527ee0b991d293db27ec52645b594da29a42c08a0880db03e403683c500a101b6175814100da05cc1bd87490e8203e42da8dc726c618ec69384128c770f642f445b59b8e0504ac285b305d64d8c052918102822aac036817306f61d243a0874707460b2c0d281ab0b6a010404d80e68b67173c11844138826042c0828f1c88bf13a48eb44139fb203f47b7409b854a026c14894b903120f341e794850825055e0ab8faf01fa3d320abc10b020a3c42036d18107460d2c07c863b0282117c1bd82cb00ca2aac05282eb15e6014402783bf07820f149b1806d02ae52a439f8cff034a18542d994b88b6b2b7c2da8afc8b6744fc020803515be16cc57e415793da055c08290e71bce01d478741578292055c54d848d154527b631f814902ae2a5418d8aa28c7f3e7c7e480751c1118ee22f8a4e80af03e4a2c840b06de015c0d28021078e0f3426c445f87460d2c032814101be03e422f8051077e01b429fc53f0ace35f431d80751dc918ee6be810100ea3d7a2b3cebd02023cf229fc4b71afa01d408681051d0112de08681051d09102e1df83c309b10e8e175814106ea0ec431d8c5680cb2aac0a09181014a0bac1a48a7b263a0dd41d8817302ce05b434a868f2b4a0e8c127825100ca102c25b80671472334a25bd3dd001235840828cc0881712a429f873f0c1d0e8e175814106920dd40b381d7849e4c5412841cb8692074c1d841418816010459a82eb16522d341e084b7297205fc175836f1d66072c1df8b350746075c8c080a505320a4431d867b0cea49742548141054a0f64027821304f209f4290863f0b6227b45e68d8e86df0bac04d85668283059c0a041cb97021d241b48b4d07820bac205804102e6039c04d8eb3008a0efc1b78283039629ec34a939729190dbe5c087470e922d341e082eb081601040b980e701363acca5c817f23022cd40168141008a0e8c0eb82990522084c0d282a90c760dbc0e885b11b1e27b41eb83d9179b45145908d832aee35d25c0c2eb02e6039c5798514807b00f41f98c9c94730bfc51aca331472115c51a4b4d966a01422b6c8410ab912de17582ab0c82021c33f86750c76102c59a94590746029414880450082039c1b3856d225209bc0d2916f1dba12dc0104b3582da028408b9459142f0f5c4ef43a38746371a0e5c2eb0762072c9ba8282894f0f041e684a6874703e41d1863fa562037ca2c43a3a9aa0f141e083bf04fa09e407c840b03ae0bac148958515fa4ac4a2c94f70552523c9cb863f0b62074429095cd29720e8c2bb440b85d62cd4205827d0cfe285c050804e942f09fc13e8a1728b128de1e295da88173164a2c8af30815284e5098a3306322972205cb4d18b25164050863b05224b646b58c5928b202845a6867f0cea18ec0eb91810522102c1b48d428817505c1a6804f04f216d41168afd08162f345c08a369ad73164a2c8b4d0c760a440b98d4306d214526a1c8752625316689682eb169a18ec15280e706ce00cc1d84c5781be0aaa4f6cf511f66390c6b889ec979f1b3c36690a295fb2bf478d81051fad2f362058d42969b0bac59ad1c916534ac41544b01a312069a4f6c11b13d92bf608580fd1ed92ab625685148827104c362865895571a441a683b094f70d2434981d50761298653089b2949f0bac07341d783ae4ac450cc0a12231285e51f912c8adb0bac14882ab0c7615b489449fb940a1604527456d830e528a2b3c2ab0c82021a0ebd459014246040eb94870ace09fc13c80451669159ea2c80a105d60aa431f94ab291e53dc2bc85670ae60e1c2b68adf07461484a5c456d814209f4027456793f609f42b68aaa83af516405082eb29ee523c04d8291230252ac154863b0c7e159c0e381d113f609f40eb8a170adb28642bd85810ad928665a68a1906362ca2533ca7b0afa283a50bca1706320cac50085811471285e50b8317142216045414a17979e15f456841d793f609f455581d706560c5c5e641d794f228dc18c8a1683a307440eb4567858e21d400f80190ace076413b89fa8acf007c00c83870af207542b3856e94c3160447849fb95fa316462b41d783ae52e245bc10b044e1b446b5456d941a2ab41958b00896f22e445b844d1185019e03384b714c212fc53844b7897212dc533406793ea27cc25a89fa807300e4033456783b2159c2b695129dbb0e7c8614ec78da204342108a5c9d6706a4a7b41cb852221d20e3c1cb038d183694b92f10c193ac623491b509c64a1a757cfe3109a4c2a74dc4531661336e026929d2442336a71cd19d2765001e27680069b970fec017922b0092012c5c180c3289133fe0d58cfe838f071c010451d8a3a00823ebc18105fe307c19682610ff61f5a6e4c5bb288937161c19328833f189c0cf4bf18392095a2f5ca411c622fc42f58dea982b4b0c6f54bf197e2374c60a8e2f23f63804a718dea982b13cc6d68dea97e32fc43f691510fde136c60a8e370aca38cc2978dc51c5e13cc20c83ff2a9a0ecc10984911b8f03e40274dc5a74247ec1098e010a0255325f8d4ed1ba6305471b85651c6614bc1c6841917e130561f083ff09e62fc65798e2e8bd70e0c404880723761edc3f494ed1ba617ac71b85b926fa3f8c2328e2f17e24e8420a8213071e)))) (q (q (ReplayFast.packedGroup 6 0x17ae9238833009a0adc16083770cae0b1414891fb148e2724861952317f605bc29f85eb147a0c84514483398e6355c03a8d308d63188430d86230d62213c01792df16fa476ca3b87cb82c20142358c5650f9633e43588c6d0b76562c63946b180ea1ac23e5ccf9172e31c469a8d3907c6020c8fd8d3d0d9616ec1c285d9109a1e9c2348cba8d6333e469c8d151aae0024aa285b5846a31da076c0ed27b5159e7d08a691f3d157e362922e8a0b4b242a844a9878217bc2a8448d869209dc1be448b9e1a087478e43a387860efc1a5834d09b907b61a5834924e901960fa806483a706446c741679ffa55dc7f841418a624132074c009209d026e1a493c680cf049c81c4065947e012a01fc57b216900e61758141007e0b1c1ba803901be07b4a2c403985d6050401f82c706ea0e8c01c40579e7e0414579906c80730bac0a0803f058e0dd404d82eb028200fc163837502da05cc05284a9230201940338039178e115c5eb403980720bac0a0803f058e0ddc1ba816702e6460424680e9178a252c567848b04c22f445ad873303a6073ca5c82ab089619045de8057222903a601c82eb028200fc163837502e646040748457159103a624682eb028200fc16383770e1a0dd40b38173037a460407484571286122c132826116462f0c5ab93630e6629ec0e981cf177e2f245e094b90b0252cc1a282ab10e2190441e888300ae157ca4d8395097e11245dc448b81be159a0e8c0091c5d03a622b8a9480cf00e418d828b00ca0bac0a0803f058e0ddc386837502ce05cc0de8067189e2bec4ce8aa30d0e1984171833d01d20744623857f296221c443b883d0f961ebc05e8c3d09160aa40c681e68917190433f90c318860e542af40e985c60baca2c82ab031a19fc6218581296621dc3d781e680cf01941758141007e0b1c1ba816700ce115c553406780720194074814105d600fc163837501be0504175803f058e0dd40b68173014a12a4245945922c23d34004853e80cb00e41758141007e0b1c1bb870d06ea059c0b99181014a01946138c33176a2a7c575831716724d8c61594b310e2220ca4a8c350e6630c2032c2eb028200fc163837502e6029401c918100ca0c6c5d5406580724604052806506362eca032c03905d6050401f82c706ee0dd48c080a500ca019c2c0857f06360294175893f175a2ebc33f81d10555019e32e870d02ce52c4438888306362a4c0338733176e01b625c83452935019e18d8bb080cb0c6c563403985d6050401f82c706ee1c341ba816d02ce05cc8c080a5007216d40368065146627c452a8a5b140e1974a5888711106525452f873314b101961758141007e0b1c1ba816d02e601b42da803906ee059c8c080650e6627b2032c70d014a28d43638065028e1ac428289f514da29c4504833d05c652c4438887711061ebc37b93bb0be6019c43782531a022872282c6c7014a12a4244845713f22a1425c9495111620cc225850514c627bc205805093df41b4223807510de398a036c5b505d6050401f82c706ea05b40b98377014a01b439f8a5913db29f422b8a6a8b6b0bac0a0803f058e0dd404dc67518ad00e62bc949113e60bac0a0803f058e0dd40b6816702e602944f68a7b0072026c1d1c0df2325026e2da84a9013627bc1d149f385d6050401f82c706ea19fc62b49ef8b0229e450f89f714ae122402e89ee8137296c5418a210136283c24489ef84c238ba4f6c9ed14ce29da4f6c9ed141615ec50649ed8afe160453949eb878e51c21d1c457140d01b64f68a5c80cf12c4223806680cb19843338a82807f286401f404185c606fc0f3403f9a4e01b405282eb007e4edca5493050dd21d0439f8a6b14b200fc9db82eb29524c14374873b0e820e8c036834b15560baca54867b276e4c14375864f00a2102c22b844b222a298a01fc06d07460d2c0328aab0282460405282eb007e0dec0b9816d25d228d44f5804113db2a0c22b8a6e80834ba44f68a71143a29b43878a4b172e0c641308a1514d6010450449ed88ae12244fc8a8501361c4425c8e6b29fa43ea4f5ca551436297452f8711172e2924509826114b2281c020c1ab0b5a081201fc36f00da0e8c1a582cb00ca050414891dd15be0104946803f115202944f882eb13de011457e82a9291e293432089f9270611349fd89f2807f0a441d182cb23ba2b7c032928d014a01b40a093dd007e286c51189eb13da2814039811b1e75281631f84191f3127b603880750c7e10647d649eb93da28c420c8a650c7d00fe036829107460b2c8ee8adf27ba46040a0806506de27ac94680a500a2013c1e08213140a076c01f8045035600840bf805d14a227b45188a49149e1064532c0771c5d293e6ff95371c1d28c672e86d11cad281656f928d04622bf4502805d04c227f617f8dea93db39143688e3e93d74f7402788b104622bf451845eb950629942268a5c808315e4175829107460b2c8ee8adf00da0d2c0328141251a524402094f7040a27b41d793dd13d6287c4fb8a0b04c201742f58e3493d715e4590809b0b0227f402e89ea813727e402e8a20808315e4527949105220e8c16591dd15be0bac052806d1556460459493630356069404d804113d92ca656f804e949f0a441d182cb23ba293a57ec041004206940274adf8142045a526ca9b149917ae7178e2d0bd638a254dca9b00e2) (ReplayFast.packedGroup 6 0x67410986468b6b33e410f819c84b315543f5419d833a00b412c426b8afa348212cc26b0c920674328864305260a4463b83ef026e1b8c9a18d771a2a33e412c827104fa08f43f585571b2618b46d186e50d9a1ac212cc19d04d64d0c67c86e31a2a31dc32485b50caa190c16182c10a0a355c29b8259047a2c3a358cb6316a60c245ae46a78bae21348ab92768a07458468a426b833a2bbc32486e304d618b4281959d298234b2281caef298235ca135c137010647ec57785b9148e09ac6c78dab1ace328c281928284d72bbc4eb930b109a21443f8915b04d651ac6a8914f1a2119262da8d9f15de020c0ce86e31a5247ec6d986d12a1e35ba2a1c4e729b1140e4eb89c889fb1c3c4b2437d8f6621e4a58426b98e615d463a419d8b6a190c16182c10cae0a440ce826b1b3e34e41be825718ee08e40388cef23f6362427e81fb1a2a355c5238c9b085e108414e8b5089fb0b0c15b863122c208121bec5b50c910d8e2378be284d716d40ce8aef0b9e18c42d6836304d6022457785b903f6173c04186430cae47ec21784fd06fa00240178d5d23b2106c4b344fd9a1634c4ad88d3c86fb07ec27e436384d60f8404191fb148e270a135cd6f1a9a2bbc2e787c4833b16d42818363033a2bbc2e7863113fe09ac577837d09fa00944fc942689fb2bbc1be959d00ea31b21bec07518e509ae1f08aef0b9e020c00492fd1ac632fc9e984e908de201c66b88011aa20eb4a37419d8b6a09ac28186b106fa31dc1608d9f06c60b0c1288237033a222a1bec5b50a06367c1b182c30582016412b837d1b1208e402c808905820adc16291fb19de039c662813b01aa046c4e0419d8b6a367c2a18d571a2a06048a087b90f3e10740c080890c86195c148819d032610b45a8437d85860b042da805904ae367c281823904d61ac41b180890c86195c148848106fa150c6ab842f1a2a10845868b510bc6064c5b4437d99f216e46ab92830a4a14dcac08d1486c7140c13585b505860b043538c9b15e63624358836304ae31dc4f68d5686c7362416082b711165484017862719de0df48ec8da306c613f428a89588d6318c43588d9293db16d46cf8239052227bcac08d1513da14dc0c98cf91616189c2f28da30d9e2d4a4f6c9ef0b6a367c11c8b0f13da17943138b730d9e368a4f7c5b51b3e08e432882c10a4a16744f686270bc617843838da316222c543878b1293db0fbc1c18cf90b724c2c42687a708d23312353c5b5168a1a9c6568bf313872bbc6508c8b08d21b449d5838319250a5e1488297228d140e2818c910f9f34e4353ca470105140e69c8aef0b9e194432186570112140c5a28d3d0dd634c42178ec68a0716d469c8d4d0106140c0898d3c8a0703e457786d1156621348ab8503197509ae2da826b1a722bbc2e786310af227b432886430f9e1a9c69e86eb0da227ca353cd390226020a135c9ed0b6a194432182910d4e020c57785cf0c6215e44fa826b0226043c37589ef13e627c436887450e9205b4650829d15822afc22e89c293e727bc4fb89f315b909ae57785cf04d627fe6b787c5801201d4641426b95de020c2dc82370b9e194432181130dd627bc13587c52376555c2eb8d1913f31494ac049f58af21f3e14982910f9e280c3a289f313ea0c5418d89fe93eb0a4c1488abb065228024e2c18d04611a9e35389c513ea27e43e7c2930522281418687ce940b0a4c14889ff061228024fcc6510c8627bc08986ea93eb27141ae8cee938b27b44e289f513ef1d1439b8adc93eb27b435385b50c6227142bc86510c860a4c14889f314062b7439e86eb09462b4a4f9c70d05820adc14982910e661cfc3a4837516122b445618b0715f60c4c9038a1110e2058c4419495150d271616082b713e21d143a4837505260a444e28abb157e2b0418d89ff08ba05b44e149c5862a0ca45648acf140205b422e89c493e30a4c1488abd062a2b12353c5b51b3e27b431386a71b2527be1498291245a0a4c148830f06422aea353c5b50c4e47b432182c305820adc11b825115522adc2f18ab50af61a9c55c49ed8b6a0b0c16082b70c66173c5778d9f1a72368c128823706ee0d7c55749c98a6e359a4becaef1a711ac62e78aef052a0a440ed81df1a2a46140d945ebaaee275c6b345b58bd6195432182c305820adc09b85730b6a173c9a183d90c3a458457780530d460ddc1028d151a72368c6c985e306be077c56d8ad70af62b622daccf90d6217ac09b89c923f616d403a897d109e4bf46a88d5d197e358c2dd838507ba11a4271945c92fb47ec32a86430cae31fc63d8549148e31cc630842f0a5e10844be8bff23b2010c20b8ae703be31b22dac88b0b6a364cab18d569393020c677807118ee222e4278d568d6317ac328864305820adc16286b1111600b467c89c907ae47ec02986e506f2020c677813b04e2368c63b83610d9a2a5a4e4c6e319f204dc4e48db71b1234646bd8dab07ba13fc0fe49c98dc604dc4e485bb13da291cabb8083246e009c68a49c98b7604dc4f69577139248dc0138c8e93db355c6868d671ae635441ee84f903f92726abb928291171ac42f5863690670e141f48d228d6317ac3128d39010647ec69e80831a8a35246988a470a5e32442dd92828bd7186c31086230aca1ac40fd95810b3a167c0fd86510c861b9492385eb010633bc69c807118ed)) (q (ReplayFast.packedGroup 6 0x8bc70782291c020d7c70986db1c0631ac63383cb245e151436c43cb9c0600946e780051c1e14941e6838b078e18f42a489070f72456c1c6841508320f2c7044907a2824d5c708823310d11b6e70185bb0a4a0e2c1c48c6b18ce1b1c33b92c50bb61964001884d0dae449c7049443049917d62fa822f0cd517d60cf85f51c02383c1af8e130db63804701826304d2237c47688f104a614bc3108e0c8db7380c2fa8e0103f61b6670682632ac517d600f82292945067e0cf8e0f0cd6154c7008e03070e38141c5895112be17d44ad859f28b638342a481ad0ce223944b0932d10a615fc426800100be4ada2fac19f1c1e19ac2a9895112be380c29b852f1c1a16a42d68593120e2584472895d0be60b8c0e08839108a1ecc0f345539386380a0cfc19f11fe154c10b8e008aa7067c47f83cf0782154c70692b5043637fa2a9c5530c3e257a2a9c579070e38141c585f51c21067e2a9819e8beb15bc2fa4553879a0f041c483c718d6319c36c8e090aa6254c2c5c679084d154e20c8e0289fb1b5436d922e833f13f470183cf07160e241e38c6b18ce067c6ff8553042608b47008181227a3834313863b0a82196448386f90e9a162c30749079c02384412982371225154e27e83cf078217bc47f862b044238020cfc3871c0a0f041c48c6b18ce08bc0cf93b51c1a154c70885f58aae257227ece1313921b343678e0f1c12241c700837b06be17d427e8329116608bc08a8dff053a373a27ece13120e38041af837b09fa529449d44fd9c26241c700835f06f624942fa89c90d9a383c117948f09f917d670989071c020d7c1bd89c90d9e382447f83270632249449d93a10bea13f68cb84fd12c1241e70989c90d9a383c1c38e05079e0f041c5822d0bde187c3148e110ade38342ab890706460c9c18c895d1262251c4ebc34722a5272670189c90cd6270c1168e0e9393384c700837b06be258a4e1c2130452105c6ff49c18fda45443f784db021a1b4424a85d587761752241c215090525f603e846908424b443f387ed224e1bb48a893f88d731ae4902488b88e247aa42ac5330335214e2dd82192475133e2678f029067070c2fb883890270284a2c41438696050a406c1bf04be078a032c46707d64e6a026c1f500ca44cc02681b30cfe4722371c25b1f6a1b8c0048e0e8dc701d47e7451980ea383a1e8c3d12612108a245c6650a310936126848b1e1e086410a86e31e3909361268f148f8b08d4ab1424d849a3c42259c557090708dc3f5424d89163c3c1268f1b090628bc78644839e22122c7878cab0f8911d611793a0849b0934786916110263c42126cf1508ea3c7c4068f1d09163c3c65a8cb107b201d46f3856500a200bc96f93cf049609347888f1301f20464119802709061fbc3f3914d10024a6c1dd84b31e323c0490c80472672034cb088e7c89670f7421b84e90985120e1c794ed083239f45798f1688eb122c7878f111e2a0f8423a8f13075a08dc3f5855516661f1223ac48b1e1e32bc659840387c2009c1c1823719fa16fc3f58be326961ee48a687b70ab614e48ad880f10b20e3c1ff85fb0806120c25986b308e920be9cc8852901b2034788481389163c3c78a80090f89203624595591e1d1f1603a8de689171f149a1848b1e221f147869343082e3c723e7d41301cd1f164ef83d71e2e3c4478a93431e3a4ac407c822903ea1b4427984970a4a06ee51f81bb15be447a3bbc5bb043e2152371d1611e191ac61fb861d2469195e17986a28cab0bcc3a3878e8ca30d54953464986aa478a166c673299103661488039059a0b44a2c80d9245117d633a9492855b19d417682ac819f033ca01448f8776138420c848e898310dc1dd83b509d2192441784c10bea4f4c9c383988c9320349e946478c8e00cc01895548c8f012402581f3225117ae1b985d0893b127421345b58b7e0f9c4024417830214dc2dd914f0eee3152162c23d2af10a5614a8b7d197e355c09b91fb1aa2105c6ae4295852a33e49a18042852b0e0c021802d052a020c63b85030dc60fa41628d14852b010c01686e3026e291c8fd829518ee140c68a8cc5193620cc6c442958c86195c21786550b9e154414a8c971a22330c4098d7a852b0a546508c8b082f041420b4295852a34640c0821d0a6e57da14ac5b5052a041465b45b588420a4429b829d172116ce95d93fc8a0704dc6bb44bd8aaa12f216cc46705b10b1663b8cef05820b141498291198a04ec08d956705fe36245488af3053a326a20bc46907ba0e14a188aee852b0f741c28aef265e32da021cd3915de140c68582951a8a34c42e7819d0caa190c2978549082e2694606804323b10a562818d0b1a722bbc0418295052207ecac081b30a4a34c410987cf192200948fd8d3d0da24dea281cd390a0606342d98aee8a07140c6a4818d0caa190c2a88d310a6e08741488b1b05262c942dd821d062a31522a5c16b00d1140e2e7897c833b16d40ce85cf15de140a0cec54b033a222c2e78aef042a34e22a5c19d0c8e152c2e78aef043634522a5c647033a33e435887c50c8619542a58cf90426194432b8083254217ac3248a47085e1bac10e8c8f1a321b442108c2a9117067410e8cf88d6333e4323819d0d621f1610e8d148d6333e4041862d0c46191c0ce82130c92291c95082271a3234a46969437191d19261138d0c8c8f) (q (ReplayFast.packedGroup 6 0x3f1c6828d030fae020c1e08019078e01d4029805122c2384c10980f91f2e47fc9048027145e0c0411994811fd2186c2d68fef08064d2c3ce82ff0326238a402c69305960b3c348824f0c311f5e03b857500320f1c03a8e1300d20c045bd89488ec3002403a81f68aeb15d43eb8b970782277c80883870aea42443eb8b97005a3924015909d07ba0f041c091fb22ca4d0c8538ed721721d847ab45758fae2e5c1e783c1071600641e38387100a47ec8b2805313be4d0c1099513141600b450691a704da09ec5028613005615d495c8a031e1515d68208575208524a61368612900b1f5c5cb9343078247ec8b2880523f61f5c5cb86e90782277c028916523f60064931820108520a9c0238983125205b4190895284bf0b8c12f47d787821f5c504909c90cb27e47b447d7878228341ee87d723f6459402890a71dae03e47ab846909e6106c9f847d787821f5c8fd91651df213cc432807525fa3792432c4190a1e10a44bd47d7940e0f0400c83c723f601445078db71b7201d4735935f00d204b40b088648f3b0bfc0c087d704d2098c0cb80f50f39283e8fd92d122b6202c4fc8089275e01d47bc92fd140928361e08387212247ec8b290cb1eba27e47714a07878200641e38a07213a01d48fd805122ca39248538f5701f23b5c034939300fa0464857931928224eba503c3870032544c1e08a0b1412076c03a83c123f645945028cab2a32281a505c3c123f601448b290ff1efa03e44be8f04941347ec028916521be3da407c897d1ddd281e1e091fb00a245948188f3501f225f475a4a059bca39ac4fc8dfc94073e0c4fc9104940316e4adc49f9820225f24f6c97b116626024bec02512f9274e00c93a691670e241c3845d08a222649fd8978902719dc2a44805883a106477c47f9916624ec18d89628fa300d4ae946af8d5e4f4a325c64b06120c8451d46e588d2040c67444ed89f25752075c4ed01d50216058808501511a0e9fa926a8caf1cec32b4649883a3b9228ed051046a391a250c38b0a3902b6a4780ac8457153c1158548818b031476e4409a376207c27c86cb2a8e4a421a7c38310090cde2f287370dd10c0e1f387f885d70bd434142b98d6e19bc39286e4855f09dc98e42ab9f3e13cc7ce42a992421c7448f425fab2207aa0d8d4210fa1069617883490c920b4c06284dc829b0b840f387c90115039e0a8805d1c0d029607382c906f102860d6854c808302945ec8c1b008230740508a53061a0c7c5d48b8f0d7a19ec60c873d2305028660d8bd9014a010460e84a118321cf48c6404185be1c741928321061e294c5c78ba90082274c0508ae113f21f02050c0a1181e19fc0d889f9055d028605082b922d10286a5988790eca21dc3d7858105be02845b3833704be20341b2818d029a0aa454c863d060902861a783030c7a0aaa020c29112ee0bac050881326c61f040c681a5181e2b84a0994b30b0221dc3d793cb0082304c5b3834f13d9029660d8409014a2e3a155c9f90555029660580a508ba274a052cc0b08ae0294603440998362f64605831f0642294c2048c1c93ff128c56a440988ba115c4e98c0708a2028c2518679081127e6053845b180d27de1f0954893eb197c34d49f384c60cdc1b249f182da48a2215c2ef04f20dd2204c42b08123022094c2e706e902ee0e081e880c3018405d81288fa702d43e949ef85ce0dda4f6c69303aa0b4a4eac59f075d272630781d50c2927166088573071600824e1c5c50c36183a4a2d0a31b86401a498c0270b76087491d4907804e56f467e490588d23cfa434c46f13a91b6e2348105044e3f7424946d987921722341c1c90c9118a6297937a87a30f4451b45f59892312c38e8be48bdb04b4a6345bd83be580a2a9c5310bb915066288c530e3a2faa23cc16f294d0f2623c83c90b790bee279951083ef0bec70783c103ee0f2e2a9805283ef0f0402982fb1c1e3804112819b06f607dc1e7838b07120f1c1c38c6b18ce0f2c6ff85ed06ea0b1c1a383490a8252947088237122117b670081f705f6383c0cd8e03070e38141e7838b07120f1c6358c6705760ae412785411c2215d411b8e0d123a167c48a45418a8215cc30987330c3115062a2868287970bec4e241f785f6383c0cd801903ee15046ff83cb044e24142a98375245246f22a0c5ed003e066c2a083cb06e917b61e089de8a830b9c17781b6879707dc0cd8347294a25120fbc2fb1c1e066c701801f0a6e14bc6ff8e0d079607dc0da81b704520b9c7008375068e0d24a528911046e25243108e1083ef380c17d8e0f0a5e383429b8dff03360f3c1e382ef03ee38041ba8347069a0d24a528911127a08dc2d686151c210f2e70182fb1c1e14bc70685371bfe066c1e581f706f50f2e0cd801f036a08a41bd42fb8336380c1e783cd07820e2c1c483c718d6319c3358213045a08bc700837b1bfe13f40138181145e383431385e90a4a15041c886590fde453467e8e110df221a417d86c4833f0c84499419b9c060f2c6ff819b0ef2383a0cdc19b268638020cdce03033e17b41e58dff004e0e4413487ef0f4608840cd45ed9c060f2c6ff819f0a6e14cc7078e0d0bda189c3148e1306be38022f6c3cb1bfe380c29b8e0f0a4a067c1e783c118d6319c2f685e909fa384c1af822d1c010f2e0cf85f50cd6084c2928e03045e383c2dd92370426) (ReplayFast.packedGroup 6 0x20541508579029a25d219ac57503c60abc135897f0cce0b3440a82a10af225c40a6c4310b2e15d44da86890d5a24cc4d288f113560a240c9851703820534a42898b08021d9c41b86cd0a750536499814d11410abe4da87111331078e16691bf12ea167456282cd237e15d438881e312d609ac4b341e38aea1c4416682f30d120e241c3896b102a15e42c885ab12de239c0e092e9124e0a2416b819303c625a486194851b5e02cc44b88d301160d143e341e383260b5c0e085750e2225ac15787b3089e078c44b825b13f50abe4228833055e2452166c06f12be0426561895080df15d403786ef0e261c745098ac312e901be1ad857500de26f40848a1913720b344d483350af215ec52a8a1c866b01bc4de8575021229641ad89b905be0b344d48a1b14a2263c50c8389070e17343028335055221143d98455089a0ebc45289830b5a212450f8937032620322e6c06f137a15d40848a59137229444c78389268a253422a844d114a260c4248309126d0cd650c85f30c0a18041548a1d038620e2166c35b02120b3419a45898032012a256c58914a90cd650d8574859b04242ba835b14320e1c4ea410980de04242ce89b4821301bc08489b484d70e2400e82cd0ce61e3c55d82ed1569042603781090b5225d2084c06f137a04244d7886312ea10c449b89a9003e23d40db826a8213164452a40b78b521a82037c5750e3e01bc05b8a7315923204360830f128502de037832514ee12b40848b0715860ac44bb8a51190218f435586c1299246dc473896712da225c4b4893d12de0b740e08667016e1a34200828b066a44d2084c57507160e24338859d1612284a037c32514ee15d403789d9095a2b4c0848a13158625da084c3cf078e0e1c5288a9116561c2435585cd021245fc2ce86128b9b0f1c4e98ac30b2e1732084c5f312e2239c4b3896d12d224f4300866708020a2c084896e95a710c44bb87090c7a46dc4b849d98aea1c7c4ec406f94ee15d438f806f13b329cc5648aed161627644c9859d95a61672585c575159216a44b549d98a4a23ac00f886314aa06dc496826b132901be0378b0a895b0e243398abb095a109a2ced1a30b3a2762585cb0714ed2c268bb830f12912c1e974819e80df0c9453b8ac3116a29dc5618b0700dd2b4e2f18ad295770e2424f8aba80df00641e3806f06b624540cd88d2960f29dc561801902de012257ec38b070e25bc8d488e695f7081c1544af980d2094a573c1bd0aea28641c583870aee28740e181c10552287c1ab8c5e8e130d643844ae58d0210ba563cac712bd10b6339842c959326d438f899894cf2b24572471d94ce1c7438b89bc95c3266434886b7033a48ba56ec95508a2256256dc6790712109a56cc19d12bd2b5e1c594d695a70e2c338859d0a912b3e4cc872113652b26564899f0e2e266a564c7210e3226ea563c9b70e322662562c96d15870e1c560c5a9075d2ae62d78950956f2554528c389070e29422e9cab912122694a4785d3156e24ca55fc21d1fe12af62d489b4957719cc2134ab9871619c42a84ab7849240340ca89088337053c02e819a895b15d41e683c10712007446284ad0e3a230c16692e90ce62ad6054842c955f26cc4db870f13692aae00c804695530f3c1e383492b952a9e00c80489547282c2894a9f8782014254cc3c100a609f41bd4a9787822a4e0b88050952313348be4a5587160e1c52a4a8786f615d41e0805123f646cc3748a7c950b26942e989b494c329844d24a8382da011a53eca7d1506267c387899c95071c5438d89bc94fb26e44dd87111335152e00c83c70a9529ee33c842e925f00641c3951285630e2c1c38603222d07ae17f8f4a83cb07ac15881e48c8b19140c78191125d29e64a48315126529de2ba871d061e299c8cb894a94e729cc4de8719133929ce38f8713133d296652c89b90e422672538c44d130d29be24e897e94db0c2449a4a6b8b5a2542534c5e512bd127633c849c94cf26ec38989b894cb16a44734a638aea258c4b0870f0e36259459589588a3b147411e82371c51297e82482351c7d296e1e0801900a205b40244a598e3a1c7c4cd4a57889a255252ac6010add294e15d8af894a313242204a4f835a0812518ca311365292e34886b7245d29264ba8321124d27ae5cf919b13d528de51b896c948b25cc4ba870f12ed0aa61548912943f287c47a49d98716007c4ec8a3d8ce2153a51bc57b12e528d600f8863234606ca519c9b3135628c62bf88f0945342cc11e8e4294470f3c1e085ef04de2862351c2b70c861a8a510c3af12e1287650e89ae943f239438e88f2943b26b438e895c943725444b9871d12e916362c6804a902f1af440b4a19936a26cc38e895e942b26644da871b1365284e4db8713136928463c387b72389283e17f80f2941b25cc228896894170f341e3948509b91f5e11e95b68ec307342bb45758ec2282c87887d70782014c109857513be105c81345758ec2282c2ba8fd30fae2e5c00480711cc1282e3b085751fa600641e3934314122e5c1ae80711cc201a41808a45127528269a1837a940f2494502c3151275280e24f80a308511f5e84e87618ec22e5c9a18761172e15d41e0805313be084c3eb8a031fda105c7cb4a0380e600b473c84171c4d1f5e7dc8073005a39223b0c57504b601dc7dc87610aea01dc7dc8d07070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc451a412b817a02cc4dc80190b4644aa05ec0b3137219c41c580190a9e168c02540b391ea02f4059812b124206fc4da870d04b60e2c1c386250c5618b428d85490a9a26bc32d818d0afe2c04a58412b816602f400f89b50c5609c43168ad703661532059c0bd0d2e0e2c1c4857500de05344b189bd069a02cc13b826f142a288c486812b29f619fc9de9177118a0c5c4a6412b879e0e2c57f84a922ce19f44c7844d130502ce0378963029a26f41a68691017a23d4171868704b60e2c00f80191242029c0df93450e0e253431e828b067626d4282827d095a0634a7d81d9135e0ec42bf80b3225e069a05ec8f505c61a1c34b825b135216040da8921037e074c2ba806f014e05344b189bd069a1c2c9a284b1129a0a2c19d853b04fa285459584c911b6263c02e80bd08aa1dd415a844d114a1e4c3d789830256069c50182a10292064c51541d391ea06d449081bf135216040e941b591ea06d40e089af056226d20dac9a911ea1a5c2c081b503a71c34a5988770f5e0b8c12d81e8836b26a447a838b003e0e1c037814d12c626f413b826f0c1616c448681b503a50a5e14b9588899f04346de4335869a0cd2255c45711650d0610b938880c30d04030449f8c4a17aa235c3850b690dbe1918a8e86a30674423428981aa0a22036c71100d902fe05f836e867b1d04a50432b8cde195a18cc40d099d028636380a085f350bc2c1424584360d4207dc0fb04890bce1f58c4485cb449c6bc42db804a11aa166c3c509550abe07f8b988553141c5ce4289804a47da13ac221281d029e050806f12c6029c4da425d87160e1c6b440a784fe188c49740a184ba029c0508a9884bb05344db80a701420d341bc814d136e029c1738933062a465c4a4423f80320f1c17894e8832b09dc1bd416b8c8a23b4470819511b902de0df81c11235029e166857500de02844b0871b12b2029c28940b5824e0932053c06f0aea258438d8959014e249416d8289029a259426484cd12aa234450280bd00de25843438575143205344b2838b07121b048bb9345190217cc30082a9143a0d040e182b510864f14226895b0cfa254a053c14d00de25942ba838b07124ba44b0871b12b2029c05a91770ff102d603780a125d225842ba871b12b2029c1e683c10d022ab2053c06f029a2594053895312c2294452b40a78712029c24f8ae4814301bc05080b502d625644af80b703c70be44a885a90d5102de4af8895016e11644a940b7816e25420b5c14d00de02d44b280a114a2255454f826b12a605bc2278894816b02840a680b505820d341a38335129e19d418a8938816b02d405082f306ed05161c48673085d02d600c866b153e09e454140a1816a15d40508a15155e05c48cb88c106362522050c575055e1c6c05080b506ce09f40a2817122d205ac456831b11f905ae19583191161051653e8903232e0c644a140b5814215d4157871b0d0e0534037838b003228644b2895902d6225417281e312760a2c05a8a6306b2133438485f30c0a1804311861f15d2051431e82a9143a1524059833b0386256c15a8843278902d603782af0aea1c6c4ac816b112a078c49d828b05ca05344b280a104b61a1c46880b5067a08fc573833d016a0a2c1728a1904b61a1c15a87af04ba239413d827515f623fa12ec2e50d3207a211fca190be6181430082a9143a0174a0a41e3829a01bc4b2917d099211544aa416b8aea0abc38d806f12b205344b2816f232e05aa050c14d00de02844b2919700de02842ba82af0e3625640a6896502d605bc44a8455156d05ae03787f8814315d4157871b00320f1c2c881e3014229f450a88bb02c62354034918b1286246402e89fd04c2466c47540a18d0e05340b5817102e622a446388c11162223c19e855f0a960a2c17280b50be6180445788bf00ba070c3e9823f108a097413093c5115a22ac45e85a10bc602820f1c14d0b3a05c40f188c68b3b15d48cb8a7c8b2346040a6831b129e0d344f783291245157e0b980192959152e1a6854b02e600643028257091b072402342af829a01bc4b089bb069a0abc173837700de258415782e7052205344dd834d0d2215d4246817102da285413f9284891b05344dd88c3232e0c6c4a542af80de25842ba8935055e16440b8848d14290abe49a806f12c205344dd834d0aea00642ce8a15233636441bb41e3869a44720a6c06f0aea1bbc0a68a7d155e078c3878961055e24d42af859d82e2164619488c28abf15d4387893506f6123613e832712150abe0a6806f0aea078c38789610dde2abc53e82e7055e12344eb85750e1e252c48f837b04fa081c48542af8aea1c3c0b888c3063646044a541e38aea05343778a7d00de0f044b18a930aea05343778aaf14fa01bc4b181e305ce123449082af277a46cc1a3827d129a14ee103890c855f15d40a686ef14fa0abc1e683c115590abe0f1801905420abc1cd8048866b0f3c1e682cb068e157a157c5750dde05340f182a1155e0064a3b42a1871221220f1c14d0aea1bbc55781e3054216b452242a18aea0534377839b1489078e49788f5029a26e449b866305b601bc4b185750dde2abc2bc81e31352064c5228593135e145c9e587a90f5620f440d883310b614ec49085f30b9e09dc31941e3829a15d43778aaf0b3e29120a6c575059a078c157826b12fe4ba419a89370cda) (ReplayFast.packedGroup 6 0x144029916502ca465c3e081a70182017464f825d9bd638bc4fc8dd2828b01041e3814d01421a441e7875504ba184c02080a10eaa09744d580a705660f041c391fb22ca56bc0a2897f09122662159c0430b5e191a0a6c9b5008305340208974855b27b4156845b08b2266a156c89d0956228a0aac2ad1136055444c42ad855a0554229897a855b261c22c897882d30ab40b4898708ba2632156c89d1146114444d427d879a0e241e383870882430c06684d884df0e241c380cd089109b6334865d126905a622a845313350556227844b113901060208387075e09b40aa86ef014201041c583872352029c1e0801904fa0afc167868f040a1d3c024816904de0a2e0d6805282d3351c6ca8077051605a467d428b8dde0e2400c83c700d2282c469911512d212fc870907700ea39b213ec19d02aa076c0538019078e2bf413e85f30bee245455382eb15f109f600c804902aa09b4053838b070e46a402089510dde0f3c1e08019078e0bd413e828b00d6186448a8e3720d2017403988d30f963e9a145c2f5186e0c8449381ab0646240213ec26704c6240448a8c370356292213bc0711c7909b60a68019014e0124136827186920762136c14d0032029c02081550dde01241c583872352076c1e783c70c3218c4138913901421d14356870d033a2bf44b98915038617dc0df888910824f144b6826d0a8e0cd2138c14d058e09b2137ca3712dd09b60538019047f01240ecc3c113e201420dfc5f706850556020838702aa0ebc4bb415580820e1c1d780a10e621cac00c8049070e25cc4b5845712ce5384506414d87360106020814d0b5a0bbc053834714b60dd20a6c5ad12ea0534313866b0b5a029c11881ab127a0c54493414d808202840a6919b137901061e0804100a502b66318252808301bc31080a700320f1c020806b1706487a020c04114d6029c13180ac825726e44fa89a8815b01bc31085ad03b101060568a6b03f601bc31086270e1a16842d585ad0af2076c0538afd12ea25cc4b6868b02560b7c28b869b10e221e43b2823f02ba053c0aa815912d6234c45a88970e62280c13681bf0082259c03989690d5a1004637876684db411c29b9066847f0b7c11589f306662fc448a422b85be0d943f088730d36197432f89a8837f0e241c39148815b07ec03786270b5a067405381bf015a25420dfc019078e00240348b831a1e51fa056c1bf03f601bc31086270e1a16ac2d680a712e616ac095857905be1a6c43c87650b5a02b40ecc253122906fe0fd806f0c42189c38685a10b5615e41c583872352029c4d789b91352145c16f865f0d3621dc43c88290eca14f400480ad04a62482056c26313e63fd40398e14814f02b405383c104f6014a037c06f0142258a0a1c0a1029a26f2056c0ad070e0e2c05381430af2469c1e783c1078e26ac0ec89b3016617a44d2852f0a6607d480c855723de24a402940b3879e0f041c580b30ce206b40df41d9936a0e1c1c580a7028615e48d389ab079e0f042bd89a503ea0762056c3870716029c0a18579234e0f3c1e081f5136a26ac05689b30af626940ecc54d0a9e17bc33f8279033f24cc190895e815b029c0a18579136a07d400e80b312e201142f881d904f202b44af82ad033d07661e783c10bd2174c4da41bf8bde15220a1c0a70402050a0d3c0a112260c84187890f12222cec0d34143879e0f040a185e9014e076c1c58019078e0e1c8d3866b042609e4136806b0c2606fc8588e73221a277c6c78027047a060498b892112261ee419087fa837f029c3358143136a2694136891d070e0e2c8d383c7079e184c00c806b145209e44af95770356067a0a4ca851211050e0538201136a0e2c0a182790456257c33f819e828726d41e783c10bde242456b8327126504ae1c5865b0cca19742a889a68183233c18a88cc814f2aac05380a102920dcc095892f0c5a15e4386825b079a0f1ca4281d90d1e1d1c39784d3052a08fc0608143133e261c46a8345097e526c44487ad01421d1c12d81e5031a523c49682d7064e07a448181bf04de24620a1c27111b10306060814284e305440fb805d07822474137805283b3029c050892f0c5a0764a428999131611444d941d9a90a052409580a7014224bc31685790e1a096c39a802d136626dc0ec82e30cba52c435680c110e221dc59e88830f5e12c40f482b30ded0766050870d131626cc4db88d90cba52c43568345097e570c43841b586420c3c4914149814e0284497862d050a04ac2bc870d04b60e2c1c381490e9a182c4af89b313560b7432e94b1038246420a4c25b014e0284497862d036a1cb4347829507160e2434e8659079e0f340a441d38af2257c4db83390b12165c4d581c122f6053c18088d8836b0e2c05380a1125e1a741c4862d0ea245dc0e9838b014e0284497869d071245dc49d80190ff20c540da892483a7028434e8019061e0c841928923116206d6a4791c9223d069e8cb874c825724bc05380a10c5a23c205ec8e106422392059c38b1479029e1c5838711ea02f44d4812b034e02cc6c7857d135e26d42b78625014d02ce0d380bd135202cc4dc88f50326524449b41a7816626e455e8588825702f405989b9003e06dc176867502561a9431689b482933494362412b816626e400f80bd292206da05ec0b313720f3c1e0838b0ce202f4095822b0a92)) (q (ReplayFast.packedGroup 6 0x12ec427824913ee074a05bc12b00de1c3402080b711ca23dc19c822b029e2324187830111c502de095865d00de1c3405382e3296221dc3d781e9037a02da095c06f0e1a010400c804b01420e1c47a81410e861d244dc8963075e275417182690af2164c145812a8283010400c8047071226740a080df290a263c228844b137210b44c14141933a01040378019008e02840a0872b13725214228898e828326740a1896302ba010447a8269014e0f341e389bd028209f42698fa08287010400c8047014e0bc40a18375133a01bc0508733137a050402088f5014e0f3400c83c706922e0c1a5892109b2236c130805d1c61050e03780410032011c053836b03b101be0208019008e029c03782f10285074e3458387210a35542ad843b0ecd06d648c8749122501b638680a1056225743998745136226b432e94b110e2220c03688d7036a0cfc1808946836b12c425a826f1311050625884b9096a236c137898e817b02f40a08248817b14cc29b907c8143028402083890032011c4248041003202f4a428046817b541402080a129220a440da806f05660e2c1c486750cb21c3405e83cf079a23c44c5897f0896266439681d30d890736226898a836b028402081a70369050e8e18142836b028417380a706ea0b2401c81b4834f006402380dd007102f602088f1136a01040598261123a0d248b48949017a0c6c46040bd808202cc05380190399028602080a7079e00641e380a1016626d44998315034e09844a480bd1239069e02088f0817b0d1c8cb830100d2075c4e48252814301040538019014223d447080bd06520c5411f40bd808202f4050c1a7014226ca05bc0ad016d03460048e36814306b405381a701a202844da826d0af252c443b87af05c6010400c81e90b1a07044d5428b90ee26bc3d780ba81431c3450c8a150142050c1a68a51131e0a2c22a88a4851705cc89b423f9156238c1a381cd93e2011a0e1cff11e463fdc6d68ea4817b02f447a41b580822aaa0d6c041125d069e02080d1029b19c400c804b008e168c57140d18082007c0db83cf078217a411f40c1879e00641e3801d070e27244e2860e816723c4134895e8083029c02080c10392053406880b306920064499831512920c040eb419fa34e069a059c0d1029a0104059828b0646257a0a4c579144102ce0a480b3029a01040d681c2815b00641e380ac829302cc2e7823e81a302cc02080d1079e0e2c0a481af0cfe12a2068c2910182029c1e080190f822cec8b28af300a22b7c02480d1069204a2068c14d01420304020874d0eaa0d5c0688510816701041e783c1033e17a42f780b305d24d8a059c3c100820f3c0cf814d014207342f480b303690ad61d792fa836b1d348cb81b4851723fc19088fa833f067c11fc0a72b5506d60da8a06839b067c0a680a10182072402080a7079e0f041c5838900320f1c1778349040a073467c805100a607644ee8375009201a48fd916502e216bc2d394db08521f043a58c250df2489a0e6c0c10392029c1778205069201041e783c1003217a42d3823e833f0f041458041029a07340cf42b38d1e1a443a6419f833e19aa0e6c3cf00820f042f480c10392029c17782b329b600246b681cc85670bbc1e78041078217a406081c9014e0f1c61291a5039b33e400c83c700d200248e7904f28da42620e1c149033f06ac0cf41bf9366069e4d5857b1349030602089b5008203044db804101820f1c1e786150336073405981a7028a0f042f481430e1a029c356891d135626940e185f7037e145c8289081111214bc2b641a7879e0f1c30a89b7123a0f1c00c806b014e26ac2fb81a6839b03040a18041078e0f3c30a819b0e9a07344da89b70e1a247435689ab038617dc0df8889108226cc9e289a4839b01044da80c100821d2c05381cd05820cd41a3867f14f107361778a9706e902ce2d280b2818303041a6806f039a137c37f86fd06a60d641e3801900d60104053814505660ad44898921061e244215ac38707fa0e0415a805d1c6238dc6f585bf08de517215ac8db11a20c3c46742b3828a0f1c00c806b1e7641a47169063024e07dc46541cd81820d340378041056a25c2060c041079e0f1c0608613039a0e2c1c385730b3625c2060c041018224740cd804105de0f1c00c806b014e069c159805d11b2029c1e089dd00a10ace02080a7135625c41e3801900d60f3c1e08387046e38ac71485571c66169c2f489a51c6a14dc0fd8e1483ef08f411b8e2c834f0f040fb90691cbe01c402e81a71fa107de1e082b31c6e391c03b81f723f6459473482cf9bf627e46f142b3878201d4039805d1f4e069e46c816300a1066e1c583870ec1030602080c112bd03463488019003a0e1c1d782b52432011426684c901a103060d38041028a03041e3801900d6029c0cd82b302b2228402289708567010c34883c7003201ac1e7838b070e07dc11e8fa70c2607342b9859b28fe234a0d3c041028a03041e3801900d6029c1c3891305663e6c0a7815d05ae069a159c91300820514060814d0142029c16782b285af232c2668918859f245415a872d0992247c48b8455008a224a15ac041070e1d542d783ae85670f1c00c806b07120e1c0d38fa1086e110448b41a782b2053c44994dd1195051648e826312bd03060a68145014e0f1c00c806b00820284285850d0782) (q (ReplayFast.packedGroup 6 0x1b403781ad12ca1a440dc815103824d0c2f281950aea13f437d82c3008602b40a241c180da01bc02083c100a206b44b281b912c21adc0eb415187120e1c220806d00de0f040208051035a259435b81c102a225620e0c06d00de01041e08a6900a506e635b866f0dcd06b6377806d00de256413e8955035a11444b041ad80da01041e08053066e257a0a8c04100da27fc0e0406f80820f04029805100de24b40d685750372054419b899b03a6075e4ff814c83a701bc02081d3125905460a881ad0aea06e4020806d0d7a075c8d841ad80820f04029870d231a2662037c0410782014c037870d0e321c848c689b70f0626ca037c0410aea06e403786b70e4e1bac0d681d7061201041e080510aea06e435b89ff0e4a05344a541d780821c9c0368353106101be020806f02a906f60e480ac80df15d40dc806f03ad06e602083c100a617941a881b880df010435e883500820f040298051066e06f40378a6c837b010435e81bc83af0104375866f03ae24d4184916d1295075e020866f078201bc02841d38d7a05420e0c9550896254a0dec27d15b62504225893e82ab09f456d8154837301b4020942f09f906d60368041028a4b944a441ad808219ec49941a785fe3cea037c06f02510656567895e8323078c023418f84ce24220b5c06d12bd057611286e281cf1a5c036804114ce039c525872115b105461848942829b0ab4094c9ed290a04a2095c99b08962632094c45714e1039e036804115c2299a06cc68f0d22299a036c3c100da0142060c041015f0e2424e40a5871229ba036c12b014a0304057804100da25ec2518a090dd10296060804100da0e243a080a512f501be051806e818301041c480d915e6162c26f80af008201b406040d989be02bc036804100de0306060873b13d903060368a9912fd02be057804080df19e403740af82da05c41c4913f055a029633c84a3084d01be1c484a3085d01b61e08051014a010403680af00de05b454c406f80de076c55540af80de076c00c804705e205b430b8379069a282c057406d8e7e01b2057c34d06920b1c1e3801900d202941c58387123a236455489b7133205442bb80d92a3a039a052c0410e8204a420a8041003a02948c980c101560b2401c40a580de076c20a8019003a02bc02380410e820bc40b980a48287076c00f81b3071605ac33b85510bc224cc0c78908825701043a0812982e2282419e408b81161f240f240c1a3261d0400e93bd22a605cc05540bd87160e245198a610d26029c33b9178816f116c453844d290a2642053c38b070e03042b7406f80de029c05b84150e1a02f40948697078201448d9837b02da0ab2094c04104f209cc48494f9123a081c4a440d98bee26aa05ec041227e26ca05bc0a700de1c3402083c104fe468405e80b712e616b431785e500a502f6053838b070e46a4037870d13d6010403780a7025209fc3868415017a16842f0862e817b06740208a4b234209fc177870d003e00741bb80bd059203640dc8039230e02ac8d982ac81b3036402041298082468413f870d082a007c33b867b233602f40dc80d98bca2a1a05ec27f0e1a0bbc1e38019263a01ac529837b040a51dc2d6817301be05b44bb84a70e2a14fc45d40b787160e1c8d489ea814f01041c58389016e23dc34886b7017a23ac478819d0cb219bc05340bd816e23dc1a6806f0e1a00640238173282d02de478806f0e1a010405b88eb017a23cc37780d902e6116c44840d98032036402387e31545036600c83c7032a01aa05ecac311cd02de38a88f311e2299419540a788ae23ca050c4fd046101be02085750e7e1d04036c73b1332115c4d9404ba1b23f5c03b906e8083010400c804b01420e1c56080a100820064025838713aa01b40208019008e52144c688f3016e04ac03780a1003e0e244d3857d014e06340db8849017a26040f2844b0f52266c41e88830e921cc4a1a8961137610dca4b40a7816e145c020806d11e615f409586650032011ca42898d0d160284025806f01b2029c0948143032208c44854143870e3ff40f28ff31a121ecc21a86c90c7104a6020806d11e6006402380a704c209a448f827112c102f602080a704c209a448f89610692069c09440b780da02840208019009601bc0da80d9014e007c47789ad0e8a05342d4895d1342524413480bd036e059a036c0a100820064025806f036a011ca42812b0e1a197405b806d028606b40ae41b5870e164c1d741ad85c607042bf837d03d105764ca84511311050e05b80410032011ca42814280db02dc0208019008e5214036814391d2114447540d9870e189c1d7406d84d20b8c05b812b0cba01bc38680410032011c02580a1014e050c0d685790b26167ca5888770f5e0994130806d132a264c0da93cb03260d240c680d9125901b6037870d025619740d68579296221dc3d780410032012c05085930c4e011c0a182e3014e098403681c103ce09c40c6823111f101b6095806f00da246a0a1c0b700820064023948515b905062288954816f04ac32e80410032011ca42806f0e1a012c050838709be1d2439889d5075e15e431386210b2602dc0a082e3296221dc3d7826912aa256c4ae93cb03262494150844d12a50506095865d00de1c3402080a1014e0e0447788e911ca23dc13182df0d5a0ce446f869b10e2220ca4b86f504a6) (ReplayFast.packedGroup 6 0x12e02585cf0012547c7d58f991f6e00bc1c2815907ae2bcc0288e95049a03e403e8da105e60d040aa8fb082b33ebc0a7c385028755d4126404b82b2547c1ec916100a6014410980f900963e6c7e28fab1f1216fc11b8383004e0604940814f1f7a2bcc74b812b83260932025c3d900a203e4029821300b20e140258ce119ca3e9c0948f9900f206043b8812b15e63a4c126807d053a4bbc8a2847308e214e429587de82573e9c0a18f9e80970f6402880f900a6084c095804b15e609340d685bf19fa1ee48a687bf22b6203c0d78e95036b008c0c941af8032084c013834f071e0ffc232846f082a137c25285df07a60fe40c98e9c835b3edc751819f804e064e14e879c809704ac1ec805101f2014c109819f046e1fac259855b049a012c0a08fae809700641ec805119fa45344078053042608dc3f5868b0f7e16fc07c8083004e4d2c1a783ff0a721194237847308e211a467b8cf500963f543ef879d05fe0fe4780935d110213fc0c983d322d2486436985df15a1067e1ec805101f23edc7ed819b804e0656126815188d2063a095c38507b2014407c805304264584017812b02863e345798e91049a01f41a082ff05e61eec0a88f8e8323009c2de418f883213cc9f4416b853a05a6080879c82b3213c7da41558f7605469b5878b2ab5053e234824c829b554c3424149904205163bd809081cf00642e283d90b92186c1fd89cb01ce0f242b0863b25aa38e44e14143849a05062df846905fe1264235412b9f2a45847f541299f4a45847c2410984361a12076c4772745039e00c85c507f60f5436c92e681b31b442ec87011afd030636a92d6817b0a341478756816f16ec0c0914f0fde1f9c8a687a701da1d5a059c6d10db502be0398e30815b412c0048e30812f025c824841d1d79025e20c841b1d6d024604b80030121029e17f824c814b294ca6d40a180320d5caef408b870a119c930406f80764b741fa8233097a0eaa036c02d2089010e83981051e8901062338be2803f4da48ae953a803b0d1425f949a80330074037801f00822b0c00c91b90091007e03689730116010c00f85750e2e028405b89848143022c036801d033a007c037804114964ee44b3844d12d101b6020801d070e01bc1d780190782007ca3b847900a1010e036801d00de04244b0804100320284a3b948512aa113402140a1873601b44a84043815e254a00ec06d12be010402180a1136602942bc801f0aea01b400c801d070e1c5c4db8a4b056e0b0c14a89c504b602cc0c78a4f037d02962bc838b070e190c33b819f017902860218579003e01bc02080192372274c024404380da257c037801f0aea010c4d98717136e022c4bf8a510399022e060806e8087010c499801f00de01b4020826b237225fc45080a1134a25c421880b311e2064c04540a1808201bc8dc88a1003e09ac4bf866f0d1e010c499806d07160e248d180b311e20a540458659031a050c2f38afe8087007c2ba806f00da0104148867b1496257c4db87172b7e26ca00fc04100de1cf439c801f014e19ec09580d9015a028416f870d01ce0ce40528365008604a2095c555071615e451881bf035e153a052c7e110e602b405082df008201bc39e870d0d36198405240d9814e02b4020806f0e7a01b406c40e780de0104394873d136d029e03780410e521cf44db804100de1cf4053806d0166096c1e383cf0e52007c2aa860f037a0512053c0a70256039a094c129129104ae056833901420b7c03780410e7a1c341c3894902520d943f088730292481a094c14f27522362073c06f00821cf449940a7815a01bc020873d061224ca050c06f00821ce439e89b2803f01bc02087390e7a26cc056806f00821ca439e870d07160e1c4d589b7014e0ce42bc80a11266481c438888301ce007c14982c3129215dc35a94ae803f0104037873d12661ca434980ad079e0e2c1c483c70cb219dc18e8909061225240da92e50c2a066c00f40e7815a01bc020873d102d0286020806f0e7a1ca40538579015a26dc19c869305be1c34036838b07120e1c148867b0cb21aac35e86d712920284438887911061d9437a80430be6445c0a240a18d3619844f1897e80870d94186815911824edc450401f803e06dc349806f00821cf403682850086028206cc0b319fe063a056c06d008201bc39e895e80df01b402080ad01b215d4073873712c201b405680d90aea010403786d70dba25641c58389033a196434a814081b301b4056804101ce067406c8a6712c2292c33c814c81b3010433780d881cf02b40b540d980da02b407389610e1a0364020801905722b1c8d0819081b302b4037806d00820f3c1e0838b078e1b7c370857501ce03644b090c50d46067414a8ab9016502b61c583cf00de01b405680d9078e0f04020835f052a43148fd8361049a45b417f89430e321c844a782b9129502b6037804107160e242ba86dd0dae02b41a886590252128c34786950256054418f892b08a224d20a8c8c308a222e2095c92d063e22ea094c57502a21a3c34a8129025627b20a8c15102aa1a54a774155808201bc36b86dd07160e241a8865882a302b403780410dba0e2400e84a3156902b6020806f0dae1b741c583890522196434a82bf0d1e52240b483cd07824edc8cc406f80820f04028806f052219ec9db8a4b02a901be02083c100a6)))) (q (q (ReplayFast.packedGroup 6 0xf640438272886317146ec83fb07b2021c103442f852e05d2216cd2b27f910aea7a842a882311fc2918411004110ae326847f0c82153a213c02706fe4fa2207d58f081d021e1fd802f279e47fc028824b022e4bf40968523004210440434425842e4182211c2171c59104e82680091c6510068c391cc87a7109421143d1883214bc1c643cf8b8a187430743cd89c6560a1e5c4692a610f2603e810101290f1e0168e1e878300b470e43b19c6209c471b439b883238ba13ec18b04f90e662e286b0872f46ec5af438b8636399a199c3bb06650e2673f87791d050e1e9e792df0466046490843818b76087489140e981d238d21bec7bf08d50dee83891611fed0de603e82ff03020d1c1bbc75d077651121bac4fb00250d9665593431bc10d861ec935486a718b49c84351805a39921a7c02d1ba10d1e080807d03020bfc3ac878923d50d169a18ef486874d0c7ba40fd82360bfc07e80f2867f510c6fc433d81be5634920433b886a122a19cc3c3077e1c0c09a84dc866f1de470f43359c3a1de471f433389e6106444f43318da2551caab432b8746143a191d5751ea90c7e3bc8e24863b42943bc902e828304140a041cb802e00c40e581b28637002485143178da2175415842cb85a20b2c09d91f485e30a7416d42ed801239ca174c237183d09fe9ae83f915e600bc9048251243e0aec0e7827f008d0b967198cfd1ce90b7e8ff920926be51e409f42dd8bbe0f4216bc1ed085509160118244858f217c92d42c385ce0a9a160ce17005a3fc215fd21926710ae6804884f1c3d0ade6f4884f1e490ad6722802d209d0ace711884f20190ac63689202855b1a2c34683988543083c17f8f3c852700947554291805e4bec9e7428f84420a743678330851b131c26887528033006435c428b80324a92142c0192bbd033e00c80ce84ff00643e7427d8032212a04dc0190135071e00c81c684e700642e442718032272a0d4c019035109be00c936e84db006490e426b80321822133c01923b1099600c93b084ab00649e3423f80324e02103c01907a507a600c91208043006401041e78b7655c4912912283b348fc3bb41b9970604fc0344185868209320c1c7ef229a054610d9276828751045a3412b88324f64a34401380263eac1c1812b26863f0c02583e302a23e244ef83d702863ef20a8c01302564d0c3bc8fc28027004c095804b00560e140a883d715e6277c029824d0426060c7c38da103723a520c1c0190256012c0a883d700a6084c02880f9049a277c579801300560e141f1825b0ef216ec17f943119b23374748847308e211bc012807d1f1e48ec3ed8d8f030a060c10081e703d23e520a6c5bb043605320a8c0130256012c1c283e3049a07640a889df256208a40dd83c501f21494aba820684574fd41c64207870a0f8c10f943105fe11bc7ea82071fb608f4ab6930a840f0bfc2dd821f040e00149ed9157109a175a103c2ff0b76087c1c892c50fce0e5c07a823319a90766aba8fae82a30e14aba8150816f009c10e80b682a31de47c640138256012c9a1802b070a3ed40a883d715e601444ef80531d4209346cc80f91f26084c012807d0302004c3ac878b0f7257a48f5415182564d0c7da812b26863f64126841303363e4c9588229037614940a8800328861e248ad8419071906ee0fa81ba833711a40a7c027031d012e095804b1c0a4d0c707814f07ae0f2a0a7ce092686053c707412b8256012c7cd80751c0904ae025838507ba04ac03a802b1f32066c0ec801907ae014403a8af31d26093403e802500a6084c07c85cf19ca338411885bb0ef20bfca18923b0fb611cc238846f1f4606140c18fa103f6079c7d381e9a7621b0c91b85350f2e20fc3d5855d03ca2b342fe8aca83cf0bfc11e80f50fce53b20a7c3dd029d066e00c802b00ea0e147d2812907b2009c02880f90302066c31f8af31d260934122807d1f4e004c4e5878b236a28e205dc2550175066e1ec805101f2066a0f1c499069d04ae701812b1c1e078c1eb8af300a2014c6e780f9042600647018025049a38046328c6907ba0e14a5285bb2862214c57b923708e611c42378a9b1c2614a429a87971c16221c0f38e110de61bec31093b10d862f520f3c7b50681078e701812b1c1e076631f81d787ba06f63bb819589b6203ca34412b9c020f648b080511bfe06f407c8027032a2bcc0958dce832b45846ff802707b2014407c81950c7d074e3bc8f94839b08d4aa241c1884212420dfc469076e44220dec2211bfd012e016804a837301f40c080230fb506de88393da83270bfc0c08d1e8097012c04192df279e0464119819307ae2bcc0298051049a084c07c80e700123ed474a85bb1b4206b603e921081cf00641fd935f005e4b7c9159161139604fc15e82d10186039c4df419380960fec04181931f323e7c4278cab07b23e140d6824d04363e8c17296068327012c04181931f56213c65583d91f1206b45178fc083270f74025824d032606dc0dc824d0096064c9e781b7005e0ad20dbd161195606da0dcc24d03260f7404181ad07b200240dbcfb5035f08640aa41ad80324f3c1fd935f25be48ac02980510462045c2e2861b184a4ce410193210a4619420c9c019279e08cc96f81191f5e213c655821705fe0f647c685c900a2060423280f923ce08220acc46709c6124a0aac3b72ae9) (ReplayFast.packedGroup 6 0xa741af8c1f046a396a1cacebb065f27e479d42fd9c7a07ac823909d21263d2c11a832e85230a4415682fd06f601d470e42fd89e6106422893f107c63742156d0071d4e0204792429185220ab40a78075145e3992156c027012e2e5c1c787ed0dda45442768f3d18423af2148c1e1018a01d46f680811ba9031603a8e3e807b1714932856507e600d401e847d0a160e6437d845b25f60f3c0b080c509ad00f630e85c524ca0fcc21585e90daa104423f840d007907868248f3701023ada0e0c3d900a203e48b291fb000e07048098f5921763b6414e807d0046106c21a41c187b245948fd9343000e070403a81e08477421c7a480811d9107867268def0102375a0e0d0571e72020475c419fa4d6208c0e0413388421a0a090c1df24d1047e1f1829a81fb043494b408180fa109a03fc3df07c6393a003d1610102001c03f8395075e0a4205ec02f17060af40618205250902060168007a2c2067c1c2808107aa001c9a1805100a62bcc07c821302d600ac2448473053e0a740118478817300ac09087f6800f02041ea819f072a17cc009807700e64d0c1d880511bd603e40034081833e01fc24e9343149a0f6402982130102386c7168a2f1c7902062448181017201c48238533228a0a7404040b99f3a44f47d64081a93a1f9c3f884af0ab22cc41f482ad004e00ac1c280bd224e1fbc8a6821b030203f4099875703c2101c05c808104760bf408f8db0894701c4830449d833e01fc1ca83dd002601dc0399343149a38bc70a8e2909f64d3ca4e419fa2c2067a248c46708a1122e17f832e88b7142c22d446b820a116222dc3f70b8a187452186fb079e075461f824e88b311a420c84f3031e116c248445188424f82197c217020a0cbc95487d48883119c08693f0887701f42379408833f067c1ec91fb22ca021a218c29d1715067e9a1819e884f44443724423812a1164046439d8fde1e8c0844379870a066a079d2a900ba03ca0cfc07f0b9e0f64028916500a603e4109819e857f38740da8df2853f3fd475d819b1e7509d6011829d04ea1e8404a419fa3f60a7c0cf825d84ba38a20cfc19f057e0de41ce8de90f3237b21cec9f9036a385a1bccdd10f32375215fcd8f1bee06d46ef419f833e38fa14fc38500560a7c03a812306f20e7415f8f2308da3cda1ceceb71d023a9417f8af129390de676082bf1e81048e75e8123004a412214fc38508820de475d829f1e750de61c2844106f228bc794829f1d510de66c78ee9036a3d8a1bbd01d20c23b940da8f5e868f1b3ca2f93ac838f071c10242bf83360dec4fc8ff082d3088414e802302d10a7e4fc819b203906d610a81b482d7386c6ec84230046386c7168df102d6376203fd16100fd0a6e23484f3083204149f8407fa68601fa133c469040704140c741c5805e0afa03fc61b0b8a0f6403f83fb01ce47fc043922b005e4d7c61282672672080c990844c80ff0f6402880f9038a01fc1ca829b002601dc7148deb1c2a009c14f8e2f09f611a41cd93e8853f01fc2f98af30762339c6e9429b838a0f64029821300a203e403f8e1b1be2381c71e8e2d004e1e7414e8dd915e6395c234845083bb01dc00941c5838a01fc1ec916500a247ec043805301f2084c0ee8dd51c2e38a40da8dec83bb0f64029821300a203e48fd916507ba09740cf81dd1bd20826013812a83bb11a44fc8dd109e6109a0cfcddb1c3a067c6f941c580fe0f648b291fb010e10c471e843b1cad01fe8b0934300fd066e011818105fe086c1a3807d06ed033e2d994ec80ff01fc03a839500e6004c1ec916500560e1406791fb1d6e3fc48248f3700462c62067c3d90b9e17cc1ca80730026459403a802b07d215e41c2805123f6014c07c8213019e0094091842113f24b4479187ef0fce0a740c087a30fe2451416d819722ea0e7205dc0bb10b5048e79e837906f5033e03a8ea51d02066c75e407fa686033c244807f1f5a01c4823407f8b8a0e1401583d908d6014c109805101f201fc8308f9d1e7611a417f8af5103a493203fc02700560fa402c838500e211e46788ced1f92093414f829b030208d423482ff25524a046d882091a261f542e185c1024604943dc8a39065e1d641fb8fd300fe1bec3cb89c30eb615540ee81c488d7014c109805101f22bcc132846b08e512267fa80711f1511ae013829d08d611e6038879d049911ce75d80711d31033e9a1802b070a033c1ec916523f611067659005004611ca067d1fb07b245940678ea91e5227e480e40cf87b2014c109916523f6016429f861b0b8a009c067829d08f2108424483f7040e119422087f305b63a6c9f44489804e00ac1c2950b068e10b47b04479a0c21e747af40cf87b2014c109916500b214fc1ca85c51d763b9474282ff046a060457a8db11a261f5408c8ee7065e0fdc77782070df6142c93e847d09ae148406790c288d7418c2358f3a88e7424c8028ecb16323d2a238c10d06be1b3c272828f8fba0a3a235c46f068d116e40e800321d5115eaee87dd065d0afe13382be88a3386c71e844f804e10649b9444d8c36171410384110d761afc2f4858f0c1d039e8fd802f04ce039a225d1fb19323e72224d14304e902d609080b4826b04d443044418842207c3f4926b0a4a18ec363810d092910ee1ec8421004a014407c80871c3637c414e807d086b02549819442810f)) (q (ReplayFast.packedGroup 6 0x51041848b1c86ab50e48568355213e3d3c3678469020a124c918881c86b70f1c7fc404b805a41ea021c04300961bc4386800706be096c11b8435293e2fdc529825b046e507c5bc404ba3f6012a036d50b08de3d7a025c06d0706012c02180a5005a41844f28f3b1d7612dc203406d809601b4052404ba3f6010c27786f10e1a001c287840d189a0d6c8ca87050be9010e003804300961042196cfbf0659012e0218007084e11248fd800707b22794110805101f255ac747804b1ded11264f28f55085705a476a4427a3f645848178f3305fe041410b8456808702948fd8007005a41cc4f28f4500863b1417f920d27da5772163c02d20a102969a182c7014a47ec831800721ca396486b823909163d82052c2c72686109c21586f103ee1c34003835f086a527c0528bf6886b2de43ff8b608857109c1639343208e47ec8b08ff5070638b41cf9060884f0b1c9a1800720d210468b0902523f6001c1ec90dd08e2459477642c7a3f60b1c9a180070822109c2158e63046e122c6fa442b80ea109e003934322c20b1c208904b1ff241b47188383120a0dba208d07b00ea39c2163d1fb08220f7c27783d922c20b1c03a9165084e0e0c21580411bb6014407c82be88571bc470e87231b8a2232213ce3f1c2e11c46ea42c7882213bc1ec9343058e38a471783830d9e45942138dd2858f10448b09343085616fc11e82c702a110ae27783d91fee3fc41c191651d4a1b3c213c5bf08420192208d1fb09de0f648b09343000e10442138e691c4a45942388de2884f13bc03a841187b241448398e3722ca3d140338ec4881b31343ff8be4880f01f4179440390121edc0a843b187c204aa1cfc46706df0fbc0c085bf047a086c940435983f64c44956435589f213bc84f403980724a12139c6c304e50d1e10a84b283cf08740f3426f84de44c203fc3dd00fd0c6610a8402862b085c3ce430b804e5012177c21910d103ee10d80fa85a30e0c94c42bd843a36a211fcd8317d107e610e8dc0834307e4924823e8187004c7dd4069805e01a45c182bd05a2030c14581a125090bae274904a8073037401c943f22510a362b384f12199001e8b08006813b00d48b580468037027400d424f8692093a13ac0c9004109ce8cb949922d1092e0bb8d2f02f908162a08bef189e1c4c5f342038d2a545a0e2c1c517362f1a0e2c1c506420c545d141c596fe0c3c5c2416b87e6067c381816a833f0d641aa86148327192c5138a2d061e28920bcc6fb0a161d4a0b5c3f30c1e0e7c26e413d827a2c5c1b78b8906222e9a0a7d41b287a488a09ec35b06162c5a094c41904550476299813c81cf041479d40c7972e1a6483740bd821a067a043c4ff172d012e17f8456807b04342284007800e00f4016804b07b2039c028805325be140c1398087021e084c08c8129017a3e2c80e8f29110a401205ec3fb26be4f3c125802d04664b7c08c810f01f2140c017811d2a5e4ce405e831905d6081417b84c70ad6062c01080c7107504767ac8193217502f6017802d07f648ac05e81b8813f1e243bd828880db00b4823404b807a00bc01683fb00b2001c2e78aef00da0f64073805125be4f3c9af812904e6021c087824b013e012c03b8ff280db173c577803d005e00b41fd800707b2039c028805325be4f3c9af8273010e03e4109811904964594094806d023a053c04fd52f267202f418c82eb040a0bdc0dc856b098e062c010809f1075053e02c807700950476016811d1f4641bc4428f40823b009c016949d0fde1f9c3d19127023a54bc99c81db10a9047682b938d1e7101b601683d901ce021c8b2805300a2084c07c811d00ee01b2094d3cf049600b4073808707f64d7c1ec802f0b8a186c6129339038a3c04226406d805a01b48228565209901b61ec8053005a039c02880f90426021c8b2811d279e092c11992df023209cc1fd935f0b9e2bbc017857900da54bc99c80bd1e6e412410282f705de06e48fe857908ca0c64280856b07564f241468347172d04769e7823325be04641268faf23fa4aa40bc403d807a04749a183b1029e04741018271025209d42b2803d080e4d0c5268af30a6605ac038847320c6112ca038108880f4d0c6f880711e750f3e64c878922b65272101c11d02524d0c10184a31cad080e9a1811d007a080c1d8c4891c35080e094810b07b209d42e2926508ca113c0a7c129023a4d0c13b90468253047401e81291f5904f6224926a8253047401e93431f3a3e2c13a8565145e3f3208ec2750aca00f42e285f307b24d0c93283cf0252053c138813d040611ec9a183d900ee01441d88deb09360c1c278811d05fe2a520a7c03d04ea15941e78129080e17141ec926508ca4d0c03b80511c2a38bc07c814e880f4d0c101cdff1c1a28bc700412980e600f413a8203079e4d0c2b28a4d07b2173c03a8af300a604a4749821308d9080e03983cf04ea17141ec926508ca4d0c01e824d00ea3e7c7c2802704050f3e01e83cf2686380c03b8e28879f00f40399343073301d47cc42918a420eaa13ad343007a001c13a8e4b20aa01c47dd4275800e00f40099343038201dc71541c180e6004a01ec3d900a6084c02880f922ca47ec9a185c50b9e07042b2926508ca00f414882fd04ea4074754897d1e5109d61cc90d91ebe3b94830853300fa107413a4399872a28bc7748f6321da) (q (ReplayFast.packedGroup 6 0x524042805700ee0f7c1c191fb05df0f5c028824d046b03e44f341498012052472e80bd0469052605e808500ae00241c181491c0e2bcc6ec8df1268e11bc3c684db2a7a550c99683e51cbe29342b28e4a829301c412683d700a203e4177401f8b72007a05ed1fb010b015c05e8149010a42e20e4c10f1da50216851909909c60f7c2338d6d19f201dc03a8fb51c8a3d4c04280b11da6103c081c10327e102c6a9091650bda5652042cf532146426427183df08ce35b467c83ff1012201c40f88010dca3b4c06f95032a42459408783af077e4a34437935f0392046409692cb1686477426282f7010a02c437786790e99052605e8149071601d486d432980ee14620a4c149001202f403a830b88d637e20a4c009017a39740a4823580e23f3a0a4c057001202f472e80f588ce13840a4804f042608d47b2810505fe03d41dc414981f2043c2288eea81fb138420c803508ce088418590e9075a012490080d31dd603f4086829d02910c2e20c80270a66077c185942506524fa21dcc81d252d02f602b80bd089e0ee424780771f5d123e6b083df00ea38fc7a6846f0916401c247837d84de421c852837d0681122e10c85bb09260e14843822d0916079c850449383024a045f18233279e4292247d33b0189122e11992dd14bd0ee605e805708ce0f7c9d7880923764d841dc955688ff05546f6444f889e002405e805707060f7c03a85bb09d211fca2e448987060f7c297936d08ff11bc6f9447b89d248ca227c0bd1482015a1e5c41909c21b44a124277899e208c96840bd80ae02f4849827707963eb411285bb23c10f2e2338d59079638f499d826f210a017c84d838520150f2e23383ed044a113c00883b92aae21348ab935884ef40141e58fad08f611fc842822d04ed11fe8498fad08ce0e141f2847d1c7a10dc2dd8be326f24b8484d447d80e23eb223dd0931f5a139c80290970a9a14c42888c408797424c1e5803508f60eb42b2822d2402426c71e8ecb085208e420d825316d511ee802822308ce425c2a68531134611ec1da83eb07da175c84d8e3d109a578c9e743cba12642142708f4b0c2220741e5435584660d5223dd005212e14c49b640bd80ae0e0c00480bd1cae0fb40388fc908f611f466390d90a5e01b49b6447d87da0e0c85d93fd0fe601b49b0447ba03a11ec01a847d075a159490090dd1dca16e420e801e88fb407429b8027044643640ef953710da28040bf855521ba00841f994b488f740746da90ba817b002402b80bd08f611f46638467153614bc23f8e0709ce122a23fca9b0a5e123a23ec0bd0012015c23e8e4b1c0e16ecaa5447d80e211c4061447b817a015c004847b08ce0fb42498488817b002402b847d017a331c2518e5b083214bc23f8410817b002405e95991c3502f601a83ed094e0eb42b2920108ce0e0c80580bc894f55dc247447d80ae119c00486d1094611f472544a388ce0e0c2dd95ad103a1064208448f87da119c247449d821e0e340278415067902f623390251dda14dc27080bc893710649b488230821124e29b848f87064db2245c2b108ff477cacf447d88321384208942518b6207223dd5591c3511e601583e527fa022c978848e88e70e149f3447187da00ac2dd808a88db00ec1fa94cb012652d4939445b870a55d222bd3af24860562227c5bb25161dda226d01d053a3b92225d0bb02aa3d620f6c1ed13e1104623384e124790d562dd957a857300cc01891dc827f00bc0244057827e015c83c80ad035f412c1f1838300e63e848fd906d2aea3cfa057c42113824b4202bc057027e0d5403a80af2156002473740afa3f602bc7368e411cc614bc49882b92b3e21448ad838d25a210546ee810f067a013a057d1fb0012359484f8f4f015e09bca1c81ae815f42a42a680af2012268c1118eaf215a10449e74449a1f255d47bb44118466079a057c5310a5e402202bc13f015e10448fd906d20f2412c36884351d7e015c22c8f3e886b106427994ed021a32f2208c0af23f604fc20890ab001201d47374411827e104403a8e631c82109c03f83e10aca39c2213c4f307fe202440f91bb0fd20cccaab4411827e002484f8f4f08d208b484484f3081b0e141ee93e48333567c3d28198815f04fc1aa8fa1015e01640564355827e0d5403b8a3886ab002409f80771f6108b61d6886a827f418c11690950012396409f90950012438c72c906306aa43941f790d7212a0e0ca85900a86ab435c72c90950706159485e83e906a90f1e77389f91ec10d56aba8f6086130f2c99f8494851f02543c08494845b418c11690950012396409fd1fb051d01a61fd92df00a64d7c034813e845b435c1169062851f01c47e5422da1c6438484a815b8a5e10640ad838c814b326490581f080ab01d4708404b9c8e01cc7db4043a3f6010c003804b212a439486b8f612a161b3c08289e522c23b9c80f842103e2354c24a404b8086001c025835f014a01547b589e522c23bc48148101053a0854174405580aa02944f282370916558474441e3a7de124a052c35f21f23ddc4f2916109f21b3c08284691dfe40dc147849280ab3d3c4f291611d9e05a4804404b8086012c9a1906c8097001c052804306aa13e4367800700960f8402c85bf13ca45841ad821b00aa3cfc082846905fe078a02ad16100aa08b459f8b4b02e245b45978287164e) (ReplayFast.packedGroup 6 0x3baa14cc0810a1647ec0bb842906763b948498025083a125414c8cc727061134a208b92853347ec772841d004a4bf472b90bb1ebe0fa401594ed00fa04043f387ed0fe21bb45989395011e02542198bfd01a60a64226883b0b460d6224ad09321b6214c86c433b82ee142c97e833b026e00d41f88203092a12a61d693830c8e5144251c6ff06d616643a94495896e127417990991c7a3d2c3688469092a20948a6815e85e70bcc012845b044a1b444fc86291ec5116e4fc8f6485e73bac7428ee90da211a4179433b82ee12748fd842925fa0cec84c8e3d1e9642141b8c3e908b50cee25b833b0d8e0dc428592fd094627e49688f651be21f9c3f6905d0fe245447b38b311a6e1252251c3831dd63a146ec83e92ae90cee19d83719eb227e476c433b8a164bf419d837113f23d94763905d02da17447b3437193f24b447b28df10fce1b443f88c271d36276a19dceeb0da230c20bbc50b22ca037c0878a47077e0f0c8f9817d02ee013ca3e8371250a04bc11840c1875a1f44060945085f311a420c83830ed61db440f87e9270a1fd424a838f071a2cc4013833a818310fc21e85630ad2477406082f8893b106c20c8eca87cf0fbc1f38e4a877b0e0c20c83bc86131b441c28469270a1e9c3f9881d0611123e012923a86c71b44234812885e71064297822a831f53b495487e682bf07ac43f408180ae173c00383d922c201448b291fb00a6084c0af82f3091a4b74040818f055a0784717837b20da41cc79e838308de0dba0c7d2cd06c63af2040c42901f2123c0f0847d004a02040c784671e7d123601a825310de532c0b0848c89274b341b1c3631ded123e07c836d04c713cc20d8c2302e250ec5ee825304c62daa1b6cbf3091e06fc74182091cfd06fe2df8237037e51ea179c15f00ae0f64029821300a203e48fd9165000e173c179809f06f641b48398ebd1e7a11bc1b6431981023d1218acebf1d8a3b043cd8eb8813f078418a809f063211f622c8e808633050479f847d1e6d0c568288ec508fa41ea179c057000e1ff40af83d900a6084c02880f923f645948b0831500820d8c156c2f32ad60ab40b48f4c85e73dac0b4902880830bcc1c2814109220c6402082ac85e708ec249838305e50d8e7668ef11d563a1c1c1836285e716fc11b8be32502405c793800d05e5124e23484671eb501060208f4e863311f46688ccd06323cb2248c1411912323474183191cfd0c5618a81b5836a123e76a84591d1d0c56852902f1dee3dc40128314836b06d423e89f91eed06d680781b51ea90c5614e831488fb138c248415f80ae0f6402880f923f645948b08007078e01b683490631fea3cec75d81a700da057a220ceed086f3d9c0b49024878f10dc238950b08820f1c84a4471a1263d7c772901d089a009420e8cfd00fa4352220c4e10882106c9f0845188763d2a220cecb1a2e3aa221dc07d28f510de872909b21ba3bb403684e100790ee627483b885d713041c2857081d300bc1d6952f2ad1027e82c8eb920ae36ec79c4085a57651aa02bc057010a027c1758fa520ce01cc07442eba3f602e6833907101d2413c20c8f43020a02d6271846727d2000c75840b1886e3ce204fc0b1010a015c05c809f016a0bac8248af307973adc3ca8f3685d701cc0048e2f15e606c66f594e31ba502d67cc8f9f00120f5c7008af31d260144a76824d016a03e421d409f9f3a411c8308af31d763cec04f9346817302c404280570902119c28880b90012411c17583df28d2265c9f140b980ae021405880b903620f2c52083e580e638a21e5ca411f3106c623390471c5a0e0c20c83ed006a06c48328565075a41a489585b91fea56b43f39368836310641c1852f036102e62408511017200248238f99208a0bac21b83e48173119c05c801300e638a4715810b0796000430640b99f3a415405c8e2c8163015c04280b10881074627481fc836316ec0d840b1a3f60f7c05881d1198e113c824906f09d214bc1ff956b10123af43f4849c889f0f7c0de41d1a3f60f7c0e8904908f63fda0e8c44f23f607441d681670852025c60041d18da229048268ff10a624d6c9d740b1a3f602c482b9049001238bc6718f3c816302c48fd83df172e138c36881d1012e4fbc1e641d18da2138c23391fb07be0a548b2810f01be059c1df83c5009e0ebc109833d255a10545408015006600c41e682a323ba0b4c412881d02ea136c4008119033e2acc261843720bd059e08780df19b6013a058d1fb02ce114423881d123f60a5423e8d331c5202c40f0447d8012126c70a4471a3f611c48248db51fed1146822905709363fca0b3c3af02ce114420941678a9a059c6064451a0b641346da8d8e83a30744824444fa3f6084c113804f1fee043c27181c282cf14c40b343cb88ce0f2a220d047001238b4208d1fb20c21064368849b082211e47fa882120aa331c8ad83d120c90f9661c8447266a27840a58aa08773106c2204149804a040403e940b017b43248da40858292021405e83b907ae47ec041807700ea004c70183f500d20b7a1dccaa501090bde03b80751c0502f60a4808500ae355c05e8e3d23f63eb417b83d700d23d2caa1909a85ef052402b808523f63eb480283d715e601447a58ecb01f2008c9a3807d0f120a743bd80d5011902f60a480bd08f9052617b8149001202148fd832885ef))))) (q (q (q (ReplayFast.packedGroup 6 0x5a46fd40d9811e4584047808100864bf4003870d07b201448b282fd042e094c07c80c706ee12543678421086e08e45bb8b6b233e29ea063ce5f1cae37c41f381be812b036438083bb03c5023e04791fb012a031c827907108d63d0a063c095011e47ec04080c7209204dc97e8e2901cf0f8c0de40c7811e020404a91fb0e1a213c07386e90d9a048401a8cc727aa1aa462e80c723821c3404383e303b20ffa0b5d1bb0eed04868fd80810e1a1b34043818d028e305c1d7857903f62c140f287b10ee61d8c03c83e307fe202440391bb0fd21fc43bb905729da2cc475e843901be27a417080d681cf213c0478081012a47ec0738e151c5e009c27c86cb073604ac1d9942481cf023c1f1808f012a020438691fb010e0ffc40487e9229e3fdc04ec29b1e450256040808f012a47ec04e80751c8a4bf409b409d812a023c04091fb0e1a213c07386e906be01d473384ff08321b3c6188c4b182e02745fa8655075a317434c82ec81cf213c04a808f010247ec03a82b31cce009c20c812b071e0f741f087ef1ca239dc3af856505da2c840904095811e02048fd870d012a1ba40738bcf00ea04dc97e809d006a331c9ea8e430d521a6462e41378e1a069a073d1fb01021c3404a86e9011e213c03a86cd013a00d466393d50d52317407386991cc9039e040870d23f61b3404e84f91896143c10c803507e2080c8fd80750d9a331c38693d50d52317460b8137083e2d2c20c8699186239d42149165160606841e183c502d5027660b83af03f62c14130826916ee2fd41a4918e812b023c04091fb0e1a025403a809d01ce3b840d340e780ea47ec71f84f90d9600d48fd870d0dd2039c1af8bf502e6294c0248047075a4bfa04ec09523f61c3404e92fd034f13ac28780e78e1a2f3c3748c4a813b47ec71f8e3b09f21b2c1ee80e6812b47ec4278075044a027401a8095075a48042148332812b55dc04a929f0d962144a87915b07a2363a04ec09d076a0f74ac58e18813b027470c82091c9902760d38e1d09fe02720d3c4f907fe202420c840881cf0ffc1cb8808813b0f74919408fa3f6020438686e9011e419c83086cb208e10640d38429021e039c53f408fa3f6023c86d9099013a3bac21080810e1a1ba41af810d0d9e10a427a8a5d184e05c45ef409da3f6020408790db0e1a1ba43678a7f020a3d92047d1fb01020274849808f085212740d3408fa3f6027484980810d96023a04ec08123f6027421480c1034f1c3437486cd1861030624e8648813b043c027821301be459404091fb0e1a1ba41af86cd14fe2fd4a87809d067a278c1838bd306262e8415282e713de54b4195824a813b1c3480e83591e51023e08790930e1a1ba453f81051e9502068fd81a701024bf40478b97013a392473584f3018237946d68dfc81834bf48fd8e6b09e60e0c6438c8522ca043c1e183c507b237f40278e7908d227dc73d80c1076a0f74ac58e551c4e00d4581920102d60682060c46909e6350204ec08f09662e5a04ace65145e3872047c095011e0f6402880f922ca4584040850b23f6069c97e809d1c5237b46ea81691c2d0276214825d095a0afc6ed4095811e0f64029821300a203e4003808122ca069c2e78aef22c247ec04a80c1013a01d40bb906f20e61f5c1bd417788fa27e418c8f410fae3c8a04ac08f07b2014c109805101f245948b080070b9e47ec0d38095013b01d40f04095870601d425a802b024611f44fc84b925a254e4791408f8102142c8fd81a725fa05dc04e845d012a023c09b803507e20eb49c183a704060a6204ac4290945023e040845d013a47ec0bb842901024bf4285817723f6069c2568e4d1bb60f741bf802529da308c3f387ed0fe21bb4014cddb1be601f429f9395011e025401480d3053a4ab470e445d813a47ec04081770a16069c97e845d097638ba22ec42908ba128e71f84ab1ba9117621484ad1cce39943038dda86670dfc600409d8102142c1998137006a0fc410184a901390a662518646813b47ec04081770852142c0d384b3012e027414c9048813b47ec04081770966025c19984290a164bf425d907120de3af4297802529da30a461187ed0dda3cf429f807d011e034c22e809d185d12ee8fd808102ee025c214850b0532069a199c1a707c647ec0408177085201d425a809706663cdc75b810320910cce1c283e30a160ccc3f98809166251a479e8ebd004a53b403e8c230fda114c376920e8667207c3f4934d1d863af47408333270906460c88def1c9a27e46eb41918976399473481911c3912ee25d82cf032237a44fc8dd0897737dc4fc8dde89733b144fc8f44896b411482b8f3913f23ae2259c075034d030601a83f10406142c060410389e6106c2348102895b0dfc14c44ab88360a662798c22834f02048fd8299172e4184255800707b2458483491651e7612dc7fa81a703e23aec03e920b257d12ae0bb832fa3f6418475d832f208d0a66040829907b2014407c916122ca001c8fd92fd088211c623890dc888310a410b8253093a1254255807d28f61102255cdf11ece08e45b5445193f212aa1d2c451213509d61d2945704e912ae7a58f29023a3d8a24ace851bb23bb41f781be85330a6484e84951dde47ec43290de892b47ec86f90f1021e3da41acc6e90da2041453f433b9db23a146ec83e902a903deabb8f6501ee) (ReplayFast.packedGroup 6 0x20bcaab40a9833a459406f810f16060f0c06c804f03420cf40d5836b28fa278c0ba8305015204140c940a9948237d2014c01d01ee161405482250052057c09940a99ce628bc7114029964216ecac592831ba10056013958b076a04aa001c01d0006005400383d900a6084c03a8e3b1c7e04dc723401580060074021824900ea38ec0eb8e3e8007031400e80430006001c1ec91610c4e45940298213002a01d40c6401580ea00540908491286e389c0b48dfc802b394c6f7843b1bad000e00e80c50086000c03a838b1c9a0f7400a8ddb004a0dfca7687e70fda456c3f886ed101600a41ff401598fa0e0c0ce916501be043ca3b8015006600c405595591c3a499c8d68df301ea16ec6c08e628007031400e80a903f6017c07b8003037a54246f04003821e490420a84f307fe20243c387e9071e000c213833e81eb0e8c66540a9818a007402180f7015203d470c95591ca103d61ee950901e902a606f810f28ee005405580a9023a0ed41ee8e192b16394208ec10f01be105497982e702fa137c1ff8809103e46ec3f4838f004e0cc471140f780ea0072062c01d01ee031407b801d023a001c8b080751c76390c70b8e4707ba0d1a08ec0f700860074124805f043201d423f40f7803a0474072801d01ee04cc03a815f804a0e2c4298e64826701d46ed40f7803a03dc08ec00707b245848b28075032103de00e80e500be54241c180751bc255d46e640f580ea3784acc8dd081cb0ebc0b3401f8da255dc5a4401d803a03d40178043033a007ca3b80e5023a35648498ecb25f20e9200fc01d01ea04748498ecb003e001c07b401fa12e35640218631213209bc00f9004823b007407a92fd001232ac00383d900a203e41e340fd891a4b7207ac04313ca043c047884f009e18c46ac826f04610076021801d000e0f648b0805122ca014c07c85e501ee03d43138429018211c410b8253092a047436780fd16dd04768798f69037e0fbc73040fd83ee10da07bd093074a3b2a07ac471042e114424a401d803a38f484990990eee21348ab815e81b31cf4a30401f844a0a740ef85310331007606c801d003e010c38686330aca436c36682252a1e40740fd80c71dca2e94a76401f81b2010c00e870d0c661594374835f0d9e007c0fd80c7018210a45ef8aeb14a609841278b6e818f010c0ce916501be043c5819241002a00cc0188a81235a0a8c933824b0672143a00fc01d0d9e0d7c38686e901b2010c3198565023a007c060842917be031c8118eeb053a0b0c5ca40c78d9e1c34a998ec7236613d4613401f81be043c0b394770b5a16a400a803124824bd405491ad05ce2f844e8845517f1007606c8383003e331c02f801d21e2437caba8f68803b007c06c8cc70086188406390db1b16361c86e8e57217608942dc823900560c0c2ad80f51dca0094a7692370fde1f9c29a84db10ba1da43f88cd70bb221ec9ef941d0d66101493f801c81eb07ec02180df021e059c58192411ebe16a41d089e304a60c1c17f8b5b138e11545aa40c7808603643108cc700be15e406390ef1cba365c6cd90bf047203d4871850b1eca04144fc82f91dd64f7c06f810f24a1031e02180d90c42331c02f81fb033a0894063833b29da1fbc26d8776818f1b441129165021e2c0c92083bf0786005401980311502112c063926708f251f47b081bf21c9007e00f8e6121e20734813401f81b2010c31080fd0182007c02180d90c4203f408e80f71a3a409482e8ea881fb18840ce80df021e51dc00a8035006600c40558415150247740be817509be142c08c80fd003f436c86e801f203903f6087804f042603f472e90bf05b2438a07ec6d11a3a386c8098479203d036606c80fd21b643642128ee50b76123a07ec4b705e5036606c80430c6202040ce9165021e059c1df83c5009e0ebc402833d006a278c56a8b03060e06840d5836b032603f408290db1cae1f1486c40fd9eca37c43e28f6281ef116c77540d98b0a030421480fd0a9a08c406c822121b6370c59b40d98b0a15340218631010208c406c8217009e014c28586fb08162cdc0b180f681fb386c6c787c52045036607e811d0a9a0ebc06c8bff2aee438a07ec11d01fa386c81184a7203d03f668e80fd21c5047611082252045036623380d9204609dc75440d981b2047408690e92aee1b4409940d99a3a3baa047c02f01be51da040c637000e18d2021d1fb011e020402192fd01b2001c38683d922c201448b28253012e10a40d3808716d6308c0b28a9d00ba09720d3d04720d238b48308f3b1fea0e0c234836e81b347ec04081a701b2023c02192fd000e0f648b0805122ca014c1298429042601d40ec851d1baa38fc20d8b6a83b310a403a81d903c655846ed41e381f2094c1b68421046e2daa0ecce6904c6378a0d3d1fb0102069c047804325fa001c38683d922ca0bf412981f7085203045b541a7834e458404741a7811e001c040804325fa47ec1ec91650882437206cc08f22c203620b9c12b1c5d03668fd8173011e020402192fd01b21c3404383d922ca09740f0809703860f8c6a54173811e020402192fd01b2411c82a8e2d070600ac04783d922ca0a7a06cd1fb011e458406c8075011e020402192fd000e0f648b28053042604841f0818d02e606fc6f7418d9be638740b48dda82e71244a1b8137828237b2090ce251bc6)) (q (ReplayFast.packedGroup 6 0x6421e80ec825b3cdc2428eb6824b0e043d28108824701f411e85b907c6087c17f94c102024aa4106884d0f761edc9858ab30f162164293852d0d92222c07785fb0fbe0494a19412188ee10f4265826d0dc2129208ec4e90a023f82081c4e921ed03f60a08f3e810f03fc234821f010d03de0858105049903d624084fb055503a6a3c83f5007654bc12882bb03aa0eac8e58284803b0f8c00e40d981020932063c6d1044e154a005c5b9047a08740c0928100164a8a05dd1ab017503161878956817f05143dc40bb87be138ca6c40b9932e4d9a055c6d1021a02a61138094810f021c158409f9c320f740aa409d9ca6001c728409b9c1e001c708409788d216fc0f8821b229a0edc3e6408785fe209a040c21f02a901b610f83e302a9017e01782d703da011a02dc6d10a6e4da402187ef07765502021d3f526d100ce72f8e1b0a66077c483402187f200bc1ec935d241201441b08251243e1e140e781e8800b1b4427980948007008400380030066414400292fd209647ec1ec89e52092014c79b8eb7021a084c1db84068067008400385cf000a4bf4001804323f60f648b089e500a2014c07c80fd042601b40558097013e034c1bd82f11d7900a6abf8046804300144278003004241141c2904725fa016405683df209e47ec82495751e6d00860018005109e413c02c8043033a4cec96e80e91fe208cc0f38412800b000c0149047000a008482283ad23f6059c0f040218052000c010800720a238a41c2802b07b245848b28f371fe2091475b40218052000c0104029800a000c02191fb005200cc31383d922c22e5c043805122ca014c8c6805b006a0eb49c19477028616542d5816f02da514410281c507e245f202dc09700b6352c0e1405b87ba30ea019c02923f600140018043033a00cc01a8cc70aca0eb49c180492402026c319814303e616542d080dd012e10a41d494510d2a2c7c1f891dd0c82193c04086eb0a6e2e44615832117b500ce001802923f600142bc804300b618cc3868033012e10a402f809b03f6094c04e8e2f20e641c475e85b9047a009410f8b65156248dc2d4853504be2db204ec0050052016c0198003013a2dd4a848ec2813b0014014805b0066000c368809d086a374a04ec0e70051026e7528ffd1fee1b4421a405f80be41cc3ec907080bf009c6d38b75025500ce0218633000647ec1c1819d01be043c0b39477009e16b401980310426490420a8a8123ba05f426f850b25d60ffc404881f237602042dd805f28ba41b42378f3c810302e483c405f87061b4455983cd0891016e00191fb000a15e402185f30c422e5c374805b00be025c2148c0513aa164c2d485ad185630b46198aeb05c602ea02fd1fb00860014310810f02ce013c2d680c70461016e36686cf20e100a68fd8005000638b4014800320ce34ec021819d0822418c02d86330a160cbc06f810f28ee0ae40be405b8006419c8fd9061008615943108da71fea07ec0638394800b000c00291fb209238a402d800707b2458482880531e6e3fc41098469076e0dba02dc003000a008682391fb209238a41f181950eee413a002d1fb000a001c2e780210706000c1ec916100a24594029825d01f2084c0bb907320de0dec091805b2b6d00168fd8004808300942dd821f247500160108003000a38d41f1907105363d0a002c0210006026c02085bb043e48ec8aa8005109a455c15040418086000c04080210c62010404d852f015e017c01a83f3089e080c04e80e71ba502760ce916501522c0c1e181af025e219a02fc02103ae017a04dce3301ce41ba020c0210006010471a90711ffa023e1f182088083000c020808f12623fda047c0030042369c70a83e30139017e00180e51d7101066c7907d1b4e41ba010c00323f60084014c00722c2069a010c00320ca47ec83090670a5e3cec0828362803b0f8471b4003a3f6000c97e8029004235847a6909f08de0074803933b06f9007601480211e9a00744f281691d99007600e800325fa00a4010909f07be3d34237848b063500860148003005e0074021819d0082458499d93d50492017c10c80c525f218c4319808f28ee17e40fd823b01ba519c2cf85a9070a0c8c05f802104aa026c050817f17060efc028816f0e9e1b1c5b840bf817e3882062c15519810106014800325fa0074062800707b22794a1c805100a603e407e821300823d54215900e818b00a400192fd003a010c12480c50c6208b40479439044a08c411d804f070a03e40208322818b4bf40178043033a4f0c1fd922b25be4f3c09686030b0a031466489cf075e0eac8e584430042194c0c540c59aca325466083df020502ae0179477075e04fa014c00325fa00740048cab000e0f644f2805100a603e410980fd00520ab42494029a5fa0ff402081b480070074001800707b2014c1098075005238fc7238ded07c206fa014c01d000645841ec916500ea063400e8003000e45841ec916500a203e4029821300ea0db401283b1059d000e00e804301ee000c1248e3f09e608943688095020a37b2001c003006a010c01483ad198e4e0ca3b81f30b2a0374a2883a907e22c7c8e5865304f900a607b801d000600d4021819d010218c41f98203005202ac732838b0b760864244848f1cc6376c28580df021e353c58140ab803a03dc18581bd07660ed420c84f30da2) (q (ReplayFast.packedGroup 6 0xebc01a911f13be0efc10180d703ea096c14a811703762b7c00d81e901461284a1f814f0a92204c31e8307027a0da41a5834d0a2a102a06bc9df077e08a495881f504b60a54654804d075e00d4101911f24c605bc0b6816101ae4ddc1408357081502a695880f9045207d40168e3f07c602a40398faf06a63d3485381992a5102a60168e3f015201cc7d740a9a142357c6ad802d1c7e35844ef83c304524ac412d8295096232a40268f4d1d9a0ebc01a911f01ae05bc0919129026a429201fc03f015257240168113037902a601f95c9005a096c0148e3f00e600c204cc81f09e6106c04c403f8052039401f86d109e600b412d80a91c063e1c11f83e3044e4d6ca3440a98da201cc08580a90581031e72180731f6502ae14e846900fa0a3a01fc25b052a00fc01a83f1040603bc279802d015637541f183ff247e031a055c4f3083602ac1ff8809103e0262055c25b07c602ac160403f805a0ebc0b384f3022610a41d7854d07fe202440391bb0fe2031c20d8bff17fa00fc28586e9180a04942578b20824b2f3c84840c79da2031c753403f97fe2ff428586e9088a30146018bcf007d044e1ee83e31c75039612d8295005a00a46b08e3f128a42840398faf006200d407280ef81be043c9ff842e81cb401c0928ecc81a3087c04a4029a3f6034407283d704ca16dc5798053042608c4014800901de1594526923b004a03cc6e780771ba503ce03980751d2503be009807702f100a61eb805101f2014c1098af304ca16dc23b808301de3e64675801300ea368401a8e0315ee446c96f93cf24563c0402f8fb900524c8413585ff0a0e4852077c07700e63adc79b8e2905fe01f41c340e581a247ec1eb8af313be014c10980e501de01cc078c02d025e1de4a7182b681df09942db802d0106004c2b280ed2aee03bc6c78e9f1fd21b340a640efa476009408940e587ae014c10982650b6e014407c89df15e600b4046c0f100e6385c0728ded1baa0bfc03e80230302083c3dc87bb0ef61e2c046814b01dd03c60098f871c063a541268da10aca008c14e818101e608fcaa840d1a3f603c409f817f0012034402ac07700a903467d3807301a105fe7db807720a104fe552813f00120f5c5798053042605fc03b8013198e08dcab18a4c82ff05fc6638a4d27ee009474980731ba505fe009817980e606c209fcaa507ae11dc09f83f1198e09fc103863104a614743618b591b4201dc1f2413f802601dc039827f1c5103c601691fb01e22bcc1eb95c900a6277c10981790097012c09f807303a505e601681532aee28040bc959d004a3a420a9c17f02a6380a0bfc0731f6605fc7c340f1942e47ec009802d15e603c40d583d700a203e4029821315e600b4039959d025e4d2415b40f181e201cc72340f181e206bc0398e3a835f00ac0a9c1531c2d06ae039813e82f34c2c428915b072256740398025069d054e6ea80fb1bd903c60398e3b1c2e37541bc8dec81cb503470b40e1806a096c14a81f527aa49b49bb40d7830e528c993943e807307d412d8295239a07fc01c40898402493c1b992790a1650bc0bc82430d3e4dda042c7791b1d00c600992fd00060a5404291fb0062022406b82010c46493c10e8335082e0f8c001821d1ac2421c7a683850056066c17f81811d9a4f6c06f810f229a4a14407815301c1035e00190a1043a543c36686c7093e43fa044d1fb1262089c1c08181109a455c9ed82ff1e9900c61fb801300060a5480a8d1b01ca363c1008623249e09cc79582ff159a07943d8876301e2022406f810f1606490494289cd006246b416a80d708722eea078d0071d5610a420e8bb081cb401c2bc821f01e200940728eaa81e34b8c80340858026000c04291fb01e2043c65380df04260c740d5959d1ac20a5ca60817d0a16429a0d5c003194e084c06f810f1a360a5ca60817d0a1640c2078d2fd01e2089c0d781ab1d9906beace831c8357421c8528e3f070a00ac1228f4c81e3000c803902f078240546c78eab0402558420e94ed085240c43f787e706e618b4285835309b61fc46118bdd04262acc59883250642114c16d4085802615e407285790a9a004c97e8003034e021429881ab01e2050c14e8b8c83573b3477b8ddb2a4a3b6a042d007205e0f0480a80851d55069e8fd80128343009c9fb4085804a0214a05419d800607020ccc05d101104e67a280eb20f503ce893915701e5017617f821f0b761edc508805d041901ae017936b07f204e4035921f102209420cacebf01d63a020c9cf2301d63fe20c8c07700e638546e980fb1bd5063603e8101084504260848150831707c4084d4bb021105fe11e81e6827708e409d41778a0213cc70441659f5e54d47dc415f842e06fa09dc2370135040e2798102819b0e0c6678dfc80770f8443783f5007606e4066806f10ba53c205dc0bb275d03b623b83f70596141c07687e50c4a1bec21f843d027636940af41638b724a2c985415f86961d42090c11505ba4e82049c47707aa0fe410385c72a5e21bc01d809307a604841d541459c6e37ac04b8e1482830f8c1ef80ac826755dc2ee412f82663782089cea10ef23a4200cc3d70226471c66f850908ee0fdc8f88019025e0aa209fc31f1ced021e2dd8086826f00ec1fa886f03720334148828a82671de46e8412f87ae09942e583f30226337c28491c7059a) (ReplayFast.packedGroup 6 0x8a400a95c90402001465483530062005c28792ad02c2111c0b691cd0502188ca4f821f151500ee00a95c90382001400a802913be0f5c114820106a613ac374850f043e1f0c5a04029800a00b400a95c900fe00a401d81c12b9247ec02287791b0a4052022c7791b0a47ec6718f2a807757240e080292b9247ec016807f037a015a014c02d2b9201fc01480732b92004c8fd95c90d5e06f48434029805a572403f802923f6427c0408f4e802b001400a884f0076000c022804b149a01cc0378077022638ba037d55d10121fa4a05802500e601b603b8af31ba5012e0028015008a00ec001884f149a000c297804b1c0201b470493af101246ecacf406d87be0e0c177404b81ce000c025806980062bcc079404b82920932022c84f007601040398077015901060018a388077213c034803b009601041ef89df07ae4ac407c8383008a01cc1a895751bed012e01d8084808b279c12640419fbe01cc736403b80d2213c020804513be0f5c1ef845f007501164ef83d700de011427d821f01290116705806d0499010604683df00d2010404c845f2466011407b804a81330f7c1c183d715e6014411a8388811b01a412d893106b601cc7c7406f9cc601cc7ea4069a3f601a41ef806f010a4ac465480f90706023477995751d1502361c1827706a23db42dd81272581020e1138421021a016a037c06923f601bc9588ca901f20f7c1c1804b0082279c743406f8a5e1534037806923f655ac52083df08f63aaa034d1fb00d243d40428ca91ee627e477d406980d24ac41148031075e07d401a911f02da16ecaaf821f050248ec42682332b4101a62a6852f23f601a4037c0df2782043c653827902ea09ec5f6830114ea0c345e5406980d23ab46d38ef080d302bc02bc779205100ee1ff88092376557a00fc25b00060bda00ec25b0006077200ac005002a007412d800300ee01d40098fb11c0600d41fa92dd10de13a49e981191012203c8dd885d003e3ebc05d843300de0eac7db860300ae1c340b2401f8026020c1eb806900763eda00ec25b000601dc7d88fb31f0e0f7c0e84015800a005400e8035003e000c146904b1f320504824851107fe119c039880f100e38a442e880125ba21bc1fa81190a8610cc03783ab20a2180c05c40299f6201cc720401f805a007401492b101f2007a025c6d108ad007e025801f00bb0ffc40480d11c7e01747a64029805a012c0148d8f2142089c0aa8f50805300b4014804b87be0f8c7204029803e0ffc404816b03fa401a00fc4f309d2427a00ed1fb15e6007482583cb1f3100761eb805101f2014c1098af323f600b44ef8153009616ec0464015800a0074016801500fe007c71f8e411c76119c1c293e327a5007e0e0801d005a01fc00a83af02ce007c844908707723b2200fc01f09e61abca868ecf0132202200fc6af213d00761d782950152412c69990450f361abc8288dcb1c5100568fd8013075e00b4018807f018e01cc28080a0800b005403b8015003e00a4002809f00120374280800900e6021c6f54015803e00a4002809f0012000c00983f10fa210cc00e80c9002601d46638014803b000c00985651f3e03d400e841928d2023c40592af100657e2026c003009a004a04fc00301ca027c03b8117845a004a04fc09f01ca13cc1168f37208a11a420640e580060bdc00183e51f31001600f8005001200a407380e500ee00240018a4d0012044e29784fb00e60e6c1c687ef0fda136c8a8831681cb00a400f800500120394073c0c901ce000c0ad8a4c81cf000c7cf80f51c023e8c1e883e3269d001600f802901ce027c0018157044a0012073c003013e13cc79b80871f31005600a8dfe811f000c7c2808f1c01039603b80dd80e638ba064c0030c7d02a6001801300ee4132050c1fd1c2d0256368810b0129027e0018faf009b01dc824401f8052007c4ef83c3077e4ac411480e5014600fe4ef83bf04524ac40fa8ca9009a005c88f80a102de47ca00bc1f5002e28fc0d985450b3e1002018c229009a4ac200fc01f2b9200fc01480310026027c1ba88b7005a01cc70c82b707ba0a6a04fc02d00e60cd2018c01f007e00c43bc95c9005a02a4653821301ce027c15b40a98da210d40544031828e007cae4803081530d3c0368e7e803f00fc014801f0152044c02780f901ba1b44abb802d019237fc08f824c82271b4410987791b1e04cc428915b07a10376113841900b5032627d849681531de4022c3c100e63e3200fc03f005202a408984290a9a55dc06e804f00a60efc1e180c9006a080c93180a1054e011428581710dd22e1c00f40dd8226084c06e411382ce03bc1d740ddaaee34740578005020a39fa064d577075e10645ff40a9828e00fc0148031006a498c07782a707e2080c2a695770152013c02983c30142011428581710dd22e1c58d8b2d06422d22022c1ef07e200d4101825b052a03240229129026a09d2064c3f1006a080c12d829527fe05ec26a8367087e21d2050c3c324c6096c14a804701ba05bc0b681610502102c26a80c9014102a610980a881df0fc401a820304b60a5407740a9aaee16ec3bc8293246d00c612d8030807f00a4054803e814701340fa825b052a00b416581170376006c2cf828705060d240e5911f03d206a40518187029d02a605484f3256203e4068c6d101a1039611492b1009a)))) (q (q (ReplayFast.packedGroup 6 0x4a5c1ad404980ae01bc017800507aa017c00a8041028e001c13f8af300a204dc07c83af062a4c94923804900f60bd40e3406f80be010400a80291c663e0470a405f80820054014806f20920bec4048807103e1edc02f80570581017e2808147209200a47148005000e00841ec805300a2412c288821300be03e40ac9329018a161a037c041002a00141ea806f000a08bc029406f828e01b601482c1005238a4002800704fe2bcc096904a802b00a400285cf15de001c020800300263e8c70083f5002a01a6010920926be03a200ac0290006380400980691f0a005400285cf15de001c049846c802b00a40018e01002a00140038e932ad601ac7d040698052000c00a8e01000a001ca4e915b10164f4c13f8fa080c30a5c8b9405d800a001c0018fa6805300a402bd161000900a6039802880973ffca4e907e808b060c1c740298052012c020804507320174030838300ae01641cf863e808b0014003805d00ae011403484850499017603a8fa080834d0c002402987c600140038029006a0fc402083ad074e012c036805d2686015c013806f02563f6a037c0052686015c2aa83e300b201bc241808e80df120c7cf405d8aaa0172036c0290082012c1f88035075a1f4421f8203000a173c57783d508ee081c09091d080bb00140038fb71f0e4d0c2418f9880830164002804b00ba01049a1806d00ea023a036c0751f3d0186002800700890106025805900810176014804b006a0fc41018059000a173c577800707aa11dc0209343040e048402b804501e6016401e8a4c808300149a1804080970074002403d8a660422014c005002600769a18002802f1df41e44005800a005c427801d04b6000c194401d802e213c002801d007a00a400b884f000a012c50b830b1ccd012e039801c807b01cc71a4029803a00a400b884f000a00f403982b3004e099c6fc403d802e213c00280731cce2bcc6f04029803a041c00b8005083a035416d829d00e60aca00ec029003a005c00289df07ae00f47ec846b049900f665489df07ae4ac407c8017000a563c01d8103009600f41b28e8d016a3bf201ec9f9007a119c1a1404b802e213c0028e671ede0d1487b807d017a53b201dc03f01ad007600e8029800a000c7d2401d803a001400b884f09e600a41d983e107ba0f7c1f1803d013a026c73780ef1bc100a600b8005053604ac0138f30803b005c4278005003a399c8fd8e0e803b0f8c0028017003a3f64816802700520ffc40487e925a60e3c87e84152b1e080408792408053005c00284df09fe440c1b98f6f0052037c69f4029804e563c1a2838f053a00a43f6401d802e0f8c002801d07fe20243f494ed23f62bcc750401d800a00740d38af309fe005c0138005109e2bbc8fd811d1fda3a841eb829d00a2014c12680ed1b3203e4109818d1fd608f428f40298dda063200ed1fb1f25005e002801704b6000ca364017800a0ad490b8005209e0ad48fd90a3002e5724846801d201a4ac401f8ca901f242ac2168ed2803b001415a904f002e5724846802b23f6428c00e90b7005242ac6528f528053001410095c9211a0e148fd90a304922bbc0448f531a4a42e4374810505fe066c36781c9147500760028028802f00148278249002e00d400e92b10452447c0b691cc803b00148fd8017209e00d493182491ada2bbc01d90b707e60074931916501be043c58183c5052e05d497a81ef033e4dfa00ed00d2146092400e403b800a4034014d1fb21460ad420182fa803b3b4c214840f054e0a745c94017800a413c00291fb21460ebc0188167201a050c7698429081e10c200acf99005a380a002c0150052331c00e8029002a331c01d8005002e02b4025805d00124114239804c80bb16ec7148e2f070615c2025c029002a331c00e8015002e00ec0308005015a05042dd804b0706213c60a806c807701cc01480170006005466380128053001400b8003002a00a402e803b00ee004c1168e031c122904705403b80ba00a40028017000600540a0828d015a00ec037884f004e05ca037ce29209208b42339045070a01bc82893cf157e0d52037c22d208a0e1423389f680c3000c009822d1c01017600b8aa4809738a41168af3208a3adc0658f3680770b044278e14805301cc00a80290aca005c001803b008b01d47d3403b802e00ec02283e30006012c02bc0751f09012e1c180030a6e089c0b1846f0499011603980590006010600f8f988077001400b807300b20102014c19d002f005400280290076005c02289df07ae00b4ae4807f0096015c726404bab92004c02584670706118202bd5c9002600b402289df07ae03ac6f94017802a001401695c900fe00a401d80450096277c1eb82292562080465483530062005c54686e90a1e4ab40b691cd0502188c2d4949f07fe081406688068097277c1eb802d1c7e138c01689df07ae4ac407c805c808b277c1eb802d2b9201fc7208e63053637d201dc005002a00a401d95c9005a01fc022804b00260e0c02b8779090e0f0202bc005002a00a401d95c9005a01fc022804b00262bcc078404b805a47ec6c28334808b57240168e17008a004c0fc8dec808b57240168e3b070a096c0a391fb00f238fc3b7846709c6089c3c885bb030202049b0808b250220ac030938a807700b419b8e4080530054ae481c1007600a44ef83d72562) (q (ReplayFast.packedGroup 6 0xf40a885f3000a363c7218af31bee377c144877f229a0b92002c5f3009201b407b82210009058e299805c82a300f40a84029870600a20a8c147149a01c404681250a66017457980e480bb009c06a8107053a10741c9877d012100f69a1803d00b9050e113814280bb2bcc02e4143804e280202ec06f00c202e403c806d0a62062a01ec3d700a6084c579805d007a363c3bc8134807b08f40a18133007a04aa0a1d3f72af2009403f405d820603d4049805d0221013606a804c817f0354a76823d007d013620e8041820e0a7405f8150807f041c20e87ef0fda4534376930d012200341058311042100ce0208033007e5724026403f818a01a401f8143009b0134090414393ca32a408f8085058a007a01fc00301d2025400f80c1004a53b43f387ed0fe21bb49fe8117007e05841e480a8806701048fd80332b920eb403a80cb047217cc01a8af319724e0c8e880e70116050c0f982c9053a095c5a7403380ea030c1c2802b006600ac1c2816282d31de40454163942e022c579824d0336039a019c16315e64584019416595e6039a0b1c075019608e407e815d07ae2bcc028824d01ce03e40c7403381ce09340cd808a800b001401940c1800a03020b0c0050899056e002950a82b300140fb4157800a495a0aac00503d5054e00284b6829f0014976414d800a4f420a5c00521cd052600290ee828b00146ce4141800a363209fc0051fa104f60028ee8827700146794139800a31e209ac00521d104ce00290228263001485f412f800a438a096c0051f9d04ae0028eea824f00148334125800a411a091c00520d104860029060823f001486d411d800a436208bc00521ad044e0028fca8223001484c4109800a4252081c005212d03f60028fac81ef001471e40f5800a3b2a079c0051ab103c60028ee681db001477640e9800a3b92073c0051d3103960028eba81bb001484d40d7800a4392068c00521b903360029062819700147ce40c9800a3d8a063c0051fa503160028fc8817b00147a540bb800a3a1205cc0051be102d60028f64816300147b340ad800a3ca2054c0051ebd02860028f58813f001479d409d800a3f3204dc005218102660029012812b001485d4093800a4012047c005203d02360028ff4811700147c54085800a407203fc0051d5101ee002902480f300146ec4077800a397a03ac0051c0d01ce0028e5880df001472d406d800a386a034c0051cad01860028e5c80bf00147304049800a38b2020c00500822bcc02690d91f9241844f28ca9194e424c86d901d04260682020c005008201341eb804923f63a647d6802500a6093410993f71f9e45840b48f8a808301040029061268600147729093004a436406090db0a5e4fdc1c787ef0fda136c3769587000a0c9c1e48f5e808300141eb91fb1f3a3a647038fcd13be3e2c02f8fcf007a010202fc00507ae277c7c5805d8a62042202bc00520ca411c9fb906680ab0444030404d800a096c0018fc88097096c001404984b647ec5264041800a4e747d640298056091200fc005212500560029084802700140018f9c800b007c03b8029005a007c0a3801500260014003907300820f64655805100423ffc07c807520f500a60098068803f00540098029000a173c03d801d0135005600a806f002a096c0018013000a001c02a4015802600540028007003e051c024802d045a09fc09c905e8093004c0148005000e4d0c71b4041802600a40028007058e391a00fc013000a4d0c02e4013802a007c016800300820124116801300ee00140168015045a000c003802107b2014407c8053042632ac00180130096415c22c8f388097064c013804b257a03f2025d06d01d63cf2024c041003e00b40018015000a001c08b822d0042013403b904505d6412a020c01f005a000c00a8005000e0104024822d15e609fc03b85010096538c8ac80b11e7d012e0ca8eb88093010400f802d00ae01dc001806c8083007c0168003002a004c1d68005000e04c200fc01f009201041f080050052001c03b9161028a38ba024c01f07c200a40208003009605dc1ff88090f6e061200fc01f008200148b08af30321007e00f80290082000c02580571bfe088402f8e0b2ad6012202fc01500260eb401a83e1000a173c1f883a702760962025c0290006380200ac029000a001c00a804b1cea00b4001907f00ee3f9a025c01500be01cc025807900ee01ee0168003000a001c00983f500420b7a03cc02d00060014003805d195600847ff907b079e3d12025c073009601be03b802d00dd012e039802d00be0054002800719562bcc7ff804b1d8a14cc1ce4073802a01a60148005000e4d0c00180551c6d017e00a8029000a001c723802d000605fa024caf31b9d007e00f8029000a4d0c7144015802a01dc1f0801504b6012402f80570006004c00285cf15de001c03983f500d101ce0148dff0412382202fc057002a017c12d806f8006004c1fa8035000a173c577800725ba2e0c13f80e880bf012400a825b000600a47068a2f1bfd0126024801504b601dc0018029000a001c0098e030042015c09b4049802a096c03b80030052001400380131c060fd413f82de802b00148b0801500820124280805f028e0014003806f00420f6402880f900e6363c837907700eb009c95e4073805200142e795111012207c3f4949d06f6) (ReplayFast.packedGroup 6 0x1fa00bc01f01d2058404280a90182009c00b94cc803700ec0024015aaee14c4049400b8022002c2bc800500060804311924f004a056c00d841900560efc1e28c25002a00c43bc808e80631b4424d8479029d00ae00186d100a245944ef80f90086023c13b807e804b000c0a08013002b08a401c400b80220014001800b006200941d7400b8016056c00a801a804b0fcc01a8203045207d412380e0802b1b4400a81050ef202b2005c0050006045c0548005002632a400580e88037042405e83ed01010056abb81288027009400f4011a3f60012005c2ff08de087c1f6807d020246d4a18878d00223722002c005000204fc002800b018a004c2b280c30056001c09685bb07d20052009c005000e04b404e801301961f1407e4013800a002c003812d018a03f43bc808b013a001c09680fd07a21fb48a88819083204ec677822913be4ac40fa8031077e0f0c1e280f9075e4a5c01a8113223e034ca8080c70c4a1bec66a828713920692005c001000a04fc57983d7003609942db8271000a03f4073800b00260574a7687ef229a029c43e401b8036001407e8005022602742b280c3019e0592005c00b0259006e002800701fa04b400587c50025002e50b8168800b00149a1801b00e2002a00dc007000b01c4002400b8002048a002c005001605ac092400b800a002c50b8af3006e006c095403780361de403f401ba9c602d4056853700b9003610f94c280170014579800507ae285c028805301f2084c07a8111012602f40aa8181023601f40db4005800a048401e8005055e027a002c03d052a000400580d1001a02a408d8141023e001401b81f504524ac401881bb00360ebc10f82ff006a49cc88f818901b6038c2a495c505a618f4140834b060e2a2201bc11f004b1de40424005829602a41c18579000a0fa401580eb022e02dca1883f7010a119411480a32561003608f80e9004a035406094ed0fde1fb48a686ed020e4c9416d800d02c208a4a2785250b76087cb0593da801700f40008037029213dc000800a806f00dc15780b4806f106427b80371042456c1e88803103a1fc408580570da20abc24b8525019213dc10085650c4600fc2d88555095e019a01fc69708c6034c02380ad045228fa01ec01f022213dc019c0870179002e04380b0800b04742b280948003000402c8033000a000400583ef02be0932002c041000301c40008059007a0014072815901aa16fc01f4005808a0004026800500e20482002c05900090136000803d083213dc03883ef009a027a02dc38326824932026c5bf009901160388001024e01140008059007a16e407280d502b200fa022caf3007a16e400083ef024213dc04f8419009900f6000803c800b11d400240418002002c0654015890209340a583088003010400a8001008a13dc240822900164d0c95880f9055e02d40dd86d10a4a125a022c00b07de4d0c06c812c8003010400a805900664d0c114800b07de285c958811f01f202a40dd811b142208f410f85250ed64aa403187e700020e42020c041002a002c022841900ca572402d810b26860fbc09980990b7200ac18480ac80cb022c9a1812d0b721b440074045802a0164002808526861f6408f4041802a002c9a1804115e6019420c806f09ee042c04b80450265025eabb86d1092d01be04581430259019608f8143010901069a18065083201bc08580bf012e04ac020813280df4d0c00580e70116020c096406580b200cc00280e9023a058c042405b883201160138044802b00541f780652686016c088404d81fe046c416954e802b013400583ef01fa4d0c27b81110b72042c03795c9002a00ac18480bc80df4d0c0888093020614c405980bc80cf04c404380a080cb285c00f404181aa106c020404d80b2001400f400b80064d0c0058059028e00cc026800300ca4ac465480f902b601bc09780b502561384033406f87de16e436883bc80cb01640a3803300160e0c0268065025e0e7c099406588320e0c2dc86d1001e023c2708064801f14dc9b4822724f5002e02c8147006601341f78003021204442dc800b01264ac465480f9017a03d49f9814d1059002e0018059028e00cc36885b9009a042423380f3001e03d406f810f052e05d408c800a801f1384233841b021a008c14e8065001e0a3a02dc08101790136025804d007700ec001404d852a01bc02c8147006610648fd83ef00064d0c02680ef01be043c0b383af040249045818a81222605f426f805b07060fbc2dc86d11b4e4e6c23480ac809b051c02c8003268600cc0a980af0832015c03f804d015902fe09e8d8f010604d2057c0b513f204aa04bc5792aee015c057807e80df01640a3803307de000c9a181110b7201bcae48015017a00ac082830880df000c9a181110126089c2dc81030a621a9a02dc133012e02d2005c3ef001500869a1802080af089c02d404d8b720fbc168402993f202b2002c033000a00a401e8071011a2bcc02680e4807b01c40924029a6865724579803d022204cc0958131005202d201ec5b9007a02fc3ec807e807f00fca76403d812603d407d80bc800b001401e8a1700de012407b81a322c2018201ec3d713be051c52683d713be01c4092803d260a04540a8403d824a049c01e80e52742084c02b8dbf02b2568a01ec03d024905ae579815181ca00f6a71809e800b))) (q (ReplayFast.packedGroup 5 0x242007c02d04fd00360038009000a00b400180fd024a024c06e800d0016349c57980f901ea02f414e835d05d10036002802d024a084c111915f0221002e0008005005a004c003c009000a00b4001800725be213c08c80fd02220494049821504620d74029804f07ae03e4008801e801300140168cab024a000c07e800901ba005c579806b00310026002802d195604948b08111043216ec9e7823325be046400180fd0012007c57980bd02ae05540d680f4801300140168cab024a000c07e835d22c2044410c92df0232042c0084005800200240348af3000203dc03c8005000601d4a7180b880130004002800300ea120427b8009000e018404380b8800b0004006806d268601840028079001e000457980690da2002c05c400f800214dc07b400580020034036934300c2089c002829d020e02e403e82ff030209049ed400d80024ac407c8a1700d208a49a18061000a051c36880b9037616ec10f846905fe14940064005800201d4002806d23f632a4034801501ed00160078001000a4d0c03040058002017c00080f7004e14dc002400f800201d48fd8001003601e4034800f00c2020c07b401b800204e400d8069003a142c0048073000e0184000849b01ed007606f83731a7d006e2868054802f0004004400f8002001c004c013001201dc03480f7001e005603c89f90171003e07b8419268601842dc86d1001e01b46548075017213dc0434013801202e400480f7000601a403a84f70832553c412914d00920d0403b4009805a000c0048121002603140688021022e550c05440098006005400b84f7001200cc0884017801203f200ac0150196048c0109161019a0234052809e802b0054010916105be04dc1ed801701ae02c4075809a802f042c00b80198212550c05e401782b616fc02d4015827e0084089824d07d6057a009c009003d004605e86d102aa1ef4040400d8932215c2ed400b85fe0af2002c5bb00190006000801d00090006005800101ba004400180048023002c000814900160014000801119521de403d401180220014005800101a203b4041827700f600ec06b400b800e002c008811f022210640a280050006004c0878ca901be0a5c653813302ea084c0138119071e1fbc3f3914d224e02d40828a0e8027002c0888011015e047a005c00500960014001829500160fdc00d8019002e043c00a85790c4609cc00986d10046369c05e8155011204143748a3a804702b41b8814e802b004c36880231b4e040c0aa80150579008e3688093015a55dc20c8469020a08aa00bc2950032005c3688153004a00a407a80bd0046106c05540298182015a012c0930052) (q (ReplayFast.packedGroup 2 0x360008005005a001c0098005001a213c0168003000e004409f835d07b2014407c915f04262bcc00780ed0162035c14e82ff065a3262008c005001a001c0168003030233f43dc877b0f3e002c579800f0022039c05d954301e100460138005109e0f6402880f922be084c017829d032e076c02380d3083a) (ReplayFast.packedGroup 1 0x4002802d000e004c0048007001601ec002802d011a000c045800f015a550c047400b800a001c0168003001a048c0058af3001e039404f84850199)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36734 : (runProg 6 (evenMask 217) (s36734,get4 s36734 0) p36734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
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
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h56 h68 h70 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s36734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,Z7511,(R u1 Z3 1)⟩,⟨(R u68 Z1034 68),Z5076,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u57 Z2067 57),(R (R Z5757 u36 36) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2837,Z7070,Z2837,Z2837⟩⟩,⟨⟨Z429,Z3876,Z7685,Z429⟩,⟨(R Z1248 u72 72),(R Z5189 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,Z6158,Z2329,Z2329⟩,⟨(R u121 Z2982 121),(R Z7176 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4332 u36 36),Z7840,(R u30 Z677 30)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z5410,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R u44 Z2453 44),Z6344,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3251,Z7287,Z3251,Z3251⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4612,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨Z2662,Z6584,Z2662,Z2662⟩,⟨Z3420,(R Z7396 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3745,(R Z7542 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u30 Z1106 30),Z5112,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2135,Z5793,Z2135,Z2135⟩,⟨Z2890,Z7091,Z2890,Z2890⟩⟩,⟨⟨Z497,(R Z4108 u56 56),(R Z7755 u98 98),Z497⟩,⟨Z1331,(R Z5294 u56 56),Z1331,Z1331⟩,⟨Z2371,Z6210,Z2371,Z2371⟩,⟨(R Z3099 u108 108),Z7199,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z733,Z4416,Z733,Z733⟩,⟨(R u30 Z1513 30),Z5443,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2529 121),Z6386,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,(R Z7306 u77 77),Z3283,Z3283⟩⟩,⟨⟨Z910,Z4676,Z910,Z910⟩,⟨Z1800,(R Z5648 u56 56),Z1800,Z1800⟩,⟨Z2686,(R Z6624 u104 104),Z2686,Z2686⟩,⟨Z3493,Z7429,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3787,Z7565,(R u68 Z176 68)⟩,⟨Z1180,Z5143,Z1180,Z1180⟩,⟨(R Z2217 u108 108),(R Z5839 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7132 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4176 u56 56),(R Z7774 u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z5349,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,(R (R Z6256 u77 77) u98 98),Z2403,Z2403⟩,⟨(R u121 Z3144 121),Z7234,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4484,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1570 27),Z5492,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2578,Z6474,Z2578,Z2578⟩,⟨Z3306,(R Z7339 u77 77),Z3306,Z3306⟩⟩,⟨⟨(R u27 Z945 27),Z4923,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),Z5688,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6688,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3539,Z7457,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z317,Z3830,(R Z7661 u104 104),Z317⟩,⟨(R u8 Z1207 8),Z5165,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6102,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2949 57),(R Z7151 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z603,Z4264,(R Z7808 u104 104),Z603⟩,⟨(R u27 Z1402 27),(R Z5381 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),Z6301,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3201,Z7263,Z3201,Z3201⟩⟩,⟨⟨Z804,Z4544,Z804,Z804⟩,⟨(R u30 Z1622 30),(R Z5538 u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2621,(R Z6548 u98 98),Z2621,Z2621⟩,⟨Z3327,(R (R Z7372 u77 77) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z1004,(R Z5038 u56 56),Z1004,Z1004⟩,⟨(R u37 Z1961 37),Z5730,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,Z7050,Z2790,Z2790⟩,⟨Z3616,Z7480,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R Z7526 u98 98),(R u1 Z10 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5081,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R Z5767 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,Z7076,Z2847,Z2847⟩⟩,⟨⟨Z459,Z3883,(R Z7736 u98 98),Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5210,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,(R Z6169 u77 77),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7183 u77 77),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z684,(R Z4356 u56 56),Z7844,Z684⟩,⟨(R u30 Z1501 30),Z5417,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2465,Z6353,Z2465,Z2465⟩,⟨Z3260,Z7291,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z866 65),Z4632,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5606,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2674,(R Z6606 u104 104),Z2674,Z2674⟩,⟨Z3445,Z7402,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3750,Z7552,Z88⟩,⟨(R u70 Z1133 70),Z5118,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5803 u56 56),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2898,(R Z7108 u98 98),Z2898,Z2898⟩⟩,⟨⟨(R Z506 u66 66),Z4124,(R Z7759 u98 98),(R Z506 u66 66)⟩,⟨(R Z1355 u94 94),Z5313,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2378,Z6223,Z2378,Z2378⟩,⟨(R Z3103 u108 108),(R Z7207 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z745,Z4436,Z745,Z745⟩,⟨(R u30 Z1519 30),Z5451,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2547,Z6394,Z2547,Z2547⟩,⟨Z3293,(R (R Z7312 u77 77) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z918,Z4688,Z918,Z918⟩,⟨Z1815,(R Z5671 u36 36),Z1815,Z1815⟩,⟨Z2690,Z6656,Z2690,Z2690⟩,⟨Z3508,Z7433,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3795,(R Z7646 u98 98),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1184,(R Z5148 u36 36),Z1184,Z1184⟩,⟨Z2222,(R Z5847 u56 56),Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7136 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,Z7785,(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z5356,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R Z6270 u77 77),Z2414,Z2414⟩,⟨(R u30 Z3167 30),(R Z7248 u98 98),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4500 u56 56),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1584 91),Z5497,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u98 98),Z6482,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3310,(R (R Z7353 u77 77) u98 98),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z967 91),Z4980,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),Z5692,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),Z6704,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3568,(R Z7462 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3839,(R Z7665 u104 104),(R (R Z348 u69 69) u72 72)⟩,⟨(R u8 Z1218 8),Z5172,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2285 37),Z6111,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7161,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,Z4284,(R Z7812 u104 104),Z621⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2440 44),(R Z6310 u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3208 u94 94),(R Z7268 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z810,(R Z4560 u36 36),Z810,Z810⟩,⟨Z1641,Z5553,Z1641,Z1641⟩,⟨Z2630,(R Z6556 u98 98),Z2630,Z2630⟩,⟨Z3382,(R (R Z7376 u77 77) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z1014 u4 4),(R Z5052 u56 56),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1971 37),Z5736,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2800,(R Z7054 u77 77),Z2800,Z2800⟩,⟨Z3633,Z7485,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R Z7530 u98 98),(R u1 Z17 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5086,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R (R Z5779 u36 36) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2854,Z7080,Z2854,Z2854⟩⟩,⟨⟨Z482,Z4060,(R Z7740 u98 98),Z482⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5235,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),Z6186,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7188,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z710,Z4376,Z710,Z710⟩,⟨(R u30 Z1505 30),Z5428,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6366,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3267,(R (R Z7297 u77 77) u98 98),Z3267,Z3267⟩⟩,⟨⟨Z896,Z4648,Z896,Z896⟩,⟨(R (R Z1735 u36 36) u38 38),Z5619,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2678,(R Z6612 u104 104),Z2678,Z2678⟩,⟨Z3460,Z7407,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,Z7556,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5128 u36 36),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5812 u56 56),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2908 u104 104),Z7113,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z511 u66 66),Z4144,(R Z7763 u98 98),(R Z511 u66 66)⟩,⟨(R u27 Z1364 27),Z5331,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2382,(R Z6234 u77 77),Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7212,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨(R u30 Z1526 30),Z5462,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2554,(R Z6454 u98 98),Z2554,Z2554⟩,⟨Z3298,(R Z7317 u77 77),Z3298,Z3298⟩⟩,⟨⟨Z927,Z4708,Z927,Z927⟩,⟨(R u37 Z1878 37),(R Z5676 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2695,Z6664,Z2695,Z2695⟩,⟨Z3514,(R Z7448 u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3813,(R Z7650 u98 98),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1196 u85 85),(R Z5155 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2229 44),Z5851,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2941 121),Z7142,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4212,Z7789,Z560⟩,⟨(R u91 Z1392 91),Z5361,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,(R Z6275 u77 77),Z2424,Z2424⟩,⟨(R u30 Z3178 30),(R Z7253 u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4516 u36 36),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1591 91),Z5512,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2592 u98 98),(R Z6534 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3314,(R (R Z7358 u77 77) u98 98),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z977 91),Z5010,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R Z5702 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,Z7039,Z2758,Z2758⟩,⟨Z3577,(R Z7466 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3858,Z7675,(R u8 Z361 8)⟩,⟨Z1231,Z5177,Z1231,Z1231⟩,⟨(R u37 Z2294 37),Z6122,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2974 121),Z7165,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4300 u56 56),(R Z7816 u104 104),(R Z640 u5 5)⟩,⟨(R u91 Z1426 91),(R Z5393 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R Z6319 u104 104),Z2444,Z2444⟩,⟨Z3219,Z7278,Z3219,Z3219⟩⟩,⟨⟨Z819,(R (R Z4576 u36 36) u56 56),Z819,Z819⟩,⟨Z1651,(R Z5573 u56 56),Z1651,Z1651⟩,⟨Z2642,(R Z6564 u98 98),Z2642,Z2642⟩,⟨Z3394,(R Z7386 u77 77),Z3394,Z3394⟩⟩,⟨⟨Z1022,Z5064,Z1022,Z1022⟩,⟨(R u101 Z1995 101),(R Z5743 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2805,(R (R Z7060 u77 77) u104 104),Z2805,Z2805⟩,⟨Z3642,(R Z7502 u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z7536,(R u65 Z27 65)⟩,⟨(R u21 Z1099 21),Z5099,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2128 44),(R (R Z5785 u36 36) u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2858,Z7086,Z2858,Z2858⟩⟩,⟨⟨Z486,Z4088,(R (R Z7745 u98 98) u104 104),Z486⟩,⟨Z1307,(R Z5276 u36 36),Z1307,Z1307⟩,⟨Z2356,(R Z6201 u104 104),Z2356,Z2356⟩,⟨(R u44 Z3069 44),(R Z7194 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z724,Z4396,Z724,Z724⟩,⟨(R u30 Z1509 30),Z5432,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u57 Z2493 57),Z6378,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3274,(R Z7302 u77 77),Z3274,Z3274⟩⟩,⟨⟨Z905,(R Z4660 u56 56),Z905,Z905⟩,⟨(R Z1786 u36 36),(R Z5634 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2682,(R Z6618 u104 104),Z2682,Z2682⟩,⟨Z3472,(R Z7424 u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,Z7561,(R u65 Z126 65)⟩,⟨Z1158,Z5135,Z1158,Z1158⟩,⟨(R u44 Z2179 44),(R Z5819 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),Z7117,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4160,(R Z7767 u98 98),(R u27 Z528 27)⟩,⟨(R u91 Z1379 91),Z5337,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,(R Z6240 u77 77),Z2392,Z2392⟩,⟨(R u121 Z3136 121),Z7229,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z770,Z4468,Z770,Z770⟩,⟨(R u27 Z1560 27),Z5479,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2561,(R Z6462 u104 104),Z2561,Z2561⟩,⟨Z3302,(R Z7334 u77 77),Z3302,Z3302⟩⟩,⟨⟨(R Z934 u66 66),Z4724,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1883 37),Z5680,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2703 37),Z6672,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3521,(R Z7452 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z300,Z3820,Z7655,Z300⟩,⟨(R Z1200 u85 85),(R Z5161 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2236 44),(R Z5863 u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2945 121),(R Z7147 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z592,(R Z4240 u56 56),(R Z7804 u104 104),Z592⟩,⟨(R u27 Z1397 27),Z5368,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,Z6293,Z2432,Z2432⟩,⟨Z3192,(R Z7257 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u8 Z794 8),Z4528,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1598 91),(R Z5528 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2604,(R (R Z6540 u98 98) u104 104),Z2604,Z2604⟩,⟨Z3321,(R (R Z7362 u77 77) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z985,Z5026,Z985,Z985⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z5716 u36 36),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7045 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3602,Z7476,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3864,Z7679,(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1238,Z5181,Z1238,Z1238⟩,⟨(R u101 Z2307 101),(R Z6140 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),Z7171,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4316,Z7835,Z671⟩,⟨(R u91 Z1430 91),Z5400,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,Z6334,Z2449,Z2449⟩,⟨Z3239,Z7282,Z3239,Z3239⟩⟩,⟨⟨(R Z827 u72 72),Z4592,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1655 u94 94),(R Z5583 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,(R Z6572 u104 104),Z2647,Z2647⟩,⟨Z3413,(R Z7391 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1029 68),Z5070,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1999 101),Z5750,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),(R Z7065 u77 77),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3649,Z7507,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7522 u98 98),(R u1 Z5 1)⟩,⟨(R u68 Z1035 68),Z5077,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u57 Z2070 57),(R Z5758 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2839,(R Z7072 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7686,(R u65 Z434 65)⟩,⟨(R Z1250 u72 72),Z5190,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨Z2998,(R (R Z7178 u77 77) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z678,Z4344,Z7841,Z678⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5412 u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u44 Z2454 44),Z6345,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3257,Z7288,Z3257,Z3257⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4616,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5599,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6590,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3437,(R Z7397 u77 77),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R Z7543 u104 104),(R u1 Z43 1)⟩,⟨Z1108,Z5113,Z1108,Z1108⟩,⟨Z2150,(R Z5798 u56 56),Z2150,Z2150⟩,⟨Z2892,Z7092,Z2892,Z2892⟩⟩,⟨⟨Z498,Z4112,(R Z7756 u98 98),Z498⟩,⟨Z1347,Z5296,Z1347,Z1347⟩,⟨Z2374,Z6218,Z2374,Z2374⟩,⟨Z3100,Z7200,Z3100,Z3100⟩⟩,⟨⟨Z735,Z4424,Z735,Z735⟩,⟨(R u30 Z1515 30),Z5447,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2532 121),Z6388,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3288 u56 56),(R Z7308 u77 77),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z911,(R Z4679 u56 56),Z911,Z911⟩,⟨Z1801,Z5656,Z1801,Z1801⟩,⟨Z2687,(R Z6626 u104 104),Z2687,Z2687⟩,⟨Z3495,Z7430,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3789,Z7566,(R u68 Z177 68)⟩,⟨Z1181,(R Z5144 u56 56),Z1181,Z1181⟩,⟨(R Z2219 u108 108),Z5841,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),(R Z7133 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4180,(R Z7775 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z5350,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R Z6258 u77 77),Z2404,Z2404⟩,⟨(R u121 Z3149 121),Z7235,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z775,Z4488,Z775,Z775⟩,⟨(R u27 Z1571 27),Z5493,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,Z6476,Z2580,Z2580⟩,⟨Z3307,(R Z7340 u77 77),Z3307,Z3307⟩⟩,⟨⟨(R u27 Z954 27),Z4939,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R Z5689 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6690,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3545,Z7458,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3833,(R Z7662 u104 104),(R Z326 u5 5)⟩,⟨(R u8 Z1209 8),Z5169,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6106 u77 77),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2950 57),Z7158,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4268,(R Z7809 u104 104),(R u68 Z605 68)⟩,⟨(R u27 Z1403 27),Z5382,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,Z6302,Z2437,Z2437⟩,⟨Z3205,Z7264,Z3205,Z3205⟩⟩,⟨⟨Z806,Z4548,Z806,Z806⟩,⟨Z1626,Z5540,Z1626,Z1626⟩,⟨Z2623,(R Z6550 u98 98),Z2623,Z2623⟩,⟨Z3337,(R (R Z7373 u77 77) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z1011,Z5039,Z1011,Z1011⟩,⟨(R u37 Z1962 37),Z5732,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2792,Z7051,Z2792,Z2792⟩,⟨Z3619,Z7481,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R Z7527 u98 98),(R u1 Z11 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5082,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2100 121),(R Z5773 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2850,Z7077,Z2850,Z2850⟩⟩,⟨⟨Z475,Z3885,(R Z7737 u98 98),Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5214,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2342,(R Z6170 u77 77),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7184 u77 77),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4360,Z7846,(R u30 Z687 30)⟩,⟨(R u30 Z1502 30),Z5418,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2471,Z6354,Z2471,Z2471⟩,⟨Z3262,Z7292,Z3262,Z3262⟩⟩,⟨⟨(R Z878 u85 85),(R Z4636 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5608 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2675,(R Z6607 u104 104),Z2675,Z2675⟩,⟨Z3446,(R Z7403 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3752,Z7553,(R u1 Z101 1)⟩,⟨Z1134,(R Z5123 u56 56),Z1134,Z1134⟩,⟨(R Z2166 u108 108),Z5805,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2900,Z7109,Z2900,Z2900⟩⟩,⟨⟨(R Z507 u66 66),Z4128,(R Z7760 u98 98),(R Z507 u66 66)⟩,⟨(R Z1356 u94 94),Z5321,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2379,Z6224,Z2379,Z2379⟩,⟨Z3105,Z7209,Z3105,Z3105⟩⟩,⟨⟨Z749,Z4440,Z749,Z749⟩,⟨(R u30 Z1520 30),Z5452,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2551,Z6396,Z2551,Z2551⟩,⟨Z3295,(R Z7314 u77 77),Z3295,Z3295⟩⟩,⟨⟨Z920,(R Z4696 u56 56),Z920,Z920⟩,⟨Z1817,Z5673,Z1817,Z1817⟩,⟨Z2691,Z6658,Z2691,Z2691⟩,⟨Z3509,(R Z7444 u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3799,(R Z7647 u98 98),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1193,(R Z5150 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2224 44),(R Z5848 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2938 121),(R Z7137 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4200,Z7786,(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z5358,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R Z6272 u77 77),Z2415,Z2415⟩,⟨Z3172,(R (R Z7249 u98 98) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z782 8),Z4504,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1585 91),(R Z5504 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2589,Z6484,Z2589,Z2589⟩,⟨Z3311,(R (R (R Z7354 u77 77) u98 98) u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z970 91),Z4991,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),(R Z5694 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),Z6706,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3572,(R Z7463 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3840,(R Z7666 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1223 u56 56),(R Z5174 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2287 37),Z6112,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),Z7162,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z628,Z4288,(R Z7813 u104 104),Z628⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),(R Z6312 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3209 u94 94),(R Z7269 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z813,(R Z4564 u36 36),Z813,Z813⟩,⟨Z1642,(R Z5555 u56 56),Z1642,Z1642⟩,⟨Z2632,(R Z6558 u98 98),Z2632,Z2632⟩,⟨Z3384,(R Z7383 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R Z1015 u4 4),Z5057,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2801,(R Z7056 u77 77),Z2801,Z2801⟩,⟨Z3635,Z7486,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3725,(R Z7531 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨Z2112,(R Z5782 u36 36),Z2112,Z2112⟩,⟨Z2855,Z7081,Z2855,Z2855⟩⟩,⟨⟨Z483,Z4068,(R (R Z7742 u98 98) u104 104),Z483⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5249,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),(R Z6194 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7190,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u70 Z712 70),Z4380,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u30 Z1506 30),Z5429,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6368,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3268,(R Z7298 u77 77),Z3268,Z3268⟩⟩,⟨⟨Z898,Z4652,Z898,Z898⟩,⟨(R Z1737 u38 38),(R Z5621 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2679,(R Z6614 u104 104),Z2679,Z2679⟩,⟨Z3463,Z7408,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,Z7557,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1148,Z5129,Z1148,Z1148⟩,⟨Z2170,Z5814,Z2170,Z2170⟩,⟨(R Z2909 u104 104),Z7114,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z512,Z4148,(R Z7764 u98 98),Z512⟩,⟨(R u27 Z1371 27),Z5332,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2385,(R Z6235 u77 77),Z2385,Z2385⟩,⟨(R u57 Z3117 57),Z7213,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z759,(R Z4456 u56 56),Z759,Z759⟩,⟨Z1553,(R Z5468 u36 36),Z1553,Z1553⟩,⟨Z2557,(R Z6456 u98 98),Z2557,Z2557⟩,⟨Z3299,(R Z7318 u77 77),Z3299,Z3299⟩⟩,⟨⟨(R Z930 u66 66),(R Z4712 u56 56),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1879 37),Z5677,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2698,Z6666,Z2698,Z2698⟩,⟨Z3515,(R Z7449 u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3814,(R Z7651 u98 98),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1197 u85 85),(R Z5156 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2230 44),Z5852,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2942 121),Z7143,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,(R Z4216 u36 36),Z7794,Z565⟩,⟨(R u91 Z1393 91),Z5364,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R Z6276 u77 77),Z2429,Z2429⟩,⟨Z3179,(R Z7254 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R u8 Z788 8),Z4520,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1592 91),Z5519,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2593 u98 98),(R Z6536 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3315,(R (R Z7359 u77 77) u98 98),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z979 91),(R Z5020 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5703 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2771,Z7041,Z2771,Z2771⟩,⟨Z3579,(R Z7467 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3860,Z7676,(R u8 Z362 8)⟩,⟨Z1232,Z5178,Z1232,Z1232⟩,⟨(R u37 Z2296 37),(R Z6130 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2975 121),Z7167,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4304,(R Z7817 u104 104),(R Z642 u5 5)⟩,⟨(R u91 Z1427 91),Z5394,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2446 44),(R Z6320 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3232,Z7279,Z3232,Z3232⟩⟩,⟨⟨Z822,(R Z4580 u36 36),Z822,Z822⟩,⟨Z1652,Z5575,Z1652,Z1652⟩,⟨Z2644,(R Z6566 u98 98),Z2644,Z2644⟩,⟨Z3397,(R Z7388 u77 77),Z3397,Z3397⟩⟩,⟨⟨(R u68 Z1025 68),Z5065,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1996 101),Z5745,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,(R Z7062 u77 77),Z2806,Z2806⟩,⟨Z3644,Z7503,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,Z7537,(R u65 Z31 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5106,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u44 Z2130 44),(R Z5787 u36 36),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2886,(R Z7087 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z488,Z4092,(R (R Z7746 u98 98) u104 104),Z488⟩,⟨(R u30 Z1318 30),Z5278,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2359,(R Z6202 u104 104),Z2359,Z2359⟩,⟨Z3074,Z7196,Z3074,Z3074⟩⟩,⟨⟨Z726,Z4404,Z726,Z726⟩,⟨(R u30 Z1510 30),Z5437,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2516 121),Z6380,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,(R Z7303 u77 77),Z3276,Z3276⟩⟩,⟨⟨Z906,Z4664,Z906,Z906⟩,⟨(R Z1787 u36 36),Z5636,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2683,(R Z6619 u104 104),Z2683,Z2683⟩,⟨Z3475,Z7425,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,Z7562,(R u65 Z127 65)⟩,⟨(R u21 Z1162 21),Z5136,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2181,Z5820,Z2181,Z2181⟩,⟨(R u121 Z2930 121),(R Z7128 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z529 27),Z4164,(R Z7770 u104 104),(R u27 Z529 27)⟩,⟨(R u91 Z1380 91),Z5340,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2394,(R Z6246 u77 77),Z2394,Z2394⟩,⟨(R u121 Z3137 121),(R Z7230 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z771 u77 77),Z4472,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1564 27),Z5481,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,(R Z6464 u104 104),Z2563,Z2563⟩,⟨Z3303,(R (R Z7335 u77 77) u104 104),Z3303,Z3303⟩⟩,⟨⟨(R Z935 u66 66),Z4728,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1885 37),(R Z5683 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6674,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3522,(R Z7453 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3823,Z7656,(R u8 Z306 8)⟩,⟨Z1201,Z5162,Z1201,Z1201⟩,⟨(R u44 Z2239 44),(R Z5865 u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2946,(R Z7148 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z593 68),Z4248,(R Z7805 u104 104),(R u68 Z593 68)⟩,⟨(R u27 Z1398 27),Z5370,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,Z6294,Z2433,Z2433⟩,⟨Z3195,Z7259,Z3195,Z3195⟩⟩,⟨⟨(R u8 Z795 8),Z4532,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1606,Z5529,Z1606,Z1606⟩,⟨Z2606,(R Z6545 u98 98),Z2606,Z2606⟩,⟨Z3323,(R Z7365 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z989,Z5027,Z989,Z989⟩,⟨Z1958,Z5719,Z1958,Z1958⟩,⟨(R Z2778 u38 38),Z7047,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3603,Z7477,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z406,Z3866,Z7680,Z406⟩,⟨Z1240,Z5184,Z1240,Z1240⟩,⟨(R u101 Z2310 101),Z6146,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),Z7172,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z672,Z4320,Z7836,Z672⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2450,Z6336,Z2450,Z2450⟩,⟨Z3245,Z7283,Z3245,Z3245⟩⟩,⟨⟨(R Z828 u72 72),Z4596,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1656 u94 94),Z5587,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2649,Z6578,Z2649,Z2649⟩,⟨Z3415,(R Z7392 u77 77),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z1031 68),Z5072,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z2000 101),(R Z5753 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),(R Z7066 u77 77),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3661,Z7508,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R (R Z7523 u98 98) u104 104),(R u1 Z6 1)⟩,⟨Z1037,(R Z5078 u36 36),Z1037,Z1037⟩,⟨(R u57 Z2076 57),(R Z5759 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2841,Z7073,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R (R Z7733 u98 98) u104 104),(R u65 Z441 65)⟩,⟨(R Z1252 u72 72),Z5191,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2332,Z6166,Z2332,Z2332⟩,⟨Z2999,(R (R Z7180 u77 77) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u30 Z681 30),Z4348,Z7842,(R u30 Z681 30)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5413 u56 56),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2459,Z6347,Z2459,Z2459⟩,⟨Z3258,Z7289,Z3258,Z3258⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4620,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5601,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6592,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3441,Z7399,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R Z7544 u104 104),(R u1 Z44 1)⟩,⟨(R u30 Z1110 30),Z5115,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2162,Z5799,Z2162,Z2162⟩,⟨Z2894,Z7093,Z2894,Z2894⟩⟩,⟨⟨Z501,Z4116,(R Z7757 u98 98),Z501⟩,⟨Z1353,(R Z5303 u56 56),Z1353,Z1353⟩,⟨Z2376,Z6221,Z2376,Z2376⟩,⟨(R Z3101 u108 108),Z7203,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z738,Z4428,Z738,Z738⟩,⟨(R u30 Z1516 30),Z5448,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2541,Z6390,Z2541,Z2541⟩,⟨Z3291,(R (R Z7310 u77 77) u98 98),Z3291,Z3291⟩⟩,⟨⟨Z914,(R Z4680 u56 56),Z914,Z914⟩,⟨Z1813,Z5660,Z1813,Z1813⟩,⟨Z2688,(R Z6628 u104 104),Z2688,Z2688⟩,⟨Z3496,Z7431,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3792,(R Z7643 u98 98),(R u68 Z187 68)⟩,⟨Z1182,Z5145,Z1182,Z1182⟩,⟨(R Z2220 u108 108),(R Z5843 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),(R Z7134 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4184,Z7782,(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z5352,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R (R Z6262 u77 77) u104 104),Z2406,Z2406⟩,⟨Z3155,Z7236,Z3155,Z3155⟩⟩,⟨⟨(R Z776 u77 77),Z4492,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1572 27),Z5494,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,Z6478,Z2582,Z2582⟩,⟨Z3308,(R Z7341 u77 77),Z3308,Z3308⟩⟩,⟨⟨Z959,Z4940,Z959,Z959⟩,⟨(R u101 Z1892 101),Z5690,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z6692,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3546,Z7459,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z345,Z3835,(R Z7663 u104 104),Z345⟩,⟨(R u8 Z1213 8),Z5170,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2276,Z6109,Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7159,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4272,(R Z7810 u104 104),(R u68 Z608 68)⟩,⟨(R u27 Z1404 27),Z5383,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z6303,Z2438,Z2438⟩,⟨(R Z3206 u94 94),(R Z7266 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z807,Z4552,Z807,Z807⟩,⟨Z1631,(R Z5542 u36 36),Z1631,Z1631⟩,⟨Z2626,(R Z6552 u98 98),Z2626,Z2626⟩,⟨Z3339,(R (R Z7374 u77 77) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z1012 u4 4),(R Z5043 u56 56),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1969 37),(R Z5734 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2794,Z7052,Z2794,Z2794⟩,⟨Z3620,Z7483,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R Z7528 u98 98),(R u1 Z15 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5083,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R (R Z5775 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2852,Z7078,Z2852,Z2852⟩⟩,⟨⟨Z480,Z3887,(R Z7738 u98 98),Z480⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5215,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,(R Z6171 u77 77),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7185 u77 77),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4364,Z7849,(R u30 Z690 30)⟩,⟨(R u30 Z1503 30),Z5422,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2477,(R Z6362 u98 98),Z2477,Z2477⟩,⟨Z3264,(R Z7293 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5611 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2676,(R Z6608 u104 104),Z2676,Z2676⟩,⟨Z3447,Z7405,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3753,Z7554,(R u1 Z104 1)⟩,⟨(R u70 Z1137 70),Z5125,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5809,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2903,(R Z7110 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z509 u66 66),Z4132,(R Z7761 u98 98),(R Z509 u66 66)⟩,⟨Z1357,Z5322,Z1357,Z1357⟩,⟨Z2380,Z6226,Z2380,Z2380⟩,⟨(R u57 Z3106 57),Z7210,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z755,Z4444,Z755,Z755⟩,⟨(R u30 Z1521 30),Z5458,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2552,Z6398,Z2552,Z2552⟩,⟨Z3296,(R Z7315 u77 77),Z3296,Z3296⟩⟩,⟨⟨Z922,Z4700,Z922,Z922⟩,⟨(R u68 Z1854 68),Z5674,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,Z6660,Z2692,Z2692⟩,⟨Z3510,(R (R Z7445 u98 98) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3810,(R Z7648 u98 98),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1194,(R Z5151 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2226 44),(R Z5849 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2939 121),Z7139,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4204,Z7787,(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R Z5359 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,(R Z6273 u77 77),Z2418,Z2418⟩,⟨(R u30 Z3173 30),(R Z7251 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z783,Z4508,Z783,Z783⟩,⟨(R u91 Z1586 91),Z5506,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2590 u98 98),Z6486,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3312,(R (R Z7356 u77 77) u98 98),Z3312,Z3312⟩⟩,⟨⟨(R u91 Z971 91),(R Z4998 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z5696,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),(R Z7037 u77 77),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3574,(R Z7464 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3841,Z7673,(R (R Z350 u69 69) u72 72)⟩,⟨Z1228,Z5175,Z1228,Z1228⟩,⟨(R u37 Z2290 37),Z6114,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2956 57),Z7163,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,Z4292,(R Z7814 u104 104),Z637⟩,⟨(R u91 Z1424 91),Z5390,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2442 44),(R Z6317 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3210 u94 94),(R Z7270 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z815,(R Z4568 u36 36),Z815,Z815⟩,⟨Z1649,Z5556,Z1649,Z1649⟩,⟨Z2639,(R Z6560 u98 98),Z2639,Z2639⟩,⟨Z3385,(R Z7384 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1018 68),Z5061,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1973 37),(R Z5739 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2802,(R (R Z7058 u77 77) u98 98),Z2802,Z2802⟩,⟨Z3637,Z7487,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,Z7533,(R u65 Z25 65)⟩,⟨(R u21 Z1096 21),Z5095,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2117,(R (R Z5783 u36 36) u56 56),Z2117,Z2117⟩,⟨Z2856,Z7083,Z2856,Z2856⟩⟩,⟨⟨Z484,Z4080,(R (R Z7743 u98 98) u104 104),Z484⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5251,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2354 u38 38),(R Z6196 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7192 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4384 u36 36),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u30 Z1507 30),Z5430,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6370 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3270,(R (R Z7299 u77 77) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z901,Z4656,Z901,Z901⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨Z2680,(R Z6616 u104 104),Z2680,Z2680⟩,⟨Z3469,Z7409,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,Z7558,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1151 21),Z5131,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2172 44),Z5816,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2910 u104 104),Z7115,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4152 u36 36),(R Z7765 u98 98),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z5334,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R Z6236 u77 77),Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7214,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z760,Z4460,Z760,Z760⟩,⟨(R u27 Z1554 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,Z6458,Z2558,Z2558⟩,⟨Z3300,(R Z7319 u77 77),Z3300,Z3300⟩⟩,⟨⟨(R Z932 u66 66),(R Z4716 u56 56),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1880 37),Z5678,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2699,Z6668,Z2699,Z2699⟩,⟨Z3517,(R Z7450 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3816,(R Z7652 u104 104),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R Z1198 u85 85),Z5158,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2233 44),(R Z5853 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2943 121),Z7144,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4228,Z7795,(R u44 Z578 44)⟩,⟨Z1394,Z5366,Z1394,Z1394⟩,⟨Z2430,(R Z6282 u77 77),Z2430,Z2430⟩,⟨Z3186,(R Z7255 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u8 Z791 8),Z4524,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1596 91),Z5524,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z6537 u98 98) u104 104),Z2594,Z2594⟩,⟨Z3316,(R (R Z7360 u77 77) u98 98),Z3316,Z3316⟩⟩,⟨⟨(R u91 Z980 91),Z5021,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1939 101),(R Z5704 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7043 u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3598,Z7474,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3861,Z7677,(R u8 Z363 8)⟩,⟨Z1234,(R Z5179 u56 56),Z1234,Z1234⟩,⟨Z2299,Z6134,Z2299,Z2299⟩,⟨(R u121 Z2976 121),Z7168,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4308,Z7833,(R Z643 u5 5)⟩,⟨(R u91 Z1428 91),Z5397,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2447 44),Z6325,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3233,Z7280,Z3233,Z3233⟩⟩,⟨⟨(R Z824 u72 72),(R Z4584 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1653 u94 94),(R Z5577 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2645,(R Z6568 u98 98),Z2645,Z2645⟩,⟨Z3403,(R Z7389 u77 77),Z3403,Z3403⟩⟩,⟨⟨(R u68 Z1027 68),Z5066,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1997 101),(R Z5748 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2817,(R Z7063 u77 77),Z2817,Z2817⟩,⟨Z3645,(R Z7504 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3742,(R Z7540 u104 104),(R u65 Z32 65)⟩,⟨(R u21 Z1102 21),Z5108,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2132 44),(R Z5788 u36 36),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2887,Z7089,Z2887,Z2887⟩⟩,⟨⟨Z491,Z4096,(R (R Z7747 u98 98) u104 104),Z491⟩,⟨(R u30 Z1324 30),(R Z5281 u56 56),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2367,(R Z6203 u104 104),Z2367,Z2367⟩,⟨Z3089,Z7197,Z3089,Z3089⟩⟩,⟨⟨Z728,(R Z4408 u56 56),Z728,Z728⟩,⟨(R u30 Z1511 30),(R Z5439 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2523 121),Z6382,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3277,(R Z7304 u77 77),Z3277,Z3277⟩⟩,⟨⟨Z908,Z4668,Z908,Z908⟩,⟨(R Z1788 u36 36),(R Z5639 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,(R Z6620 u104 104),Z2684,Z2684⟩,⟨Z3488,(R Z7426 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,Z7563,(R u65 Z130 65)⟩,⟨(R u21 Z1164 21),Z5139,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2207,Z5821,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4168,(R Z7771 u104 104),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z5341,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2398,(R Z6248 u77 77),Z2398,Z2398⟩,⟨(R u121 Z3138 121),Z7232,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z772 u77 77),(R Z4476 u36 36),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1565 27),Z5487,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2565,Z6470,Z2565,Z2565⟩,⟨Z3304,(R Z7337 u77 77),Z3304,Z3304⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5684,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2714 37),Z6680,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3524,Z7455,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3824,Z7657,(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),Z5163,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2242 44),(R Z5869 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),(R Z7149 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4256,(R Z7806 u104 104),(R u68 Z596 68)⟩,⟨(R u27 Z1399 27),Z5371,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,Z6295,Z2434,Z2434⟩,⟨Z3196,Z7260,Z3196,Z3196⟩⟩,⟨⟨(R u8 Z797 8),Z4536,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1620 30),Z5530,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2616,(R Z6546 u98 98),Z2616,Z2616⟩,⟨Z3325,(R Z7369 u77 77),Z3325,Z3325⟩⟩,⟨⟨Z990,Z5029,Z990,Z990⟩,⟨(R u37 Z1959 37),(R Z5721 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7048,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3604,Z7478,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3868,Z7682,(R u1 Z411 1)⟩,⟨Z1242,(R Z5187 u56 56),Z1242,Z1242⟩,⟨(R u101 Z2313 101),Z6148,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),(R Z7173 u77 77),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4324,Z7837,(R u30 Z674 30)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z5404 u56 56),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2451,Z6338,Z2451,Z2451⟩,⟨Z3246,Z7284,Z3246,Z3246⟩⟩,⟨⟨(R Z829 u72 72),Z4600,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,Z5589,Z1657,Z1657⟩,⟨Z2651,Z6580,Z2651,Z2651⟩,⟨Z3417,(R Z7394 u77 77),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1032 68),Z5074,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u8 Z2020 8),(R Z5754 u36 36),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2833,(R Z7067 u77 77),Z2833,Z2833⟩,⟨Z3663,Z7509,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R Z7525 u98 98),(R u1 Z9 1)⟩,⟨(R u21 Z1044 21),Z5079,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2080 57),(R Z5760 u36 36),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2845,(R Z7074 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z455 u77 77),Z3882,(R Z7735 u98 98),(R Z455 u77 77)⟩,⟨(R Z1253 u72 72),Z5206,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2335,Z6168,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7182 u77 77),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4352,Z7843,(R u30 Z683 30)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5415,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2464,Z6348,Z2464,Z2464⟩,⟨Z3259,Z7290,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z859 65),Z4624,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5602,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6605 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3443,(R Z7401 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,(R Z7545 u104 104),(R u1 Z45 1)⟩,⟨(R u30 Z1113 30),Z5116,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5800,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2896,Z7094,Z2896,Z2896⟩⟩,⟨⟨Z504,Z4120,(R Z7758 u98 98),Z504⟩,⟨(R Z1354 u94 94),Z5310,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2377,Z6222,Z2377,Z2377⟩,⟨(R Z3102 u108 108),(R Z7205 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z739,(R Z4432 u36 36),Z739,Z739⟩,⟨(R u30 Z1518 30),(R Z5450 u56 56),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2542,Z6392,Z2542,Z2542⟩,⟨Z3292,(R Z7311 u77 77),Z3292,Z3292⟩⟩,⟨⟨Z916,Z4684,Z916,Z916⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨Z2689,Z6654,Z2689,Z2689⟩,⟨Z3501,Z7432,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3793,(R (R Z7644 u98 98) u104 104),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨(R Z2221 u108 108),Z5845,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),(R Z7135 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4188,Z7784,(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z5354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,(R (R Z6264 u77 77) u104 104),Z2412,Z2412⟩,⟨Z3158,Z7237,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4496,Z777,Z777⟩,⟨(R u91 Z1580 91),Z5496,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z6480,Z2585,Z2585⟩,⟨Z3309,(R Z7342 u77 77),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z964 91),Z4967,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1894 101),Z5691,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),Z6702,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3563,Z7460,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3837,(R Z7664 u104 104),(R (R Z347 u69 69) u72 72)⟩,⟨(R u8 Z1215 8),Z5171,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2278 37),Z6110,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z7160,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4276 u36 36),(R Z7811 u104 104),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),Z5384,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z6304,Z2439,Z2439⟩,⟨(R Z3207 u94 94),(R Z7267 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z809,(R Z4556 u36 36),Z809,Z809⟩,⟨Z1640,(R Z5550 u36 36),Z1640,Z1640⟩,⟨Z2627,(R Z6554 u98 98),Z2627,Z2627⟩,⟨Z3341,(R (R Z7375 u77 77) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z1013 u4 4),(R Z5047 u56 56),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1970 37),Z5735,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2797,(R Z7053 u77 77),Z2797,Z2797⟩,⟨Z3632,Z7484,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3694,(R Z7529 u98 98),(R u1 Z16 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5085,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z5778 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2853,Z7079,Z2853,Z2853⟩⟩,⟨⟨Z481,Z4052,(R Z7739 u98 98),Z481⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5221,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),Z6178,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7186 u77 77),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u70 Z708 70),Z4372,Z7850,(R u70 Z708 70)⟩,⟨(R u30 Z1504 30),Z5425,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6364 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3265,(R Z7295 u77 77),Z3265,Z3265⟩⟩,⟨⟨Z894,Z4644,Z894,Z894⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5616 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2677,(R Z6610 u104 104),Z2677,Z2677⟩,⟨Z3449,Z7406,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3754,Z7555,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u70 Z1140 70),Z5127,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2168 u98 98),(R Z5811 u56 56),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2907,Z7112,Z2907,Z2907⟩⟩,⟨⟨(R Z510 u66 66),Z4136,(R Z7762 u98 98),(R Z510 u66 66)⟩,⟨(R Z1358 u94 94),Z5329,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2381,(R Z6233 u77 77),Z2381,Z2381⟩,⟨(R u57 Z3110 57),Z7211,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z757,Z4448,Z757,Z757⟩,⟨(R u30 Z1524 30),(R Z5460 u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2553,Z6400,Z2553,Z2553⟩,⟨Z3297,(R Z7316 u77 77),Z3297,Z3297⟩⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5675,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2693,Z6662,Z2693,Z2693⟩,⟨Z3512,(R Z7447 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3811,(R Z7649 u98 98),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1195 u85 85),(R Z5154 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2227 44),Z5850,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2940 121),Z7140,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4208,Z7788,(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z5360,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,(R Z6274 u77 77),Z2421,Z2421⟩,⟨(R u30 Z3174 30),(R Z7252 u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u8 Z785 8),Z4512,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1590 91),(R Z5511 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2591 u98 98),Z6490,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3313,(R (R Z7357 u77 77) u98 98),Z3313,Z3313⟩⟩,⟨⟨(R u91 Z973 91),(R Z5008 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z5700,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,Z7038,Z2753,Z2753⟩,⟨Z3575,(R Z7465 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3854,Z7674,(R Z352 u69 69)⟩,⟨Z1229,Z5176,Z1229,Z1229⟩,⟨(R u37 Z2291 37),Z6121,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),Z7164,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4296,(R Z7815 u104 104),(R Z639 u5 5)⟩,⟨(R u91 Z1425 91),Z5391,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,(R Z6318 u104 104),Z2443,Z2443⟩,⟨Z3211,(R Z7271 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z816,(R Z4572 u36 36),Z816,Z816⟩,⟨Z1650,Z5557,Z1650,Z1650⟩,⟨Z2641,(R Z6562 u98 98),Z2641,Z2641⟩,⟨Z3392,(R Z7385 u77 77),Z3392,Z3392⟩⟩,⟨⟨(R u68 Z1021 68),(R Z5063 u36 36),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1974 37),Z5741,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2803,(R Z7059 u77 77),Z2803,Z2803⟩,⟨Z3639,Z7488,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,Z7534,(R u65 Z26 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5096,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u44 Z2119 44),(R (R Z5784 u36 36) u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2857,(R Z7085 u98 98),Z2857,Z2857⟩⟩,⟨⟨Z485,(R Z4084 u36 36),(R (R Z7744 u98 98) u104 104),Z485⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5266,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),Z6198,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3052,Z7193,Z3052,Z3052⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4392,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u30 Z1508 30),Z5431,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u57 Z2490 57),(R Z6372 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,(R Z7301 u77 77),Z3271,Z3271⟩⟩,⟨⟨Z904,(R Z4659 u56 56),Z904,Z904⟩,⟨Z1782,Z5625,Z1782,Z1782⟩,⟨Z2681,(R Z6617 u104 104),Z2681,Z2681⟩,⟨Z3470,Z7410,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3775,Z7559,(R u65 Z125 65)⟩,⟨(R u21 Z1152 21),Z5132,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2175 44),Z5817,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2911 u104 104),Z7116,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),Z4156,(R Z7766 u98 98),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z5335,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R Z6238 u77 77),Z2389,Z2389⟩,⟨(R u121 Z3132 121),(R Z7228 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,Z4464,Z768,Z768⟩,⟨(R u27 Z1558 27),Z5475,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3301,(R (R Z7333 u77 77) u98 98),Z3301,Z3301⟩⟩,⟨⟨(R Z933 u66 66),(R Z4720 u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1882 37),Z5679,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2700,Z6670,Z2700,Z2700⟩,⟨Z3519,(R Z7451 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3817,Z7654,(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1199,Z5159,Z1199,Z1199⟩,⟨(R u44 Z2235 44),(R Z5857 u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2944 121),(R Z7146 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4236,(R Z7803 u104 104),(R Z586 u4 4)⟩,⟨(R u27 Z1396 27),Z5367,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,(R Z6284 u77 77),Z2431,Z2431⟩,⟨Z3187,(R Z7256 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u8 Z792 8),Z4527,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1597 91),Z5525,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,(R (R Z6538 u98 98) u104 104),Z2600,Z2600⟩,⟨Z3317,(R (R Z7361 u77 77) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z982 91),Z5022,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5705,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7044,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3601,Z7475,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3862,Z7678,(R u8 Z373 8)⟩,⟨Z1236,Z5180,Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R Z6138 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),Z7170,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4312,Z7834,(R Z644 u5 5)⟩,⟨(R u91 Z1429 91),(R Z5399 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2448 44),Z6328,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3234,Z7281,Z3234,Z3234⟩⟩,⟨⟨(R Z825 u72 72),(R Z4588 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1654 u94 94),(R Z5582 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2646,(R Z6570 u104 104),Z2646,Z2646⟩,⟨Z3412,(R Z7390 u77 77),Z3412,Z3412⟩⟩,⟨⟨Z1028,Z5067,Z1028,Z1028⟩,⟨(R u101 Z1998 101),(R Z5749 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,(R Z7064 u77 77),Z2824,Z2824⟩,⟨Z3647,Z7506,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3743,(R Z7541 u104 104),(R u65 Z33 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5109,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u44 Z2133 44),Z5789,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2889,Z7090,Z2889,Z2889⟩⟩,⟨⟨Z492,Z4100,(R Z7754 u98 98),Z492⟩,⟨(R u30 Z1325 30),Z5283,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2368,(R Z6204 u104 104),Z2368,Z2368⟩,⟨Z3096,Z7198,Z3096,Z3096⟩⟩,⟨⟨Z732,Z4412,Z732,Z732⟩,⟨(R u30 Z1512 30),Z5441,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2525 121),Z6384,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3280,(R Z7305 u77 77),Z3280,Z3280⟩⟩,⟨⟨Z909,Z4672,Z909,Z909⟩,⟨Z1799,Z5641,Z1799,Z1799⟩,⟨Z2685,(R Z6622 u104 104),Z2685,Z2685⟩,⟨Z3491,Z7428,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3786,Z7564,(R u68 Z175 68)⟩,⟨Z1173,Z5140,Z1173,Z1173⟩,⟨Z2214,Z5822,Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R Z7131 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4172,(R Z7773 u104 104),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z5345,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R (R Z6254 u77 77) u98 98),Z2401,Z2401⟩,⟨(R u121 Z3143 121),Z7233,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4480,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1566 27),(R Z5490 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,Z6472,Z2568,Z2568⟩,⟨Z3305,(R Z7338 u77 77),Z3305,Z3305⟩⟩,⟨⟨(R u27 Z941 27),Z4910,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),Z5687,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6682,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3525,Z7456,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3825,Z7658,(R u8 Z309 8)⟩,⟨Z1206,Z5164,Z1206,Z1206⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5914 u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2948 57),(R Z7150 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4260,(R Z7807 u104 104),(R u68 Z602 68)⟩,⟨(R u27 Z1401 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z6296,Z2435,Z2435⟩,⟨Z3198,Z7262,Z3198,Z3198⟩⟩,⟨⟨Z800,(R Z4540 u56 56),Z800,Z800⟩,⟨(R u30 Z1621 30),Z5534,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2618,(R Z6547 u98 98),Z2618,Z2618⟩,⟨Z3326,(R (R Z7371 u77 77) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z1002,Z5033,Z1002,Z1002⟩,⟨(R u37 Z1960 37),Z5723,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,Z7049,Z2788,Z2788⟩,⟨Z3613,Z7479,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3875,Z7683,(R u1 Z424 1)⟩,⟨Z1245,(R Z5188 u56 56),Z1245,Z1245⟩,⟨(R Z2325 u77 77),Z6154,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2981 121),(R Z7174 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,Z4328,Z7839,Z675⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5408 u56 56),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u44 Z2452 44),Z6340,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3247,Z7285,Z3247,Z3247⟩⟩,⟨⟨Z830,(R Z4608 u56 56),Z830,Z830⟩,⟨(R Z1658 u94 94),Z5591,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2656,Z6582,Z2656,Z2656⟩,⟨Z3418,(R Z7395 u77 77),Z3418,Z3418⟩⟩,⟨⟨Z1033,Z5075,Z1033,Z1033⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5755 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2836,Z7068,Z2836,Z2836⟩,⟨Z3665,Z7510,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36734 ok36734)
