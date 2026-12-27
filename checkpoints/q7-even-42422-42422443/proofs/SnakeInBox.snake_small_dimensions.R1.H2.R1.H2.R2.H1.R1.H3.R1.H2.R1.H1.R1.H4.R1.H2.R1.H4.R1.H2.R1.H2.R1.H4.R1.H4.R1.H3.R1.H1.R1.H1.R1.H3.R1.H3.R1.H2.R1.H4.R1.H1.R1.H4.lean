import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s43842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590881) (lf 8560280156475442823248) (lf 57349)) (node (lf 123705863938201) (lf 1035922481959714860) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570810909) (lf 1080973873812209716) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604255219359170596) (lf 6936669400828223897608) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 110512261243017) (lf 3244315) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 8855193843688383250456) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695665) (lf 9298276029010826690656) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150666052579048063144) (lf 6936696424625011425292) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5838675991) (lf 3342675) (lf 5838675991) (lf 5838675991)) (node (lf 103915460010125) (lf 9298023790048298139676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670280) (lf 1153057303689166860) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175145169) (lf 8707655920994969059354) (lf 16175145169) (lf 16175145169))) (node (node (lf 4093878285) (lf 1035913683047833628) (lf 4093878285) (lf 4093878285)) (node (lf 1515699) (lf 1080973873006903336) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 1044931878560006192) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315284664) (lf 7674692301558441803812) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335443) (lf 141304358969537) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 1080966174814896186) (lf 6644080675) (lf 6644080675)) (node (lf 7084401006900703232156) (lf 8855446067257749012544) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547813) (lf 6493992579054663139336) (lf 16443547813) (lf 16443547813))) (node (node (lf 85771571798148) (lf 3309861) (lf 85771571798148) (lf 85771571798148)) (node (lf 128105521160357) (lf 9298113859841822457880) (lf 128105521160357) (lf 128105521160357)) (node (lf 14228717700) (lf 1112473779482869768) (lf 14228717700) (lf 14228717700)) (node (lf 68727060930605) (lf 7305703363693911605260) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2214797321) (lf 3342687) (lf 2214797321) (lf 2214797321)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 1044933530176258074) (lf 761941) (lf 761941)) (node (lf 2056437) (lf 9445669799132769419290) (lf 2056437) (lf 2056437))) (node (node (lf 990879889489084556) (lf 864774701003046936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543157) (lf 8855464068462118993960) (lf 4362543157) (lf 4362543157)) (node (lf 6510305367) (lf 1153024867290284083) (lf 6510305367) (lf 6510305367)) (node (lf 2072701) (lf 8707908128071660404772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 88255274414894044227608580) (lf 1117009265485086804) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 1135030264822464608) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 7674692286165279014920) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 97317584773257) (lf 3522871) (lf 97317584773257) (lf 97317584773257)) (node (lf 102266259734690) (lf 9297870667660967264284) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035945575462789254) (lf 1112510063367127048) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1135039063399366828) (lf 9445624755439914237964) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97318524526737) (lf 963880282023968798) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120885333) (lf 990890335050367008) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 7305703374689027883040) (lf 8121131061) (lf 8121131061))) (node (node (lf 516127) (lf 963856091828633628) (lf 516127) (lf 516127)) (node (lf 16711622809) (lf 9297969755648862617644) (lf 16711622809) (lf 16711622809)) (node (lf 1056865) (lf 990906275217506384) (lf 1056865) (lf 1056865)) (node (lf 141304224719069) (lf 9445669811227397324848) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1188963496369373188) (lf 3293453) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8412526040113757855876) (lf 1144050654458658936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862534705) (lf 9298276022413756923988) (lf 70922862534705) (lf 70922862534705)) (node (lf 136904835916005) (lf 9445723832432693313544) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 8412490002516081475612) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 806241099718197260) (lf 1794255) (lf 1794255)) (node (lf 70926084186217) (lf 8117288053041151606810) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (node (lf 1532083) (lf 7084360464600666636328) (lf 1532083) (lf 1532083)) (node (lf 745499) (lf 1062947929356861476) (lf 745499) (lf 745499)) (node (lf 1040503) (lf 8117504229121800667168) (lf 1040503) (lf 1040503))) (node (node (lf 10625756950164884652056) (lf 109962438246440) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026805) (lf 8855401020266358947884) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474209) (lf 1153049059969204328) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067259) (lf 8560280145480326545468) (lf 17249067259) (lf 17249067259))))) (node (node (node (node (lf 155655) (lf 70926889394241) (lf 9445777915210640457808) (lf 155655)) (node (lf 106113677861009) (lf 864786795630952494) (lf 106113677861009) (lf 106113677861009)) (node (lf 103916399665309) (lf 9150666023434607001652) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676963) (lf 8559982879317617229832) (lf 15906676963) (lf 15906676963))) (node (node (lf 7379454317793297612932) (lf 3440925) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 8855211858086892765208) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742819) (lf 8560009903114404757516) (lf 7315742819) (lf 7315742819))) (node (node (lf 10671562903) (lf 3277145) (lf 10671562903) (lf 10671562903)) (node (lf 8707709976289488437388) (lf 1117002669220626460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898621072) (lf 1112477079225761818) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16174948529) (lf 8117414153830718210074) (lf 16174948529) (lf 16174948529))) (node (node (lf 85837127663781805736280076) (lf 864783491928686632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2023609) (lf 8265096200508301541416) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 1153019922709741616) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615723) (lf 9445579732637779984420) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 73733) (lf 141304224751809) (lf 73733) (lf 73733)) (node (lf 15235063971) (lf 1026926277821235264) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 9150666030031676768320) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13208400238713586335782) (lf 8117306057544056471560) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 3154370567) (lf 3522863) (lf 3154370567) (lf 3154370567)) (node (lf 128104984289417) (lf 8412724187497681911832) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 806241099449761800) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 8707655913298387664908) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2214797321) (lf 3424615) (lf 2214797321) (lf 2214797321)) (node (lf 35737416622121) (lf 900812295054360606) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 1153057304628690970) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 8707908122574102265882) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853224588) (lf 1008889889079164952) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8120705081) (lf 8855473075661373751336) (lf 8120705081) (lf 8120705081)) (node (lf 8523620383) (lf 936857586157355078) (lf 8523620383) (lf 8523620383)) (node (lf 70926889361469) (lf 8117414165925346115632) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 95119098552453) (lf 1026943870007279712) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 1080990367828803686) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243881) (lf 9445579717244617195528) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 792721505079361672) (lf 3522875) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12483674274) (lf 7822176177757792567324) (lf 12483674274) (lf 12483674274)) (node (lf 13490512009) (lf 1112516660436992008) (lf 13490512009) (lf 13490512009)) (node (lf 17114734799) (lf 9445669791436188024844) (lf 17114734799) (lf 17114734799))) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607889) (lf 8855446048566051340318) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120885273) (lf 1062947929088426016) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 8707655924293503942688) (lf 16980582645) (lf 16980582645))) (node (node (lf 87971601793174) (lf 774706006990356510) (lf 87971601793174) (lf 87971601793174)) (node (lf 94905178124558541550665754) (lf 8265006130714777223212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 1062963868517138483) (lf 8657838113) (lf 8657838113)) (node (lf 139104664527069) (lf 8707908134668730171440) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 84122371432583) (lf 3244303) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745435815) (lf 7895909108658213191704) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288176160) (lf 9298167937122211463254) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789404841) (lf 5903651734897633214476) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3557007379) (lf 3162443) (lf 3557007379) (lf 3557007379)) (node (lf 12684992677) (lf 6862999529118679597084) (lf 12684992677) (lf 12684992677)) (node (lf 1695943) (lf 891789696731340812) (lf 1695943) (lf 1695943)) (node (lf 70926084186161) (lf 6493992588950267789338) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946378253) (lf 3539327) (lf 1946378253) (lf 1946378253)) (node (lf 3825639461) (lf 8855247895680004816936) (lf 3825639461) (lf 3825639461)) (node (lf 14698569883) (lf 1112492473865175088) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 8560280130087163756576) (lf 2023655) (lf 2023655))) (node (node (lf 88521357631641) (lf 1026913083681701928) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504365) (lf 9371954890327439704108) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589652128) (lf 6051162634893771505672) (lf 140752589652128) (lf 140752589652128)) (node (lf 2105473) (lf 9445777904215524180028) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548883) (lf 70926084087873) (lf 9445795936206219739228) (lf 548883)) (node (lf 7084274890716363292816) (lf 963869285968166964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138605) (lf 1080973874214862906) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906709733) (lf 6493974564656153624584) (lf 15906709733) (lf 15906709733))) (node (node (lf 147336437276676) (lf 3277089) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318121824421) (lf 963880281621315608) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 9372063014101892137072) (lf 581699) (lf 581699)) (node (lf 62129722712165) (lf 6936714439023520940044) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 14429642899) (lf 3277149) (lf 14429642899) (lf 14429642899)) (node (lf 1360121175547961382) (lf 8855401011470265925660) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14295916691) (lf 1112492472388780058) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 7674737332057157451802) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914386186381) (lf 1080969471201927232) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564839) (lf 8265105207707556298792) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 936852081955274803) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255266875) (lf 8707755005684329529380) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 303109) (lf 9482770506747171700960) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 1144019868133081152) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643271) (lf 6936768480020026228744) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 18119770142) (lf 3260721) (lf 18119770142) (lf 18119770142)) (node (lf 8560081976655523119240) (lf 9298185917435860516888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027736550504384708614) (lf 846751504722788360) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057823917) (lf 8117414146134136815628) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 828750302635278472) (lf 3211625) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62125695672361) (lf 8264916051025648255006) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839052823) (lf 1112485875721568288) (lf 5839052823) (lf 5839052823)) (node (lf 2056419) (lf 6936714450018637217824) (lf 2056419) (lf 2056419))) (node (node (lf 2214846487) (lf 1134990678645768216) (lf 2214846487) (lf 2214846487)) (node (lf 12416622761) (lf 9372026945722454507560) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145255411742) (lf 1044943977214443590) (lf 1576329145255411742) (lf 1576329145255411742)) (node (lf 114852675792889672658419772) (lf 7674737344151785357360) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 1144037460319125600) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588751483038) (lf 1144046260170244208) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500738601) (lf 8707754990291166740488) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 936845490254913672) (lf 3326269) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 59926672416805) (lf 8486258964412544385052) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 1112518859460280328) (lf 15638077641) (lf 15638077641)) (node (lf 15503843503) (lf 8707908114877520871436) (lf 15503843503) (lf 15503843503))) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855301943827497320592) (lf 7084324435803647606824) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967193) (lf 846775147242684452) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8117414157129253093408) (lf 16980549861) (lf 16980549861))) (node (node (lf 104464276209814) (lf 1008893187614048286) (lf 104464276209814) (lf 104464276209814)) (node (lf 16845873339) (lf 1008916279237279788) (lf 16845873339) (lf 16845873339)) (node (lf 70925010313297) (lf 1153035865829670992) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131228) (lf 8117459208518689669180) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 110511187370119) (lf 3178773) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 900806797093486616) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 9298239994716249522262) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899593) (lf 7305604284502109274124) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5704687645) (lf 3178833) (lf 5704687645) (lf 5704687645)) (node (lf 15906349229) (lf 8855247889082935050268) (lf 15906349229) (lf 15906349229)) (node (lf 22549495889) (lf 936847138179645452) (lf 22549495889) (lf 22549495889)) (node (lf 62129454063665) (lf 8117306067439661121562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51129237069837) (lf 92368640958504) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916265447589) (lf 8855274917277769089064) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057749) (lf 1112497971423395888) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034793) (lf 9445777888822361391136) (lf 8658034793) (lf 8658034793))) (node (node (lf 88521357598865) (lf 1134999474738790440) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860061) (lf 8855446057362144362542) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181492323) (lf 7674476113383164837896) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841345) (lf 8707800060372300988486) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 1135006071808557108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103915996946589) (lf 1008916280579457088) (lf 103915996946589) (lf 103915996946589)) (node (lf 15638241445) (lf 8117288043145546956808) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 3178789) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402121) (lf 1135017067461705752) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295834757) (lf 806221308240166920) (lf 14295834757) (lf 14295834757)) (node (lf 59930565189677) (lf 8560027917512914272268) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7895918115861830975622) (lf 3211615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702695) (lf 8855464061865049227292) (lf 11879702695) (lf 11879702695)) (node (lf 981902380739747986) (lf 936833392875012122) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132506789224625) (lf 9445624763136495632410) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 121506840682637) (lf 711652313672171544) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023591) (lf 8855446054063609479208) (lf 2023591) (lf 2023591)) (node (lf 1008927827197329564) (lf 990895284127760444) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816731) (lf 8707800041680603316260) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074117765) (lf 9482770504547611443392) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 131954818285680) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 1080981571735781462) (lf 8523341871) (lf 8523341871)) (node (lf 15504007335) (lf 8560081958509419560968) (lf 15504007335) (lf 15504007335))) (node (node (lf 114908697043081) (lf 3359031) (lf 114908697043081) (lf 114908697043081)) (node (lf 11745468579) (lf 6862900449926877265948) (lf 11745468579) (lf 11745468579)) (node (lf 127008023044231) (lf 1112497968739041288) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399366828) (lf 7674737324360576057356) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 828750302635278472) (lf 3195245) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11216124826914795126824) (lf 8855220868584682405918) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135254360342678) (lf 891800695136108576) (lf 135254360342678) (lf 135254360342678)) (node (lf 1859763) (lf 8560027928508030550048) (lf 1859763) (lf 1859763))) (node (node (lf 2080595991) (lf 837755302262030364) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 7822230229749414133804) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 1153030368271532102) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180253) (lf 9445624775231123537968) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 1117024658647875696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 9150548947436481200212) (lf 35738221944865) (lf 35738221944865)) (node (lf 13282160193960349040680) (lf 8707800026287440527368) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 221203) (lf 3522881) (lf 221203) (lf 221203)) (node (lf 33538124849165) (lf 6641602571436743295004) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044949476249747592) (lf 720652909616037900) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131956832059566) (lf 6493974574551758274586) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 483379) (lf 8412490009113151242280) (lf 483379) (lf 483379)) (node (lf 1549304248956256280) (lf 1112503468176310308) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547829) (lf 8117459193125526880288) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293663) (lf 783718703803252776) (lf 53330676293663) (lf 53330676293663)) (node (lf 138001528610971) (lf 8265096202707324796972) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838113) (lf 1062977062656868403) (lf 8657838113) (lf 8657838113)) (node (lf 9335178535360133824700) (lf 8117504244514963456060) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 110511187370117) (lf 3326229) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663461) (lf 6346436649659320827928) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557105825) (lf 8855473106447699329120) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803241) (lf 8707556834106585333772) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182981059645284696068) (lf 3293521) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 130304007577765) (lf 8264979100320919928860) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353737) (lf 1044933529236733964) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952557) (lf 7305703371390492999706) (lf 17248952557) (lf 17248952557))) (node (node (lf 6241394717) (lf 125353990062147) (lf 6241394717) (lf 6241394717)) (node (lf 1098981675520925874) (lf 8855301938875533361192) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441861204) (lf 1112503468981616688) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283577) (lf 8117360116132747804708) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123705863954577) (lf 109962706681900) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221912093) (lf 7896071253637961613364) (lf 35738221912093) (lf 35738221912093)) (node (lf 126459139874978) (lf 9445363544462503018504) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023743073) (lf 9445723866517553774662) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 155653) (lf 70926889590849) (lf 8707854109065387671632) (lf 155653)) (node (lf 106113677893777) (lf 1080958478233501740) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714816837451367415836) (lf 8265105214304626065460) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307766132963) (lf 7305604282303086018568) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 6641602569237720039448) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695649) (lf 9372063005305799114848) (lf 141300197695649) (lf 141300197695649)) (node (lf 8855486620552901755048) (lf 7305631306099873546252) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5838725143) (lf 3178841) (lf 5838725143) (lf 5838725143)) (node (lf 130304812884133) (lf 963880281889751068) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229322158224) (lf 720660606197432346) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175145137) (lf 9445525683944693301274) (lf 16175145137) (lf 16175145137))) (node (node (lf 6241361933) (lf 1080949679992627228) (lf 6241361933) (lf 6241361933)) (node (lf 1564857) (lf 1117002670025932840) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 1112516663121346608) (lf 123709890978005) (lf 123709890978005)) (node (lf 1121531563521933496) (lf 8117414159328276348964) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 89070240841860) (lf 141304358904001) (lf 89070240841860) (lf 89070240841860)) (node (lf 10699552943005363372067) (lf 1135009370343440442) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808194401697964) (lf 9150593972437638709312) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074085041039229092) (lf 6936714436824497684488) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 94567664820356) (lf 3326245) (lf 94567664820356) (lf 94567664820356)) (node (lf 128104447385737) (lf 8265105198911463276568) (lf 128104447385737) (lf 128104447385737)) (node (lf 15302459524) (lf 806232303356608520) (lf 15302459524) (lf 15302459524)) (node (lf 68726792429613) (lf 7674638245168773726220) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 270361) (lf 3457381) (lf 270361) (lf 270361)) (node (lf 26941189365801) (lf 9298239962830412316700) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 1112516661644951578) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8560280126788628873242) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853224602) (lf 109961364504600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8120639541) (lf 9150611973642008690728) (lf 8120639541) (lf 8120639541)) (node (lf 6510305311) (lf 1153024870713393212) (lf 6510305311) (lf 6510305311)) (node (lf 68727732019293) (lf 9445795905419894161444) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1543577607) (lf 3260675) (lf 1543577607) (lf 1543577607)) (node (lf 125905424130211) (lf 1008923973939626070) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 1035953272043389028) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 8117414143935113560072) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 114909770817673) (lf 3359035) (lf 114909770817673) (lf 114909770817673)) (node (lf 11678351522) (lf 6346436651858344083484) (lf 11678351522) (lf 11678351522)) (node (lf 1035945575865442438) (lf 1044909887320383496) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17114734823) (lf 8117504218126684389388) (lf 17114734823) (lf 17114734823))) (node (node (lf 10404369013426501156891) (lf 3285391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 97318390276241) (lf 1008916278297755678) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167513) (lf 1044923081459916832) (lf 5839167513) (lf 5839167513)) (node (lf 8389566565) (lf 7674638256163890004000) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615255) (lf 1008892088102420508) (lf 88521357615255) (lf 88521357615255)) (node (lf 9150449853405299277976) (lf 7084387488397454164012) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 794657) (lf 1112510068198965328) (lf 794657) (lf 794657)) (node (lf 141304224653533) (lf 8560280138883256778800) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1188972292462395396) (lf 3326221) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3154452519) (lf 1144052853481914492) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 8412724221582542372950) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659657) (lf 8707908112678497615880) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 945853788618670227) (lf 3260743) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12685025453) (lf 8855211860285916020764) (lf 12685025453) (lf 12685025453)) (node (lf 1786062) (lf 1112485874379390988) (lf 1786062) (lf 1786062)) (node (lf 62129722695761) (lf 8560009910810986151962) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 18143888236557) (lf 3383707) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466531) (lf 900818892795314216) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 846773490995847216) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 8560226086891635212320) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516225564) (lf 954855489643642920) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026797) (lf 9371909854331165917228) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345375905) (lf 1153051258992459884) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249067199) (lf 8707854098070271393852) (lf 17249067199) (lf 17249067199))))) (node (node (node (node (lf 286727) (lf 70926621089889) (lf 9445795929609149972560) (lf 286727)) (node (lf 123705863905425) (lf 1008901983707070510) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021045) (lf 9298239976024551850036) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 8707556831907562078216) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7379454317793767399558) (lf 3178785) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728186064937) (lf 9150359763266782461976) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595480224) (lf 9150666049822886068324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 8707583855704349605900) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893319) (lf 3178845) (lf 10268893319) (lf 10268893319)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 1112479278249050138) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 8560136011600552755226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88521223397517) (lf 1080956277062393896) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 8855392010868080934952) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 1153018270221000752) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 7674737337554715590692) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 141304224686273) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 1080969473349779520) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 9298239982621621616704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400238713586106406) (lf 8560027915313891016712) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 148437157003270) (lf 3178801) (lf 148437157003270) (lf 148437157003270)) (node (lf 128105521160329) (lf 8855446045267516456984) (lf 128105521160329) (lf 128105521160329)) (node (lf 1468229559387742274) (lf 1112485874110955528) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 13429788191944845590572) (lf 9445525676248111906828) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825410057) (lf 3457383) (lf 3825410057) (lf 3825410057)) (node (lf 62125695688745) (lf 8855193846986918133790) (lf 62125695688745) (lf 62125695688745)) (node (lf 712787) (lf 806234503990509600) (lf 712787) (lf 712787)) (node (lf 2023651) (lf 9445777885523826507802) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 1026904287588679704) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 9150620980841263448104) (lf 3825541145) (lf 3825541145)) (node (lf 8523538463) (lf 1112503470458011718) (lf 8523538463) (lf 8523538463)) (node (lf 68727329366109) (lf 8560136023695180660784) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 1080987065535823968) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 1117019164847833190) (lf 12819226783) (lf 12819226783)) (node (lf 66527500754985) (lf 7674737322161552801800) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 936836693155217544) (lf 3195197) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1417261) (lf 7895963154052764991516) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1062924286098300936) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114734767) (lf 8560280119092047478796) (lf 17114734767) (lf 17114734767))) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084346957107568115856) (lf 9150593953745941037086) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967253) (lf 1112518861070893088) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 9445525687243228184608) (lf 16712114405) (lf 16712114405))) (node (node (lf 855771900802187414) (lf 810734804009386014) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819341499) (lf 8855301941074556616748) (lf 12819341499) (lf 12819341499)) (node (lf 6510321745) (lf 1062963873282097232) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527037) (lf 9445777897618454413360) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 92918464454791) (lf 3260687) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503532199) (lf 8264843990133075312664) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268019740704) (lf 8855464093750886432854) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915977) (lf 6051225687487578062860) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3557007385) (lf 3195211) (lf 3557007385) (lf 3557007385)) (node (lf 11611185293) (lf 7084360458003596869660) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 891811141905858572) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 6936714446720102334490) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4093878299) (lf 3178881) (lf 4093878299) (lf 4093878299)) (node (lf 4094074917) (lf 7084387486198430908456) (lf 4094074917) (lf 4094074917)) (node (lf 16846119067) (lf 891809487940640816) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 8707854082677108604960) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631633) (lf 1035920282936459304) (lf 88521357631633) (lf 88521357631633)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214430625952) (lf 6493884492663606050824) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841401) (lf 9445795918614033694780) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548899) (lf 116061638510497148659695712) (lf 9445795942803289505896) (lf 548899)) (node (lf 8264866511433774596240) (lf 1008905282241953844) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472885) (lf 8855446063959214129210) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132901) (lf 6936696422425988169736) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 147337511018500) (lf 3326241) (lf 147337511018500) (lf 147337511018500)) (node (lf 92919941079177) (lf 1008916277895102488) (lf 92919941079177) (lf 92919941079177)) (node (lf 680003) (lf 9372081028500401651824) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 7305649320498383061004) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671546503) (lf 3293533) (lf 10671546503) (lf 10671546503)) (node (lf 11879702695) (lf 9150548916650155622428) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 891811142845382682) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 8117459189826991996954) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121506572230797) (lf 123158724870211) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564823) (lf 8855401018067335692328) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 936852088599216188) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 9445624768634053771300) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 9463472261) (lf 9482770506747171700928) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 117661167124566) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 9372081002112122585152) (lf 4228341791) (lf 4228341791)) (node (lf 15638257863) (lf 7305703361494888349704) (lf 15638257863) (lf 15638257863))) (node (node (lf 148437157003270) (lf 3309873) (lf 148437157003270) (lf 148437157003270)) (node (lf 8560118005452542083208) (lf 9150666008041444212760) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 891787497708085256) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 8560136003903971360780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87971199107208) (lf 3309929) (lf 87971199107208) (lf 87971199107208)) (node (lf 62126769446957) (lf 8855211861385427648542) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151175) (lf 846775146974248992) (lf 5839151175) (lf 5839151175)) (node (lf 2056403) (lf 7305649331493499338784) (lf 2056403) (lf 2056403))) (node (node (lf 2214846487) (lf 711654512695427100) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255378974) (lf 1112516664597741638) (lf 1576329145255378974) (lf 1576329145255378974)) (node (lf 114852675792889672658288700) (lf 8117459201921619902512) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3260681) (lf 11208302727) (lf 11208302727)) (node (lf 125905692565637) (lf 1080989264559079524) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 1135043458961997944) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 9445624753240890982408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252833928) (lf 3350935) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538393350157) (lf 8855193845887406506012) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399305) (lf 1153019920025387016) (lf 14027399305) (lf 14027399305)) (node (lf 17114456239) (lf 9445777877827245113356) (lf 17114456239) (lf 17114456239))) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (node (lf 8855301943827497287824) (lf 900814494748737576) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1549304248956272724) (lf 891811143516471332) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549845) (lf 8707709967489032486944) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 1080950781652107294) (lf 1318945) (lf 1318945)) (node (lf 138001394393243) (lf 1026930677746794540) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555735073) (lf 1044956071842349148) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131196) (lf 8560181066288524214332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 110512261111943) (lf 3195157) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503515783) (lf 8264852997332330070040) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 9298276023513268551766) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899561) (lf 7674539165976971395084) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182836931263069306884) (lf 3211601) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 15906218125) (lf 9150395794262824747036) (lf 15906218125) (lf 15906218125)) (node (lf 184725470445649) (lf 1112503466565697548) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926083956785) (lf 8560027925209495666714) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51131384569883) (lf 94567664214060) (lf 51131384569883) (lf 51131384569883)) (node (lf 134702859460773) (lf 7896071247040891846696) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 936845484885434416) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121032761) (lf 6936768495413189017636) (lf 8121032761) (lf 8121032761))) (node (node (lf 106113677910169) (lf 810742500590780460) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 7084387492795500675124) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8117197971152999383048) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808625) (lf 9445669823322025230406) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 864793392700719162) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905971885) (lf 1080973874617516096) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 8560009900915381501960) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3195173) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121808009) (lf 7896161310237346398232) (lf 97318121808009) (lf 97318121808009)) (node (lf 15369576581) (lf 630578722608611336) (lf 15369576581) (lf 15369576581)) (node (lf 68726792478765) (lf 8707601870102859120652) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 3244383) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 9150611967044938924060) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1112503467505221658) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 8117504225823265783834) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 121508719763613) (lf 756688309945958424) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023575) (lf 9150593959243499175976) (lf 2023575) (lf 2023575)) (node (lf 1135030266232520860) (lf 1044938479656304700) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816699) (lf 9445669804630327558180) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1155205) (lf 9482761497348356702400) (lf 1155205) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 136352864796792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 1117010368754810966) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 8707655911099364409352) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773261) (lf 3408183) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550791341) (lf 8264852999531353325596) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575865450695) (lf 936847137911209992) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 131957302001836) (lf 8117459182130410602508) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 101165808427144) (lf 3244397) (lf 101165808427144) (lf 101165808427144)) (node (lf 11216124835161333678124) (lf 900818892124225566) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108003719927611542) (lf 1112497970349654048) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 8707601881097975398432) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 864776900026302492) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 7896017206044386557996) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 1153057307581481030) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180221) (lf 8117504237917893689392) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 891803995751907463) (lf 3195149) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 8412490009117514285188) (lf 1135039057157390448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 8855446078252865290324) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282196222757368004648) (lf 9445669789237164769288) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 679955) (lf 3547567) (lf 679955) (lf 679955)) (node (lf 59927477723173) (lf 6862963500321660567580) (lf 59927477723173) (lf 59927477723173)) (node (lf 876611) (lf 806232303625043980) (lf 876611) (lf 876611)) (node (lf 139654084542638) (lf 6936696432321592819738) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417827) (lf 8855211866882985787432) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 1112510065246175268) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8560181050895361425440) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 810740301567524904) (lf 35736342732825) (lf 35736342732825)) (node (lf 16845856923) (lf 8855392013067104190508) (lf 16845856923) (lf 16845856923)) (node (lf 70925010214945) (lf 1062977067421630568) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872510601273245884) (lf 8560226102284798001212) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 92919001391241) (lf 3227927) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 900812294651707416) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728433) (lf 9150666047623862812768) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789159081) (lf 9445426597056309575692) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182981059645553131524) (lf 3342673) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 103915728511117) (lf 9297996768450533867548) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 1112516660705427468) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175177937) (lf 7674638252865355120666) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537319477261) (lf 131951059927107) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098979476296319140) (lf 1008916278968844328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839366271999406669852) (lf 990890336124108848) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956185273) (lf 8707655926492527198244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454623) (lf 954857688666898476) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311917) (lf 8265006135112823734324) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 5903651732698609958920) (lf 1876069) (lf 1876069)) (node (lf 70927023743041) (lf 8707908146763358076998) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 286725) (lf 70926889525345) (lf 9445723872015111913552) (lf 286725)) (node (lf 123705863938193) (lf 1116987275252531244) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899516968988) (lf 8855401024664405458996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638241507) (lf 7674539163777948139528) (lf 15638241507) (lf 15638241507))) (node (node (lf 7379382255801213173892) (lf 3293467) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 7822194189957278826520) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197630113) (lf 9372081019704308629600) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052579047833768) (lf 7674566187574735667212) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 84023517438318590189256710) (lf 3211609) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 130303739076749) (lf 1008916278163537948) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823360086160) (lf 806232304564568090) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248952529) (lf 7305757414586021543962) (lf 17248952529) (lf 17248952529))) (node (node (lf 6241624093) (lf 1144000075715338268) (lf 6241624093) (lf 6241624093)) (node (lf 1515687) (lf 1135017068535447592) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 1062947930162167856) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315186360) (lf 8560136017098110894116) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 109964048859200) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 9298167925027583557696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455))) (node (node (lf 94568470151309) (lf 3375401) (lf 94568470151309) (lf 94568470151309)) (node (lf 101716705222793) (lf 8855401009271242670104) (lf 101716705222793) (lf 101716705222793)) (node (lf 125358554284164) (lf 1112477078017802248) (lf 125358554284164) (lf 125358554284164)) (node (lf 13429788193594314408036) (lf 8117360102938608271372) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3825410057) (lf 3359079) (lf 3825410057) (lf 3825410057)) (node (lf 35737416622125) (lf 6420223629252828135454) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 1062947928685772826) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 8707854079378573721626) (lf 2007251) (lf 2007251))) (node (node (lf 8117414157133615939724) (lf 954846693550620696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543145) (lf 9298185926231953539112) (lf 4362543145) (lf 4362543145)) (node (lf 8523620439) (lf 1153024867290767420) (lf 8523620439) (lf 8523620439)) (node (lf 70926889492573) (lf 7305757426680649449520) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565667) (lf 1080981567977685078) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 1080989268317175908) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 8560136001704948105224) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 114910844559497) (lf 3391803) (lf 114910844559497) (lf 114910844559497)) (node (lf 12483674284) (lf 7084306414808068325404) (lf 12483674284) (lf 12483674284)) (node (lf 14027399367) (lf 1044933528968298504) (lf 14027399367) (lf 14027399367)) (node (lf 16175128783) (lf 8560226075896518934540) (lf 16175128783) (lf 16175128783))) (node (node (lf 10404369013426366930962) (lf 3408241) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106114751766673) (lf 1080973872335814686) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967255) (lf 1044933530578911264) (lf 8120967255) (lf 8120967255)) (node (lf 8389566549) (lf 8117360113933724549152) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282395) (lf 1080949682140479516) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 8264979109117012951084) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 1044949474772582480) (lf 8657838161) (lf 8657838161)) (node (lf 141304224653501) (lf 8707854091473201627184) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740061028098481635332) (lf 3162383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6912598055) (lf 5829873772398985314328) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 8855446079352376918102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659625) (lf 9445777875628221857800) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3556974611) (lf 3293511) (lf 3556974611) (lf 3556974611)) (node (lf 11879686285) (lf 9150359765465805717532) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 846775145632071692) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695729) (lf 8707583863400931000346) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537319477275) (lf 3408255) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466515) (lf 8264952085320225423400) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 846775148047990832) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 8707800039481580060704) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516225560) (lf 963862688898400296) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026781) (lf 8855446056262632734764) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589652176) (lf 5682227753418909384712) (lf 140752589652176) (lf 140752589652176)) (node (lf 17114816703) (lf 9445723861019995635772) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 548871) (lf 70926621089857) (lf 8707908158857985982556) (lf 548871)) (node (lf 123708011454617) (lf 1080959577745129518) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021037) (lf 8265006138411358617658) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789605) (lf 9445426594857286320136) (lf 15369789605) (lf 15369789605))) (node (node (lf 7379454317793767399556) (lf 3211553) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 7896017195049270280216) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 9150666050922397696102) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1630370142566047842) (lf 9445453618654073847820) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 14429659287) (lf 3195229) (lf 14429659287) (lf 14429659287)) (node (lf 3288719399) (lf 8265105201110486532124) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 806241100657721370) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 8707709964190497603610) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 103914654638235) (lf 810742495423397932) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 9150539916047970631720) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 1153057306105086000) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523833451) (lf 8117459195324550135844) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 106501) (lf 141304224555201) (lf 106501) (lf 106501)) (node (lf 1859747) (lf 1116998270368809024) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 9372026958916594040896) (lf 4362592315) (lf 4362592315)) (node (lf 13208400238163494748198) (lf 8707601867903835865096) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 18119639046) (lf 3211569) (lf 18119639046) (lf 18119639046)) (node (lf 6789194545579406164104) (lf 9150593950447406153752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468220762288046086) (lf 846751500763291656) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 13429788193594314358828) (lf 7305757406889440149516) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 88520954929289) (lf 3539303) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446959) (lf 7084324430306089467934) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151175) (lf 1112479278651703328) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 9445795899922336022554) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 1080947483117223960) (lf 2214846491) (lf 2214846491)) (node (lf 8120639529) (lf 9150666016837537234984) (lf 8120639529) (lf 8120639529)) (node (lf 1576329145255411798) (lf 990900781685899334) (lf 1576329145255411798) (lf 1576329145255411798)) (node (lf 68727329366077) (lf 8707709976285125509168) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 1117015862554853472) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 1117024662405972080) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 8117459179931387346952) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 936845489248239752) (lf 3277117) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33538393350181) (lf 8264898035527627112476) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 1062947927477813256) (lf 114912455614601) (lf 114912455614601)) (node (lf 16174932143) (lf 8707854071681992327180) (lf 16174932143) (lf 16174932143))) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (node (lf 8855301943827497320616) (lf 9150666011339979096094) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510256153) (lf 1153019921635999776) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 7305757417884556427296) (lf 16712114389) (lf 16712114389))) (node (node (lf 104464343359642) (lf 837756401773658142) (lf 104464343359642) (lf 104464343359642)) (node (lf 138001528627387) (lf 9298023798844391161900) (lf 138001528627387) (lf 138001528627387)) (node (lf 8657838173) (lf 1062963869255565392) (lf 8657838173) (lf 8657838173)) (node (lf 139104664395965) (lf 9445795912016963928112) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110510650499207) (lf 3293455) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419427) (lf 8855139800492854706200) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 8855473100950141190230) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803301) (lf 6493947545257412608012) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5704491033) (lf 3260747) (lf 5704491033) (lf 5704491033)) (node (lf 15906218149) (lf 7896017197248293535772) (lf 15906218149) (lf 15906218149)) (node (lf 184725470445649) (lf 891789700019830796) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084153425) (lf 7305649328194964455450) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6241361947) (lf 3277185) (lf 6241361947) (lf 6241361947)) (node (lf 7852171301) (lf 900822191330246696) (lf 7852171301) (lf 7852171301)) (node (lf 1126020867820241050) (lf 891811144321777712) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2039929) (lf 9445723845626832846880) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 1080956279210246184) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589553824) (lf 6936606350433440595976) (lf 140752589553824) (lf 140752589553824)) (node (lf 70927023841393) (lf 8117504250012521594950) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 9518817198302440767492) (lf 116061638501487749844697152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773784) (lf 1080962876280012852) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557073053) (lf 9150666026733141884986) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443580645) (lf 7305631303900850290696) (lf 16443580645) (lf 16443580645))) (node (node (lf 147337511141389) (lf 3391779) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318121824393) (lf 1080973871933161496) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 9372081032898448162936) (lf 811075) (lf 811075)) (node (lf 62129722712109) (lf 7674584201973245181964) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14429708439) (lf 3342685) (lf 14429708439) (lf 14429708439)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1112497969947000858) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 8560181047596826542106) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 121508719730843) (lf 1080987063388209219) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023615) (lf 9150548923247225389096) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 936852084572684348) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8117504231320823922724) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074084997) (lf 9482770506747171569856) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 123158725263456) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 1080980472224153684) (lf 8523341883) (lf 8523341883)) (node (lf 15638257831) (lf 7674638242969750470664) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417976457) (lf 3326257) (lf 88520417976457) (lf 88520417976457)) (node (lf 8560118009301034123400) (lf 9298239960631389061144) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118210990497927) (lf 891811141637423112) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 8707709956493916209164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101165808427158) (lf 3539307) (lf 101165808427158) (lf 101165808427158)) (node (lf 62126769446953) (lf 9371720695450234617886) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839052823) (lf 1112492472791433248) (lf 5839052823) (lf 5839052823)) (node (lf 2056371) (lf 7674584212968361459744) (lf 2056371) (lf 2056371))) (node (node (lf 270367) (lf 756690508969213980) (lf 270367) (lf 270367)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1062958375723958342) (lf 1843297) (lf 1843297)) (node (lf 141304224768237) (lf 8560181059691454447664) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 1135032460087623780) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356162593) (lf 8265105231896812109908) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282196226605860044900) (lf 8117504215927661133832) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1204243) (lf 3375425) (lf 1204243) (lf 1204243)) (node (lf 59927477755949) (lf 9150341751067296202780) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012041) (lf 806229005090111500) (lf 15638012041) (lf 15638012041)) (node (lf 139654084739278) (lf 9445795892225754628108) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8855301943827363070096) (lf 7895981175048344272936) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1549291054145634328) (lf 1112497970618089508) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549813) (lf 9445579730438756728864) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 1116979578671136798) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325083) (lf 1080973873275338796) (lf 12819325083) (lf 12819325083)) (node (lf 8657838161) (lf 1062970470351863900) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345000124) (lf 8707755018878469062716) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110510650499205) (lf 3227925) (lf 110510650499205) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 8855148807692109463576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744801) (lf 8855464099248444571744) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474212521) (lf 8117261023746805940236) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182981046451145162756) (lf 3244369) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 103915728511141) (lf 9297969746852769595420) (lf 103915728511141) (lf 103915728511141)) (node (lf 184725470445649) (lf 990890333708189708) (lf 184725470445649) (lf 184725470445649)) (node (lf 13577380161132188794928) (lf 8707601877799440515098) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 2214830093) (lf 105562780491840) (lf 2214830093) (lf 2214830093)) (node (lf 846777897163571364) (lf 8265006128515753967656) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725987057693) (lf 936847140595564592) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 7305703376888051138596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123705863954585) (lf 837764098355052588) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977629) (lf 7896044232040197341236) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 8559919828922833928200) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808609) (lf 8560280150977884684358) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 963872584503050298) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 1117002671636545600) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079461) (lf 8707583853505326350344) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 95118293082253) (lf 3227941) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289445) (lf 8265096191712208519192) (lf 128104984289445) (lf 128104984289445)) (node (lf 15369674885) (lf 1112466082901360648) (lf 15369674885) (lf 15369674885)) (node (lf 68727060930661) (lf 9445471633052583362572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2214797335) (lf 3277151) (lf 2214797335) (lf 2214797335)) (node (lf 1433767) (lf 8855473069064303984668) (lf 1433767) (lf 1433767)) (node (lf 6241820755) (lf 990890334647713818) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 8560226083593100328986) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730829) (lf 774702708455473176) (lf 121508719730829) (lf 121508719730829)) (node (lf 9076653869361316282518) (lf 9298167911833444024360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135028616763703452) (lf 1062952878165819452) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846119099) (lf 8560280132286187012132) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 1008922874427998292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575611) (lf 1080987069293920352) (lf 12953575611) (lf 12953575611)) (node (lf 9076843046387410583718) (lf 9445525674049088651272) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 114909770817677) (lf 3424567) (lf 114909770817677) (lf 114909770817677)) (node (lf 12550774947) (lf 8412426952121298173980) (lf 12550774947) (lf 12550774947)) (node (lf 963883583378350214) (lf 1112503466297262088) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 138554573168812) (lf 8560181039900245147660) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1269787) (lf 3260781) (lf 1269787) (lf 1269787)) (node (lf 11216124835161333678120) (lf 7896017198347805163550) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135254360244374) (lf 936847139521822752) (lf 135254360244374) (lf 135254360244374)) (node (lf 9224480056518695862450) (lf 9445471644047699640352) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253979) (lf 109961632940060) (lf 253979) (lf 253979)) (node (lf 12416524441) (lf 8264952087519248678956) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 990906273405468723) (lf 6510321697) (lf 6510321697)) (node (lf 139105067049149) (lf 8560226095687728234544) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 1144046256412147824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 9150593983432754987092) (lf 70922862567457) (lf 70922862567457)) (node (lf 13282196226605860028456) (lf 8560280116893024223240) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 59926403915789) (lf 7084324429206577840156) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 806234502648332300) (lf 876635) (lf 876635)) (node (lf 139653413453998) (lf 7305631313796454940698) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 981886983952621714) (lf 3391869) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417811) (lf 9297933724652820332584) (lf 417811) (lf 417811)) (node (lf 761947) (lf 1044933530847346724) (lf 761947) (lf 761947)) (node (lf 9298276040562678857908) (lf 8707755003485306273824) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53330676293661) (lf 837761899331797032) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150620029082) (lf 9150539918246993887276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474257) (lf 1062977063395098728) (lf 141302345474257) (lf 141302345474257)) (node (lf 2089087) (lf 8707800054874742849596) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110511187435657) (lf 3162395) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 7895963151853741735960) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728417) (lf 9298240000213807661152) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835670185) (lf 6051252709085342334988) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182981059645553180676) (lf 3195219) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 130304812916909) (lf 8265006121918684200988) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178546321) (lf 1062947927746248716) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177905) (lf 8117360110635189665818) (lf 16175177905) (lf 16175177905))) (node (node (lf 51129505521677) (lf 774702703288090648) (lf 51129505521677) (lf 51129505521677)) (node (lf 1098981675319574692) (lf 1026930677478359080) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839492374438441861148) (lf 1044931877552939056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284712) (lf 9445525689442251440164) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223381137) (lf 963864887921655852) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311901) (lf 9150449850652492824628) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731139264549) (lf 6051225685288554807304) (lf 57731139264549) (lf 57731139264549)) (node (lf 70927023611969) (lf 9445777909713082318918) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 548869) (lf 70926889525313) (lf 8707908152260916215888) (lf 548869)) (node (lf 123708011454621) (lf 1135001673762045996) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472891) (lf 8855446060660679245876) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425509) (lf 8117261021547782684680) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7379454313395251101828) (lf 3326235) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 8264916047727113371672) (lf 57728185999397) (lf 57728185999397)) (node (lf 7121298999747529801888) (lf 8855473108646722584676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9150666052578913616040) (lf 8117288045344570212364) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268893331) (lf 3227993) (lf 10268893331) (lf 10268893331)) (node (lf 130304812884109) (lf 1080973872201596956) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670224) (lf 720660610760835098) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952497) (lf 7674692296060883664922) (lf 17248952497) (lf 17248952497))) (node (node (lf 51131384569869) (lf 1080950779504255006) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 7896161319033439420456) (lf 1515671) (lf 1515671)) (node (lf 123709890977949) (lf 1153018270220443696) (lf 123709890977949) (lf 123709890977949)) (node (lf 8523849851) (lf 8707709969688055742500) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 141304224751841) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 1008911879311720512) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 9371954901322555981888) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273252903) (lf 7674584199774221926408) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 94568470126724) (lf 3440943) (lf 94568470126724) (lf 94568470126724)) (node (lf 128105521225897) (lf 9150548914451132366872) (lf 128105521225897) (lf 128105521225897)) (node (lf 15302557828) (lf 806234502379896840) (lf 15302557828) (lf 15302557828)) (node (lf 13429734148749317144620) (lf 8560081960708442816524) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 204809) (lf 3408231) (lf 204809) (lf 204809)) (node (lf 62125695688749) (lf 7084306415907579953182) (lf 62125695688749) (lf 62125695688749)) (node (lf 134155184283858) (lf 1112518860668239898) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007219) (lf 9445723842328297963546) (lf 2007219) (lf 2007219))) (node (node (lf 990895282651873420) (lf 963853892805378072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543129) (lf 9371972902526925963304) (lf 4362543129) (lf 4362543129)) (node (lf 6510272543) (lf 1153057306910392380) (lf 6510272543) (lf 6510272543)) (node (lf 70926889492541) (lf 7674692308155511570480) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 4764803079) (lf 4764803079)) (node (lf 99517413531813) (lf 1135024763506229334) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 1117018065336205412) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 8707709954294892953608) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 114910844690577) (lf 3440955) (lf 114910844690577) (lf 114910844690577)) (node (lf 12483657890) (lf 900812294920142876) (lf 12483657890) (lf 12483657890)) (node (lf 15638012103) (lf 1044909888327450632) (lf 15638012103) (lf 15638012103)) (node (lf 16175128751) (lf 8707800028486463782924) (lf 16175128751) (lf 16175128751))) (node (node (lf 10404369013426501148690) (lf 3482023) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132503030833297) (lf 8265105202209998159902) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510272537) (lf 1044923082466983968) (lf 6510272537) (lf 6510272537)) (node (lf 8389566517) (lf 8560081971703559094304) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771900802187414) (lf 756691608480841758) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11585104751533025091634) (lf 9297996777246626889772) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510223393) (lf 1112516665268830288) (lf 6510223393) (lf 6510223393)) (node (lf 141304224522429) (lf 9445723854422925869104) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1188972293469052932) (lf 3211535) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11342766243) (lf 6641530511643681980440) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241696) (lf 9150593984532266614870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404873) (lf 9445795890026731372552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704458259) (lf 3342663) (lf 5704458259) (lf 5704458259)) (node (lf 15906250925) (lf 9297933718055750565916) (lf 15906250925) (lf 15906250925)) (node (lf 1712335) (lf 1112492471449255948) (lf 1712335) (lf 1712335)) (node (lf 70926084186193) (lf 9445453626350655242266) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 51129505521691) (lf 3441023) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482805) (lf 8412526037910170271784) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 846773494955343920) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 9445669802431304302624) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516209176) (lf 1008898685172187176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311931) (lf 9150593961442522431532) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709823778976) (lf 5903588682303826657288) (lf 123709823778976) (lf 123709823778976)) (node (lf 1153061709118619838) (lf 8707908141265799938108) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 286739) (lf 70926620958785) (lf 9445777921807710224476) (lf 286739)) (node (lf 123708011454609) (lf 864790094165835828) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021021) (lf 1008916280176803898) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081112293) (lf 6051252706886319079432) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1155085) (lf 3244321) (lf 1155085) (lf 1155085)) (node (lf 89464347826477860678582308) (lf 8264952076524132401176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 9298276037806919712880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3244381) (lf 10671546515) (lf 10671546515)) (node (lf 4228259887) (lf 8412679153700431380508) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1112485875318915098) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856689) (lf 9445579727140221845530) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 121506840682651) (lf 864785690951942188) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 9298113868637915480104) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 891816092325429308) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 8560181053094384680996) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483134469) (lf 141303956250817) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1135012668878323776) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 15638257891) (lf 9445471630853560107016) (lf 15638257891) (lf 15638257891))) (node (node (lf 18119770118) (lf 3244337) (lf 18119770118) (lf 18119770118)) (node (lf 8560118009301034123428) (lf 8855464059666025971736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229558381068294) (lf 846775145363636232) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104396091621) (lf 7674692288364302270476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3178857) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416605737) (lf 7895981169550786134046) (lf 35737416605737) (lf 35737416605737)) (node (lf 712775) (lf 806241101060374560) (lf 712775) (lf 712775)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 2214846491) (lf 1116976280136253464) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 9298239969427482083368) (lf 12953526453) (lf 12953526453)) (node (lf 1576312652178309150) (lf 1112510067527876678) (lf 1576312652178309150) (lf 1576312652178309150)) (node (lf 68726792364093) (lf 9445579739234849751088) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 4764917767) (lf 4764917767)) (node (lf 125905424130181) (lf 1135030261064368224) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 1135039060915486832) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 8560181037701221892104) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 936845490254913676) (lf 3309885) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 26941055082509) (lf 8412471988117571960860) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1062924286836965384) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114652847) (lf 9445723834631716569100) (lf 17114652847) (lf 17114652847))) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855234388183685070992) (lf 6641602578033813061672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120868889) (lf 806241101328810020) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 7674692299359418548256) (lf 16712114357) (lf 16712114357))) (node (node (lf 104464343359638) (lf 109961767157790) (lf 104464343359638) (lf 104464343359638)) (node (lf 12685107355) (lf 963880282963492908) (lf 12685107355) (lf 12685107355)) (node (lf 6510321697) (lf 1112518864292118608) (lf 6510321697) (lf 6510321697)) (node (lf 139104127525053) (lf 7674737350748855124028) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 92919001325703) (lf 3326223) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515811) (lf 7084261376612771282968) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 9150666042126304673878) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789388457) (lf 6936669403027247153164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5704687641) (lf 3342667) (lf 5704687641) (lf 5704687641)) (node (lf 12684992653) (lf 8264952078723155656732) (lf 12684992653) (lf 12684992653)) (node (lf 22549364817) (lf 1112497969007476748) (lf 22549364817) (lf 22549364817)) (node (lf 70926084153393) (lf 7674584209669826576410) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 33537051025421) (lf 3309953) (lf 33537051025421) (lf 33537051025421)) (node (lf 93091568025198314593337380) (lf 8412553059507934543912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 891809491229130800) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 8707908125872637149216) (lf 8121131113) (lf 8121131113))) (node (node (lf 123705863954589) (lf 1116985076229275688) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064438813) (lf 9372026947921477763116) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214430625952) (lf 7305541231908302716936) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841377) (lf 8560226107782356140102) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1106053) (lf 141304359002361) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 1116991673299042356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472877) (lf 963880284305670208) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705812644005) (lf 7674566185375712411656) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1206988891270258692) (lf 3457315) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 128104984289447) (lf 1117002668952191000) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369674953) (lf 630578718045208584) (lf 15369674953) (lf 15369674953)) (node (lf 68726792478821) (lf 8117306059743079727116) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642887) (lf 3162463) (lf 14429642887) (lf 14429642887)) (node (lf 1450159) (lf 8855446047466539712540) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 936847139119169562) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 8707755000186771390490) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 103914654638221) (lf 702645114417414168) (lf 103914654638221) (lf 103914654638221)) (node (lf 1368215) (lf 8412724196293774934056) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520916) (lf 1112503469786923068) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8560226089090658467876) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122437) (lf 9482770506746634698944) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 126457260146790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 1008923977697722454) (lf 4228243487) (lf 4228243487)) (node (lf 15504007367) (lf 8117360100739585015816) (lf 15504007367) (lf 15504007367))) (node (node (lf 97316510998665) (lf 3391797) (lf 97316510998665) (lf 97316510998665)) (node (lf 8560118009301034107016) (lf 6641539521041959993372) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127007083520135) (lf 891787500996575240) (lf 127007083520135) (lf 127007083520135)) (node (lf 138554573168868) (lf 9445579719443640451084) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 101165338640520) (lf 3178861) (lf 101165338640520) (lf 101165338640520)) (node (lf 11215908654132681343016) (lf 7084333437505344225310) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254360342726) (lf 891800691847618592) (lf 135254360342726) (lf 135254360342726)) (node (lf 1859795) (lf 8117306070738196004896) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 810733704497758236) (lf 4228128799) (lf 4228128799)) (node (lf 12953526441) (lf 900818893063749676) (lf 12953526441) (lf 12953526441)) (node (lf 794717) (lf 1112518863621029958) (lf 794717) (lf 794717)) (node (lf 141304224768221) (lf 8707755012281399296048) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13355901063) (lf 3326217) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 1080990364070707302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 8855401042256591503444) (lf 35738222010401) (lf 35738222010401)) (node (lf 108807751488355205487820840) (lf 8560226073697495678984) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 188435) (lf 3408193) (lf 188435) (lf 188435)) (node (lf 59926672416781) (lf 9297915703657241051164) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 1112473779751305228) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654084739246) (lf 6051252716781923729434) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434227) (lf 8264916056523206393896) (lf 434227) (lf 434227)) (node (lf 1549304248956272664) (lf 936847139790258212) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547861) (lf 7674737335355692335136) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 774711504548495400) (lf 35736342749213) (lf 35736342749213)) (node (lf 16845889723) (lf 1117002670294368300) (lf 16845889723) (lf 16845889723)) (node (lf 6510223393) (lf 1153042462899437660) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513899808129212) (lf 9445624781828193304636) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 92919001325701) (lf 3277077) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 9297870665461944008728) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 9150612004428334268512) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803273) (lf 8559982881516640485388) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645553180690) (lf 3260753) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318390243469) (lf 7084387479601361141788) (lf 97318390243469) (lf 97318390243469)) (node (lf 184725470445649) (lf 1112510063635562508) (lf 184725470445649) (lf 184725470445649)) (node (lf 16175177961) (lf 6936768489915630878746) (lf 16175177961) (lf 16175177961))) (node (node (lf 4093911069) (lf 123154966773827) (lf 4093911069) (lf 4093911069)) (node (lf 9002857885867424759972) (lf 8412580081105698816040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 936845487502917680) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 7674638258362913259556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106113677910161) (lf 864785696119324716) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311925) (lf 8264979113515059462196) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 8707493781512778776584) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 8707854103567829532742) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 1008908580776837178) (lf 2617548835) (lf 2617548835)) (node (lf 139100905906333) (lf 8855401031261475225664) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676901) (lf 9445453616455050592264) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907479523460) (lf 3260709) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716168319113) (lf 9150539907251877609496) (lf 101716168319113) (lf 101716168319113)) (node (lf 15302557896) (lf 806229004821676040) (lf 15302557896) (lf 15302557896)) (node (lf 62129722662957) (lf 6936768482219049484300) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1677910025) (lf 3318163) (lf 1677910025) (lf 1677910025)) (node (lf 1564847) (lf 9150620974244193681436) (lf 1564847) (lf 1564847)) (node (lf 7852499029) (lf 1112510064575086618) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 8707800036183045177370) (lf 2023669) (lf 2023669))) (node (node (lf 846764701413228684) (lf 810731505474502680) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515577) (lf 8486529186987256873000) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 1112518862949941308) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1144052860663316666) (lf 8707854084876131860516) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 1080980468466057300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 1117015866312949856) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 7305757404690416893960) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 3473719) (lf 114910844559501) (lf 114910844559501)) (node (lf 12550791331) (lf 8855148809891132719132) (lf 12550791331) (lf 12550791331)) (node (lf 1035941177416278150) (lf 990890333439754248) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 138554371768492) (lf 8707754992490189996044) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333661736) (lf 8855301933377975222302) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272597) (lf 1112503467907874848) (lf 6510272597) (lf 6510272597)) (node (lf 8121131093) (lf 6936768493214165762080) (lf 8121131093) (lf 8121131093))) (node (node (lf 253975) (lf 954848892573876252) (lf 253975) (lf 253975)) (node (lf 16711622825) (lf 8855247897879028072492) (lf 16711622825) (lf 16711622825)) (node (lf 794705) (lf 990906279244038224) (lf 794705) (lf 794705)) (node (lf 141304224719085) (lf 8707800048277673082928) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740061028098481635332) (lf 3260685) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113556504708) (lf 1135043455203901560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 9150666041026793046100) (lf 35737953509409) (lf 35737953509409)) (node (lf 132506789404901) (lf 8707854069482969071624) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161207443) (lf 3211591) (lf 14161207443) (lf 14161207443)) (node (lf 59927477723149) (lf 7895981168451274506268) (lf 59927477723149) (lf 59927477723149)) (node (lf 181426532859970) (lf 1112479277309526028) (lf 181426532859970) (lf 181426532859970)) (node (lf 1974385) (lf 7674566195271317061658) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 1482931) (lf 8264925063722461151272) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 1112516662316040228) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 9445624766435030515744) (lf 991351) (lf 991351))) (node (node (lf 10625612834976808796184) (lf 864783497096069160) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 1112518865902731368) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093889002893577470014) (lf 9445669817824467091516) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 110512261177481) (lf 3195163) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061861) (lf 8264898033328603856920) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115288670369) (lf 9372026976508780085344) (lf 106115288670369) (lf 106115288670369)) (node (lf 9150666052579048063176) (lf 6493974566855176880140) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080579607) (lf 3227987) (lf 2080579607) (lf 2080579607)) (node (lf 130304007577741) (lf 8855301932278463594524) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 1153019920293822476) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952553) (lf 8560081968405024210970) (lf 17248952553) (lf 17248952553))) (node (node (lf 51131384602653) (lf 756690503801831452) (lf 51131384602653) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 1035937876733116456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 1044933531652653104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445854497302812360888) (lf 7305757420083579682852) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 106113677893785) (lf 1008900884195442732) (lf 106113677893785) (lf 106113677893785)) (node (lf 33538661785629) (lf 963880283500363828) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930430971941) (lf 6493947543058389352456) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590897) (lf 9445795924111591833670) (lf 70926889590897) (lf 70926889590897)))))))
set_option maxRecDepth 524288 in
private def p43842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c8a051bb8b6a46e6290857aa36f173c2bd51b58252019a8d9c57b236344fc47951af834602828d6c5fb0a36129a8d5c93912b623ca8d4d12d0125469e03291a581ea468e427887392b621ca38ac4d10e29468608d8218a33f134c879519d8726121a8cdc04122d946662e18bc8a32f113c3f351958246217c44881e6a327048c5555191833e167a8c7c0b922c9463609180f4a3171c042805189805a00a46f7518792a221d28c2c28d2307049c033c02900cd4606113825ca2ff08b401147158e2a14020efc1df10fb21f44ac888aa2fb05dc8ba517b8ace138a8bcc8fb1127234c44951778f523fda8bac45903c5451e8a38214a2e7441c1ce877b107545c62ef8502a2df02f4849516d851a018a8b5c3c5058d45a611682c8a2cf177c8b2c4d30a05451601c9144a2c700cc05c80a0a2c30bac545515f844e0b028aec22704ad232e4ad88caa2b716ec2be50e58bc643928acc5210afd455e0148060a2ab0a0c2ff823aa1130bac84451538a3615fa8a8c2eb1f19453e01c913b844e44ea466c9431199453616a82d31d7d452e30c825ca293234c4315147823601828a2c2eb014d450e37f87e10db522464a18890a28322b419d511b8592446c162513f92b6243289ec5d709ed44ee1758256a273174427b51378bb613da89ac17f0af944ce01d8619094544c61e282c8a25f175427b512d90c6234c47d84f6a257009c049512989ee0cfc893c8b311f144961138022a247066c10d5121804e018a88fc3cf02b144760b190f701b2432a441c9431105446e1138308a2331c1c36d5117844e0b2288ac0370111444e02a84c9097d41ce1419072a2230ba4887c22704b544368818092a2170bd41a550238f5e0b7c0c386a920460252884c93f1225441e23a8483073944161b283630045440e81186a8a0e3009c1469070a20318cc26384bea1ff20ec36588349167247c45950fd91f613ba87dc5bf0b8216dc80250f98032029a87bc02d02ea024287ac087010a0ef409a50f3806e128a878c5d309ed24fe48f893ea1df00f425250ed877a04e2875c6c909c543a6088853891731d9c22488b88fcf1d9c3f3440d881a1e5c3e943bf877e0ad2873c35f07660de2872c7050a0d438e030886590ca256442650e1870e0e0c0e848ef91de137a86fc09321bb13bc86dc86311a623ea83ec76520f9436603190d792a221423c2c7650f0943564ad8938a09f1d94827448d8782413a1e4c443104612321acc3590791434e2b081bd02814346103848aa19f080c24550cd91ba24da865c1412193409c42c507d8cfa41f24b1c8e112a221a24b0c91712b223c246cc8d911b62582461c9631185431e135863ca157180c39e50418eca0efc85548b78ea21abc3e8444d889a1b62452c751116d0a3e147837f20822292862c75506f5430e0c28e7488270d7c20983af0eaa0de2860c6b30fad42fe3a887d486fb0d7c1be50bd89fa1c6a85dc35f075e0de24a9c6b104b922de35787d2839b22dc4a941c983920e4c0e650b982da39a285bc1e1216b216c859c95b111942c63aa87d49093212446c492b928e24aa857c7650e9e0ed43bf50ad8be618f245bc95f116d22e63cd87e69097212c45c837e924b23544b18924a1571d243bf50a98e6a0e72853c75906f52dae1b087670f361cf21bbc35f06ed0dee1af837a878f0d641e34a8b844e0b0a542c107026d152e545854b15092d865438aab0d3e2aa2112c22504e921de4a188768fb7159c0ab437586be0dd23ebc7db0e421f5a562cac516c20fac5b550a58ed604342868538a1471d943a58aa6a1431d443ec909f8e62188a84dc765213542763a987d897230dfc82088d4891f1d945c8413b8e421ccc293413382760e1c099448b891e0e0c245509b877e1d343c15099984e31fc4068c82a12f0e0c1c882b2a12b30a464787f11921424e0cc909180760282847c82508861f9a846c3bd056924ce2408473073921164228932a1170c14844c0390145421e1dd8784a10b2e6c3b28a7f20f62e6a841c03b094542063b2907ca0ff00ec051507d877e1e1283cc93912b624c215bc2f701450ac61588385056d2a9e1df8782953f41e454f8aa70a7e2ab283dc3c10f092e461e08782971b2e1c5ca8b9b0a7e2e325c3cb87172215045c44b878a8a152c5c3507995362a8c2a08a9c953715142a58a9aa0ef1d2c3be5075822a113c29c87330fcd41ce01782cf20e3024c837c33920db216c4ad88aca0d70c5c36c506990be24464a18910a0cf143c39e506580560a24031506389ce138a830c2f30d75417e38985069143247c450505d8df61aea82dd02b1131408601790210125416627387010a09415e00d9055817e4132829c28120a3011c031504f8e921e02826c2e50145412e00f801b20930aa40435047877a0aba822c95f129123764ac88dca087226c4ad884ea083258c45c503f8536021a81ec55d0b6140ee00f90398c6612fa81bc01b094540d602680aea0670a8c04350318df640be2738504a05b2164815c95910c940a6096839ca04f256443e502590fe256c4335023927e247c43050218476407e42e889d92a2227280ec5ff0d4d406e216835907c60f1a80cc76904d60e72646c4490f360f72127c243049e008a5d5d019191a193c5d550198c8219145d642a7821a14e214bc2a7052e0e7280bc057098540561d083e108c9) (q (ReplayFast.packedGroup 6 0x54254dc4e907ba1e742714639926a2a6c31c46678ee22faa31cc93512da18e42f088511292216481388dd0cce48766cb80af206a02c401f80411f9e06f472084e91e0e1f6c87490e5899212f2333c3211292023c6cb830b2236440445c8f070fb60074874895d09d212f426186db0cce1c6a31cc935153624d44288321011e18e42b38f07037a02b405880010616024c42c911b204e440231cc93512da439449a88511292365c43088b30c7202bc81a80b1067600fc7e781bd08a613a47838217042a1f6c874807d097918e642c902710a20c84047830b22364404783802d0c7144061e281bd0ac202b400481468c73023c428832106163f7449a911b061e0c344a487db07b60f5401080d501ba03841618309045e138c430893f10b2364c6c88d951b2e13a42cd85991f9e1e843a98491009a1ab4354873d107a02b42fd86890bf218e40df8223073a0e7c1bf50e5926a21441908949011e364c6cb8e41019a44ac01380410426085c42e80af015a046c22983b921ae0c2c0de805f20da3c1c13b8fdb22361f6c1ea801d004203741ce90158c6a09d254dc86712df47bc4b6c02d0125257e0498001015d25769188fce92b706f48698959801202b214ac295054a0e724aac04d095925463708fda929f010442c894da05602ba4a5c491112d25260af802d126a025c42c9027031e3c1c4a3c0d921a5250e02a9124926b3f74491c2cb05ba0b5c7c0921d1f4d0a3e013828e8fbf00b4865477589ce43923b1c551153518ae3b1862a8c5b1d8c31646298ec618a23b0c75f0ee912c63b087de895f124425844ab892212aa1b7c491095d0d5e1ab836e895b124425648eb885a405246dc4e92201232646d88c89153236c45448d392aa23aa44ac9551129211e469884691a3234c46848a391a6228a443c8d3110d21e6469887890df234c43748bf92b622fa45dc95b117520fe4ad883e9137256c44d4223928e088a48fc9471245245e4af89489087257c421490992be2572462c95f1189241e48f896e919f247c4674901928625b247fc943121122f64a888bc820b2544082484192a2210247ec951120d23864a888e0912f256444b483d92b220f2476c959122d1c764a7871c91d7252c38e48e9929a1c72346c9350d19142e480850a917f23f428548bd91fe142a26fc8ed09bd22ee47584de912f23a426f437f917e0dfa44ac8bd06fd21ee45d837e8447225c1114843912a088a082c87b020900564218014907f20fc00a4847908e0052420c841002920f641e8014891b1d9424650c78ed2431a874c51521d142b63b490aca11f1d9c84750758ece41d283dc76520f541de3b29076a10f1d948434aa78eca2a9a3c1c7650f051dfe3b2877e8efb1d943be40e386ca038a3c0c7650f010de61af83788c7b1da431e503b89d240ea153c76b054d14de3b585368a731dac29c453d8ed614f291ac2ed1515428e33990a290a33e9c428922d1d5d24764a1891ca19705a406c90cb012d214691a8fcf1f4e365c42880c124aa495a92cc021057a056a92bc055099200dc8798085010e128415485250a46188c2f982a70981495618b925385c22a2a8edc7710cb9214672088511fb90a7614e825a90a3009c020812710a23e0416e885b8126216c4ad91da90a3009c0208061109e21444ad895110b621a404982cb24a302bc927c30b1515493601e852524971884253524989d2138a8fec56523f9491e3b88a58a24b00d48925245854a0a540e281c30739490e2fa802290eb254443a80f4a48313842cc523f8c0a185439e523d89b2128a91dc5ff0d5948e60b48f0688ff11fc1d552378f2e0b1a91acfa7245a3abc016852f009a124425688df12b6216c91a43ab80a20eaa91acfdd243e024a919c47106360d4a911c0b524450eae029839c851f448403083ab051d48c60269229892248a2917c21d241148b605d9092a4570134431c49110c6234c47392298a5e12b2913c37f117a25544538310a44b00a490552238332488601980a0a43f0b2c16e8f81243b089c904521b804e485290cc06110af234c42b52178ee230fa90ac0912427218c46988fb09e148460c787daa41f0134013920d8122216c4ad884f2417049c030408d8552022e04580170119482618b82c2a40f177428352058f5e15f2901c0472241480609485cf03cd411602391ca84c30dfc38e904511750966130801b04b11d463a887d8a3ff143c2b651fd8ac61cf28fdc5c322e947e6155839ca3ef00c41b580fa91830dfc46d88c0a1672b9c1018bcc90ff256c43f490da16624328fac777107547ce8f98e811cde059c75851f3a3e6058c0be8f08a3e73d440b88edaa3e3213c8f7c95b10b547b612582b0a3d704a409989aca3d300a482851e78052472a8f2c03d0945478e01391be991b0d8464651e18f321f9a8efc7af0d51477645c86daa0db009c146809320da0cfa0a8c15109c5476e4278060a3a311048e881ce87bb0d8422383dca3b347640bd816502fe39d28ecd1d9030e05cc73451d99d0e05bc77051d7850608ea8eaca31144e1fd451651d386c20f728e8c387090d14ee3b5853aa39f116419d51cd90b6256c42791cb825201828e4c1831fb1471e17591c5844e0b1a494c9551251470e0c081851d8522d646988b4a383143439e51bf851a41424a4c9490e3946f600f825aa28303ac2aa49399272) (ReplayFast.packedGroup 6 0x3f6c249c619061111a66ca8d91092612543d187ab0e3a212445487a51fbe074c190848508d225d44c783431312098c18848e98b9a49a246bc1511fb2052c42c48c981820aa41a948c5924a119a421c4670fbf231446b414b8aba252a008c1511fb23f74491814b002249ba0a7c55f028500460d58859205648e442f8911204e21844508fdd124605447ec808f030600b40088fa7016202b4185800b007e01347e7911b078a499c783814f12863e0446d91551fb500464919261030606ac6c98d970182004426e87df1e0e0c5c0e182950cae3f7c3d2915a8caf1214383835282973f7449181511fb2052c9374533919225a20a5c1511fb2060c0a5450b8c6e17e2145c6a909ba15f20a5c14b10be24440a88fd90aba46ea0a5c6571f4e3f7416b885f1222218449f81511fb2052c354822389ba45620a5c02d0cae3e9c7ee82d710ba435c42c90272056218445088b3229205447ec808f03a636446ca87a50f461eac7ef855d0516136c34486970a16247c185911b078a499c783814b07b60f541118f8106122b8c16186ff043a475c7ed4223861e0c3418580371b26365c299801d01aa0374070822301522af4112c60d0c421cf2111c22f1b2636446ca8d97015a21040df8843044621ec474839f01b60e747e782930c76089248fc0b1015e0ce419d804b009210c41d28b9108cd052e7ee81511fb200b401b855d0cae3e9c16b8859205621844509149011e446c1ea814b0a663e0418482c3043a007c11d827705063f6c37f84d5140607f488a45339b2636446ca8d97044e250c0118fcf007e0eac81a80db015a0e7c186830f0e3a06fc460450b82a23f647ee87a51fbe3e9c16b808f1c8203344c08041123e0c247ed86ff1405036e28e853301b6142a4c0cfa7011e39040668041123e3f6c37f861914a5247e836828d0c03114c8d0805e851705447ec8fdd0f4a15743d587a3005a195c7d382d710ba435c42c902b10c224fc8a4808f1b22365435388ef092212540068493015a02bc48b88e906160c341878965124e247c316920b0962446c783828b130626043618984851712447e7800d092a3e9c6c88d95029606fc43d839f051608bc1b4830906ea2632145cf810c02250c1458e41024a017a32bc1511fb23f740c18656a43f1d2c33085f30c45234e0de87de8e87147446946579fb2487c3a1831709ba217c48891bb0cae45640608d931b2e1e843d28fdf090a1c1c41b821906a61f8c907c12d0529195e42f8911243e1d0c26e91bb1c820c5c9298f8109ba487c42f891110c2211449f920f1f9e13a432b857d0d5a16ec2ff8fdf1fb61c1c49a465789d20c5c9298f810f421e9434b8fdf090a1c1c41d86d90eda18943198fdb0512195a4c3c625095d1d0e1908861127e45240e98d911b2a1a9c35487430f4a1e8c7ef84850e0e157447784950926261c4c8871d0862212423440118356004478380c11b26365c0e281c3052a157444b84911f9e49c601b80550992021a008d0270abe00440a0526f83060252936c89512cd49ae28d857a8023004444b52698a421602933c55f24cb03640a2520ba04e157c44b84950022124c0a2871d22e723241e3495d830625267208275804e02420fdc29706a505467ee8151129217847ef86e91f4e487c3708fdb04ea07ec0fa81f903561b7c8b9886710d247bc470912b1c820aa404584cf12b945ce91c82a906a6022c18584cf016601347e749499fba49948b9926504ea05444a48fdd243e44ac9058e40a4cb09d40a889491fba216481581ab0dbe48e49058fa70dca3f6c05880ad061601347e7926389d224d2905c6df243e030490581f3090a3f7c3708fdb05521354045520b8182364c6cb821b021204bc9308295241549860d581c51e0e497e2b087dea47339044a8c041015909d60a886df12923f746c98d9712a209d42f08fdf0dc21ba47ed8fa7243e44ac72080c1055248cc91c925f025e0834096920aa4bf0304108847f88fe020a91cc019004a1f6c91c8096a43b0b5c895427584ea45ce7d3910185ae25b213acd931b2e487c8958e410182084c10b812f025a11c424283ab073a0a547ef802d06321b8404b8fdb02d218d4783827500421f6a4a8c1510dbe25247ee885910ba40ac47690d712a217847ef86e10dd23f6c7d385b51b26365c8808f070fb6006400e80dd22e603041548083246604bc106920b873a0c641a95173805a3904020920aa28f13a425e5101837a15842d785290a5e3f3c2748633098600fc056495182a23f744a886e91fbe1b947ed83211292216481586df011e364c6cb91011e0e1f6c2b3815900420374070802d07b60f548a3917306120b0c185921ca2e70a8c303873d0f821ddc30b91730c6a1a02303c6070c5e17e28a3c32110ba435c42c902b1c8203340208213015e046c195805ea2030c84813902b220206f4058830b223525467ee894902a23e9c6c98d9724be3c1c3ed801d004203748a380c10426085c0978471090a0e7414a8fdf063209d431a8950a28f252492f8f07005a159c0ac8e4100823e9c42e90d70b32166c3a987970fa612148a3525f90b2409c92ec169128d496e0209257837a02b254dcfdb126b18cc36c48d980820182428c041015d18e646c87b282a324d44b6863903562144190808f10b240ac05680b1009a0c2c7e7911b1536023c190911b09d2))) (q (ReplayFast.packedGroup 6 0x2af622291d2953716bc48e88e2951b186c35f8753094d26ce46f91ef0121263e3a987d4931b1c3c30886ba930b00f430f86bf0b2a129a4c1c4c900aa02124bfc0d902da0502477c79d07b9231e1ce8015821e044c0114007802a06ac0038eaf11de02d472080bb1f4e254443490d7008207ac46348ef800e3abc4779090923f40ac05648ef802a23bc2ae81ab000e3abc0f4891f110621ac0d5803b12a239044bf803f009a02142648fce92ff06ac4bec88310d602b2492c0411c81247e0af818b12ea3c1a477cfd9000e3abc9118e410082066400a81ab245a3e9c056886921ae231e8a289731f0122fe86a871d8f4a1ba4356436d81760b94092801b013d0496172920881d318cc25d4015800e3abc01d8fdd002a057c84880a7017602d41658fa71c8201048a28f8100560a04074801309b612447e784e9024a08ec44c889d205624ec05786a706161b7c3728a9a824b17ec2ff9083098e3f6a074c0071d5e057c84880bb016a3f74092803b014e0b2c8a2855d1f4e39047c0828100560104463884f109a226c45d902b0d121a2c05780ad061e0c340df836d001e03a411b436d913621cc015836d048217ec253851b024e03e21b6cd911b2a0da41b680f111821c7429588be918f3e9c7208f81117b0a0401588898082231a442c04100c62134815925681cb17fc32c4015800e3abc01d8d931b2e005484880bb016a3e9c72091451f020a04072897f09220ac47e784e90c66131c27184a3094219bc30a86050a1e1b54423c7990e7903960038eaf024a3f7400a90910076029c16580bb016a15748a28fa71c823e04140802b0082211c00788bd001e00ac45d88ef109e228c02f80e5046d211e7d38e411f020a040158041110a1a2c4238f811c8201047d382811112088410f8d911b2a0c3c48f884f109a21cc44d913f205606ec056836906da06fc43d89170a3a22fc2d3857a923f3e047d389731c812216020828100562212463c12700bd22f648f889b227e260a444c02b107a213403148859176247a423c0af10ce21b44348873113644fc45990d703760ce402f869301de15fa0c4c30b015d00560038eaf0076062472080b520fe249400a803f009a3f3c27484c911b612fc2518087010a18ec1259046802b001c75781891c8202d483f803b05d600542488fcf09d2132402a88db097e18dc251883f894209e63ab8622802b001c75781891c8202d483f82eb1f0200c4092803b0a4224947d382cb03163c1c2af8fdd1b2636446ca8d9712fa00541858889122a08c62db857a837700c442340158d161a2406c855f002a06ec0a09025016506ee10f821d006203642af81b9037609e40a288851102409c4509187121608c441f8847848246b407d483fa30e00c41b4836d11821c7428e857b01ea151c45e4231806208c41cfc52101f509e61e283c70592231c18f831d112a0e7c1d5839d025a021404184d5055d0056345803101b2157c423883d107e245444c8867016606e40dd801504f2260e11d85fb0d2e454c253498180aa008a00ac03101b220f400a88991106499c1e388c7112a0da413f823692fb001c757818b1e0e0364092855f11de221c86949718f4a1ba43544925800e3abc0c48e41115302d41114189800e3abc0c58f0701b204942af8fdd008200a44548fa7031202740fe892512d2049c4be496981b2157c420830b015e219c43f883f24ce08748b5484185860b1410e83c5108222040a24601a38e1804545492585a23e0411382c3058e180618583c5015e40940a2418991523e9c020805d024a001c757818b1e0e157c01d907f05960bac7c082810c020c2c0c4849112e23f3c1588633098e128c33784e90db118060148041015e219c4368869227e22cc86b91bb0c020cda0c4c02901b2247c43f8189107d247e42780629113036444388470313499c10e9130824b001c7578fd912d202ec7d3892524463904020819903a636446ca803b014e247c05780ad086e0c340de81bf1e0e062417587db0ace22247c080dd01c2138c44a853909d20e7c09283691f9e0dd409b852f1519247e0038eaf033200ec053896901763e9c9118e410082247c43490d712e700ac140806292d3001c8498eae924b001c7578199124a02ec7d392231c82010401d80a712e62604783856712d126060de80ad12f3219c43f897581b205024b9c0071d5e066401d80a701763e9c9118e410082156c4b4c029024e0bac2718f8109d20a047e7805f129714bc42688dd095924960cc80a100321f6c78381bd1365248e47e890e923f0bac7c046078072181a46bc90b0af522a60038eaf109302ec11146ab8756020a303c2eb013d088e172907e82a305c404a40079fba05447ec8923000e49ba008c2290c0d001e7ee81511fb2004442f8911000e060c3498222892b0c5c36d4469848203bc02f400790be244442e90d710c224fc42c8fdd02a23f64008892311ae3f3c2ae8897000e003423486ab092a146c0c1857e892b17ec3d18fdb0bfe3e0487784c9092a39023d1c8db098e005c25244958c9e018a234cfdd10b205447ec88d71f9e157444b800700262184450801112461a7424a84691c81125602a84c9006e236c7ed86e51f4e03040438277053608ec7c044699fba004434e885902a23f642ae88972056248c047805d10a248e421b84691f4e0334372897312f2) (q (ReplayFast.packedGroup 6 0x4b3e00384a1253626147e7804d259e3f6429381830a1a4bbe2978b02a59f364c6cb91fd259d0a96757800708fe4a6c7c0802f12ba00dc250851b25de3f640c182a51f4e0b3c04992f190be244411852618046144429342a592ba00dc75789851b26365c060808b010a0a9400f83ab08e20844930844708960b2c16052ef800e11fc4ae90f30c36182401b84a11fb626146c98d970a4647f439e87b90b3617847ef90770ee249247e7853725db14bc61d52eb8c4a1962974c5e10b354b9e43392e5a3de024a971c75906f94b8638887c30d794b7e1b792af8616189436c447f92ba132423f8fcf009a3abc7ec8fcf030614842978231095a29e6470890e88ff25742648fcf006e3abc003847f1f4e48ac96f802d255e3e041678a78a55f00b49578a7994f2025a96fcfcf009a001c2708d91259d4b76422865ca59f3f3c9678fda9b2301346c892d3a06a4ade43488e1245111fe4ae84c9006e001c23f92b7092e0b9c95652b7800e364c6cb92b7094d11fe4ae8fcf009a13847e78037000e3f6c6c98d9708fe4b3e29784ad11c623fc96e92cf25a54b767e7852f000e3f6c4c2859b0b321f243e185230efa3f7c29b87710b82319a969c5b50bc2154c3b88fdea59f001c7ed89850a36129c2cc861b0b6a17843be837d1fbe1dc42ab80ed01de2bca95ac4bf0c62184424f92978a4a475a8e4c6f70c264b3a53cc16909c6159c783495da52e3abc8e4895d1f9e4b7453c529d8ad60f6c0ad4a79a52e29e40668e411fb63e9c146800725364b4a53ccfdb1c823abc94b91c9256a3e04144895d14f23f3a8d3c2e70d7529e694e8e4092bb3f64003895d0dee3904308849f14f2146c895885f030624448d3495d9c823f6c95a8f810512480c42791ef12b94a66322836ea3934a5c94c92dd239124d627486f712694b7600386110946005c46d52db876a1e028e4d1c925314b6606692d38562278295ad29b000d4a760209121109e47bc95a529b8c3e479294cceaf252e39047e792d325363e9c94c8f81059e0a0494e9202a537001c3878e41000e010401389850c22128c53c8019024e0184427884d23de40ac04b80ad02d206ac94d52d7876a0de2969ceaf25a63f6a96ad02b1b2240d2969ce411f9e010494c8f810512252c9015299a532001a95cc36f12c640d294bd297098e4ae2968c2cf05024afa967c01125514b36176825aa59715942b391d2a5930b3c963c281258b44ac8f89120a5870b9c16152c18016408295fd12b257b217495dd0d723054abe30f803d255e129a95cd29723933f6c7578e41004e01048e48f810512018c42791ef256a3e9c167912aa56b001c72086fd256a13a48958d931b2e29e495bc6090c36475a95acfd91c824ace020920ca56315a439e51c99c82010400380270c3e00f425384e9253e3e9c1468063109e47bc895894923924abe16592ad8d7e162427152aba3e2024a954c6b7254f1f248eb52a5a53a478a4bac16912e94a8e38587d4a41b009c0c1920ca433486447352a1a3e2024294fc2f913114a5e94b8eaea53b47c4895529b8fb63c1a94ccfcf1c82011c0138d9110a2049c8715297800e3f3c720804709b2184437b8a7910c644aa94ac2e7131929e616586ba930b001c53c8985252700cc948c0b5251f0bcc051528b923216ba4c2c00714f24a2c26490f30c223f6c30d86090bf600dc2508eaf22b63e04017898502be364c6cb84e924fe138c7d3850f05061cf404b856b10b240847839027001e434a945d28b1f9d4a362978a32a5173abc003915b1f0200bc026898502be4a264318096a2b70bb48ad5287a05a40d2942c8df250747bc04b4983806e260a940c7c30d6d49fe27480c100aa00dc2648983094248e685284bc88ff0be423f51bb85e641fa8b5c5130a7129e693f8fcf1c8201048dd818b1e0e0364003898502be00ec93c8fa722d63e0414082f3014607f491c812714f149fe7208041237600a40cc8fd903163c1c003815f09220bcc4b4527d876249ee3ad8378a4f302ec93bc2ff20fd46ee7208eaf130a057c013800723760b9c7d3809710ba435c1768f81050222228d3c6f70aba469c35b5273807a187c25350ab8c1e42aa1bfc92b06fd46ee4c2800722b646ec939527585860c2c19c52739c823e9c7c08281019a275c91cc2b1241718448d051bb800e456c7c08e411d5e009c4c2815f012e218445092090dfa08748dd86baa3af47f427151bb8bf6184411d82891fb5469e3d0857ea1b3143429c49898dfa1aea4c2c2cb130a26244c8c033016a028a4c4c0071c82469c7c089850052062c78381991fb20b2c0af907f0176080c7d38281008243641658969015e0c9c192899113121bdc15850d9808200a486c8868a34f26140c58f0701b206647ec855f0596057c0208600a3431bdc35d516b807200a430f84a72106146c2638fdb051a049c8d3515b807a187c1138a8d04be096c8a9c3b106f111fe01a86fd01820a6c1a7923306aa0c64814847ea12f15742bd5029825e40a2118c55d046136568a48090930b3abc165815f000e26147c0802f059e3e9c18b9209131a1bf4162801b0d7a1e5c5468d9506a20d3406082771c82425c8e9814d09c613a40488fcf1fbb217486b90509b2b1e5c238848523a6063c3ea4985859600f430f8985151a1afc35d86f90faa1e5c8e24985859626126c8c30b2469) (ReplayFast.packedGroup 6 0x1e542715319887212c2267c4cf26314f4e851909b09494f4641c88370e922a9a9e7c5df0a0d4f3621e91d2a7971e1c25853c98eaa1e5c8e98383088a48d41bb53c78862119a9e2c14907b9310e6218b8316fe190c5be4c43a78a19443258c42a78b312c3228c4692c313b44b085aca7871bac27853c189e24e3c05753bf8f261f9a9dec0bf01494eee3868500853b00f41138619053948f601e923ca77300bc16e8092a76f000404853b585ba4ece2ff9020a76313c49c79034a75f23bc16453ad85c2089c2b3856515160b1c18a91d2a7570bdc053537b82fa4dec9c553a98f421af215bc039056d4e9e0c785670b314e9606a87daa7470e8413046c18e1e00ec17f86110d814e86013939f82fa02429ced21b09dd4e6e0cc92f48d83029c25385950d814e662b3815a923f247c42644df89be4e5e4888578a72747bc9c988f309dd4e56291873ca727011c42c885d11ba435c256854700c14e4648f88f0a71f21bc47d538d912e23c29c5c5d309dd228e4518940a5cb1b8c972538991e213b2972c02b261e13c490dc85711f53f667ec921aa47b187c91e4fcf804e3c1c9728fcea70b238447a537ba1b602427e7c047109e237c7e75317a36216027ecc0470122216442e88dd21ae3f3e1b7864924053d3e47c84f09e0f009c720c4f11b2f436c0494d93867202c42ecd02b11550a969c285d926f639040198fcf00aa365c84184a10eae4e1c2ec937b1c824c5c0af8033014e3f3c02a82a51e9e364c6cb816102f23c1c7ec85670a46496439e802307b6037416481590896073a9c3c5f50be6008c87484c0a70b4dec72084c91f9d4ade459833e9f9f4adc7e75383803a022295bc04d256e0a947a79381809a4c0a9bfc4a1097a148c29c537d82be45129bdc2a500ba176498b815f212203442ec931702be4d129b8c28926e14de60058062a6ef136484153758f2e474a9b9c02b26194dc601585ff261e410e821823aa6df1b9419c536d809a02b29b5c5c3036a013429785af12424da64379302a68f04a49a352cf89aa4b3a9b3c5af0a5212f29b2c01d02b54d8e2b39248a6c3064c050535f85e60b0a9aec3a30ec14d4e07a800900c14cfe06c911ca60325449808868a62f176401d9353267e132425090830eae015498b84e926aa12f29adc0b705fe028a9acc8ff11c54d5e5c88464a6ab14342935353854a3d3c7208121262e3f640209351836a16f4992534f8ad615a49a4c6090c361cf299dd097260621bc48a5305a60a213298bc5d90076364c6cb9349267e4c5c02a84c92106128499d84bea62f4d248bd8f071c820a947a791cb805201048e5884d20564c5a945c87f25154d3629f84aca69706b44a8534989d24cfa9a3c041264d4d1601d934385ca029a99fcfcf054a3d3c091933ea68314bc61c533f854a3d3c0269326a09b00ec05b904ca67b2384440533b8be64a5a99cc52f0b5d4cde2fd9020a66b045429e51f9853247e2999c55f223a16f446bd02711ad4cc6996857aa65f058c2b081af0b5e246448d887f11c2050400484aca65b21e448a52cd844e4b32995c54303c14ca628a853aa12f16f484b531f8ab6138a989c00901e94c3682292a1808e252a8e6c84f23de09d28c6c027261a411288ec1af0ac205027edd2a123953abe01e856b0ad2089425345d99d5e00b42ec49258abe06b40a0887d90fa07822eccfdb1d5e17647ec82a51e9e05f4048885f1222224442e91870b9e1484091857b03c2156c0d589249fb717647ec82a51e9e3abc783855f035a44727d3c041239925f62af81ad12fa0502492ceaf054a3d3c7ec817d035224927c0c01f04b9197e36d865f0db924960ab80d50f7314848c645d9854a3d3c75781751fb624941528f4f1d5e364c6cb929b005a3e04091931f006e43cc25086090c36148c39e87b926524c4c8c3885d111e025c16582cf0d7a3e9c3888fdf0bb206d40f05329854a3d3c0919327836a170c992d30326470784990c89110d54c7e49282a51e9e048c0659314a63b00d404280890536033a98dc133132d4c5e0d680aca60f036407a4fdb924a3abc9838fcf005a0a947a7817521ee21748c3931321ae4c5c7ed91cb1c824c6602a9038a62f0a947a790f710ba435c016931721e6048c0308e40a6270a947a780090082390401b9312a62f18fc1528f4f21ee21748c390d702ea00b409180611c8200dc02a84a10a36149407a80d5004617d44a18622a62b04cc4d1502d815a40b404853138942146c8c65307a60e3aba988c121132d4a7e30f929e924b2494757530f85124142492c2a51e9e4c1c7e781751249252609488d8924b132449282a51e9e13244a48e40a61b213c985d1ef21ed4c1e02682a51e9e4c1c984d30510b14c1e15290f71e9d4c168159303836a02b24a4c027239a2522980d0d7239540e62749038a5ff16ec2bc52f98076261617980a6854b261415292f925fb00ec05352fb806602d405052f9800e0bcc15252f7860a00e405352f581760bfc05252f381ea024443b885ea5b70b3c049495d845a17e243ac74f25b50a96003895d054a21d4967c61121e50236060808c90eb0a9426a895c88ff06f405842a588fe3f6c4ae8eaf000e00dc879929b094217ec304861b1f02146c01782a502364b3c93f8fa7059e0a0c9798fd9030649bc810885d001e21d2979c055006e128429182a7228d)))) (q (q (ReplayFast.packedGroup 6 0x30faa15cc371522154461d542781360c2401a80cca8230e54a085423a28a026c1bd82c7085623baa0dc6f90d6e1a0441d934928330e043c140b3809a02ca80bc637202d2a7e4f08c11147109b654f859f0a4a09b2573d41f01b250aa55cce7701b22ae2570ce9115c62b8434e8ae6a6bb0a341418e2c9d230b5c16882d51d212ca6a118f2890471be435b426d953e08542b3856508fa4f342428483042609b437c86bd05e60bb43408c59063a0c2c41186f916525032625c74126b92ca635b84970b3d2c763258b1c9047033437c86810d6e167c2b38565279a158c4118611092e4d2455b82af0f0644541c78c5500aa14eca138c11158e2ca409f8b6c9823194c3248c4a958339b406c9434957339dca0c8eb290471be434086b710462ade2b185650ace20be3088d212691208e06686b70b3e18fc157882300aa125c88a48238d6e167c2b185650ace14dc24b93491822509a340c4e108eb1da43b386d484db2a7c10a847d090a11d424184e1158209b436f87050dfe208c36e830b063a167c10a85670aca4f3422982130d022ae455b80cd188a0b2ca0d80d9105e50646b4482f89c247f41ce895d092e50b406c882f19cf01340208e32988b029c00d82c6956f0de497d8c45156e11fc433887f24b92ade55b8eb4988b158c2b2855b19ce348c8fe822d12ba31141634d239a46506e19d88ab205611fa7a7c16f0129348e4698ce299cf0b2c1638227045a47f467382d505be0b6c7474ce79ad20b5c6734ab98ac615942b38ab91e52348c77f8f0b23fa0b54116895d06760b1c4558c452056488c05780411c112ae61bc85630aca159c2708bff23fa0e74116895d058e0b2c622914524460abc24b941b285a3d3c55c542d80ae12faa0dc2a51c0a3bec777828d06d62d8a622c22506112ffe6878d111a4e2ffc16a92fb0676335c4b788ac97ff328468d8b4380824f02340c2150ace15949e682130ac6156c1b182c70d02026c882803f16864f0468b4b4381b220be9e0942c8d030b2c1c783650612033401a8943220a14ec036942701b2234ca0c8ce484db08545608821153e159c2b2847d279a121423a84830426138441886d90ece0c2c18e882f04da0b1c5ff91c7168617e48fe941b0cfe1a0403f8c450492132ca14541b86be00f412e84a300fe0ad2690cd9b283634825a1c2151042138436c830b090611d4418876704da2ffc165859f0ace159423e93cd090a114c2b18b43044950de78080d9286150d6a0c8e9ea8633c04a0c8fac9687138436c830b092e50345a1541d929a22aa5a1d41d286a50bc5a18d0c97ff0b2c41887670b3e08542b3856508fa4f342428483042613841849223017a026c1568bff202e12ec2619107007e507424b8681286250d6152941b1a2d50c6a188d7f28671bac9e0541da83a3492a18c6e327812ffea1491fd17fe17e2a14c38f00b644125ffc3770b3e08542b38565279a114c8fe8605092e50a406c8bfea85f1bac6075429892e2ffca148c11285750ac371942da82605ac152542ba8421baca0c8faaa853001c6084bff8ace2ffc0038ab897ff50a47a78bff054950a6a0f8f1527623c725ffcf4f1e223bbc297836b17fd3d3e3718c0f1df23ba49728dfe981f0cec4598f4e905f208441887670ace159423e93cd090a158c607853b071e045c08891fd045a0b1c2fc802304a620ba607c82110621d9c2cf856309c214e41c7811723fa12fc11684970bf120be04d830890431384410882f0da92b0654f82150ace159423e93cd0906158c3b48c5918aa2b0429b86330f052b0610a8483153e159c2b2847d279a1da462c8c550cd650341858625158247f43c18633284e2d0c6d49035009a14bc43488e1095d2d0e2df8b05168604fc60754279a2e344c29785bf186d19ae3358782a84b0364a09541d86be367455bc1bd02d62ada560c76918b23154317878295733c04a0e8f16800f159c0038f291e021bc478f4007a8460364a0c8fad0de2001a55bcac1156e0fb455c5423a8363f9aa10d41b0549507e77f86eb1e39507619d85d9206930466088b07027e2d12a0dc0d9283305aca09c47f18bb40948694c59859245a41b191fc98ab1b3c3638830953f085427085890f8220a440e882b0daa504c3b1ca9f0ec631542a3854318b9315662c854d18cd1d8e2a787630a923152a0bc663215936d681a8db484db008400f801b023209b2623c3ab0111311618482a301992df65be8c47188a19446264c478c9e194c6234b7d97022e0c3268b7ca82b1bc427854138ed2158c29c838f23fa18dc29b54118716112c8b491fca81f030c3ba540d89ce1c14280540b8a425012a04c6eb09e54e3634d938d09e5501e01980b5010950160c193e1280741a42bd540180aa12f29ffc55d11754ff6026836ea7f70a3c89553f98b7e13ba9fbc5cb09dd02ae19d88ad115647bc8158093000202aa9f3d1ef20564f9c04853f58226042404253f3810a021c1349046a6b700cc9ad53f1921615f29f7c3bd0565440e881809692ff157c4bf53ed85e60b1a9f5c5210461137e34e869109bd4fa64438914851f009c0208851015a4484030843701fe0c8c131828ea7cf000405653e5879e4f8e0ad8021058d4f86016818301214f7e02384aca7bb04840b080d901ea21c49edd02b26954f661e7815aa7af19f4553426d80464414136839ca7ab) (q (ReplayFast.packedGroup 6 0x1dd40638203107620dc3a58c8d1046493418490cb058d044e008872309c2159c2b28015033606642c6856317ba094c190854b002a066c2b38565063e474c185815f0226094c3bb82d7012a2184459832117ba00440cc858d0b16493418482c70036129c3ac874b21fe114c101833b13ea281c4f986eb07da0a923bbc11304a60c845ee80110ace159400a819b033216342c58777063e474c926830911de0b1c00d84a70eb21d2c87f820313f6267407789f28eef094c1908bdd00221c8c27085670aca00540cd81990b1a158c2a5411384a60c845ee80110e4613842b38565002a066c0cc858d02be158c50081130616152e88d8c8d23a6152c9e286dd07260e4406687770c7a14e402a90e49403094c1908bdd0022159c2b28015033606642c6858b154e49341848e911402446c16193c500361d2c2534a0186160c7418f8ab923a60b1c00d84a70e9643fc62a82030906280450282af0c96275a553c32102be1bfc3bb883b278a080c88d830b202e1bac5dc47798dd6256c30bc5bf2711094e5ee80110ace00540cd81990b1a162c0af855b04a6185c3bb87790e9e2a9c24283170e0e20dc64682c92197006c2534e6d8dc613c24add0272056256a553caa7054a3a8c77d8fbf005a06f416f90ca954f2a9c7368ea71d52036437190d309e22b0644188f6954f2a9c1658ac1187e23ba560c2271516097c12c831d006a0ad2553c0950ebb47bc47993f88d2b024c37192128c2f094c5ee80110ace159400a819b033216342c5875d19aa4f1488d90ff090649341ba425397ba00442b38565002a066c0cc858d02be1d2c66a93c522360c2c5608253054a3bec7df82df154d094e2b38565002a066c0cc858d00221d2c66a8bdd278a446c1858ac121fe080c2c5815f0ab600b40488859205650943658bb9015e00240069431112e1b8c34a8ae70c2e0c241295425805a02448f788f31062506e36f84f0a78b32349e6883499ab1214383883a97bb0044393871f0aca00542c685632692208a5ecc28306d609025dcc9ad147e20be2a78a588c071be435e454ba78a4f3410c42538eb21d2c1298bbd17721534541425384a603bc5ee855117b1094e2a58a86802300542c5943528720c5c129943f00220b1c17682cb0b1a208c2c5819b0332057c2b185650c0650343ba820321fe19c4a0d460390461be4129943b061620bc2b38ac1202e509466a8e6f1cd647f41b5860315721bc41418b69142a300403f82b0a02f5094739482f904620bc2b185650ace156c9a488d31a1920be41185fb0ace405c41782a51dde345c01791fd06d6025c30188611e3a22841418240905f208c18585630aca159c04a91ef11e6505441752838c0647f280bc30b154f11fca09886700064a0a129c76b0eca1d8a124c041009a37ba089d4251cf10046a1a9439062e00540cc819b287e0b1c18482490aca16342b18011040643fc30c94190449004600a819b033250d4a1f82c728720c5c184824904a6044c125831d0b16086455386ff002247f48829017285218cc41094410d09405e00891fd071e158c80b808b0a7619c43b14aa78aca00540cd8199286a50fc1639439062e0c24124825302260864241831d0b16158c112838f2886405c29d8aa6a88744142509429096a2a9e3c187628cff0444011467d946e27843258a3a849350d4a1c8317002a06640cd943f058e0c242c6943b0b162a9c124803d04b90efe372800684930c5c18e856309c209241df91fd071e0e04a149105056a18cc37f867f0cfa14e425d467f8cfe510625a8762877f0c5c18e801112ba0efc62a4aa7a86a50e418b80150332066ca1f82c706121634a1d9017154e50f2a1fc363045a47f2a1ec227006a0972a1dd0bb06f20ed487f5017806a158c2b384e100aa250c88280e30222405c8fe4aa78546005401a9435044e0b1c089858b28721634a1d895d154e3152a1dc56323fa431c1c791050a7601ac10c88210ec550e69e58c58a86b159c2b280150336163464691d3279a20dc41a83830dfe1e0aa15c6370985509e0758c00a847011c91254119106217c04b53cb89c24ebe3b487670db945fe3ad837a8cd719ac4778e91187f0b7c16e8f7291df23bc7d682d91ef523be16982cf1f0d19ae560826d9d223ad412ac2cd1d350056136856704aa19ac4778447057a00540e848ef8cd609541368c3f0227159ca0881d10736044c0878c590572008a335c25504da159c33588ef058e0b141b1822d063e07441cd91fd187f1f04292859e8cd7159c23e87c70856109c2cf835f0eb6111c0e8839b0226043c8bf91fc84ab159c13690e100361ecc0e88c3f24120b1c477847d0f8e10ac10d859f0eb6508c1bd803504aa19ac0664c3f803609b42b38c3f05c60c5c9d74c3fa79609b42b3801b0f6607448708c3f08fa1f1c17882e90b3e509c335c39b071e5034382883b0e9a19ac4ae91fc987f00ec9e58c3f250200f418453cb84da159c00d87b303a20e6c1c793cb23fa17cc27085630aca50ac36c83172692094c24d940d284d50ae12986f90e0a1c1ca13d427007600dc0665427843611f4242909306114f2e3e087570b3d1ece225844705911e1e3c393cb0f6624244b24c3f8e0e1c1437c801b04da159c47794270592086c18f86c7105607444ae859f071e0e6c29291fc952f50ac61f8a930a8a2a5a61fc5490a8e) (ReplayFast.packedGroup 6 0x41be8378094a24711e4891409f832e0bec04f546b83264882a34c0dd0386055aa33c3b106e918061758600a8cb05fc8ba546385d22a2aa30d3850959517e0b88140a8bb41a404a545b860650c2a2cd12d27c113d62dc84f4a8af00dc2525455836a1ddaa29c6f109ed51461e782c4a89f175c0948bc6a89b0bb48e2544ba3c2138a8d0c613060a468296fc04d2056237496f80aea8930c1c052544788b20cfa9b4d231009a4da44735445817e0adaa21c0470a5e2a6c25654418abe059c0a0543b82fe16f42ae9204a8731754277543789aa43caa1ac4c5093d4d9e2ae88ed205616f498181b5007e4d9aa18c227079e0b1a1b7c04706dd509616b8092a84347f42cb541f898a1282a08c0bd2111500e04284bd2797043487a4d958afa365448a53c5818e14229d6c0e10a314e263a98526a3eb175c0948bd309ed455e86480908d731f1435c5125a806025288cc4c723c943fe01080dd0f671ecc0e750e5804e2f1a871c02d2429432e85d8397211942ee03d90eca16b139429d50178dda13da6cbc1e7216a43da691c07d03fa04ca56cc36b059a2b62690c18102ea3d4a66ac20900fa04ca62cc16f12b5212e01d84a6808b01144254c55a3020c2260ec4ef0596365a60bc8f709dd304686e809097ff1bcc27b4bf3808248925eec36b14cd2f4e90d806681d313a40744bcd821a14ea119c233046a10125e3c041273a01825e1c0171f012f0602080789767175c2774b7f9f02020a594c67b05612b9e01b84a6937f265c4db80ef137d2b760b5894695b7060416c8096957b06640524ab9919e101255bc58f0ea61f4254fc19d014d24ee040867b09b122d637586e71f5d216e29c876287ff08941fcc03d094d0fbe1fc83ff07de2fca33ec67d10422b641f08adc904319f41f283eb176920666088b830c8e2dfa3bbc041123e018a397cbd517a619345eb4681818e1dd20a2c0d9005a50440a2467d95b62ecc1fa8bc28a970dac6a7449d86c20d7c410426d8eee09b224cc8ef1d510efe2978ea087371f048fa42a78336109a129c253179a2f041f08bc684a7094c5e183ed1769094e1f383f7176507461468b8c80f3009c42d401582120742008c1bd1e29001e33e80790022001c2c48525054e127400a8389077247f441d88350d86257200ac007054e1264a06849d002a01e42c48cd50a4a162c129867d002215942b38137073604248fe895d18aa31649e280cd08fa085a153c0070a4a1624129807900220a9c87f8483026e0e6ca1f8106854f19f4003852500f2162400890a504a6158c2b2856709c24f2c62c943f23fa4f14083847d026e038c41d8835070a008c361895d092e12ec02d410b983230742a28c16802b001c29285890b1601e400885650ace00ec84880a704120bbc41a90ff278a1d9c62c4007800e167c0cc854a800f27d4129867d00f200442b185670f421f0c2c687c1103200541b691450076424405382b1094e02f416585fb0c460a9c395822d0be6041c085830b0d02001c1df8ae70dc63ddc71a828917190efe0038567077e1baca10941e8217159c2708c59191a1b72083c10b020e008a340c30b0562046c0718023007e1a043978b2926ba2e32397c6ad126e250449f902b116a23e419c872f05020a0c9e08e568e5f13c423f8eee8d0350dc35686811276435c8ab4681a78238d200ac67d0f8220642c687c313ea094c2b185650ace138400a84a70e5e4eb4112839b072a1a04382882b019a074410b48198dfe124c34091fc802b1f043e185650ace138400d803d002a1da440c8c590586323488c830890330c5c18f830923a60b1a397c623045a17cc00ac72f0daa1b6464680148e5f1c1c40c83090dba19ae55e82c684a700442b18567244604b401b80e304a6129c250807109aa4494011822d0a961f0c3e086228a9727d403c80110aca159c2cf8cd5278a07fc41d90ff0df2446a129c5670ac6004409680e3006e04bc33e80790aca162c2c48525156e20d4418845308fa4f3485d86df0df2004433e94390a960c2c03c8cd50ace158c09680e3281e488c2ad8a9f04a619ac3974ab78ece1f8ca1f83ab00452a7e03c8cd50022503c911867d0aca159c2ad93c528720c2c2a590ff0e561a0422986df0dfe188c11382c705961cbe6918bfe8cfb01e4008856706ca0d841c7836307161c9ca1c82c706160c5c0e88ab9244600dc011806900e201bc25090f30b16162410b8c5508fa1cbc18486190cfa3482397c72f0df22a7c55b4bb985de0a925b5c04121c602ba55cc01107020e3c09b4aa7a8663332500c31d063e0e724fac19b0f8e167a410c19b08fa1f1c212409b85062e8203cc07900220f043b285630f061bfc04d819b08fa1f1c41b849323fa2dac1af8424892718144fa409b80f200441e087830eca50fc2b28567092606649118137150a0e3c1c98109021647f48e980230c5e3114410809b042d124e1e087830dfe1d94a1f856709c2280433086d90daa0c5c64682c70c22124a500c379287e27d48fe836506c20e3ca1c82c7026e0c5c129830913f71f0c41149f58c5e257203cc01107821f043a6874b0b3e208c0cd819900f11dde16b88ee8a970c7418f902884a74494037943c82270c244fc40798aca159c926849f094e006c03c81370726474c1648015858e0c5c18440118ace00542c5819b0b1a066400881130e0a))) (q (ReplayFast.packedGroup 6 0x545c47388571292508c7eb551792923f5ca8ac04724514eee26893baaa2752ac42e550f89a218442514863808e218aa86c8dd2451513e2ae857e982f15ec55ec911182d2526a868eb7157a3f944a482a50b96543c939884b1f1218447f482892a26513c7aa5513a4f23ebca299511a436460aa27d50f24e63e240158949289e0a92a87cabd1fca252415285cb0a36543c87e885710f200a40939352aa1f543475b8abd1fca057c0bc93bcaa1b2af47f28949054a541e2e590dd27c1252655e84e512921bec35d86bd0c36540e9ea87d492930bcc26284e525363e2455e89491f5e0a04165802b1d6e4ab6049885d21ae222291cc05d0191252638982ff0a0a3adc0638948957b541c95684e5098a4a6c55e92390e260bfc2808eb70bbe4c7c7aa5239aa0e4ab427284c52472140495ac58309c548e695684c525363e247d782812a0e139455e812700ba1c3435882b10946005c91c8a7a957b3e24093805d256a1c4c3868faf05623fa41468b5314f60b3c0998eb7017a2af295ac5010b1e1af2956c4e92a0e540c6d38da3255a3fa426386110946005c95a52adaa1a0a341448faf1f12187c17c92acaa1b0a946d38da309c615949a4918324361624a0d86b6aa0f49cca838f891fd20a24a869435054a460c86b88f527f154366d38da32a17186c3049509a3fa4922a83c4c72a0b184424f55038ac64922a80c03709921282a7fc289294d53f698f8eb6a9f703ac033547d914223e427a53bd9eaa181e01d8606a76b0b949de4607a9420a9497c8feb28fa181c9da8f88a8fb0db445a53b5a12202d405d8e4929523eba303d2f91fd600e4113860705d6528416180b501760a941858e49116a2d0a9b7c1b50b7a1574a3e5325851a3fa24a4cf551fca4e8442e90d71eaa009c4a44263a3de23cc42c902b09e202bc056832b086e098c913418983120b0a96dd05925b63f9405e80c3018e3adc7248faf27ae009c0498859205623b427387010a0216d42ae885106161b6c36c87dd0c6616b42978fd6a63f05d49a352db89a21c042ef84e70a013f762868536868f134c2824345a76a0b74017809310c247bc479885d21ae216481588b3001608bc347808f1fba0c241a280631c910d1696d8345018203141a183471eaa0a9437180ad09e607645bc52dba4ea39b415252758e12134c817522f90ba435c9bc4fdd843a48bc1618faf06164dba570cfdd012511a616e822f0d1e023c190830908d2134c2688e4905623fa414089d70dca13f45ad4469a5b63f940c18ae125b63f94047822f0d1e0c8418484e705ba00bc04b886110ba217c45988a121ae244498f84691fd20a0c372823b043a49d2234c4e70e0214042da857b0a36128400b803711b639247eb8281008e11a2570c68f25b61f5c7f2808f045e0c8418484e70bf617fc7f4870109a240bc280818315c208140d452db811e08bc34783210612139c16e802f25b6392414094fb2256218445093250bfe3fa438084d102ea14042ef8f54a9f7139c96d8e490502023c117868f06420c2416e802f012e218445093250bf617fc7f4870109a2140424f858f0b222b82992c23b043a138c2b385650cd719ac16152db89a646dc7aa80c322e146de01792db10be2444273931f236e4c947f251b789a600dc250851b02fa46da9ebc2d7059e3fac94d8f88a64b05d487b885912b645ec7874c4b836a4c92299c0b909ae416221ac2f31fd50d5e21a878f078e14cc25841cd86ae073462551f38176422a8ecc1830302390a369c6d309c5439e0b4816d1d99413e8ec91f28ec31d6c87343ad875a1d823a0c74d27ad19e633c908086af1d041ab43778eaa0dda414c8290776413aa7cc7490ef953de09d8ab6a9eb1d2c24754f3a71e11fa80fd01f047d517e2af945f21920252a78c7c70b3547360138041239a018a126c3b10eb209341bd48958e9e53c2024c04900962252a78c3b50f052336466885ea79f1c249e754ef8e221f1435e54eda1ae017aa75c7cf0d7953a62da84f2a9cf0c2c16254e582ea025aa36c0b928d9538e3b88a4ca9c30ee409a54df89ca5002a6ec74d091d536e1c98538a9b328eca6bd07b2102022aa3ed47d0b5d53560de90d3204a02caa69c5d9067553460af91b8a99f157499c54cd806a0dc414f8256a9970bbc54f54c9833a5272a63c193014d531616981870129530e01792daa8e301041469470a7b3159c9ec54c189fe2782a5fc30b28c54aee95d8880a97b1f3439e511f8ace065488f404590ba435c8c2404380860112a5dc4e509c552e61b882a104ad52de0c08096a96b0b34a2351b5a36a22baa59c30b22c152c68158616a95f0104a56c8692957435c91254a98502529e0159474a94b176419c54a385de0292a4ec0392939528605e80a0a93f00e418080a2a93b0c04053549b84d20ad2a4cc7b70e7951ce0239472a92f0e5c156549587660dd28dad0d72369524e1658a8aa923048c0f0548f80aa021aa46c5290985522e2908554a36346c42be530180824c02a44d48509ed06c602481b10159247e48f8060a90f01048f35485a61623ca8dec01723794c3e015930ea907239c43780aea9031394266947f80aa12faa3ec92110de02b2a3dd1a301e551e63b88a3aa8ef0b04010815aa8eb0104a39c4f12436018aa38c4f124364482a37c4f12436480a0a1c55f035a050aa36c0330145) (q (ReplayFast.packedGroup 6 0x295c910815f009230662eb9490809301240d68f0e94af44fc52b8fe518320124787855f08ce53448484da189de2ecc60cca570b963f92233c60700923c3c0808e49016e02d405c8f55054a06b42338c191fd52b062eb945288cf040472488b508ce13c2303c0491e1e04047248607016e02d405c8f55054a175c0d68da11fd62b04277803f272136860808e490c0e02e415280b51eaa30662eb84ef00923c3c0808e49006623c44c2815f12b52b0615281011c921a3c45a84ef11e240ac05680b1009a0c2c7eb84cf09d21c6c25e86db20ea2d124e7c4e50979181e0248f0f0202392456092231fca181c8b181bd0b6e273c0f78a348c0f012478781011c922b049118fe50abe0a942e5860709de057c479913f23712b067aa80491e1e06b40e489ce886b2ecc5608878809310d40c58c19054a064c0248fe49833040472484d309ce10d40c581930202392405c85e90a051e3605c803300aa1394266940288bf0bcca3644358202392401986071eaa458c15280a1014e02dc22f8435116a44f222fc8f1205604047249163054a117c7f285670c0e3d5492493811fad117e0808e490c0e3d5401989851fd6174c0808e49036a4c9422f90f1116a1b8c09280b720963fa222fd3250aba23c481588ed015a16bc01f804d0a52451c7eb40499eaa174c0da932509d615bc2f5855d020239246d08da5146a13bc4c980b711e623c49ff8faf091640ac4768c19015a02c42d8845508be1e34024896726314c960808e4909de119e478902b015a01342648fd68087010c46a8466a26308741859130a36b1bec283518b8b0a138a82ac0412605369e273918a90f3058499f465f860a1afa131d0fd10ae21e49a941018202197c78782631eaa062c9de426384c60a944a4d423290d197e32f8101129223cc478887f2056369c7f290551eaa05b493380410c0e02bc1e2809d29cd41564a493db11e1369e4a488f1205604049a58a569b4705849834a579eaa06649de49498cbe25247f58263054a040427884ef116a02ec2eb8f548cbf040483f82e514ae3e24015865f1fae25247f58263054a3ebc45a905494af295c080907f22660bdc6d1465f8202295c84191b51b4618648da865f1b47098c15289491fd622d452b871b1471197e08090910076295c25084e9236a41fc4a484e30b163f942878faf1f120a040158263054a3fac45a90830eae17ec0af82cb1b4e368c302873d0f3251f42b5865f04763c3c185800f282546d6111810094af040483f82e504c60a944a48feb236a131c7f486e3020241fc02e8faf0e360a344f682b1049641f45298a590c86295c259826b148a42342a489aca36b040483f89491fd6098c1528fd705ca3ebc45a82eb1f1200ac82ac28128e5098e080803b04c641547d7516989ca13142824b879352152452144698e9a1df2131c4e704c63fa41468469020200ec4a48feb236a41fc84882cb02be2e1c7eb84c5283e420c281851b0bf616d495a8fe529fa22b49928339061645a2a7ed13f21aa15ec828c4dd0d4d2e1e8da804109ce098c7f4828d08d20c84080803b12923fac02e802920a2215442688b3108a237499284ad1f120ac429485ff13da27844f4865d09f2125c5c351b584c63fa41468101017a3d548da94fcaa3752cc81a54fd8082139c1318fe9051a11a4080803b12923fac9928f8900560b4419c830b22d2131427e80631fae4f0e96f884ca2d300ec84184a10eae188c39885f322d21b7422487e6a64b4c94a598338a64b0b2c05384e322c24b968e3831f0f3a05348e9503b801608ea131c10100761344250851b2106181430a8da71b46139c380902f0a0202f41314469820200ec4a48feb1b4e368c36f86e51fd2139c26885050a02420c25080bd0c2a181428d82639eaa010495a8fe509c6143c39e856b1e1e059c99d410188d2040475b802712923fac81d8faf284a217486b82631eaa04a4033828d05023fa40c48f8884c73adc01389491fd6509442e90d704c63f5c23484c500824b6c992912088d311a402e80cd020111a64a48feb1d6e009c23493c3012511a615289491fd6098c7eb91ef11e6217486b84f10dc63fa446d803f2449098e75b802708d23ebc97282a504c625247f593c385ba546a972c4691f5e040481dc0c729fa3d52234c9491fd63adc01394252a3e47bc7f488f327863f7c0c484691f1106262689524820325247f58eb72a3a0a9408081891fae0d1416e8f8924aa0b5c7d74345804e098e9c9809283130a944a48feb098e3fa41a28f8904c61b8ca384101aa3a3adc01389491fd604047eb92e52a4a3e2416e809310b240ac274903b11b618cca93803f06120622a93c70320d54b9615289491fd63fa4371834514723e2492a871a8203547415289491fd63adc0808fe925ca547c7c48263a4aa3eba080d51d054a011c75b802712923fac6d08da52a4a3e2416e809310b2217446e90d727be448403082850202098aa8ed51d1d6d549630c91e4aa3b547482c951d12923fac0138fe9068a3e248f2803d0bf6128481795210dbe3ebc14694252a3e21847eb884525d61394a91c4bb285a4362a90c709205d54764a48feb098a13447eb8fe92a3e54747d7551f804e478c8f89424aa3b0d14a8dd2551f115466473885724490d164a48feb05120d12a8bc5fb093d508e86b88f5176549de05f92769293) (ReplayFast.packedGroup 6 0xc2c0594313999233141ce429185220c4c1a553cf818e4f3aae1ca4f040e28baae0c5df0b3556fe3d386acab7b22e421255bb83023f82adcc1810549247e020891eab6f1d9c36b55b58aba15e29e7c4e7279d56ce1af8361084156c626e8578ab5f1e9c52d55ad8dce3902ad5d4b7054956a689591f111b112ce2598762ab4f01547d755a58eca1d9c41c559da6da3e3a349c6930af10426084821aab3356642cf559b862e5672084c109042d5666a6e883a852f1c5c27486332b3650b4acc8296ab371c5cacd55a3a5620572ad0c5e30a11567e43488e124611aae81486aaab3b0b8c1a8559b89d218cc81c8685285a01643bd839d2b330c6c3f186d6a32f492436d8565232d565e2ee940c95272a544d184ff152556562b381950b35564e373912eab230a8c888558f9f2e133c7c5532b8a7e4caaac6c5bd24d1562e0b781631ea554e60c79538a207060c3d29102a2af497c78e511d82c6455c88e53918dd24e4258cc651163156262b3815ca23b058c88e5587859e3e42ac2c1691e51560e909896cab030d841b182c8a06700d4819557f824e05b407a557d8f421092abdd3e912fd55e688486acaaef46ac276492f925e1962abac2d50f5e1ab2ab9d1f92052022aab8c2e9084d55be3d781730af955b62df8a4a887f10fc244556b91ba5452ab4c45b1ecd077e0d781df10f1550e0919542aacf4e748225379a6f208daab2c36b046d558e37582d5288d558611485f8aabf0ca40f2555d84ee443e01c82eb221d255e16a87af051705fc145492b9256255aaadc22705d20dc412f55598fba1b72557caaf191615246355557927e1ab229ac441082a121a22ac0dd004506de1af836304b904761b58bb6820b11540db81e301da079206bc29f05260e72027c0d7009e047429a810496bf0cbc1928b5ea39f0b548e7554f835e553aaaac4cf1d4d554e37186e71f955546522807d1549553e0b29174a3bf0b548ef494186020a92468c8d1128154f6a9e86acaa9b003c07d554b821203743ed5015845640522e4c4630b92078aaa4c2990c6a1a12160c2270581551e06e815caa8b064c2b3859caa8705dc0f342c1879e0ba41605541835e15842d7553daa7a0cfaa9fc2ef188b0f3c0c88c44aa7b4354456553b832654e62b38158921b05fc2de943b121a45d2a9bc16902ea060c77055358abe05c42be553388f210aaa98c18303023d42a97c769098554b617e94eaa12f05f484b552b8ac2225aa94c36506c2056aa93cf3702e23b5aa8ec7dd0b615436113866aa56315ac95854d182d20242205c25f08161afaa3ec8f309e9517e3b88558a70f16d41a7d12d01210ace1a78351076e0aca999c10902690a56060829497b300c45ec472b8e564e1a4bec16712f924960b38924a1ff05c4a2f4821a1fe07221f7c3ef1041234e2b088d2828b05a40a24fd9804e3f62334c1672665036e24880da8747015433441cd87460732a38c6f128e1050e0b38142a86300a49ee4f4f85be3d3a61fc2d7187d50a61c69428800f178400348a585e2229204fc0bb013d50ae1749430a79313a4a1549f58bc227d214ec2e10539102e20593c8a4cf05b49335423807612828bfc3b322fd43a63b590e886e71cf41b9825e828f40940a354058f9e500e37e86bc94c72984518880314c5417e063905ea7eb13942668504a7b7159c0c7859aa7af071488f53bd83ea48427f5c0c51fd54e46231833aa6971f3c35f520f8186483a99fc2a301154ce62ae85aea5b70b2c9045275862e5142226c44d0da930ee29787711875483e27284cd22e146de2ce87a10d5941d630c90ee9fcb461c4474fdf8502213402f4f0f899243ca334c4c9006602e478780870cd245a27aac56526913c3e272947e9d6f159c0ca859c852b0a54042920f010d0a56029805120520a540454e4985c60f2c18a82c0914b0f2c1624467860e028a080c55d280901260808fe508ce4fac0248eb702023f9448a914927c1119e02481831d6d04062338fdf0202392401b84d30942012475b88a509c2159c2c185031e1e030c0de816920e922962338fdf0202392426980491d6e22940ba8f551faf030c7c4c4e722e122962338fdf0202392426990f31f123f5c0de8f0f036a3d540c788a502b13f5e7c481011c92119c7ef803709a612842919075018645c42728fd70a6e42d62978b409f133e242338fdf0202392426990f320ee00dc2508523035641d406191710bbe4fd427290b51fae2a5c29781e9160541d60248eb708ce3f7c0808e4909a600b401b84a10a363d542e1812318960784824c009111a21cc07a48a58186177c284859b0f2e229281fc5c326713fae38985049f5f00d481f4f8988ce3f7c0808e4909ae3e2496d8f549f133fac7d784671fbe012475b81011c9206248db8f889fd7040472484671fbe369606292749b430f043c048b5806e135482444679b4a23cc0808e4909e2119c7d788b50de236847f54fe9811a021c0979233075536968f780491d6e040472484671f5e530c7c48da51fae41d416b93d71fd6135491a8fe906164c9637893b0a0eb01244b78eb69b4b012475b81011c9213249eb896c88cf119c7aa81011c924fe44788a5724fe3f5a6d0d2cf1fd1295e026950c8c0f01349fc950d11e1119e5d98049290a3ada024c6070202392402484d31fbd01266d088fb112623cc23381011c92))))) (q (q (q (ReplayFast.packedGroup 6 0x58f60689088ac7756246a455df86165602ac4c36306c24fb2a94c4dd0afd018689b8060a95700ec8825443804e1a529f3c8f327ce23c2988c36106ca5622236c2f708d94c2e1b183611a1a02ba80fc031203d447688e88f1271546560198980a29740ac4788bb2a26f0d8c1b095dea23b40ac81389589fb70d8c1b082e7058d343618582c898230d8c1af914a981b03fc913446d853611b25fdc15f030605a46a08bbd1a092f16144918296771ebc4d84b01804e44740b180091fb52bf60bc93ea838f00b460841318bce28d2030cd2f15fa34bc0308ca9006626046b681c7026216d41c5838f06c20d940e781b5009a4db4433913f10fe2c0443c8c4b1a1a03bc0ae953b0ab615ec6bd4b0186c20d940af816102aa34324c0c36306ca2602030cd2f00c22bf6a428ce080c30484014836306ca00ec011803f260a01824e5d02b11e213ba475c1af0ac2510a211cb0107da2bda0e3c8eb0846071a475c1c709d623ac03a9423019d23ae0e381311a5e0e2c1c7835f0a36272c6bd88eb1a1a072c0d7807516752be602a9616939734bc2758af902be059c4e58d0c95f334bc1b18365019e4cec01989cd807e008a4e5c38b071e0d841b281cf02a923ae2c88bbc884713ac0684359a95623d203ac06d00ea44120e3cd2f07020e3c1af81350246267a098cd2f15f204c40e385d719c234bc1ac815f08a6465487b4359938605f40b18d7b177a34320e3cd2f0262338457c81c71aca272c2118d7b0ba605f44e18359149e107c31cc36306c20b1a1acc35f14260d8450f842d19c234bc6bd817d13861c9c1c0835911d61fa43d28807100636145258a4d0dee1dfa1acc78b11aa230c1ac813d0341108e6978af9026233840e389cb1aca0d841af856f0bae287c50989cd0f421e2c3a384250846057c165809523de23cc57e863911d52bf640384f2939b293c3e387cf1b12361498588f3226d071e6978af9038e272e2e38a26838f34bc57c85d706c20d7c50f83e1142504c60988d6507160e042438af91a5e0d841af81c71af6174c4ddca1f14260f8451341c795f20e2c1c08131090e3594697817713720e3c1b081931376287c50d81d9038e27324ddcaf907160e0409884871aca34bc0bb89b903260e3c1af89bb1426283c0ec81c7139526ee1f4854b07c20bac4fb49b986c20d7c4dc89b707c226ea098caf91a5e0e041c78afd033a2ef49108d0d195204c40b0931095fb35ec57c8d2f06c60d94848803b0046064401f897d1a192be669784eb15f22bf45e280d097ef0c1c0534bc5806635ec0bc9617007e01b4250851b267525f606c897c95fb13ac0674af989d6033c69785d715f206745de8d0d1a5e058457e4bbd8ace54a257ecd2f07160e3c68681cb157706bc55d4af99a5e175c6b2838b0702121c275836106be2be45fd8c0d07d60fa457e963b17912be61b0835f177a2fdc1fa83f315f258ec5e24bbd86be0f841f283e3177a2bbcb1dc09d019d58e604e81a8ac6f1f0c0d456358512019ab19c88b03c151de0bf9476ac631f1c152562f898e5492b16d0d90b3958ae3ed819505494a0e171926c8c1f183c941562989c21672a3ec815120223da9ffd3ff28f9589e17d907eac4b146ca1156238ba65162b10c7a10b01587e0c190e29eab158c7aa48d182ee0dac16d87a711a1574ea428e1caacf175cab348d1aba62344356561d830a51de3d78580a4db159c0ca947698cf1dc42978c6688af115c93646558ee21952a72c02d29c9586e45186a6aa83550443c528b8ac24a2c4ba5619830649bc834d06927d5585e01b9104ac2b23dc27a4a1186d614bc5085541aa822486443892098070dac6015613abde024ab08c24d0855583e43c888311ee44f2399c7330fa558362978c64abfb043429e501f86d608fa48dc18106d6407c04b41418a5e06bcaa0856102ca246448d887f11c257f40a0446d806a11b244fc877113d5256a4a808aac1705a478456098dda44bab03c4850bc2086a1cecd491a960e7243dc2fd0e220d521b4c91706d221eaa5ec7bd297958160ba81691db942a617182c298931ca4854481990323134624864b1701580e0c081691c01562eac58f0d02f63b92a2fc5d528bd58062e6945ea8831bb47334959835a2564a2055ffabfe05ec0c38f6aabff3d4c0be8fe2939f015426689ceabfb00249145477879e51da9f2c56703364f92059c1ab016557ee0b8895aa46f48dc33555f98b72171473055f785ce1af2afac2fd0d7557ce3d488e88d730bf435c55f18bf6469aaf7d1ef11e62eca387c70f2a5957b638786ba8a7f14fc4aa55eb90ea1e043a5825cabd3111c0e755e7a06a354aaf1c3192bc55796240834c88f71da43b2868486ab11ec1aa446d86be0d8c12b4315862a11b41a5548f899a523aaf1c31b07394f660ca93d8abc3132c2728504a08b41147c755df862e0b22aeec2772399576e46e8858abab1c5caea55d9832a1f6aaebd2551e655216a428bb2abab11ec1a641d591e623c447a91ef2056435c13a895103aa2362ae9c7a708ba101289bc6e7226d47563ee91d50fee1ff452648c9890a1c5c46455d1831a0842885c4792215573e31980e9285a1b5422685390e661f9a862c427218a1082ae6c8b902b9572e18b82e3069957261719208aaaf555c43055c7803e006c04255c5a4aa388a7d7c9110afd33260608fae8167) (q (ReplayFast.packedGroup 6 0x4fdc479913f0aba16fc7c287af030a15f2b31c9cb1f3a4fdcb328e990076598ab32c9cb2a0e3e72b31c9852cb723cc89f89cb1f3a057c9f550c99e1e132402a872b2c75272eb2d8ef30ac2272c21a8f39008206f4715897524463a624e5d65b1de616fc0de89cb015925d6016897521925342b30c4f711ea435c5f9565f824642de0ba90b721ed59760c982ff25f9596e2b392490c0e3e3a9c2d38524614ba63e192e8acb34da47c748f7836a16e42ae857b12162454488902b112623dc05881e3065a13d2b2bc18b25f559562fd884a989704846255045898a4112b29c307153d098e2908262aca321fc8158958ac9f06047c254a3832e528ab26c70922d1592e00b84a0ac93123c41a56478146006c33549578ba61bac87888f3227e43544ab5645860e590e3e28602ac830bbc83f5521817e5482b1dcf0f04f25402b1bc027012d585e0c8949c8bef09bc2fb863c95ef06b49b64a9b8a5e2a6c4aa467d8e9a4d521f7c66d20ed0fa630f919e87c719f41f783e915d20f8c57543e987e60fa457b4811ac2e204461187fb1905094e166825290231fe44088c30ac2f203440587f3184d39be758816d1cdd579e3f58a2ea3ab475452855a7872e0e1409b4f81806a3e0404455818c3e00f412d4455806a096c1d880d707561152a72c7c30c0551ce0b88090a75705bc16980968a2b145408880e2a64b00e49d552218e9a1e024ecc9ed13be0cb44ec443d887a1e7a7edc4c92b4d03ce07d854d01e53756371802f1b6b0b747204d5186162142692c18b25e93396144828319512ef60cb9448873f063c5de4337a05601d647893f680e301c4aef833700c233946ea8d51199a01d467e93e110b240ac4c08db480eb0d8405a9221232a01d40af81971b6a34946ce886701b221cc8e38d6106d600c41cf4d51abbe2b12672c0712bbe33945628ccc99cb01c4aef833700c2488c4c08cfd1b6a00b443391ef1a82024a562c029024e2daa03ac18b244101c619b807100ea01041c68363071e0d841b2944d1fb6562431c958100460b2c185805b015e28a4433886923de435c5628d5d1a9e51c466e4ac5808200ac832809319f101d61c6838b07020d8c1c7836519ca329c7ed95892b02008c6548c990616016c4dc8a29062501c619b807100ea2b147ed95811302353c18593251aa501d69678361289a3572038d2cf00e2562467c8fdb259e01c46bf8337298621648158d45130236c2038c3371aa213247ed80711a8200bc72080930de2216452b8d6c80e30e341c092cf045e0abca39828300ea132439d838f0a761c9c96783810f060d8c1b289e513de008c03885491335354619b8fdb21e608bc967838d07020abc6a8947305061bc45c086b10c7151ceac48ce09aa33504017809310b240ac72086f1130235b46a2d5df20692b1694d8ac500e6585a672c36128992b161b1835f0c3e0972514c611098e128a19bc337007a00dc030836106be28a46958ccd1ac2577c428886723de530c4b682751b0a0b2c0af8479084128a619b803b1a5633f219bc025066e049caef8b6a9437216481595df10a10cde01e80370076009400b84eb193233346538caf05b20dac049885920563f6c653838d07160e041b1838f06c20d7c1568ca9019a276c14182c906260c2c46d9035196907661b58b4e820316e40804061abbe0cdc56280610c720b2c50d8cfd1a9207643788ddb1452219c8f794e4945336d442884cf1999286e030863905961bac0ee8a1a92bf23cc47891ef2056257a0eed3c1000239020ecc1dd12be02c443091ef116623cc19d81d909e50776433886d205647bc45988f1012a0cec0ee84f2943701843758ac519b606d40588a0fa05623c489e43379a560cda03bc07700de008a4fbc6110d6d0cde562806106c60d84a2682c906160cdc6728d512986216481589b91b3640d44288d8f099e32ba4dcc6f120e50cde4fb817700c227dc22c832107160e042438ac509d60cdc0678b50866f286c4dc806113ee11641b1836105920c2c31c944d06420e2c1c084871a821e8435a8ac500c20c84275835f019e283c5148d45012a337411a90350bb20cda6a2c86110b222cc467902b066e08ccaf34a1b937201844fb845906c60d84164830b0c725134190838b0702121c6a08ac509d60d7c6758d5302f6025443088b3066e09dc0678b512c821ad451449b9958a018419084eb13ee11641b0838b0702121c1af80cf16a2283c50d84e907d6138c4dc858d03513506165863893ef27dc695c2f10c7127de699806113ee116c6a68ac519b60b4c5fd80950df2218445095071a821f0c35b85fb0c3e18446958bd91a8927de5628061064213ac0678ac519b634cc5fd806105a60c841c58381090e2d444fb89b90d6628ac37996371a99452e1b091c680d701ac15a4ac5a2962b12a19c161183150763759472a2970bbc31c4b5186c20d7c5078a1b07da28ba562d58900c258ec190838b0702121ca55803f06c60d84164830b158a50cc6ce4ac586c60d84164830b058e0b2c8e394ab007e0c841c6838108b22d441568ac5283a452c6b0541d86c60d84164830b007e0a04666914b8dd650748e74b5186162d42607c5d9239d2d468ca8b510dd6452c6da4b5188b2303a562c36106be2d44562809d13bd59064ef8235141d58eeb1d8061295600fc1b183610dd658fe164830b2781) (ReplayFast.packedGroup 6 0x16d402487712a113486a6c8f531a424da47ea51258b9e4492690c1e9054a348427384d32bff467c02a9481097a17ccb1d90e91285536669081e9054a030c7f384d3281e5362690c1e9054a134cb3181e9054a06247c3802f1ea6348404b885d230e07a415281891f0e00bc01b958b89a6128428d812301ea002499355098a5e48c49ac8552a9b301243b894d89fc7139c28140c59fc603147ea8f5303d20a94a848e47231a415c75a4fa79f4e4e82062cfe31ea607a4152968b017e031475a8e47268e562ca5795fead1707a4b2682a4a76f057c9a34fe3aa12391c9db8eb503d20a94b458fd5279e593c7f1568ba76e3ad40f482a5018e139426296250a063f8c2da9096aa1307a46d282a4a76f07a482b82a4a373172c8dc41e983d25a2cb508e472a0214946cf8d9d006e015478784c904631caca8441e9ad165a8472381e91ea63f8cb468eb52d465a947d693b711e644fc0bc8230ad4b015401b80b705ee22d486442318992508c28d82311fc55a8eb4596a11c8e1324b468eb52846146c7f181e91ea641fc97e80b702be23dc7d6569b806e186415184a504b21d8488a53b783d23d4c2e996a11c8e5a2c267969aa6df4d9c9b78859276d5a860f496999ea65a4e0948323836a00a448f41e9ad263f8c0f48e472d323ad4b508f0d03164bf484880bb1f5a4fdc191802b05d63e1ab50c1e91c8e5a4c7f18337866e496aa03c15f04c507a6b498fe30b725a2c0f496991d6907a626480552cae4bec05a94071e1a07a410081bd13a15a7ea808f0f0eae149ab4ec0290b96049c5e3569ba8a63f9ab4cd68d2d275a4cb4bc8f127f15a5606088b4ad2716fc81396931d6a5a2c27788f311ea47bc86b96951f5a5a5c5f98e46ad2f00dc02a84c9018222d466490c8ad2b5a2c6cf8d9d29863e1cb178fe728e2391ca808f0f0a4649744b682251e1a0b2c1ed91c4ad275a2c9118e4700825a44815925b26c63c32b48c84d24495a3e0de85610b7e2a6ab46d5071fc55a2e3038fd48a7f237429f524fa49e40d295cc6db0daa0c2c31292b88647010447988f111ea47bc81590d7015e018c18583230502024c7c391611d69522e2db948a801b40ac44b800d260521f643c85c702c2048443e5689859e3902b43c1790f715a16a5993b0ad071354899565191e6594447852eb80aa13242748f0f097e17ec9754a29807628a2285c2290a155a060cc9144acff0a048fa567d89e2486c46c567b898e0a5a821c02b20862222b3cc309058559de46d8017145159d614686f123e9098e01485cb024e098ab38d16328da467c3ab84d3006e021c042824b040259c428485270cde59ce39b8622ace314243589082acdf1b5422691e0acdb134482c566b82be1602a87c03b2a1d59a6175946ca7f7237c47391ef10ae21bca6193faaccf132c27290390c66005ca9184a0a81b178ca06566588c60122b31c0c320b1415e17290572411596639b87230a4d593e026920c9f13030c7c4562589ca13148b855eb8996369aaf4c5912845567683b8771135d561e00e95e90fb5045602b80dd097a04543ed54af8ace52eaa52c56702b2056c00c801d021e4dfaa48c56720c53e262698f88a4eb0b8c93a546b85ae561a9eec2e923894d46b0c82df05a63f32980d5eb0d0d4a1e3b88c4ca4331dc43708c4ca18b00bc049496392c62552822c52f0dca31927cec52f1f2f1f742d648138ee217344094f8f837a2a6a61fc019003a021a477cc3f11dd3ce622580149de7007c00d80869d334a1ca614c9599264254617cc9319291fb63f6909519263a623f6c7f30ff61fb46174c95900e3252649c80d0fee324a74cc7f30fd630aa649c803192538ae3f587f51849357e1c7873b0a71272e1c1846f088a4312440d4a5015d16662e19490880f272c7cb84071d32220479c80bd0b3213946af8f8e9103272c7cb859909ca59622ccc5991e72220477990451c560484020906922f63e72834c17926a141164408ef30b323ce42038e9913963e5c05c916309a61e34a35815f28463e3c7ce851b20d122062cc8f39080e3a644e58f9710f206bc441886b110238ac3c6959c9103166479c88791102435c2038e9913963e5c01493dd208a5892834c04d267516662cc8f8f13963e5c2038e99017a357e84990911f3a062c7798d5d837a25fc812936c8b33272c7cb84c513963e5c2038e99017a140c2cc8e2b024e42442038e9913963e5c05e818b03de080477981bd1331166605e9163006601541008084880f101c7ce84cda7c2060c8344407805a272c7cb9301099a38ac061920f080e3e3a266c4cd13963e5c98085df1abe357402094af015a496c0d58ef3242254e40c785670032007407095c10b32128c3a98797024e1cf43958f8f0a5e48649ef53019e7206d4b2793011c55593e79c81b5099a272c7cb93691f1e139402a84bd006e54049bf90a50246045453844cd93963e5cb278f392cc638ac2669658acc73ce40da89cb1f2e254443490d72089593eb2789cb1f2e030c7158041098a54647c7564f93963e5c20384c51f1d101e4e58f97246214bc9b488e71e7221bc2ef936d035606f4779818f242254e42b3821721d25704203964f1381596e0239519aa32545284bc55d28153e1684b817d267624540009149273d272eb328e991f0a272c7ce93f72cb63e8617792fc9f0b598c7d089cb1f3a))) (q (ReplayFast.packedGroup 6 0x241671e87b91d56270c4828fcb098e504a4e1c11502be06641318fc6920b049c01d802911b2435c47a8e6d130a3f32475c18b22891ee6a478fc10bdf049c2df90e4822b045459d8aad1f8104567a58123153a00dc08a85ef09422aa42f7851b120a01247a588eb1d5605d401681151f8243dc2eb885d10be461c44880fd2a8617b41fb89c30b2a293a2f7c9051e9623ac7558175022a3f1c0d485cf13861ee42f74a9d9e9638f40908115262924167a588eb1d5605d408a89051f8e2a747e090f710b2409c2e388791e0606542f689c2967723ac75594851e952a7654e8aad89a61314a098e3c953b24147e38115153a00dc2508aa989ce4ad42814a9d920a3f1c7a588eb1d5605d408a8e3d024243dc42c902710f23c0c51ec195263524162908f4b11d63aac4828fc121ee174c86e49058ade3d2c4758eab02ea1ee471e812126a51ee64758eab1e9600dc269919f0f721282475ca3d022a424483f803b1e96048c4828e3d02662a748b48fb911d62aa4781819105e601247e38fcd0fae2cea554cf4b022a00ec51e89051c7a2a748b48fb911d6424483f813d05de068a475d3611e06170c4754a9d920a04cc71e8f4b024628f401d8aa9094213e45568fc70b9e148454e4aad822a00ec7a5936123963c0a554c9051c7a3d2c01d81150a362aa49b094311e052aa67a58fc70b9e146c4828e3d005204cc0918a3d022a1c0427386fb1f9611a47e692392106131427c8fb9155a2aa402386510bfe01947be884f293e44fca3b8048a4731d5c87ec5270a1e138a482cf4b024628f408a909102be41fc16584d3233e1e34a1185fb0eae3ee428d90fd0dbe1ac47e6870109ce3f2c28185b50b223f1c09d852729fa1f4439b88df120a188c9fe8559293e092c32580490f5e2e1287ec5090b2217a25e8c2eb1ef928f67e0811500763d2c51e9361086a3c0a51ecbd1022a42440af8fc11e963f1c2e98fcb022a048c13185210bde38f451e8a351352125c23480811492293432889e697a33f0408a8f4b21fa38f4090813317a2268c2638fb8a1fb3f0408a90911e961354a1185d721fa17bc51a50fd8b2228d25e8c0292acd2566a838eaa910f05e41314115910e3f1c7a581151f8210d49b48f0326c63ee2443c1151f823d2c2eb8123019e03442b781790a4217bc91c938b21fa2c14479889310de221c04e913f03ce25645e885811e060fec9a8523989aa132403e807f27163f2c7dc8a9d14fe23c4026849711ba4a6455441159e96045491c8e3d1f8e05e49a35239806e134c8cf80b909423aac3dcc7571f8e4f8442f8911112221748c3802d0a3605e46c48d8d0f72048c2e7852701aa036407e858103c2079c39b8f0303560fdcad183cf009104567a581151d5600b40ba92391c7a00dcac59187111e4c360da8598a47348e408acf4b007602e471e8029291e128428d94311e06064c9868fb909ca0454a52958726fd523e2629413acb63ee22c5c58b09c54e86a76885ca6a306440244d8b85de01226c3c2c900420572235c56f02be00dc250851b1f0a3d2c9f5890b204e4974781818d009211ac16c83e91ef911ae7e3935100910e960b6817903063c0c7a596571d5506e67a5909120fe057c0cb82cb009206e43d782f31f9906e6019855f1b16361c8dc836b01b200c4489890b121e22844679027107a461c201840512fe087c0dd8433074a11ac0dc8b90a6a74e8442e90d7230e3ad2994c28921123df284ac3db05912fa606480cd17c7177c2804b3589c21e7a597cb2f17be2cc42d58be8965f2f8c59785a516692f8e2d385a917c5324e3f69095192630b2989c0c51d2223bc74f530597664e3c981527d8c12475a864c037219148be01d82f3130a46d683f819901a1283e5079302a0a700ac8295015806e132402a80889f5b3eb47f3c2811fab0a342034fad9c8a0a0c711487d835e21f23f6c7dd0fd938ae3fb8e2a9f0f00b4a684f5389ce46d218ac2e306290a4617082909e1b1244a954535863a40520f6c6eb2aa506ce0f68534809f06cc0274b438dc62d0a06dc55d01b53046305850a97f700f4608471182f62fea35cc7110d71044608893289a7b018469e4dcb80e2372a4b4c16d12d13ad601493529c8f04848344ae1831652821d1c0d902da504a062c3a31c8e0314b4c41e991b2010498240c5818a2b8401d81e9054a128428d8f530746391ca50815f03163c3401480d901ea21c4690d02b24b52b861d18e4703d20a94262965b1fa903160628fad0746391c0f482a515c206247f3828d1d6a348495f4ae195c217ec75a8d210746391c01380c51f5a3e1c14094c3245e408282cc79d058d3d4e1d181271c8d367e14080272986408442e800b29d92b8675a80c51f5a0e8c7238ae125a23e1a6ced1872626017a570cd210746391c01380c51f5a07a4152818923ca3f9c262828d15c23f52690c0c5059623bc01e82271a42129c12d927d04bd348606288ef0c1a18847d683a31c8e07a415281891fce0a34113803d0596009c6cf8d9d11122134815924f1faa139c2718d21283d0e8e0f482a5018a367c6ce803709a6467c250875707460b2ca368eb511de183411384e709c6348628782c70f3a1cf21d1c1e9054a467c01b8d211d6a02e4a368f531faa0e8c864824b291d3d4e6908eb503d20a9405c803709a6128428d84e720b240bc8c78fe70e0a) (q (ReplayFast.packedGroup 6 0xa4e1498fa509920a4c7d2805504ce07b401b808685272f3c7dc426785260a942698267054635a47c3c0491f5606bc79f81ed0c3a031427391711f521f5c3d294d70ee2314a6b4c293054a2f3e26981af1e7e07b438295a08527099c14986071f4a4fe447991ef099207b40d78f3f006a16fc02a8f031d3e35a46b28085146a40a40fa82011f0e4f8477b8fa90ace0f540ac4267979e099c7d3c2a50992181c7d24bcf84ce0a945e78f031d3e06bc79f81ed006e02140968607099a3e947d484e926fd099e13381ed2cd9099e2698f031f4e09a4133861d2cf13e9e2698bcf035e3cfc0f682af025e00dc0424bcf80aa3e9403980511e0614f4303852f054a18741849313179d235e2af90d30b72235a781c1af1e7e488c7818fa51efb0154b4f84c92a0214348a34f03835e3cfc9118fa92cae357477b446582c207860d6895b2c6506be2328e9f035e521415241d5804e07520d7c1af26d23e920d7c1af1dee0784a578fa8835f21e40d784651d3e058c813888b0b3111960f08fa903da424401d81931dee11940d7856110f221fc48c903f1f4a1394262941f0b22140a232c1e11f5207b484881931dee10d415241e188ca07826b3c0271f4d358e8b1946d02be0b2cabc858083c30784152856f03a607b44468fa509ca1416281850517231c142f4488d836a16f42ae8a9a8c3b07b4818446583c20a9478184d31c610ea68198619054643bc00f876104b9099601790de83c307847d2804d02f2174c6b38d632716071c47988f111ea23ec74f913f2056237486b88fd112640d49b681b123ce10dc71883a92846146c2c0936d206a10dc0d8812304ca079a1d4c1790246148423281e683c3078426483a883c307841d4d69d1c6107860f68983023605e42e9855d036a42dc0f08e9f111a508c89f926a83db18740f68fa91efa23cc8f783a9016a4f8474f43a983da3ea47be88f3227e2bf479f4265a06a4ff42ac826510060ea49ab44659ace358c26484d50ab23e947d587710ee64ff4232862717213df630e8f7d1e7e030c15281ed27ee3ea27becf7d1d3e074c06781ed1f52187401b84d30942146c7c24f7d83da3ea430e80b927160a9230ece310082187474f81ed241a3ea2474c7a511d118767be82a50c3a38c27bece31008202f479f81ed1c8e3ea230ec1ed2d3a3ea20f6cf7d1d3e18746b48d651f963e942748fcd2846420c2928523249249f42b2923f044a43240f64fcd9f963e9426384c91efa3a7c274861d03db07b40684f73851222120f6c1991f5638c415284e3245e451400380c51ee607b4a7f4fcb8c3a3ee630382a48c3b3df474f80bd017238c479f8d8d20aa3e9443394af10fe18727bec08f1efa3ee401b80c309a6128479f851b1f8f00b40ba8fc1824606d499390490b313df671880411efa54647d24f7d9efa38c42728a7722f63bda7dcce9f1efb0a9430385bf1f4a071c0b493631ded3d2e0c989849e073c0c2628fa49e0704a4a8a852f11c623fca454e3da5ce4c0a6c6d65b1c61187643c8ef68c170bb4a2682270d761af430e860b246e1e5c39e856909c5362602692b8990f1df483b87490d6d2f4645c86d697530c5c16247df864a406c3ef846497474cd487485370a2605725cfc52f0b82154a59dc6fb0a012ab611283ff0e7a1d6c12f4aa985e6482a456c5d3262e4e2a120c02b115a22bc44d90d726f108e6015805e800b09040028238953b1e743354a9994f23de47ea8e2894f329e47e182811cb929e614182891c6d1c86390909e93871cdc398856c93670eec3c14959a7a20d4a4a3c6491745241648289471742190c5d449478ca2192c64349058ca6191c3268b9e897343a401184b9022e14f2235d1b1271508c601782dd21bd06e601389b327f9045636d86d504e218f2032c065022a134c264846b1f81045603281b91f8e04541188fd71f8108c6118846b8c0e3ee2118c1b91f8e019401b84a10a4a43cc6c48d8d00aa08c21d2c1bd251506e64828f0303723aac03283a50ade00dc4a38fc109a6467c25087570aba58642db93eb0a4e11ac48585110a1e14344768157035616bc29794df1f71251e0dc8958920b01941d2894727d24faa0dcc065022a488c97d96571f8e057c781855f120a3f048dc81b92846146c03281152cae3c0c06c92fb032e01240af8037016a028c487918705d647dc7be41b980ca04544828fc12cae3c0c9118fc7006e02d405181d309923ee4248804d03722f42482c065022a595c78192231f8e02d401b84d3094259c40de80550b6e3ee4297890480cb04540328fc7138629e48b78eaa94f301947e389c31c7a596c53b8fb9295e3c0a53bd25d204a496a4e1cfc11c7a248601481270b7e2f1a032ce3d00ca5a747e040659c7a270c7dc80652c9e3aaa3dcca7927d5019671e89c31f72011c093856f0f72045401d9423210602f40328921294204ec3ab8fcb032e08043ea950f00922a643d78fcc938738f4093856f0f72045427289c31d5600eca119083017a028ca508ae102761d5c28185050d62065c10081ef1e061f547e68049037a1ebc53b49c3a56638f2490c115017a3f8a482c97f12424ce2032c1270052045401d909315c23f1c781852101b255fc43b8853265201923dcce3d005204543dc8eab007624147e084c5017a2b847dc90931e06011c7e380d9244a148442788732afd) (ReplayFast.packedGroup 6 0x1e842298425054911b61b1836112710ff665d95df154d0c4e04f843f01561ce4393870506260ff427e914b0bb10ff61c0838d056a1ce439383fd08da527c3118d4f19ca254e2ff89e888db019439a872707160e041b0835f09121f4c6b287a714462d421fec3810e4e1dfc1c682b50e6a0e2c1af83fd293e12243e9846d051a27bc4ed89df13e20fdc388c80300910ff639c8727071a36643118eab0c7a13144f04313862602ac382843f0e721c9c6bf8db10e220ff4a4f86231283131484143fd8e6a1c9c1fe4711887e02ac27e914b0e721c9c2ecc62321050ff63e983fc88db334c6b48cae862712a404f838d01560e3c02d94aa813f02ac18985d9015610fc36f809f06c20d8c6868710813f3acc6e5919500661ce439a87271ada36c46d480b70e0e11b40308db90c46354c911809f0bfe36b43e88d8f0f522952388d035205623c427891371ae91766055843f0dbe176401983612bbe471c388803f22091c469e08dc52bbe355c14188808bb302ac189c4e706250ff61908381071612246f08d691b350c4e393873b09a6508c74f852681571b7c21f80ab06261c444a083650bb23714aef863907fa36a44a190731aad0ff636f836306be013481a888110ce21b413b8953050647bc86a88b31b96355c19d803505d2097404a82a50bf60ff435645d98dbe10fc05583130e2217644a0c36519e233e4aef93b119d6250447c88b30672250c50d49419cda01c2388c0ab087e0d8c1b0871119e2326467c8071127334345a14711862602ac21f86df0e223714aef907119751c4636f85d9abbe0772189c0ab0dbe0c4c89b8d7508c7375c670431381561b7c89b836306c235d457c8d6d1a1a4ec2055c36306c21c2418980ab19c2118ca4086c70591118e6b6802d0126351442c40ab86261c1437d8709087e1b7c1c68381128202ac13b82af08c60e041c682af04ee0d8c1b082c90c720ba4185906f0e2205d4699446386c60d841b28cff19b6118c19f88ab0592250c815830b206a33aa055c6df087e1bec38283131282139c055836306be329c01a825704ba17ec1b1836106ca0b244a182e9061617646a68db90092303c81a45d99272363c69990350bb24e42653c43f0df60c4c3938739194d250627387390e4e2504653c623233d286e1418cdc815733f46ed8de32bbe41cc6b080ab1a92250606180350e4e1cec26984a122e2149a055d5df08c606d405543138e0a1bec384843f0dbe25041898cfd1bb638c4aef907086270e041c682b507160e3c50d8f3f0626326466995df20e624e46538caf05d218e279fc36306c23cfc020836306c20a347374a1b943606de2fd838d07160e041c783130bfe06dc6534a1b86c60d8450d8f3f99f24874781c859205634344284a1b8bf617fc0db836306c23374686907092831c242758ce1143625020dbc03d036d3ace34786fd00e235d24a9c68f00e20d8c1af82770506355c01a895304ad3aae4f789eb0c8627a274fd163231e134caf44e3180e232ec37d8ccc9b333f9c1c6838b07020e3c1898283194d250665d8709195110fe36f86f70e0210fc37f8d991c622502737cd0d110138c636f87030dee38c41b183611cde52ac01f8d0d154d39be36f836306c20104b1f4e31871a0e3c65494ab00b6131c8998d4f00563746093967c928310fc3808cbb0dfe37443818d750dbe1bdc6cc836306be577c02080af110221b413b82811166355c19d803908b6250412b4d999b9636646788cbb1437286c8954d999b3233fc64c8041261640ac47895929baf3c1c6544d9986c60d84164830b129e334c4af912e929f253c8954d8da056214221fc43f139b0a8c5fd49398f4e116c49c86ac887f1bfc38086f70e061b7c4e684cf087e01946b68d7500c2488c6bd85d109e623c46a2d02b1a8910fe2678dcb0e6a1c9c1c0836306c20b2431c830b05de10fc3e98d8d1b523744152903508b6534a6c6c36106be018491180b51b1a01246eb8b510f5e288e50c83e1144536366b48d8f1b3240d42e8902b11e250226b4c45b16a12f7e8d59408939b1b7c3818701006e133c1b1836105920c2c5ef89cd276233aa4e6c9cd12d9322681a8d6c939b2164815836306ca27340574bdf9aea33c46d48e991aad2c760298086958f2c245638653160d2b5e58e8f4495930c2c8af4575aa6e15d473a81611d0d2aee75587a51d511cb639685268aef059c55d457582f242e22b9d0e71e4915c62b985770aea15c45644573971e2e742b98ad6845708ac16345778aee2b325e7c5670ac6038a5d5c033153d2e2601980a6963f37ac75382891d1d2c762de85b91e852b460aa894780420b222bbcb890aee2e720e5c441039521c643889470306582a4a3c8711cdd241675981831fc11926324890515a2191c56949058ca62c72324cad51642192458f4871830205ac86147df920a2eac64589471911187601390de87531e5c9e64293877a42ec03d949684cf10bc3ef41ed80521484abf41af83da06bc79f82671c620a4c84990911f52057c0c58ef700520364093852101ea21c481390d28527099c7188e9f052617bc1524293835e3cfc0f682931f5258947d282671b190a4e2668e9e84cf099c2698fa684cf07b40d78f3f04ce0a4c02485c1006e3c0c74f808b010e04b402a853d1f4a181c29782a51f0e18741d4830926262f7cb0c85df1f51)))) (q (q (ReplayFast.packedGroup 6 0x17ec80f8eda8a13263473488f323de25b49f08508931b0dd48268dfa90570dd46fd935b1cd20adc76b82cb05b253bc76d42b7856e4a7c77242b7856e39a4016819f1dbe20ac77186e32a0e3904284c5091dc1254e083813490570dd46fd86c189aa549234ac181038d0ade1ba8dfb016e0ada1bad25506ea1a52142d475278213c4b3e827b050a23c481580ad086e303234acee1033e5a7476f43758d2a39a401d934310563b5c34a8e690076067c76f819d013a3b6c1b583751dca1b0437e86bd29ca3b8c54685931dce0df437685c5180d0dd676b819f1dbe0dd4771882d8dc653fa1bac6951cd2067476d8ed705b6067c76f836b10560274015805d0e0604cc0938ac52cfa2a0c18586e728ce0dd4af28ee690571a541118e688d2b20ac7728695131920ae34a8ee3105a47bc415482da7720a7476b482b909e2fca147d3b9051d1a560cf8edf004e286441586951dc920ae4a98edd033e3b7c0138a19012613a442e90d710b240ac43088a1011e342468286fd105a18dc94f8ed720ca0a24005823b0bf64aa44154a19833e3b7c04785091dc215d413a91ef11e64fda4a9c19f1dbe023c7ec8fcf0aea142628492551dad142616e82d91dca3b6c14bc6fd2a59067e0cf8ee524aa3b5c14b8edd0a12254c77190571cd20b742698dfb005e4aac987495389a214264a98a191dc61c6414b8edd24aa3b5c0cf8ee50a1239a44318af88a1302fca11907f21222a9c2844af985ba44aa14bc709052d2a9e17d8591034529f68cf85f32c750a5e2728d091a0a36942628dfb14323b8c14b8a238c661b5422686d9143747843694a19aa4239a492a8ed7033e3b944efc2dd13bb431442e89cda1ae2f124c6d2951dc51c4ea0f80170979067e273819f1dc64eec4e6819f1dc613ec2738713131a18444fb82fd06820d0c24f868727aa462c36d8817131d27360cf966d1dc5067e0cf89539b4a37ea0cfd2551dae0a2401584e70e26067c26289459dba24e60238925a786018a0cfd2551b4a37ec93b8e690c7e1c244928ee12a5a565c0cf8edb1dce321c0c087711611249676b82891cd215bc2ba91cc92131b7c37686bd0f8a3b9a463c5d1202d20b66a886d8905739a4a838ee08fbf134425147b185123cea3bfc817277d075e0eb93c68e77110c8f047398896231a393c74d1b41107620e90b08deb0814b1c467f8e9e4b5a1dac74f076a0dea08bc1170cfd176620793748a974bdc30f92730b2a197a29dc51b2ca912260ce944888db11b402980512ae511b60428087053240a2231c0d9124910fe96f8858871f080c615438b81b207b21b1c52f18dd0d1e89b81398272353c21f838b071e32a40208ce1068e35fc09c8d4f002e0d8c1af8bfb0c3209dc12f82cb25890d1e1c781391a9e0e341c0835f0c7e0ad48a783471aea01c431f81391a9e0e041c6838f056a06dc16586e308c510fe01e9104871f0d8c1b082c9068e35d403881391a9e0d841858639238e0b2c670895f1cda27346bf438b8272452c6a743658bc603221a3c1391a9e06241a38381071a0ad40db803d013e1cd439d836106ca0bac2739063285213148b4850117d2032410281f902aa15b21a3c1391a9e06246bf809f0e721c9c1c6838106ca467c26986391286092c1c54139827200dc1a38ce1005e18e4165836306c2024c42c902b059226041858c88868f18e41778d652b12361409c822f013e1cd4393835f062635d40309223016a35ec3ec854b0f5e2862189c4e701720d1a09cc1391afe0c4c67094ab071a0e3c02d84c701d24364a114313995200ac31c82cb06c60d840478f0301263382156c7ed192a30ca09cc38d045e0e0415686390e721c9c39d838f0c7e339418986230d6a1a3c0388d75087e131424b87830a7635b45c6813900ca1dc42978b94827332a41c0838f0bc634bc09c81290a5e29f221fc63f0e4e1ce4311868f00e20e341c082ad013e0d841af83fd16c62db45c08b8517061d1c3c583ed0ffe1bd43d8890912890ff63939418871718f43c18818862718fc1c6822f07020ab404f8727062617fc0388d7507161e0c5be438b8c7e027c39c8727071a0e0426287830c7a1f7a189cce5071a08bc1c082ad013e0e2c1b0835f16de2d9c18980711b0a35d469586b71aca0f841f58b77159e1224416848704063d4a189c38d045e0e041568ce5013e2e841fe86e106c22dbc31f872706c60b241ab8ba70d9e0c4a1fec35f16ce08bc2a543138f061f7a04fcd41013d06de1b1835f007a095a055c0bb20fd027e0559589013e02ac21f87390e4e0e341c0836306c206dc6e58e311bb61c243828d85056a1dfc14683130c460b243638eab09fa310a0dbd137013e02ac21f86df071a0e041b18361056a06dc6bf8cc500820c4c6cc8e6e86270d7c8a741b786260e041c6809f087e0ad405586df0e721c9c1fe85d908da06dc8a58d990c4627a2236c6df0156027c189843f07fa176438d8381071a0ad41b0835f051a275c4ed89dd08da24e418082a507c20fb44ef882b13e124e639c87270c46254c6ab45d98e6a1c9c1b0835f1aea01848489093032e35ec3ec8d650f5e28648e3854a87fb0d8c1b083fd195224e46ba43fd87020e3415a835f229e0e041c682b50e721c9c1b0835f1b32188ca55803f07fa11b46ab85ff20ca2d645b38b6f109e215404e90d511662b3c356833f07d6) (q (ReplayFast.packedGroup 6 0x1d541bc440b864234d411392371516513422282270c724a6c01e958104be1aec1d8867b04d2115415a42b7a2a6097a0cfc6bf26961aec7988a8b044e48dc2b386cd09c5040e25c840b056e3b8c081819f1db25a0c9678ed705a23b9225cc40b056e3b8c08182cb033e3b646fd84b91dae0b441668ee51db6543c97e8edf02be06741318ee08973102c0cf8ed902060b2c15b8ee309723b9416a8edb228a00e411391c70812186412f44b9a89a48d497b8613088a176435f440b82060b2c0cf8ed91cd20b3c16b8ed706263b9215bc103033e3b6415b8dfb08163b5c25c8ee505ae1b9416a8e691db6242408182cb28da3b7c6848d0509e223c4815951b1dba250c78795010a22089225cc1030596102c1898ed68817067c76c82b71bf6040c16582cf1cd251b476f86f1059a3b6c5d58ee11712057c27888f3227e4faa15bc19f1db20a34081840b1dca0b5c1688e691dae00a425c878d098a0adc76e490987a2471a3c6c19f1db2040c2058ee505a23b5c16b8e69210618842fd942309720b5476d82cb00762a7c372828d00ba04cc2939183024e143442a8a93152221142a2865c8973102c772819f1db2040c16b8e69059600ec16a878c8817040c165819f1db20a3402e863f06260ac476b82cf1cd241fc01d840b09721af437d81030596067c76c83131dae0b3c734803b059a1e3676d8a9f1dc24bf40af82631dbd12e6081819f1db20b2c1898ed7059a3b6c31f86af0f8a3b9c37789088817128c35d84fd01a10c4ea2682270c3e00f420542b791122194a8d4103856e3b7c08184b90f1a131427295ff056e3b7c3c684c5062639a425c8ee502063b8c0cf8ed91bf624b48f28ed70bfe049c6cf492d862639a425c8ee5033e3b6490e885d21ae040c77186e520e20c2c14682b71dbe1e342628d091a0a17ec831892d1dae40840059120925b00f43068621222e12843ce90668f1b0adc76f83131cd2040c77184b91dca067c76c8edd2a3e37ec37284d3006e1284831850f0f1a3b844968ee70e0a14dc9a0492d856e3b7c26980370942146c0cf8ed9233e17ec25c827f1dc91e3615b8edf062639a40818ee309723b940cf8ed91dba547c6fd84d3006e12848cf90630a1e565c2c190770a6e3b9c2e08c6689730adc76f84e70df61e346fd919f09a600dc1f485fb1dae24b44a28edd28fe273c0cf8ed902063b8c14183131cd212e410e9020928b0adc76f84e725bd24b61898e69033e3b6442c94c28f1b0adc76f84e7062639a40818ee3033e3b6402e828d004e03248b4894486270adc76f81031dc6067c76c878d1dba0c4c2698dfb051a139c4968ee50df64b7c4269182925b040c771819f1db2011c14686e511020c2c8b08ed726e217fc832821d109e215416190d5113622cc17786ad000a263419f49099dc63b9c83b877117590c4e4de83132106508c4968908937b0c4c36f94230a36420c2fd82b71dbe51b43588ee509ce1c1474f918f1dce3b842da87a51ac526361fb8eda86270adc76f81031dc6067c76c8313051a0a0c6fd96691dad0c4e15b8edf0626420c3c68edd056e3b7c0818ee3033e3b646fd804710561b94772929b09ce3b5c9e190648f1b00ec15b8edf02063b8c0cf8ed9098a507c841878d1bf60a34484892d10561b94772929b05620bcc5a9492d856e1c1476f49099bf6040c771819f1db20a3477384690ee22e0c8f68bd690572f548f68b8080b3016431d84be868b1bec36d42b7833e3b640818ee3068a3b5c14186f10b7e514c47c8845056e37ec30392eb1db91c368d984ec868b067c76c83451cd2040c77183758de2560a1a2c2b71bf6040c771819f1db21bc46848d0509e223c4815951b044e0bac76e95011e1e250c3ab860d0a221cf482c9248856f067c76c81031dc6069614686f12a2213c2081c1031dae069476e81891dbe0adc7349685033e0dd476c42b7834a3b740818ed703123b7c15b83451bf50dd637591a11dc90ade08186c11dad069626781a5098e040c8998ed6834b040c76b8e69031237ec0d28ee5004e3b7c0cf83751db106960cf82b70e1a034c26381031dae342468289f90606069427491c8834b069482789bc8e1b040c8d08ed6856f040c76b819f0e1a57848d080c88207040c77292cf056e3b7c0818ee5033e543c064966c8a671d4c1d0c50f0a4d0ade0cf8ed9056e39a4a61885d21ae0e8476e84cf117a37ea1d0c19f1db20adc73494c3005e040c7729393259e37ea15bc10315523b9213fc55d0e3a1e942dd93971279040e0cf8ed910563b740818dfb00560a0413f941d1dbd09fe4158edd020637ec023819f1db20a040158063109a40ac46e836f206a189418584e70e021b62081c2b71cd2040c2998ede820750dc2fd882b1dba18fc0cf8ed91a06341c37584f111e623e4478804d21aa226c459902b11ba4f04353936d12aa4ff4187830d0d12040c314892d118209fc00283a1067d20ae15b8e690a13131ca118057898e40e4074805721b10ade0cf8ed9005e0adc6fd912b0502217486b8063240600fc46d8edc856f00bc0cf8ed9056e3b7c1bac6eb1c810ade2678edd005e139c380843f0125067e0cf8edf056e3b8c1ba8dfb099e181c76e42b7856e3b5c0cf8edf131a39a46ea8ee50a1213c43768ee7105625b443088a1033e3b7c3768ee710561b7c15b8ed705ce48248d38909043a) (ReplayFast.packedGroup 6 0x37fc70686e9112e25dc4ca84fd13252fa62ef80c708f2448c10b810921c204da5e2c7a10f9a1f1c7068b6b9942327c9e784e71bfe0b5ca1286e910c2216449f88dd09c61ab48fe85fb12ba18dc9188e02951705d40b48f89020529ee0ba81690206177c53d80c309ce459253dc17502d2040c03c815f193e580c6508bc51c1523663b88b9e8e330bc4a754079830205a40168175020629ec09385ef00f21c645f98be911b22dac1858a8b24a60ba477b48d9808223625f4c05d011e1394b1284c523ca49340638be90c1a027c5fd91fd29752fee3b5876909752fce17683128e3329ec0af818102d205d408185ef00f21c645f985df09ca131459d4bf3acb6344c7828d15178b1f3c17895c116df3d5435f4719830205a40ba81030bde29ec03c804116de1c6446cd225005a213c8f794252cb63c5a38cc02d024e177c38c88d913be4f3c78048d9acb63bb238cc8d9109e47bc5e28af91e021c647944bc5880e1c647744b6f830205a40ba81030bde29ec03c85df024e0174b1284c5018e2dbc7808ef50502565caf58f2d056256143b885c121092dbe0208127178a13942ef84c50a02027cb1280c71a1e3ba44ef8eff0bf2138a03cc041024e00b4152807905c60ba41788efb1dde3c7ca128281274101e6020812717e601e47778b6f05ba501478f4bf38082049c1898f1f00f20b5c92a8efa97af1dc42e085568e331c6426893c4978b0b5c03c4a7b8bde05d40b48103030600b40478f1b178a3bf40938a7b0ae60b5cad44a7b824e3bf402e8bd71e460a348c1884d09ce1bec96f8f1322d21314280929b04160ac453d4bd7acb659dc7894bc5830617bc0b48f1b0e1205d40b48103030617bc78d80c722d2596c7894ba785fa482ca778f230dda3c9a5cac0070b3517e62b18565247e127c29285f88c630b3c6cf45f989c247f431885f9003e12fa5c4cc83190a200c6134ac5824e00b4562967d064e56a25bbc75d0125142e926924923fa183428541cf870e0e0c0e74b6f9df60b3c77746038f8a0bc430142b785d6089c15b910e96db0b9ca0146a589ba1a92222c55d0f4a4bfa207c2f30d7e00e497b944d044e443c207844496cf064417d92fc96b30e441c182b4888311040e7433b88b60b3419d4b518df6321a585d13f275215f2584c1230ab12b260c993b4954f16e42ae8c1695231c0c15480c11fd129b62de8c4a9433146ca8b49bd8b620c2c4c6c7dd0db525e617392e0929b0b440d749458a2615b2496d2370d7924269b6938f1cd91eee5858af101de29b20a3c1bd24b615840a3467b98ba496a309c13b10950dce01e822506e512d61469474879346cca0442a1844e533420582250a22008c01f83ab015e0f2c564406b80d603141668f3b044e067c745803905960f2430c910f1096097c150927a8793067c74582cb00d603141668f3b07923d941908f6f0de241fc7b282270072458406891c7061652c40579035007e3d7401184c9249213a40a9867a879300e4053916125ca418a0f6d25b037a15844bc406b833e3a2c03582cb1e7654fc08192fd02be06747b580d90792508c28d81ed11ae3d920f6d53f02063cec97e819d1ed651b470e82810082036409381ed234608e21e4c55f01b24bf40af907f0a420f24a368e1d0502460c8d181ec87930c847b280d10b961354386839d8de23dba035c19f1d160b2ca648f6b044e00e4a9f8103073a01aca5c94cd1ede387414691c5078a4aec933439d844e0b1c01c92fd081244ec134916080d70c841e491c507960e746a48d4b0816089c01c907f25fa1864112840901be44ec03580228793089c01c825f058e102497e419f859e0b5c169819f018a3cec1e48613096a05a401a911105463dbc8cf8f650de2438a33dc5150979184e16b819f1c3a0b2c16980c5059e3cec1e4867b1eba011c309803d031244447b2827728de480c193878d929a213233dd1190c270c84545803d2ab6526c88843c985ae067c16980c5059e3cec2058d491a960b2c1e4803d031208947b786131c3a19ec7ae85bb283d19ee8f1884d2056493a309c4d3094216ee2879062896b50ac08143c9859e0b5c0cf8f3b1eca12d439b87250c320f247b744b585ae067c16980c5059e3cec2058d491a960892205c3d127b90f2637882270792587c7b543c98de200f46a48d4b23fa148c25083c901c2040c0b490e2879314640118529007e12d47ae946109e1067e16982cf06420b2c0cf86390816187c30886090c3634b47988f35080e1bc41e485bb1e6e1f3c8fe84e30a4658a42cb815f005a4e1a2ddc61f0c22101c213c6f12c3d0f2630f8f351a5a18e49a483d10f760b1435e83c9084e3cdc36684e30ad6040c27a842992b623c2213c61f1a5a186c366927c8793187c696863926920f4416380210f761af430d815f0852109c94e83af0792549c59a927c88170b2c0cf82d3059e187c31c8d2d1e62182430d90630df61af42ad91fd0f421eec3e28f3726923cf42b485bb0206549c2be895b1215067e16586bf05960b3c169819f0c263cdc20587a10f8a3cf43c694510cf6040a3c6c613059e0b2c169819f08163cdc3e28f3d0c7234b43e587a1005a060c33d8103079e0b1c010822d2b4606ac185809110b240ac058467b830600b42af85cd1b29184e16582cf05a6102c25cd45b0625102e798840b0d7d111612f83b106f3))) (q (q (ReplayFast.packedGroup 6 0x56643a68313842a43843c1401592ee099c0b480151df606041528d1b1a2e0c54016815f0b820c4c78e83dd006e4b3c26a94370c2e128478f85fb0a46160c374923f05ae133c788852f284a218442c893f11da0f44353879f09ba3e5a1eecd1b1a2e112a189c31504ce05a44bb808d06263c42046ca8b249100560c0897704ce0a9418a817502d2040c23c8d1b1a2e057c01b927f1e22005479083131e3a1354a1b844b011a549414a84a10c0a18548bf85230e7a0f361e68424862714bc91888e311fe0a463b88b9f01da2f5a00ac4790f8e0052133c16902ea040c18980c10522260c210817502d2040c18980c10522260c0af8181005a0c54190834716d6167c13383dd08f21f34891844b0422163c3be81ab091a303c7968f2b12123c62246ca4101da26ba148c15f030205a4016817502060c541898321068e2dac2cf826707ba167c0c0816902ea040c18a831302be0c841a3802d16d6099c24680c108f20a443b38d290baa47542c795010843181c68a4291862605d40b4810308f20c841a384210b3e060418a815f16d600dc0609029052a112c26486071e2e3c546ea82911dd910860af818102d200b40ba8103062a0c4c190834716d6167c13383dd02ea05a4081831302be0c54016859f0f9a04bc210444b806e135430b858f09411086060844b012647bc47986c306f60b8c23889cb08420d4422386df29d2085a361c47101820a6c17a86c2889711c406082cb08960a6c361c31b0695112e1bd83cb08410f7606280490dce175427988f323de4ee492a8eea84cf03043f485e12c0e1f1c24287c10f6e085c09780c507ba06ac361844b089e23244ac85bf1e16123c36f8a4d144e282c50f8a511c821dcc3c782668d8700dc68883ab052a5a542648f0b12123c122cfc15f030205a40ba8103062a0c4c19083470d86286c00ac0c10bc2085c2cf96070a4a3ce400a88c9089e592250dc15f030205a40ba8103062a0c4c5b580c11436181c78c80551fb6260c54595011e1e5a54096962d0a4a4f243114a1b830205a40ba8103062a0c4c190834716d61b0c0168c1714351b0e23c84711a2200dc14a84c90d85305e0af818102d205d4081831506260c841a38b6b005a1d942ea8c1723521bb43739585006e13545484c1790ea0b2ca9980c505ba00dc775829d13252e9e17195329437286c5d34c0f8ee2303a50dc0c1182e0aa438183532466286a60bc5d5018222e460b84f711e647bc04982cb1751305e3768c0e974f030453187ed0e062e9c607c6071e2a30367ed90c896d70a5c5b54be985fa500a5d3c77114c6297c3f88a2c96d749fc361c6071e090c4e1508313062a05d40b48103005a06040af86c3174e2dac2da84d52a4a21ec7968ef50de62f9e89694c2978b0eac29a4ba78bc22dae4dc8071018a349c30b46c385420c4c4bb8169005a06043618b6b137203125b5c31502ea05a408185e102be1f1c5ca4a8baa02148c2928f0f00aa132401b84e10aca2fec4c0872b0e791b0e38d86c294f71754a2946c3806e264c36189b91e523cb437887710baa31ea4dcc6eb1149264e83b8469094d1b0e2da887b0d8611a483b8ae690f7509486d94088d873ca479686f10ee2181c62684c91e2d0a86189831512ee05d40b48103005a06041a38f01035e343c43d8eff0dc639b47208dd511e20b2c774902b249a089ca6687830542019438d8771189a13243038ef88543493411394cd0f06102c01b85e113ea1f1c23e88351076148c15086c32ac22ab243dc16902ea040c18a8313068e06040d78f0102be343c26a86172a4a16d42f08ee900ca21c69dc86e72259185e01b84d5286e128430286150a4647f4a5e859a8c1f183c940431382d200b40c086171dee4b3c78586f11c820b2c16783131dd5185e0af8169062a00b430b82f126961a3c0388b770d73187c3e782cf1a162dbc271859d29d6148c9a48573a1d615ca30bc169062a1f3c0af868f00e200b468785bf21be0b2c5b7859d0a464d2ca7584e326921b242b9c3d116690c564bb807902d2060c7038f1b0d723c8c18a8efd0ae61bac9678f24862b060c0b486b91e46057c0ba8103011e21c403c8e0712ee3c6c30b8d1f1a3a03041548037062a0a522b9c18302d21ae4791808f00f2381c4bb8f1b005a4b3c45285728d73057c0b4818302ea040c047887100f2381c4bb8f1b0c2e00b435c887b1dfa264c792929b1de243cc4dc82cf050617ec1859021043a0bc416149939dfa2296909942490f7060c03c81691c0e057c0ba8103011e21c44bb8f1b006e185c68f8d1d052a21ec2b98dd51de2089c724487b9a3a347c01b829525360bf44e588a48d731bc437186ed1dfa3c9479380c108f21ae417e87c52c2221ea30bc61709aa3c8a30bc9931dfa030430b4993805a1bc472082cb059e0b5c77884b91e49185e01684790c2e16d427790df11e20b2c81584c91e264db481a81ab06160844040834a8c2f11e410b81ab09923c4c484936d1e4a40ac5d3861692ef060c4bb816902ea040c03c8e070186347c68e84d3233e00dc250813b2cb21d5c39e850d139e4a34789497794f605d40b4810300f2057c54596030bbe00b45e295c10b3e156c5f48dff284a21640038e0d0b8225dc29280071c1a37fc16b8ca1193e177c8fe8b6b09261a5c704877d0ee22f9c63b82e923da37f41418b9a92ef) (ReplayFast.packedGroup 6 0x3d347ac8f5b0aba16e437884f511e623e489f88b3053a3ccc1668283067e116c7af82f3130a1be40af8b0a976f2edc03f8b4e853b0c1430f829c9acb4cb407d439d8dd60e7229fc4f111e623c489f857f0a7e15f254eca9d058d358e01d94ca920317fc14189009ac306145534d538aba16e42be4d518aba16e46a7c57d122258526a6c5ff04cd1c2e38592809a97243c8c380f69a931da4adb4d4585f62a7a69cc1031a6f05ac0f64d3585fe482a221c443103a4efa699c0d910812fa62ae93f70b722fa2697c5630a464eb208fd65b023d34b601d8619056d34ae22d833e96734a848294a8f85e6539214ec84b0a364bf435f815f2c41047e14e8f33023e3d6c547969d1eb20a74799811f1eb60a2459c802b0dfa54b47a68d2b1d060b643c792c510c2002c45095649a575a747ac829d1e66047c7ad8289167200acb2e888502052a3e4168f5c8e1f486c9fb46f5830e481208fc29d023e3a0c37a8f5d1e661d749dc46f580ba0a7459c811f1d0634ac3818f33241618444fb870f25021f240998f4d06fa3d7c093818106d6299c2ea899f0dea2a3a695c11f1a533a0ca838f588d531b9c89c427b8f5e55dc354411f96720c8414e8f33005634e469b80411a523d642e593f7178e23c447a812b023e40ac86b80ad015e018c21b827b244d34a659c804105ca00ec14e8f3300564bf4a638a9f02be040c7a68127244a03641b5947a850b0104015828496730a747998f4105022ce4741819f257d2ce614e8f331e820a040158b391eba1baca3a4d278926138c2b2856323fa48fc292884a96730a747998f41050201742758aa90562136406889e092031ab400283f7067d22c6392856c83b30df416681d8853b49547a088b11d06067c89591ef11e624047ae86eb28e23d6c14e84f51eb124064588e8324aa3d040cf912b23de23cc02e84eb2536136414e93f71eb122c692a8f410cca3d7437588b11eb612d601484b491630a747ac883da80e4512332c61f081d0a7630c803d249a0a7474194c9056d0a76093829d1e82067c5e043b1920222c21aed65b1d710d6e1ad835d10790dee3ad83b106f50dde20d837684d709ac33290ac966f461caa6483f907e43ca593c1bd02e240b2592cb25164e2cdc1958b3e964b2ce4592832d16552ce619483351671347e3ab91c084cf1ebc1334d1d86d6553480f4c45860e3112689c51b28ad27162db8fec81fb1fc43fb8a5e81ef03f400180f684e728844e283eb142909be1378273004534465be90ad103134260168d089a1f541c6f44d0d837a170454d4d0ba33e1d446504d09802a025a683cfb71baa3dd2682c3cf031a2b42681c47d107524e60138938929b0b6c4a64cfd82f60b7c04a4cf9aa7e040a672c1bd123d33868878f3499bb0e1c8ce4cdb9c16397c88e8e1c8deb164c20f86f486930d248674cd38baa17347ca484380e2355a3c5c19117ed09a613486d88933107c860406b85aa01aa216c42d10861e2a12ac0c511de095424c4cc58eca1d9c4194caf870e0e5c15a478b8f1610b41f383c699533a1c3d78e80923700c448d460f8336183a653c2fd29dd30be3fd8c2e89730c0c25c4b3b89ce2cea650c4d30d850166274805888ab006c947435f86be115264fc4e9232d325627495ce92370b6448d4c89805a440a641c4d52d3530be36f8c2e83bf05840ef4bd9859a2f6263bc1bd020519de33b846898cf0bbc6464c4baca243c2007c00f046d310e2a6854f173530ce92e933d246115569ac855495f74e1427844239ce605b476143e188460f841fb8afa8e671c943994c278abe05b48dc4c17879e0bc49f1434589ce0d12607c04d036a02b499091748283170c0a04be9961623ca5d3c6ed00c924269328e06919324240bb88c896d7139c3e6c7cd215a1b5256dc04905a60192520c05504e618f250dd4232106146c2fd95790afd282e18f82c905860f2c18449cba61243da074c4c701d125c686a913f0ba21e94ad8897092ef114c36f833513b1251e11382e929992426a9888c9030a3a1a28cc5230a32540499a48c9919205d40bc8eb0919354c47404751acb209e22ecc4e92801121e35a8750877b165484e4077877a041c03b8136888f052422385d8848f091ca334411875e104424348a5a426025243dc59b0275056e4a3815a8f030eec3c047cd8daa09c436d47c18c3e1aea3c7c02f15b51c5e37b86d48d8700dc25046b98ba22f7c38e4315a9e613d2133c55f02e60b6cabc857c82d315b4831407986064d2a00ac15f02ea05a4081807912ee0c5400a960304ce381401686b91bfe16fc43d8e0b05e218449a546b98d861f3c3e38e0b1c1a1b9c35c809323de23cc89746c388f21c3c36182e3054d1b2663d8c7d10063082361c4791942327c3618e0d0bc2183c38b839b092647f2361c7e911721b0c43a8ba68d87382c37384790e06324a35cc2dd053a37f2133c07902d225dc00a9603062a00b40af82670f9e2fa47028e091bfe1bc401682670f9e327c72082cb0d721afa133ce091c0a382c3718267114a37fa307c5e129e1099e7048e051c16099c1eed2551bf9099e3718db4802b25dc133816903020a9468d8d17062a05d4081815f002a3c842f0861707b9167e974844b8e16183a1eec9f508fa1f1c2f083dd089620d4364848d800e138a225c9f508fa17843a68421891e0c4a1eec5e11076)) (q (ReplayFast.packedGroup 6 0x198248cc8df1232363a4b8c5d1281223cc35c89711a2717ec6894d8f895e363c2d64f878612280a6c7c6251b1d3db647988f523de435c895833122410c9e9fb85b911e2437c8158327015d3d3616b86eb11493cfeb4e8ea497bf064c5ef4f398b1e27da6cdcd9b288d252e4a590529e4f166c29194989e173b8ca294f09ad3a3e7a1b6c18b06d93c0e1ed8cf883d304840f44ef78bee36b2775c0070c1d3b9e14695629dcb59d40544ee3a2f20f62770ce3101893b7e26c8b809dbb05ac76b4edba9d624b2759c2ef01a241fa0eccf091dfa00ec5f982f31d663bc454682b11532076276cc37d169d3b5e06c87909d6700ec1798a8d0c22129c83086bf02764a8a758c9470816451411382eb0072458450091c7063a1ce40288107022e046420480df044a097a737c197293939a60148dfa9c93174c054446788ce2fdc06841bb80620614166836b001e0b341b581ba9c63065c7d04bf7832e2fda6fdc2f312d1378e3ac884a957b172c55e8c26918302d4844442988524fda346c8c10d191e4602687909baf1bc414194cb1bae03126f0c6f3225d376e17984551259375e6cd94b49b73174c37186a49b6b0b4416680c49b6324047214dad862e2ea464686d69b43435438e91ad12e1367e3d795b123bd366e893913c8d4b1a9429d94768ec344443b091808d4b1ebc35289329b3355748fa4d8f8fba1b5a6c2c5671b09361e2fd82f1269536160ca8c169aeb185ca5e83d30bda1f8459a4d6990f2382269dc2cb153e25320efc45903bd34762c8884a88bb04cc68e437586ea019422e81ae9a3b048c4d14cf9a6da40d40d5830b1b0d2efe08d911485171ebc2e990f111e644fc86a828a91ef05e447b4af1942a2efc04e8af097d323cc439889b115b00c416688ac83232d9c0c88bdf81a24242499c7af226922b60bb8d1c8cc300649c146358a4222b2240c36b01ed0f6622c954286eb1164b32411f8f425632054c37524aa047c05486071d063ccc1ec8dd51eb90f661ec80a90c0e3a0c799802f06ea1bf46ba809323de23cca1c89791ebd0f663038f331eb202a43038e83005e0dd42e593f721be23cc16c91ef1e9a51cc5ef411f8152181c741811f1c2a0dd469d80611eb60aa45f4870319f23d746b4803709aa43cc01684a10c2a1814291873d062e56b47af87b722861f8459a86d711a618d43308103106220cc1ec8591090224ccaa58c469aeb0b64a968f4c990746f46414d6985ba575a1bac0a90c0e3a0c7a0819f06ea181c0548e831e8233e47ae8d29805a26e267cc6071eb6047c9678e1498bb18148eb4be98152181c6944bdfa4ea040a1aac2f506a92f0e173831725860b14a7285f717a12c2e3f08836951f0b745bb48af85da482a44ec6192b21210601b84d50c320a8c420933f1de62f0c1d9c3b312a5210626a90328ef3025496a885889b7519ca4a447f8dc64072111c21d024902a6054822308fe02a401d909126c2057c08188411e821de426d4841815211fc01d93612d1e040a26dc84108fe02a4848819d1e82136c7ae484188fe02a401d9361020642440af811f09d6384491787791c391e4662e925688ff02a411180a920fe0bbc3038f4108fe3d743758b0a8a7f09dc002447f88fe00cc054928e88ff02a408f8e151c32088c848815f20fe46ec70e847f05de384a23fce110f5e1bac9fb853f11e6137486a91de815311fc08f80a9016e3854248804d00760b949a19255062e531c0af8e0f020600c406c85611081152e2928615109511fe08f80a9016e3854248804d1c3211fc17d953f020649546bd8e0e88ff02a405b811f1c32384c23f8e1d0f5e00ec9a1815f27ee23cc89f8d5288ff02a405b811f1c320bfc97e815f0dfa2fa2054cd69015213ac0688033299602a427580d10066181c7a684db1eba01ac37584f111e623e447890d5113622cc815854b1eb62404799916105d60c2ca63847f0205152e37584f111e240ac479889b21aa34ec03084d52d0650dc69394231e6617ec2708523203e1ab419d923f00161e847af87e10f3e495c1ed810289b73d34967854b1eb63ccc3788283059a16fc27b88f911660cfc22d8a8f1ebd10ce2b08f8e86771bac3d385c517be1ab214ec5c50676449c27940a9853a02a47a08f450922013467c855f05de4bf40af80d91af6180479740a9853a13ac06884330f223d647ae86eb1a7600cc03082ef2a7e4bf4081815f1aea3d6c0548f3322c2471c2058947044e0c7c2048a010756097c01180df044902a616880310bfe0a0c26d8d7b001608ec44c889d204e22bc4bf80a90671136e00984db2c3608ea6bac55f1ae91e463c8953f1aff35740814d7589aa508c28d85cb07911e467b586eb2a7e040c177856125fa057c6bf84f08be335d4278443387be00cc1838bf702be064408192cf2c8a36142198f5b1ebe1bc42e8842909e510ce967868f0866505427886f31ee110ce248855f11e623c443f88bb11ba499c4bf93fd08661e442f891730d1936169678f590ac23db47b48a7b1aff23cc478887f2056499481a83c529cd35ee01889689aeb23cc89f8c26853b0a746b44d6d830a06ba6b4c6071e810a7614e8b0b0dd635b2585cd691ada181c7a6806b0f5e13c458588f29adb181c7ae4d699eb23dac3758afa961744fc86a91df0d5a13742fd884b0a3616e42bc429d89d6034401992cf0c0e) (ReplayFast.packedGroup 6 0x25ae3038fbd261e38d2441d473273e040a3dcd3691e850d9616c92750549088e2668305009a181c1118fbd1d8a4d6c93c8e571c8e3d8a111c60706ca1ee411192790ef3596c6f84159831a329c0ac4223a53e013430382230ef235fc0268607006225f40f48e0484474a7c37e804d0c0e220c17f8b6713120a942fd896b0c0e385c79a8029261e0a241b5884f1136088c11e496b809a15742de81b5260621a443588e1123a4ff42d886250fba0c5c36b48839be2391c74247b98c0e12a49ad888d0f363a1225cc7b924610d96182804d0c0e12441b284b91c6a00a4b498f4325f2062c6fd8efa8973181c01d888d25223d0a1dac19725e9056645c815886bf2a3435d86bf0df2540a182c607060a400420e8f9505060d7c01d82f3151a4a3c0268321076a0a941be82cd06d62d3c158807f016a420c7b085fb2606416c00243b58076181c5fb878b076a3d8478d888310d62bda1dac03b17ee1e2c7b088791e350d7e19083b5060a181c2548dc306be3e54167802f009a12e4152857183024a2225cc321076a0c1430384a91b8640041af8f95059e0a0c02682f10c06401437788810616514478d80151dad107630f92730972513417686bb0d7e1e5c37c898e860b0134190860709220c142668365007625ac1528571080e0bcc4c2841d1af63c722b8c2a509524a6c97b908b09b2107405a81a2883b057c0c585711ec50c1620e803b251e26141798305009a0c84303849109522edc26c82b121de119c0688b53054a062c1668c84976f00ec179928f0c0e02d469982831cd21e2c15282cd06d62eda734c03b251e02d4179804d092235ec9b481029a67181c9b48f34990b389c7348eee8ef33cd44be8eee8c171364305465f85861aec10e9336883b0c8426683b4860b0c8494d861f24e61de497b908b060a197c3e086f921ce034403f813b083a09623bcc3210c0e0ed425c87788c1703343054779854a0b4c0c3877892d72fdc3c58f6312fa3c72412c07f1759207e0c392f10129204e8f889728c8f05f4892435fa5360d7c26c424186d60904695460b856243bc4f045718b7a303a19ec33d0cba114c401880f1c5632121b2c3b509ce1bec23a8d3306ca04e46f58ea725be21349878e8f21b2182a1b2cd33076a0d946fa86fb09ce013496f884d12e6101c17690da86cb0ed437d84e70952362496f87dd109a25ac1b2905d0d6e1e4c2b887bf1036205c83182ed05623aac1d0881e8ae31e8437d8571221e191c6fc930f1d39191e37788128ae343644c7927286cb0ed437d84e725be21346c484a90c3e0ac4755910f224615c48188365167515c630d86fb09ce11d424b8647103e205c3c185710702440c30181a6903f2e3429b851309c5191e27d881f104a27b44ec89ef0d9e191a891c6fb09ce438c273944aa21f3a5c9878df29d5743ac1418de8855f0abc6884d33a1fa0ed24edc81b277d0ed688786071d463b146f8828d019a3b0c026849100522224427884d2056237481a93fd0616189491a8e950562278469989d705e20a940dd836b0936276c1da8eaa9a670b2c1668d330549443e303910f1d8944663ee8d8887631bbc22d87a90b9a1dc469583b11029443e01b86071d863a8c679910f054a0d7c74a82830376237c91841bb90e6226c0dd4bb7806e2a341be8bb713e50d7e01b861f17e60bb4113835f2899443e88786071d46013424884b91d2a0a0c01882f11a66180c1858ec90dde2202887c0370c0e3a8c67982cb221e0a941668e9517e6089ca26861f06bf0f541af510f8596181c026849109723a540188d3322170c2cacf90349a673b0ca288e730846157c69948b1a7aa22c43ea50fd89ce467c650861b21f9440e9a784e29a571bbc6954fad9f5a06ba56acad5054943be87791031cad191e32389ea95ab0dd4ab48f42959f2b4c567864d15a944164f689e90c9a27ba881d0ef1c6a0a0c71345338a661ada877cfe71f7a0a247bb50eb9fce2c7a873ce6f22b5438e1c890ad0899436e30f905c94ab019406690c30f8e295286cc3030f81431616f896ca1870b7c16b81aea1831bcc80750bb9c6e1bc472e50b7853642da641c619190542e60c381aea16f030488550b1a856005284fc1832b7542261859492a10b13640698a3892c701f48c9435f86be097a2d0c5a30b42258a837d24d007a129cab09394a0671be481950678a42367a82cc5b92b69414e2af956ea09f14f41138116a09306341e98158970f17547674b098a2614da3b9ca8100fe2a523b7c521161109863b9876f04c124ee49d907d170e2932819c7c32502178481950398baa538a819c61b0c12125ca1050259326491a4b1c96326d90a1e14387730cb92f0e37e8bc2a03f23cc80ed1ef2201406e29193490fc220c441b84830f05405e18b92c30bee3fa23cdc0c10f353fa618b8bd117513f8e3f286d68f371bf418b82e724122ea41a885f708e2121436b879b0fcd3f6601786f12d113f5e2f0818f0ace4e9c2cd85231fab1edc249873c952313545484fcf91a637f27e6cb6f09c53f2e2b3860e95231c0c1908347055200dc23d8a90885b0f9c2164fb98c5212ba7d5cd8500293ea6169896c9f4f1ebca9490229f4b14bc5224fa1a1aa44fc3d791df030a54a262ec52518b93e5e37991389f1f29dc77f4f89830e57ca2e8c2cf005e1bcc2e891a89e0715ac7814d8fa3f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fa182c7c9060a3a841668eac8f931f241418fd90de2366c75647c99d421dfe2eb826488931bf418b82e717524b0c00d85f70dae1af422488b913b620743bf87c9069a01ec03f84a11fba2a5a6b2cfb318963be2699c0a9008e10d477c4d2b80661e2a686cfb3223a3be267cd3f728a63eca642ceed223a3e3260cce931f1652147994c17836a3062150d29305412ff64598d2a97e73c740de915692eb15840de8974974f1d2c3c14b37965a3de41698f8295cb1bc45d34adbac123a7250bc6fd05ce2ea445c8494923712143e4c6fd062e0b9c1a84305965a3dd41698f7e801f0dac0c0800e85430c140468305006e4b3c0238b3705423ec47c58eb91fde36a46d582cf17e63fcc4c986ef0ee21f240cd8d8505e2005457247c992360a941b5818108b6285c6048af306922ff2150d2cf0f920a846aa8d711fb236ca150c7c90d1e01c401b92cf17e62b6c15084071f261bb42ea802d1f560d3a150c02f190a0a847da85bf059e1bcc8d442a1805e1bb460b82cf1b0a1754150834e990b01947ec8ffc95b700dc967868f00e22fcc3e48adb080e3dd47c98f7f0dda00b463bc2d31c812b6e0178b2d012647bc4798adb182e37847da4b2d85b22cb256dc0651ffa2b6c3788e40982f1bb47204bf393f61be481985e10f86186c80d84a08f931a3c03892cf19de3af47498ea105061bc45f987c91d8229ec3b888f9108a361c32e4bf3a59e3af47508e9305063ab4166836b0b7e514c47988f9113622cc0028d2b0bf627ec7604b37860a4b3c5e14305860a256626480552a023c3c8a3861b26a91c362dc855d0e190c1602383051d7213347f64305808e4b3c4ac83051f1a3aec7d98fd91fe90c16a838304965b0b3c0d74305808e4b3c4ac8b2d1d263a8402392cf1d7a0a0c37884f511e600dc89f868f00e206ec2908c271d5a416473882f10f420c149a786be965b33bc6aa8d711b6600bc16785b90de246a202cc4c9130649c402c904692b30304967927f12b12b560b88428939305cc2144965922e259498c49598dfa0c5c173920928060d442fb8fe9103a1b5a239c31b0fc611cc4ac4471863611c41a8497f91e644fc82c496b8aba0614386492d9d5637d23a1c1bd12fd147e28f8742828b157c0a2491b86fa1d6c30d8ae6913f0dac3c7891b166e217207dc03106d62f6444f80fa8b3b3f7429b85630b3922ae2908d648f9327ec7aa860e8c5f1e843d488231d9117260b990d2801f003c07d40a585e6376c0c580a4891339cc76484558ac234320f4d65d03d10e7e72a81791c2d0566466936c808f011c1cf8158880b39542ae9158875314bc48c4047808e12a45e1839fa52a011a0b2c6fd062e0b9c6d68ba90d7a0594af641e98dfa469c173897928062ea47f4831702cb0ea4135834c808f364402381e881c316dc4668b30808f011c30380e11d4605942e4840482cb181c07080471d463ddc0268efb24ae219c434887f21ae05944b586f716a60bcc596892d0332034422a4165a44621e47a140e1808e05940708607073e064c17990f90fb606acacf936c873f3a5459c8df081c303842e4860726d23a12070c6072cae3a54b2b8607031e159c9748ec9009a361415282cd01c23b141418d2b2452237445540e18c0e595c679818f0ace4ba41cf86f72462239c437936d206a3c0c67c81ab061622e490886d701c218bc39e90ab0f921ada0b2c04715aa2fcc60b80d10c0e122415281c9119a4db4179886b29ca27244488164982f011c5f98199009a261400d935f06164b4a56ac0470c0e2fcc91181c9119a4db443588910066594c152922305e62b54a72816497e7181c4818e72976f1b4434245c980663d2a0b2c2cd1dde3cd47cd81650b912b560198ad513092d4e18394ea965b0bcc4c2801b1db52b561798033251e53948678ad5165923360da8c76808f07a40238b530ace138c30f88cc96a72fcc02348cd85da48d436686ba808f07a40238607119a0b3c16982a51b0a30cc77748cd8c0e23346c282a515ef295c42c802d296d240e0268af6919b295c42c8d088e17495c77745538bf627ea023c60726d23d0c02392cf1f7a07a401b84a90a5e1c2c48188cd0ace063ca3492e90a7a01944c987710b822f5c2a988cf81da2c4a466c60718663bea385c8dd12a9011e023860b8c0e1016b2d8e34808f233c11781e9011e181c25480470c160b3c01786f70c2227dc38587a10f9e396c152818108b60dac04b88cd0809011e02392c9119f181cb2d8d911c4d100e113852f14660d9608b853c846f0bc47c482a483d3056437b860703d20d947dd920b259e27dc72a87a1046e0bb47ca4237859600b4303828105e20a940c0836b012e218442c88a1119e40ac11b8403226240d21b2c4cd03d10576aa38d8f02b907a60f48365155205625a7c19705491e6e00d89848ef3357473943658c0e1de2182c18d182d088e855906083d34b3c0acc607044640043cd8e55060a3eec37e802903d22d3c7ca8289261e24e43bb884f109a13840d591ef2056237481a93fd14ee515418586251e363d8436b836502b256e4b1b4b4f8c0e088c182929f1f7507a630382230f3639540149001060a3eec76181e91f2a0a243bb81bd28aa3c6c6928f6083d300a48f981e91ec12bdeacf9256939700b471e479b8446181c1828fbb26b63b0c254897d0f363d824bec04d1395) (q (ReplayFast.packedGroup 6 0x1c4225807526c60754019833112ea37f2198c1d500ea4d8c2bb83310dbe101c27888f1205651c42a9d25b1dd10cc6274868f00e211d419882cb0d76182433b4331880e009c34780711c8218ec57241d580ea00cc023833103aa37bc01785530b3e38cc1678e410de6394c30889fa8b3f011c01986f7052e38fc3c791ef11e627dc3e194391ca5154e0198047066207546f78e4f0aa63f6471945538aa6075603a868f00e213a4225859f066200cc6fa88231bd61bc475582b100ea4d8c6f280cd037a27b44e386f921c237e43c281d48e3313a41a0467789d24924954861b23f9180e17889d68b3f01d41988033104600bc274868f00e2167c3e787190dbe390416582cf19563f322cfc02f165a2dda198c0750d1e01c4023802b0662180c6778677252a3a8414088bd109a435c81588f524b6515473880a9031e167c2df8c848cef180c198802b0066011c75e82891112435c47a86771d420ac406686f113da1be4b048ec08cef154c301c0750d1e01c4274844b00ea4d8c198802b0066208c87592490aca158c3018677110a335a33bd36300561a3c038863b0cee24d64de96088c0733ec30148238aee01d233bc8851cf518eea8589fa8c071a3c0388ea7269227ec76985c5024e2f4c5ff4331866200ac2df8c1c889b049c5e04331889a01d40238bc306624b447da4553978601d2226c0750d1e01c4274857708961134198c3310596539457294fe889b4d8c2a9844d2491154e9688d82889b158c2b2868f00e2180c2b18565005644ac31d90df10b227ec2e2902b24b63caa225c6f70c661c5c22686f708ea138c225944a86630a240158e410662154c572463b8d1e01c49a4460385962cb49a4934a86634b049624075806601d41988d0f1c510cc603a80472d3a3e3474b80270c063de4a388407126a0c2c428886710d240ac8f790d711e244ac444833109e1180e0238f8d178e011c7c684e9142d0ace88191a683ab1dc44f7407580662cc403a867703aa0acc3018fd91c6d180e274860305b234cc7214603805e13a43478071139a437a159d6771cb9075633b8075005e2cc427481d50c7e0a2402094ff111247343bb92c50dbe213486b815f03560b2c81588f510a213bc18585b50db218ec1598ae50c062cda159c0330566032c41189e283ab01d433b8b3100824b246b885bf03a935c6b3b8fc283ab1bf401784ef21be23c447a81d505960b6481590d710a222241858277126a0d347b484791fc127364e695f89a67329c50b4d15861600fc05749e3842a4fbc1a64823890a285a33bd50700eb2cc401980751be6010433b8ecb126a0c2c057902b2d2d19de020802b19ee13a43478071051241943bb884d21ae06f481588f51cea02bcb04830b1d9e138c88186f9104615ac2b48d3280eb2cc403a8677179259dc60c8ea68cef00cc59886772cee37d233bc03300ea37ac066863f0de20a0c15889ed0df237e4290877113c6278433b89ee978f13a43478071139b329c1a040758aba16e4598967700ea00ac27486fd08ea1a3c03893f711e623c489f902b11da2f240208bc724b602bc73b830b22061b6c35b87dd0f4216b42a19058937b273447a43418dfa11d424a82e71752469c8818c8c80eb15742dc80330dfa2cc427483411bce06d403a891ba05623b44de80b08f2b1ea46a8434180662cc4b3b8df50b721bf4347807109de246c4788d1509d21bf423a8ca71bda34ac6f291032492262435b87950ad20d04699c7bf0e7a18dc36c4d2b82e6256a48dc033166259dc6fa85b90dfa246c68acdf90dda1dc464385e518f532165ff8ec0966300cc0238b31190a1d74a614c859d7637bc60cd3f7243622f2598c033008e2cc468a8e4d1f6630646424d158066011ca838b3099f349d471f4c1d983a482a642d2951fe93066020828929fe4b1437682d91ff2329c7e84b319d4237bc75d8b31179301043874b31a52a3af2387c70f20c92816167961892f33b143b88ec88aef13a4224c979142d0d260678059899e0162182c1ad0aee027459842a1836a171c2d7411f801240b2019c033011a2564019d2cf0542011c1828f8b008e3d5c08f935b00660bcc1a494cb1a563fb478885cf0246118a1a4c0471f623d5c15282cd08b20d24a7285ed091646621a4c0471eae3ec415284591fda173c5e4411f808e3d5c75c802f023e3ec406782cf06920a9417880471fde00dcb218a8d1fe61df43b88a04869305ec04b885f112206d48fd411f808e1bf45e182e71fda05f49cf885f1222047c35e430588920a840548047060a101c7ba85d728a623ec449834900660f647bf94cb1a5632121a4c047060a0a8460c430588920a840548047060a3ed44ed8ebd00660bcc05189850692532cb228d2b1fea3ff478a96511f2d0d2605480470bae3ed47e982cd08b20d2436f86f30d7a3ff43e18bc98bce2f240da91d11661276e2eb87c9805e0b3c86f4305854202a42248047060a00cc4c289db02be02a42eb87c928a50d26054834929ca122c2eb83750bda2f221a4c349015127fe6d78c4b1a290d262f385c717ca1be41a483751791276e0af82f313b653940c98ae52c1e3be24edc5d719f21f2647d889326190c1615080a90892011c067830505e21f244ed82cf006e2a34b21877d1d8217b481c49db8152011c7508d33005e4dec6c28fb28f9302a4b2185d70bda) (ReplayFast.packedGroup 6 0x25fc9fb423d805608f453c877728aa06f4054803b130a062c789423d856200ec1fd82f320fe4bf430182050b7208f45e48fb4847b0a041668b5682cb011c0d3807502ca08f469a8ff4847b00ac144877728aa06f40548d251e2505960d3823d02ca01d417f834d8dfa3bdc904423d80ea0bfc4c494030dfa011c0d382531a6a17ec0158ba9062e48249a28797043a17dc0c590bf0dae02a440e85d3069a0ebc13b836b04790ebe45088f909dd094e7e880410e1e3f4c69a8c19035d0766704911d1c35069e03a81a70a6600ec0ec924909d200cc179928f130a2a7454680d102be081410181eb003e0df41d78577059a0fc4289856d27aa1e7412943f189d2130c3178b2e875f390c2148e0086ef27b45ad8b71013a2b4c1f583e507e22da45bc8baf075e0dda2bbce37139237fa198d24909d218cc1988717003e32349f64533834e112603a803307f70bcc12043a39ada38da19bc0d10bce16fc51a4223a49215a42b584e90dee11d411142bf9cca0a0c03242358baa01920ecc075249208d40d384e9006600ec51482b103b21b7c37c88b10c060afc179928f130a0d7c101820521f60fbc5ce8b5716ea2e6c1fd8710857f11242cf41d98066069c03a8a29056200ec924823509d214cc30182f3251e261435e8a9d040608149ea90bf003e15b428984c30c5e1b6c41c830b0eda07647f382890745076692482f3153a13a400f86bd27aa15b428984c30c5e1b6c15f830b0c4a14cc85f87e9043a17ec01581d90cb624c444d823b047a0cdc37882cd16e20d5c5d8433786d606ba0ecd24905e62a7410e8a290746076419b85772085076660c81d887473bfc1d18fc28c5f1b3c64682c48c0703448d745338a66212a2cfcfe715323eb43ca8064866313a4319871709861e644a242358066069c19886f705621be436f8075249215a412086b1046a212c22490fb0bca149c27b875b11ea2d9486b94fa848341fc97e818b01a108d6358884b21f61794293875b048202745668b15046a2bba224cfe7051211222bbcfe1059a3f0a198c0750d1e01c419844499ada3f0a198c4e908ea440c83042fd85e601d2120ca1313ce08d4524423795ca43047e141a78d1e01c438c40758066011c03a81a71f163a5471384e9004e09049b1804105fa1f3c19880151ab2025c11b84e285fb00cc03a81a71c4e010417e8e951eee011c7c5824126c63bbc01382a527560cc642c902b0e150bf60d38075008e3e2c2bb824180ea069c74a8f95030600cc03a81a71c4e09040238f8b2cee43bc8e68e94848309040d380751f2a3a540198e27004e011c7c584e91ab21a3c42182fd1312329ca0191031f361e8477781710abe334c6ca42b3889e4efa120c075034e3a547ca80331c4e009c0238f8b054a061c120809110ba435cb3b90ef111109060d38075008e3e2c274868f10860d020d3c0750066011c0d38e4b00563ae41208fb1059e0a049564241a52a011c03a81a71d7200cc72582411f620b3c4ee8fee848301d40198047034e3ae437e8241054a0bf465390168483011c7f78e4b0dfa0a2416c82e7062e197a0eac7e90bc9069eb3b8075034e07546788cf304821f3c92482f116dd09060ea81a709d201d41528241059a1124751424180ea00cc0ea8df11d8a0a240d38075054a4d8c7398ec519e600cc6f88cf10aee3a8c92d863b10da2ff476441d5834e01d401981d5052e1f3c87782b1019a492430182cf1af208de1658d4116dd075601781a700ea00cc15282d903aa43bc92485650ac608dc0b7c16f012e256c42c4237a6c6381468b8d1b1df63c749a489fb04823c820eac577034f01d401981d521de0ac411b8df11d863b1401581a7066239cc44482b3109d0cc627484e319e633c488182f1079e0b1c35f822d0f964ac2159c8730715069e03a8ea3054a0b340198ec3019a275c1598e7302e6069a159c4e909c633cc67891030c5e0cc435989f0846f00cc0ea82b100ea43bc0668237056619042cf8e348c830334320859f1f751906066859f1df605c48e642b3846e00cc0ea82b100ea43bc0668015034f069c4da423789d200cc0ea82b100ea43bc06684e3005e0acc65d8e57197a395471a9103059e0cc404989d70df2217c72d8911046d0ace274803303aa0ac403a90ef019a138c15986410cee0b2c6a082cf1af2440ca2883310d7e1b1c3e5895d256119de01980cd0c0519067de859f859e180a198c9e913da441435b86410e92167c4f542b383aa00cc03a90ef165a00bc95641d580ea07540198df11d8a0a2401582b3110a39ca159c4e90dfa11d4190834705650756274807500660754198802f0126217c48888591caa19dcafd8e048cef395427486fd08ea0c841a3910313121adc17e87a1054a061c20241d580ea13a4198807503aa00bc049885d21ae0a2437e9065001657c4810459f8c6e4ac20eac4e903aa0cc616c8d3305490756800802f008213a45e081d5164e3c720eac09310be244437e847506420d1c88184e313121adc2ad82fd0f420a940c38d950a9a513a03ac033008e07541988e931c4a01d490582cb0899112e42c832b1b1901d602381d506623a4c0198e2500ea101c5e194711ee90cc603a868f00e213a422581d50662101c66f80750d1e01c42cf902b11e218ec56d459f806607541988de900ea01049b192571cd50cc627480750d1e))) (q (ReplayFast.packedGroup 6 0xf417680470826088a15ac7230e621f52134c38907320ad2023c2690066103c0234079854a1c347e8404780f20bb43278269006600f4023923d0f9e0cc2023c033253649cc94f804700f20bb432790410cbe0b2c18186b3131e1e4c91e85d300fe08da32fc0330c9e01e43e0929b24e648f403f8fdd0bca43ec49d464f84d2193c019465b9f6235447d9464f807a4b32317c0150c5d19060548f568c773ae475d84291ce1180e4ad8f1085db00cc17686028c6b3a8485c8fb28c5f3aec0b68e708c273ec475081011f65180e13486be8bd71e7428b873c8ba73fcc7fc8ec11ffa012457283c3830e22921cac5370ec50d06a4685ac80f300cc13482ed00660d049b18079072a304427486bb0d7e027c9534395872a1ca48e9944c86e33a8c1d28efa853f0a7c1b88477025e0f0a1f9cc7b07e631f22cfcc2117ca0cbc5cc43b5876a167c403880d14bd167e51687ff145d0966857908104b115de2e38ad688d7296452e87eb14b5119e40587f914c109a630f803281af13a402a8269006a02248a38243022e035a224c5e710750f9e3ce950c876f28ac51083e714b5069e5ac83b7034d0fce3f58c7e846f08dc1f0c3e1101a1fec53043f1a3860a921f0ca590fee29721daca5b14b2200c515435f943e289c1f38a4e81330264024434da1d2451a1a0c41d00650cf6482909f030a3b2a198c29f06f2088a17fc6c905fe32044068c2485ff201c40287ff18450bf61f08ae915ea0f9c57540fd94c603f4af38a2c855b2e247158c810fe2308a134c76b2a5d094e5448beb0a922f8211bca2b145a1fcc5184223844e0bb412f41a7995e0ad480c826882af4ac40ab41739022426463d87f71841059656781650ca62c620b2cb210c9e2c6a04cc181030a3b3a03ac7ed055a324c61787ff186100ce03a8aa902ca011c0d38075013200cc7258f8b00563fbc14494551eae4e6c917409987e2069c0b280471fda00cc03a8099046e05940198047034e392c0208075076a391c7ab409982ca011c0d38f8b0066392c7f782891fda01d415282f304463c440b9834d1f620ac41668ac313ae0dac04c8340844701d41798033030a09040d38165008e01d40198e4b00824d140c58a6d1ead069e03a81a707e600cc03a81a705fe0c841a382fc834f01d492481a704465914129422380ea069cac48222834f01d4019833102ca00cc0d38e2700ea0a9401d833d056243bc71a82cd06d60bcc1a0ca8d1db10cf60b28033034e32ec38c41a780ea0cf40b281a71f2a0a941a08eef02e607b20d3c07500760d040b282a50066069c877924909d20bcc54e835f043a17ec01588892086213c16688731f760e2c77d43fb8c2647fc4254341834e11220f4c0410f1a22220d3c075034e0c841a3871882cb0d040b2807507f6119c37b8b5303d1119e0b28075006648ba1fdc34100ea05940198bc3245d0d0603a816506820fce183803b153d0d0603a868f00e2059417e803305ff49249b1856505e62a74b23801b01a206644c242fda49213a437e82ff280611d4a7292a70c6e59ba0b2c075008e059417e830706823e341f9920b080d0fceb228f93118e23cc43f803b17ee1e2c05488791dd90d0603a82fd067b00cc198c1a7046d0bf60b280750066011c17e8f8d1c4a3dfc02093f711e240ac69580af20aa3bb418580a905e60b0c0c5879a85fb01d43478071044600cc17e8165080e38a471180750662388437884f511e234ac1fd8dfc866338a42dc92490ab613a437e82ff268a500c0af87a11aa6242c4ad891b1bfa06d40c58e0e85fb01d4347807105fa088e111833085fb01d427481650d1e01c4019803b05fa0d7c97e815f067a356c8818ef10082256c33d884d0006018c1a08a98867b01d417e907f00762a3497e84e906be0594203803308d60ac412080d108ce0df410282031fce16e437885fb28a62d945ba8b57173223e41f98b5f064a1be435788b3108a0124365833c88d701d497e84e900760d7c34780710dfa49e423a91030345119e0d789c91dd108de01d846682cb01d40b29645060e00cc023823708d6393472985772416393a2bbc6ed09ea00ec4798bf70f1621fc05488791c0511ae019807502ca591411b9249034e094c23590bb00762fdc3c58e192c1e381a235c03300ea0594b22924904a6069c15882372bf20c1c01d92fd151a2fdc3c5815f0bd604cc3be93f7154e23cc43f846b0aee0a0c6218a7e8aef384443c8dfe88d735a470d423780ea0594b228307008e08dc2358ff9126a482c7fa446b846e01d40b28033007611ac233453390fa3c52235c03b17ee02a418392fd02be500c3d08634846f01d40b29645006649240d38253056200ec5fb85eb21f611ac11b8a792a2213da261c0650ee23f0a235d6452492094c183846b050216e497e815f00762a3483f8b7b1a461df453f8c43154d11ae01d878b17ee59149248253034e156c18380650b724bf40af803b151a11ac14488c711e623d489f90d70efa15ec621963488d73d1c21a8efe84a713a437b86332cdd069e2749645142d05960d38033008e05947268047006638fc03a82531c6611ac72786f70c2227dc42587a10a360eba235c2830de213d4479803b0375094e17f94030f4216e42ae927925fa02a40af846a847b116c379912882cb069c03a8033008e094c0b28aa904790fc65548074875f) (q (ReplayFast.packedGroup 6 0x179c2db80dd1e6a19046ae852f020654fc152837d180503760da890d054a0374a9f8009009a19a47884159800e1354a118fdd21061854302803702b2148c0e28ff31b5236ac320923f23ae048c3db87e1166a532c1ed82a503be3c420e2c00709aa508c29190830c2a1814b418037038a3d9c69f8d3d1e6a48fc8eb852f0f6e1f8459a94cb07b60a941be88cd03920dac59e41c5836a4db4435889129960a940e1c1770b3105662f38fed1ec214bc2e181b502462d1c55181cf2665055e2978f8a826b0b2c16a8bab0549046602681b52606219c43590d5123a414481f40df8bce20aa06ed33b02be05fc5dc92fc810b137c63140078cfe133c00340538302227a003c8110ff600dc26a80531d2a3ae4764852f010a0374761800721e6183c2508615054a0c241be8fdd06d62eea06ec5b70aba3ae4026852f092233cc67885211aba39cc043812f025a280448c913f0d2622ea043c493006e135404380890116198400f8051141614f41d5877b0d0e2a5c30a833103f2055a043c4d505320aac0438a01220e47e43f180de810f00dc02881c301ba210c08c408580a63ae4297803709aa3a142e180cf036a4db4433886b10fe224448e84a110f216cc7ee83d91ce60d5c15283cf1439014e0ac8087010a04b43fd82ed026a00dc26a805321e6128430286150a4647f439e812d025e138c50081c5178a40a20e2c7e507ae2cd4a5e911a80a7203c026832b00a614d20acc08705da04d4042812d23f204bc01b84d502b243cc25086050c2a09ac291873d14023f8a0acc02d284a216446e902b05da20440ac880e810b021c1768135006e1354042808900a6014419690f3094200b430286150a46509439e8859205623740e28ff3220e17841eac7b716150716044803f0a5e12bc3128685011200fc00f8a0b188e1dec92b81c4865b13543fd8087026a0bb4042803701120144029803f06570bb4436813509aa00b4407942510b240ac46e852f095e02bc312832d06561a143418b730c2a441c3c042ed9a9235646d5830b1d3104d66ab8da92bbe3a62042c811010e21b401b84d5010a43cc250802d0c0a185429194250e7a216481581351fe6234c0e2cf031e4102160438811005a509442c902b11ba203c0ac8051010905668fc852f009a40d4257830b0c4a1b5c3f196192009037e0e283d508a10216436943709aa00dc04286150ce62a5c0fc811901be149c250413589aa43cc2f0893a810f056426a890508f600dc04390f30c0a18540678ef312a60e041dc83c123ae2edc17640878ff6056426a89052bfa00dc2f380cf010e3bcc028813513ca279c2d387b3138d04d619a85e7026a0ee41e0810a920b0aac13b8811006e1354879802d0bf6509442c902b12a608748108f8b27023cd20acc03709aa033c042808b2b8e00fc02980510556241487984a1005a181430a8523284a21648158a0b0f6631240ac873d260634fa0acd31102b236a2482c4d5006e033c04280510a7a022c15595c70bce251428d8905152e1d9449a4945806e1354252893b8ce62a5a49aca0b0755241669e8f851b7d1fee3fd867f89aa1864a2b82a3006e1d8426a861905461a1c01b8f81222219fa3fdc4cf0ff5231e8519436901f203c7f6486d89aa21b23fdc4d50ff622c675c852f006e210c61c48af8a423b0a41cc5e118c91fee26a87fb1abe4d046d447fb8ff6135443688af21e6181430a8c390a5e20e2451cf951146576c9dc48af805a509442c88dd099a228e9188fec90db00dc421cfdd094120e67f98dab23fa1fd2415cf611fda170cb0647fb89aa1fea411d17f06f6022240ec5e70b8630f2408c2d105ae3a52407ceb928d65862406c82b2105202e737822705d6090454e9248900f0aec25bc2bd02a713a492486db0db2319c25b81530045200e26480551005145602a90a50a2a093e1279014900b132402a90c910070d344a147ff806e015426489832796451a3fec2d705064eca3fdc0cf14711fe601b883e8fef131c46d80572c950ade24e860f08fa569415b47f58c1e0c247488bd48fe755d445180048fe3131c3f6c0cd14711f6615b92488fab04cc09189ac8f9f03443e5c5e72ad9146609d85188d67179c2df86b28f8306642f0854b0926349c0038f2724811e6e09089ac8f2b222412ec1bb109d08a63e3924d007a11f430789f50bc215942b191fd107608941148895213609723c6c4e909190116022921c8edf033438b4731aaae509238cc7d9213a492a38bc2e914051c465ad90cb15111bf61778b5a85f30be43e046f980ea083c23546f78c361ada364c1211c951afea9f88cc8d77122c1ba8c208d67033c52545618aba158478d46b18c0e38ca357c5d517cd1a3e06682b121de27b21f5cb1718260fac6034173902205cc347880f0ffa3242347c173102230b43fa8c288cf7569c8464677983631343fb8c5085db276433b897705d919de515832914190fb65108a5b07da2852233c67708ce29643fa8a5c8cef294452687f31495197e270966e8c9f173c3b745f98c7e34422f5c3610bd5096683b8258814b2ef405245d38546320a28cc76b1a3d011e5a88046881f00f455643998ac6146215bc4c70bf100e601c82b6871329f4a404033806622bc0234331840a0804045430392b63c4a176c32b1411011e019804705da1f0c20e422387ea3002023c0330c3e) (ReplayFast.packedGroup 6 0x16944e98a5d18ce113c1f68411076d03760e58fdd01ba3d8c320852f1872125c03f809b19c103760e58fdd0a3600ec06e81350a4a1a4c04e80df092e01fc26f809b0ce65324152845902ee2bfc4d98164813717fc04d40df8076072c28d8fdd01ba04d4349809d0a4a420c2fd811901be532412582a508b205dc56389b315fd037e841803b026a1a4c04e85250c4617cc06f881929ba1e0c33081cf07761f6c4668abf14ea076c59f40dfa10609dc03d824d160e509c3b940dd81ba037a0e5c03b1096077c848907f147e0b2c26d9361033a0a940e58a2b08b21904297826b1489072e66e81cb119a274a26dc5e709b6292a0efc84b0bf600ec26f81df026a1a4c04e867f0c82240c918810311be159c86a91b68cff00ec349942300fa01fc425867f29920a940bb86828d27531c46681c916651a0e04e82510f7519fe3398283073d19ce9b48f8a873f2e2c5408b5b01da027456941df8bce0e7c2db81de8cd32f9416a82a50d7e585c0e48b4882b3001c0ac80d30cd23b146f886e5051a27b46578e851be243b43cd466981a619a409989ad0246049c70b46698dca3d8c72b921d10b21916815905482b30564003808d0c8a3a1476185bd0bce132476286e5187919160038159011a191437284cd2001191e06787fe8c8b056426485e7187a136e2e185b71ec10166125805882b3001c0ac84db000e056432286e51ec63fbc8c68e568c8b001c0ac90848b5f0ac48f683f889b73b14372908482b3001c0ac84db1fba16bc7628e851d721b94297812318722a9424b94dd010231ac6378651172516be16b85af0dca3d8c4b681750c63217c448930c8b5f3f7416b851b0b5e12ac32085c312da00b40ba812310b2217442f9027230e224443c80f50b320f6478880d5035658aa255c52f1872291424b807f18d62e4c32284ab203a237a2d7cf631fde170c297817518ca164458844db806e001c06784df0dca136c74293691d71137e7b193691fdd136e16b84a7147e09ac52285430a8226b4a7a8a5884d714dc392873704d6188a08ccf6302323fba135d5fd0a7a0e1c08b8783048a2fac2a78a8882b3001c1358158873f3fb49b48f6084d7179c7ee80df0b6e09ac76290451d7109ae7ee80df0b6e157428d85e705ae09ac3728c6506ba14bc320426b8c8e3d8a06fd0010dca037a0acc0070bce05642db84511d8a1b940efc52118b505662f390011ec21b9441585c3024657f45554085a15a09ac58e400782b214240ac8007073e0214b40861907f2146c04284db03be3fb473782a50556243c8c390d7024e061475a41df8c320fe428d808509b639bc152951511be44fc15581de89b739bc1528e4b090e5a0472a44878aba16dc3d78579085b295c48540858c3202140a0c54b0073532401c408582820fe47ee85e7010a3fb432085b702521904099842c810b0fe428d852f01090aae2ae85b70f5e15e2042c49103be04cc15581290aba16dc0428aaa885b26a42438b6082830fe47ee851b1c96385c248852f085a5324152813302ee05040918e05032629a2216ce170b86179c72a8c650aba02121cfc159000e0e7c21684db09be2ce47f98da91b561f0226dc4df03be049c29085b71c620a943d7818506d6352c2c0442d8c7e396c65e8e4b197610b43e08e54885b38c4152818527d610b4485439f82b2001c1cf84df09b60e7c140803b055604a403388531122170c1ec85ae8b6705dc5ee45afa9960a9226dc39f0bce077c09982ab0b6e136c26fd65b1f15136e09489a905a22a1c243c09d02f229aa1cfce27073e385c2e18e4b0a5e00ecaa08e0501a24d821cfce170b860b442f38e1702660e7c09189a9150e0274535441585960b545a792fc85db0b5c176435d8aba191a0acc7f702b10bb6b0c8e5482b3001c243835d000e056420a84870c3200f490e885d21ae461c26d84a70a360bb47f981271d6a00540c085670c1e0a9226dc007090e487442c82d72ad612c6b0c8fec890f37c472582d708bb48ac4b6445185ae586221dc5e1033611f43e38109043620ec1e08136885b23b446e902b0a5e15742db814b0b5a16bc3458689087612c44b38929009a40d41868fb8882b001c20a835d243a217486b82ed117a3e2a20acdf11c96389c1d5d22b29850cb618581ab1a090cae2168a2082b3001c069832b02b204cc1d585e70b860cb21d5c619007a129c7ee85c3075604a44d689a91356163c34e89b08757392c2978123134d0566003832b01a605642de856f0bce0eaa1ebc1c9119a27421d5c133065b048c4d4432b9c2e3a1432082ed90c648720e2d373231a3a520acc811000e034c09981df0556048c4d6899d061205647ee89a7038a1a744d885950f8e265c0ba8ec8838b0aac29781c482b3204400380d302660aac091899d061226b41768159134a26ac34e89b10836107c4cf80f1137d056615581331022034c2fd86750ce2056409189a5135a26744d7899b0612150419a87c7134e268420a859c85db1174155ce170533596c32041df9fda596c72a41c59d72392c7c586c90c6105667648f671cb63e6c0908630800f133c26a80072846146c841968302b24becb2b80b52446057c0cb856120fe136c1528fdd0276121c0e287af0afe242c81381df0e863c420efc7af0a5e291a0e2cf9514223fb20acc4d5000e508c28d90830c2a5a0c7ee81590ade)))) (q (q (ReplayFast.packedGroup 6 0x1dc573406f800e201403740ef816a0162037c039000e01bc97d9657016a488c0cb907f05d60a94039818d109604ec84e80ef02ae14bc7f78fed138a3534788418d854a17ec85080ef02ae14bc7f689c504ce3c42077c2a518e21ebc8008f9505060dac5c982471809022601b94232cb220fa039cfdd0a6e01dc425406f8072001c037808901c606340398ae701de06dc2978ff31d72178416b8be50a8a151c5f594dd151106de6358be10d460b5c16a8c712c623b22077c007007201bc04480e3031a01cc573851b059603bc7f98da91d7236ac11485e1005a0a940c0819d012e21748c381b70486063c4698f1084872c5c2a28b20836f31945888c6f031e15449838f1081df001c01c806f0112038c0c6807315ce14bc63580ef1d8a3b242f08c65033a31bc328855117260204552419d912a426ca1e40ef8a5e31ac0db82cb15ce03bc15284ab005a060404b8b1110b2063c2ca8f1d18e21a5c78640ef895603768048dc5045101ce003803900de0224071818d006e03bc06e822704b6097c039875b24c1037606e8eb905ae093206ec52f17c20b5c06e40ef81120b2c0778eb91fda27142ae82e9054a061c0ce40ef800e01bc04480e301de146c17482a50486121c76142438a360b2c255881f200106de3b487650486371a077c2cb01de01f412740ef859603bc126419d9d7204b6a2e86f481df14bc096889501dd063624b8621031a067412282cb05ae0b540db8ec919e608a41524245892e188430685fb048a14bc129811b2aa109167f98da91d7236ac2f091fd274e09142cb42538a5e04b45528c5720ee153441c42458f42555c684419d848a094c16b819c84a72f845ed8543151201f45014245848a01f4165824f9f4a09362588eb8848b09442fd824d20ee1e0c24182e9054a09142978aa518ae301460f854d07ee31944138c70849b0ba4152812d048b3ae47f689c50aba55d488486f4831b0204851824b04a60b5c0968eb881c700dc827408980de00e4003881101c60634044824d061209bc1228eeb049d09be7f7809b1f15095e203802f24565092127c811101e093c0ac809b2c323e52126cbe1049a14bc7f74089902202040448ae70e82095c122826b0612094a122cf9b048a4022135c5e10f8e340a044c07f0111095e7f78f8b0bfe2aba127cec51d2a09162ff852f18d5090e637864318d906367ee8ae681c7204403780370072001c24b80770a6e038c040807d031a0222071c0770a6e204412280e3031b06348048fef13ea14bc1848be0831b093418489f51fe63e6c29782831725038e03b8537048a090c44a874b0f060eec3118387101e03744078077102200b40ac824d06123e942fd806d284a490c43080e3127e0f3c0c6957d0d59090e40880770a6e076c126880f04860372126cb5b17c20a0c0ab4243861200b440780770a6e076c2fd8811284a228c43088590aba24fc47686ad0f42090c3ac84190c4617cc0c186488487090c23e883b106616d47ce4245902201fc851824d04a60c2412189f50111090e7f9852f01df2a9462b80ef1809076e7f7812d8a5e2a94637854f18ad02267d2880e80ef1c94b39406f806e001c03781db0112515c7ee87611f02225403b4089800e00e403781db006e188404495fd091e1b0c09685270a2209141218ec4848b0b5c122412d8c42123c30680370a4604b43b48085215a07f4104820b03e20e34138873d23fa2c9443d81bd0f6e1e5ca9c8f20848b149c0ac85110487206413785f8833b3ae406ec8af0a5e315a044c6210c1a17ec01b808901ba007c1b2812d0eca225483b87830776095c1c086c3048a090c0ce42458a4617841ea873c84870b2c17482a507e20254430893f2aea40042558fec83bf3b14228900083b700dc879824b04860d940ce82d717a906769a08eb880ef2df403b406fa1e6001c0ce87370e4617cc29b806f03b6123c09641db800e01bc122819d0e6e14dc2f985fb006e00e4044812d007e41dc0ed85e103be1282122cec51d2a0a0c5c041df902200b4a12886110b224fc81586ad24ae1e849ed8bf309563c42096c81900ef4d047f7406f833a17cc2fa80070e4200dc01c81df048a04b4037807b208e01dc9f98391179e1b5c3fa87e6848b00dc0ef84a1000e4f4c0ce87370a6e00e412287f526823fca122c583152d077e0ce81dbacb21b0a0e5c02d0e61067600387f882b3586480040dd9482431c88a4039800e056406e80390dca3d8cb1e8e5721de101c09ac02b28a900e6003815901ba04d47b18e17051a06740e585250266049c5408a950562125c01c41cb9ec6385c14681cb20fe16bc09981271501072e7b18e17051a072ca6482a502660b54093839f0b5e1c420e5cf631c2e0a341588f3505a204cc1cf419d9ec6385c14685e71ec216dc5cc8caf21da049c5554135800e056406e81350266048c0ce94c9054a0b541758a88833b0ac4877813302462a0209ac00702b203742f385c32c7a0ac48778b9881bf1a6cac640dd800e037440280de8233429412740df8dca137a06ec1590076001c06e919500aa1324787950121921cac08c80df1a7e250c17582270a2204ec20741199e1e132402a803b026a1a4c122834d0045037e2f385c305d619a202ccf0f20fe016493840dd82b200ec00381cb1fba0374848907f09b629142ca8591033a4d8452582a50b4e) (q (ReplayFast.packedGroup 6 0x37e47608105034a3b4a06acd29000d013e00380d50dd634a402780f909e223c481586071bde236c68a926281f3181c37580f929523a4a07cc105009f1bac158804f019a27b206ac0d50c3218fc01e822f000e1bac30381051a5237bc2df84f111e623d443990d711fa05f475d85e12a4a129c525851b2312049c9128aab1d6a15640048cd501f230841fa81cc82fb181cb4e8dee820b1bac3f840d5800e035426c803d0dd6181c6948def1d7a0a342df8a39170230f41058caf27a62a5429e8c4d0a9230e206ac78d000e03542da940911ea435c0a581050b6a052ca0488f3227e1bac0be855d0a4246e4613905912d6057c6f287a11bda0f3c23e957082fb1bac2da940911ea435c066819712f605f20cbd185067a098a0bec55d0b6a502447a90d711e61bac23e82e9019a280c51588bb0d321a6c1978a53075e019c4f690a3105d052e80f940881ab001c37584f111ea435c69480d5020b37cc8c28eca81ab1bac2dc80cd1495013e7f3892c80731ebc007c1851aa1001e003800f00723d9406a8245009e037626790c881ab001c0078039009e39647b28f99050204d2027cf65009e03547f885c301ba53241528177181d037606a8ff11eca223480140d59b96373c78784c92a02188402c82250a4e159492440598a1a1762021d4650085013e7b28e59009e596c7f8404fac5e401c14685c30252019c427885310e62244027900329920f64152404f825200a42908da307b23c7c021d617018900e600780070072595c05a92231e3e01648018d5d1fe100e600780072016396401c8f990502010c7f8951511ce215c8f440438f1a400c72c8f9900560a0401d81968073001c0078e5905d64bf40af818b03da3c7a007c0071d8e00e47cc82cf005e003c7b280dd1fe2071401b804309aa013c87984a10bf6146c2e1852f02ea048caa080971e3e218442e885f1142461c44888ad01ea166406280d503565762027c00700723b1c7cc82cf2c32400a021cff11d8e3d947cc82cf200e0a0c027900302ae170c297932f1e3e05d40918043032a2b2c4e0829314d1013e14182cf06ba146c02785fb15cd013e2ae802f02fa16f46ca939f10b2052c3c4885f11222184450885d059e0d743a28dcd1b924084002821f04421474082804f06d1071606e8ff11eca071472c40dd81ba02347638f651f3200bc1678e590502091c26381750242025c430885d1142435c8c382390016002411d8a1901e9091e7cc8e590502034c7b282b109d2138c2b381b50392271a06ecec71eca3e64167900306ba146ca808f651d8e00bc9cf88592056415472c400f800e00e480580dd001e400a121c5e1033611f413589f529ba086a021c2a506120dac5aa94671775003e0078ff11d8e3e6401782cf2462237c8f78eeb2b55003e7638f99005e0b3c00780371516015426495010c1e208c15283090302025c56c8859031e316478f400f8bc23b1c7cc802f059e39641408043098e0adc152818106d6025c430885d1142461c0028a19001d010e7cc8e591d8e0b3c80385e10086060400a80c50f8e4f6a06ecec7140a3e6201cc00700723d9406e8243048b4da47f842439d8e3d94046931f1cb103760038ec700723d9406e897d1fe1077e297904f18c9037676390031eca05f406e8055099213a48a3852926dd03767b28ec71ace3962037c4cd200500e60038ec7201600e4801806f1fe20374360965b1cb103767f8802d02560a941698181250a48c2037cec72c5e401c09582a505a6060402188031cb1010e14692bd2c6d00e600384cd1d8d001e003803900de037402186e52012395c0ef880b2cb63fba114c2eb044e138c1208a9c83bf1b9472b8ec5243a216446e81df2a2a3fba0efc78d0dca077a021c0390086105406e806f045208ae737803d05d64514113815920fe2f940c581eb1666169c2d48be117de044408b8c8d0456016c011422981ba00e4021806f101506365b48ad307ea1004a9e415985d64514102907e8087001c037804309b21fb2095c49d08fa018e2f095a50451010e021803900c61e347644063807201bc021818d000e00e40218027243a217486b878d23364022021c0dd00de00e40038043054a0b540318df11caa1ebc0c3809510be24442024063800e00e403780dd0086077c03182a51d86157414685b71d861ebc8e188af0afa049c0148fa1121e213c6ce4063800e01140ef404383be074c1ef8159051a090c7618dc11b7a0b5c8368027243a41c442e842f21ae019c031812b0085090e0ac855d0ede0b5c2db942b1ce6108c4579331071505661768df081bb01bc01c800721de037437290091cae0564121965b0f1a3fba121ce570076101c0159001032f38c43ca82a482b31b9472b90ef1d8a487442e81590f1a435c72b81971d8905663728ec5080e0b440ac4197a4063fba0c6c78d1cb5037603780070072063420a803b01ba38c415282b121de2d6c5c0880706ed0636003806f0d1d0376003806f21de0ac476f406f8072001c03786e5031a03740cb8ec481bb1b9416b8803044e371c6e29009006e3fbc248804d0a5e0d940ac80dd0bc20a945f9802d12da06040c793a727b640b442c8b0d0a461edc0dbc5a3112e08943488b0e825b061c096418d8dca06340cbd2fb2cae02d40af8f1d00b203643c88fee831b43243728fef04ae3b120abcfdd0a6e) (ReplayFast.packedGroup 6 0x75e27988f521ae075a100cecd1cbe51c480641e5856205044f641d7a8b205f66fb91851da105067f3935d1cc501e62df8006809f001c375804f028205f403c92230152171c89e860711e623e447888fb113622cc815889303ae1b0426a94370bf6358c0da8a0f0162002c01f80010402558c22c8277177e0792100cf7f05a208ec091955e83af001c0be8141009e01e491180a91ac6075c375913d11f6224c479889b0c0e171c0da8a0f22fa3dfc16881ef8002002c7bf91551fa5075e91180a90dd644f4044c8f1205606d4a5980b080f305f40a080070dd601e426a8089103a02a2044c17d009e050403c84d52846001c7ee81d680f305f40a0804f000e01e40f785bf01521bac2f387cb12c602220f7c04f02fa001c0a0807900e6075e37592fb2cae02d483f85bf039b074c5228a4b03de081c10085e513a628ac4d685ab074e297440d8c670656296a043c2d5120101e601d86eb118202a42f385bf227a181c47d8893228a0bac113815f17ca0d9416a8c65010e01e40da932a810f44f4479913f11e2181c4ca9617010e0c0a0c6c71f0e5905f606a814082a7496484a4141809e00ec00386eb02a605f40c681cd0152171c89e860711f6224c0a094cb07b238fa0a0c0a90dd644f447d88930c0e171c01d81410c32075a0a0c0a90dd644f447d88930c0e171c01d814103af47d414083d929963dfa0e6c6eb03324bf416586070b7e073472985e11c6208ac0eb8e3e839b502447a90d70c0e066497e86eb05d638c40e681d70bc222f47c941d78a9638c41be819925fa2c5c60383eb08020d8415d8c7d081a35243e041cd917a3dfa0c6c03b0dd64ddc0c680a9227a181c47988f921aa226c45981cd1c9e532c71f82d5239e240418591611c490736375803b039a3f9c8fa41cd8dd644f447c88b30c0e532417594c70a663b9c43e8f04831b17ec375819925fa0b2c8f686070b7e502447990d50d5a1e840c68e530bc22e520c6c60703321bac8a28fe7173217847c994ff1ff905f60a9804f000e1bac0be818d03ae02a430381cd1c9a59fc7c641cd81521bac89e88f321aa44fc30385c70d4a0734122822f1c4a38fc2f382d105de2f92122c51b02f21c32117c6070c7e1baca1186710cea198c2f38c7b173231e462d873f075a09f4495862a839b212c28d85e70399075e003804f02a605f40c686070b7e502447a90d703ae393445e8f8c83af502447990d5227e181c37580df03ae38c471f41d78dd6502447990d5227e037c3038e3118323dfa0e6c995039a31d20c6c6191096146c37586070b7e06342f3899518ea073472680a90dd636620e6c3af0d2e4ffa0c6c6070dd639bc0c68fd105aa08aa0c6c6eb26fa1c320bec007009e054c0be82b10dd6181c0e680a90b8e44f4479913f21aa06347278e4d1c4a1a9416882830dfa38fa0e6c0070c0e013c0a9817d0dd638c40e685b909ea23cc89f90d51136037c7bf8fad1c7e3f4c168870f005617fc81d41cd8c0e39347c694ff1fe905f60be963c810f021c9ff417d9cde1bac303817d05960b5483f92fd1fa2057c10285b90aba35444ca938c82fb1bac115415382fa054c027800700761bac0689361119a07244e9418d85621bac7f380d113d905f60278509009e054c0be8007056216fca0488f9116606347f3878d057e38ba0c6ce3103324bf4165803b0dd62e6419c85e1061601241bb84b703324bf41659083284617ec292837d031907162f08b9882a7001c37587cf02fa013c00385091c621bac15885bf02a62a64a048b9913da23cc47c88f5040a435444d88b321ae4bf416591831c5236c472e41538aba0ac4718803b0dd613d447988f911e244fc86a88b301be3eb44c58b9913da225c102820b03f2083c34592fd15a62a045958b7905960e9c21881d70672235418588c3078e2dc415e8153101905f6027817d2c79065e3db822482fb013c737962f000e1bac2df82eb228a0564113907f0482080c5f28a9d1842167c16a832500922fc436993d081bf55d429d8d9e810f0c04a4e8be502be037a027c0070dd6013c043817d032e02a42e3913d0c0e23c447681c51d260b440678a03036a0c244e983df039220841e793d914423aec1ab903c838b02a43758037019e06d450789d3007e089c4108022832f013c043864682fb021c003819702fa021c1a4804e82fb001c043817d032f02a42e3814a82fb0b5c0038087009e1bac06792711406092c7874087809e001c69480d502fa021c30385bf0dd63b0475d8e93032e0b445f28eeb0611021e00386eb15f6001c0278d2901aa05f42dc81d3006e1bac7608cef19d63a4c27a82d111e623e486a889b116621140ce84d5010e280c23683090fc60f2c1ef8a5d06ae2882043c4d5000e13d4479913f1d8216e461e8ceb19de082c0438c271ce1067616886eb1d7a0a0c2ff847f12020a1c89483390cb21a24217830d118a18b20cbcec10bc23aea0bec007009e035469486071d821b0401b86070b7e1bac278822706ca23cc86a913f02fa3aec2f08a4b187a319403e8aab0a86152462d8c7b092e06720bec56f01f2419c75640f9a85618bc31d40d590060372027c0070dd6013c069860701aa03e405491eb1bdd03e637580d301f204163ea8de681f316fca0488f521ae034c37580f90dd6034c8f540f99472131c8c28e88809f001c027860701aa))) (q (ReplayFast.packedGroup 6 0x510c452817b1c21091e86186071c6602a40139612842706bc303808d1d42181c7a095ef19f9071e30e8e38832f010c00781970c0e1e3475041b78ed213020cbc1af0b7e1a52021c00f00863d0c0d78ea302f6430c318809480873a8c0218e35218606bc8958859205638d42f08ea3019a08044a88efb0356063c9088213042e120c54240439d46430c0d780430bc235e41a395011e1e146c29185fb005a234c0298efb1eee065c9ed40439f6214bc24885e11d46430c6bc81af068e08040268efb031e4e9c9ed85231fba1edc016818112da2c345888adf205a21640db8308801f093c00781c71d4a181c75093f711e240ac4768042838f093c12a90c3035e091c0e38e3684ab003c127863f035e181c123824d1f65003e12781af04aa3a9475387af0dc6003a12ac1af2186091c7e186e31e0e38dc0d782470c0e20147d9424f9d46430c0d78fbb0aba16dc0964247a186091a126c4cf1f85091e2ae85b90259091630381af1f6618d43d78d50845f3f9c5c04087810e447a03dc217042a123c034902900f614d2100cc5910b23d3a0f2d25b1de9075e12a8f86839b13a451141c58bda1aea056c8cd015905f61848e911405043e4818640810f20849ec40799fde3b5c78e40738dca021a027c5210555010e2ae85b924c618cc274830b0daa02bc3ee803f0681001e003804f1b9601e40878037008601cc9118607015216fc6db8fff02023e440958ffb09aa152ca1b94230c0a148c091843523fa48fc78b87b70326531c07f80c506fa11641b5817714ce496457583b912a503fe0c9922301fe0f4c9b288228257488c05480371bad0406303922301525a0ca648ffb1e160312039c073015216fc3038ebf0202276c7c841018c0e1b047fd86f1291101ce01b807302021354a1b84a10bf61854302851b0c0e3afc6db8fff1f2247f40e241018c0e3afc7c88fd91ff501ce36086071d7e3ffc09593f9018a23cc169896e8087043c03c804f000e040402180730152181c7fb8f9102fa3fec26a94230a3623da0bec0a904021bc414185e70f962e6403f881c80e70404003804f00f2043c02192fb02be595c3038ff71e2e036403984d52846146c46b40738c0e595c7fb85b9016a41fc97d8ffb0de201cc0e64043ad06181c7fb8ffb0b72157437884f511e623ec89f889302fa02a462581b500863c5a0bed2fb02be46e2080c10f000e013c03c81010c0e3fdc75f8f910b720506a3582648203050426a90750a36181c7fb81011d7d05063038ff71d7e109c7fd410f80f2013c6e58007021e05043038fff1ca2075c7c8828102fa16fc0f280a902524e7403341e59b6e1f020bec6071ca23e44140817d05621bc476f41d7828253249268d2d02fa1bc40a086071ca20a34772819925fa0b2c26c880c8283181c0a08ffe838f1d7489541418c0e3afc2df9485038e005405481810ace183c062410f80f2013c003810f0282075c05486071fee221c72841d783ae181c7fb8e511f2216e42778281007623cc0dd8ee083af1864425851b03ae02a43038ff702f22a9a0ebce6f018a181c6b08ff6828301e40278141000d05f63038ffa8283181c72881a51ff5043e03c804f000e181c7fb8ebf1ca216e4a2c93f900823db203cc0d500f103fe0c983d32a764e64212810f088101e603c850900f203fc027800702fa16fc0a086f1073a398c274887d045d05060eb8e631c3a2b0447d88931c3a04cc1ec8123018a532415881411501075e27b88f511f6435c44981d7028246148fa8f6e83af5324062918507b23dba0bec1d7033216fcb308e670bc245140f240ff80f2142403c804f000e03fc0be86f1073a4034731938b025223d447d90d71126019c19a81412402057c0bf949d018907961588141173105f62df85e702662aac09381231c3903fe003804f01fe1bc412340ff800e013c03c85bf09ee23e4459817d048a0ac40a081e51732081410581f9041e4bf45408b2b16f20b2c19c80ff201a398c111cc19080d03fe21883a701fe262c2df84f711ea435c47c88450446146c24b8ba12306332c6678e5f1c5a4ffc1d7830d0bfa1e2434642239096088c5c54245848a091e806969d1cc509160ac8e6f0b7e091428d80c50b7e12d44b58e5e848b13dc47a90d711f221144258c5b044717ec11185211cbd088e146865d0a9e019a0bed083187a28e4102820f25fa2c1c60d82cb101a050473782510446031203cc079099e05f20e2c60f005e014c062417d900a01e63fb817d000e013c03c8e8b1bee59d4768407982fa001c0278079038a1bc41ce8e6309d22c04117d17b1e5107162df94891c3a51c47b7417d8fee001c02781c51da216fca2988f521ae05f20e2c007009e01e40e281d78de21e3480941c5800e013c03c85bf09e22f9c47988f523de435c0eb82b1028207147d141d783ae404c8c28e6683af04ac7d480c480f301e426781d6840316e42e38f6a83af201403cc07903ae131c19b800680f3075c263804f000e01e46fb8ecd00ae41d460c8e9a80f3013c10080c5000e01e4169822f0c3a397a117c0c521ba5312100c0070402075c0278079019a08bc6fb8ecd00ae1e8c60c86191d3508be003804f045e015c3d186190f9238b2117c4c7004e58bc117847d21be0ccc512422f8f923e8a100c7f103af01e4003804f0402075c3788ed11cc608ae0138041064d) (q (ReplayFast.packedGroup 6 0x33cc76184a103ea1c9c8bf820d12f231320facbd50612066c583803709422a540758c0106f6405445841f38dd200dc3f4833503361284583801527b2159c88f801d104630040758a950e4e07d40f986770566166a19ac6e90fd243ec2f28c3c841b066c01b84a10a4643cc3028617247e52f4105820d079a11b215bc19b0a461d5c01b8765132621d49108605070211dc39e83d1084909c640881b10dd209c40d887a50ade204437487e9056e22bc2e68c4f186a53dc61e427189aa09c419a433d8bfe1c7215bc6e9056e49bc28d886128ae24fc2fd871c866f1dc404d433590221ba43f48e951d8a25e414185ff0cba41e438e409b8506026c83b8bac8667173419941b3806e06ca199c7a50dd200bca61910d10c2217c26e893f122215e4689871c865f56bc0d7432b8fd21f5c062860722ee296a193c771191d0c9652d87a71fa10c161658259189a31ec1828a58862701fc52c43118ee20ba412c8a5917d6313463d830580fe083c5d6832f18510c0601695ac83bb518c18581dc85db17543b8947d2c110afe2ea814a857b083c61542b783061e949378c8910be13747d742938fd20a943eb95ae850f005457142638ace098c88f427d8e1601347c542718b9a322426e940a84c706ac1e78263016109ae4698f1a84cb095452d42638616056a12dcb23040a31f212ac38f1645093e3038ff91e323ffc0b8c5cb0a4205c2126c6f10dd64032123c6f10dd63fea109cc77018905c62af83c8823f05c487f8003023d078e16a86eb078503ee37285ff17b20a0c07d88991136237449889550a8219720d9c8c727a506c6019800e829314bc7ee8c38801f001c0078fbf026206c47a48149086a3c020a4c00f000e3efc09881b11e9206cc5ef86071f6e10d47808193029106ce7df81b11e923f140d988871c7506ce0d88f491f8a3efc0d98fb70992540428d855d0b8e05e42bd890b039f13a49b341b38c0e3efa0d8cfbf0362488c71d804103663c04a56925a8367181c9b18fb683633efc7e281b12d3a38ea0d8cfc52cae03bc0b3cf011aba3eda098c007001e3efc7548131290a3d22098c00f000e01940988fbf0b7e3aa47758695035d04c600780071f7e3f142dc855d28163aa2094cfbf0097181c7db40138c9a193a007c00f0026001c0258129026206d401d8bb311f6224ca6581c3035d04c62df803b02ce0344277909126c204c44784167811a02a2098c15f12b6040a094cf430b861ee47d881671c6a034409481312121059e2e18123026205262679145219104c60af819303c23bea025c013000e012c303857702923d142f38131129238da098cfb3099204c412641498026179c003800f0096059c0d88577036a078c068909120fe27440e481cf036606440a481af13760de41af41e38096004c003800f1efa059a0d8c5770bce06c406887cb146a1b8c2638f468363132412341678c0e02a46b58d6f001a06bca9f8d0c8097004c00780071aee35cc7a18fbb0b7a157400681b5054a179ca9f8efb03920f5c0b3830512b62d2435093f0801b16f40da855d287605fc4858915205623b40068893260606c405885b10d16078c02593190872115a009c00f000e019400982131242093c077878d1c6d093e12786b10b7e13bc6738358849f488cb2b8fb32d1e3bf2109c007001e0194009821304425a74009422181de4fdc479913f1c62087e2dc855d0ade06bc3d783a30af9084e009969d0026181c71992fb2cae057c2148ef882f7066405340438c0e3dd2009c04302f60bbc021801305d605ee71a92fd0482057c0f68efa8027010c71a81af00263eecb2d878d1f61004e71a965b1f6214242ae8e351eee00ac16d80411ae635dc7de90ef0bfe41940f487772086213c42681c10026087c110913f112e0c44155868b0a3e229a090cefb01b21ebc2ae94230a3615fc48590270b91010e05a92231f76528c97d965720fe06bc0af8efb01b20bac7bb803106d622ac9f5400f800e010c00781211cfe171c109817b1bd5084e3038ea1042602343594121801e010c0038121290a24847084121801e048402142478b7e04c42678f4682631b8c61e41218b7e033c090808d099204c2090c5bf015206d4b2f400f8086003c00380650242091c6f5824f1e7d091e007800700ca3bac123424f819a10ea123c1210086003c00395071c6e009c2df93f921be23cc16e91ef1ef242c413a412181aa0482109c6e32aa904860038065001e010c09081c78c0e3a82090c347024227d4135874d08fa1f1c662819b0bc2185c9ed94dd0625065e16e9618824303d426688050c7e093207ac6071f66148430940d38d4254d2021c00f000e019475180431e8603d471a80d3032e05d487b812110b2409c43c8a3d1df5065e021800700ca003c07a8e351e863a8c6b38fba81eb3d0c75181970f8e02347d885c30a5e05d487b8123005a550442e885f1df6461c44881951d6e166428d81ab274a03d20cbc1131d45010e003800f00ca065c7518e35004e010c7dd87c70bc227d428d95951df6005409380d925e5065e003800f00ca11f46bc834700863eec3e385e1033627d413586170a4a4f6c21040438aba010c7514113899a3eea021c5b72815003e0038065001e010c0cb821301a6044c73f89491bd505ee277864511e1044e0d790c3048e05ecb1784c7022505ee2df81c70dc6) (ReplayFast.packedGroup 6 0x1b044c9859d03ba3ae44bc836283bb1e9c12982a481c7007440181dd008609440d8801d0d8200dc3f4899301de095c3de86e904aa33c46798eb912f231ec2c7858507fe122407193ac84ab06c400e80ef04a2094e16b86e90e2d094600e8043006e06c43f486e901de296c92687d30f2e0a9412986e91496164c2c784a7044e0b1c128827284a703bc021803703621fa400e86c1132649342da82530fa61e4c23342538362095c077c1b10dd2010c01b87e9003a1b044c980ef0f421e9c15281ff8336071c0ed820f0df222e417482a683b71fa42cd82ff0e760fca0e3c7a10fd216d440088090fde166c614873b192103be00e880303621ba402180370fd20074360899303ba076c07781b1003a010c36080370fd2264c0ee81db0dd2071c10581ff0b1e129c071825283ff1ba43f481fe838f1ba401b87e90d82264c63d81c712f1076e374924d0fd20a9422d82550e661f4c3cb825b0416163c0ed425b9842104c86783ea84ab0af463e41dd8b8206c2077cfef1d721dc416b80ee838f1ba40cd82d705d250ac14340ef85d22faa021c01d006e06c43f480ef040e010c37381dd04aa071c3d284c314b108d63038a590ee23ed20eec0ef03621fa402182350dce00741038607038e1e942618fb3099209bc61e41c7808603bc0d887e9046a1b9c00e81dd0fd208d437381c683bb06c43f487d703aa31f2021c1b10fd2007410380ef006e3a8c7dd8fbd0f4a17343708771030605f412a8c8f00861f5a0bec25b29f231ec1028b2081df00740d880ef02fa1e943d3880303621ba430381dc836741ec0d9426f989a082c0d9c1b3202907767e88ebb05ae077209dc75302761f420bec0ef02fa06c43f4801d0dd217540e3420789aa081a106c30517d5071e02181c682fb06c437487e90fae296c0d886e90fd21f5c077817d0992313a0bec6070fd21f5c37485d518fa13cc10788f3185647bc22d91011d5903be0d886e9003a00dc3f4817d01de09bc3d28ec305ae09c426a8255053e0ba410642718fd2081ca6b9247200109be077817d036200743f4804304af1ba452d4255a0f621d4840907716fd07fe4a382e90f0a2fb464782d712f103be077817d836200743f4817d008606c40be81ff0039081e151861920ea1a1c43a87271f0107fe37487e9044e251c17481ff0f4a3b0c16b820d09aa081a106c7e90f0a199c8004207806e0a8c30c930083ff0ba437487e917da0b5c76185cd038f179463e417d8dd21fa43eb82a50f4e116c1f8825482430b5c50140ef83621ba414940438816010c38f87d08087089c174863908161f44392872306e500760d887e9003a02d491194a30fae010c37380ef065d03c613d84dd1a9d03be0d8801d016a488c3f494a30fae010c07792230baa1b9c05a94a320fe0b2c3f487d7006e13b44798da10dce181c1924043816a41fc16592fb02be528cb2b922303620a943d380431eee3eec77d855f06d603c43708fbd09aa0482078c7e91436302c26a8875064e3ef2021c1b1016a528c15287a725f61fa4374845b185607fc1038ab518fa010c26a8c4e8087421c2a88c8e803b0374078801d038e03c400e804301e200740d881578fd208d443840f181ba00747518f77005e35e409c803703621fa47d880f102ae1b847de84d5286e181425085fb0eae47f428d85230e7a014c152819b297a185c15b85b52a9214bc1b893d707a611b481481f902b9055e00e8fb1006e06c43f4817d09aa3ef44c9877102ae0d8a0bec01d1d463ddc9dc80f1003a3ddc751802f21e617ec01b84a10a36014c152819b1f620b740d887e910c2216449f88ed0d5a1a9c3d084dd056e16742e0852f0b5a1fac63740f1803a3a8c7bb8fbb036217343d293b910be24440c19268813715741d4401d81ba026c00e817d01e2026c00e81b103e71ba430385d503ea135427b8ebd11f221140f941f58baa181c6778ceb05a21ba401b90f3094217ec3ab852309e60cec47988f911e23ab486a8845205623b40cd86ad0d4e07cc13187a109ba3af47388493247e06f48fe83d12a3a1e7a078c09b003a06c437480f11d2e1e940be84c9099e1fa42038771189a53e4627417d8c0e3a4a078c09b003a06c407882d10dd205f42ea84f311f221140f984cf1d9507ce37482830ee217fc32e417d899225c2078c2d1013600740d880f109aa0b443038ebb1d7a1aa42ff88bf11e503c604d801d036203ae30389711d75026e00e82bf036100760d886e9006e1fa40f984c909aa264c00e8e951d8a25e4189809b092e02041a0401d83e6135401b81b10fd2264c374801d00fa03ac923840681d706c437481f30992135413881f5003a0204097807d01d6066c01b87e902fa129c03b90a7179a0cdc7f7852f180a315c0788b1082fb06c437481f30992135400e8081006e1fa44c984970626095c13740eb8dd205f200ec1f309aa00dc0d887e904e213240fa89930dd22044106819b06820cd4203877115662fac59080eb002a30249ec8567223e0dec20d801d0b3607e404143418fd2264c253807703b714dc0ed87711566317c2a18c6e866b135401b87e91326132437484970626095c7f743138ee217fc645420d90221ba415283090f4e2a245f58bed0aa2153c5f2858f17b507d637487e91f2a40043b8809b20fa0c4a0f9c271102206c437480370fd22f5418481f319e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c47e885f11e0905c67fb85f11e2d03c6165860702e239b447988f921aa226c459807322a21ebc2e580f082e3181c78a81711fe9081e3038ebb1d5a3afc9fb85cb11e644fc86a906680f3076c019801d01220a9403c92231d8a3ae46798ec72462237c44d81ff1d2a080c76e8e728407178404f8567274e4f6c29187b7044a138c362906e80f3076c01980791d8e3fc4b2b89031e3d01e615281db003a1b7c07d80791d723fbc7f680b501de41fc1758f8a81f7057c97d91c280f3076c03c88c109723b0a03cc01d0dbe0a9403c82032cae12e47ca8f1b01b203ea101c2031d8501e6762965700f1080e7628eb9054a3a542ff957514ae24da0edc01d0dbe00cc0ed802d0361076e00e809103b6075a0ffc5ff17b1076e15280330366076c57b8ff083bb00b42b841db854a00cc0d986df03b6060404a88590bc207743d093db14ae180a0eec859204e218449f809f0dbe1ab42fd922b1b564974113848d1e221b14366909520dd076e1528033036600b4049885911ba40ac43088a1116624fc2f081db0d5a1e849ed8bf300e609f20edd2311fde17fc7c541d7854a00cc0d9808f03ae470c7f6922b0129075e01982a50366007436f8187012a216442f88dd1222075c2908fa683af00cc9188ff081d7181c76080eb1d7d038e15280e30fae3b1c76483f106121ebc22d90b3140d071e016805280fb430cac1407b842a01f410b4035844e00d404f9463128e0ba4365807a83670b4c16b80c480f70c7418f819b0bc21f1c23e883508561d943a7873900f506c64dc821282fb181c75e415d8dbe39020a8c08b187e4ef20a4c81100da3b1a09fc6071ff21abc7c64121a29a031416b8eac81df0b541b582830bfe1fca071c2cd05aa3e62048c0330e3501fe01986ff201501b640882cf1f310076019801c808700b4a61809103063e5200ec1b1003a010c7df807f099e13243f48fc900da2b94943407f803a010c094406d899206ca021c06d1006010a036c043099e4324021c01d006e06c43f480430de601b491180e30d82264c07786f30fd2181c75f8ffb0baa1dc453d9287060a31ec4af807f041e2eb41948c2881c701b491181b10086007437986071d7e026e3578f9080db06c402186f3003a026c03681b1008600743f4820701c503be52c86070ee23fea071c5d50de61fa43038ebf1fee3fec7cb877111e60c1445291ef12be05440c3830b1e2e0b04062406d8362010c379801d00da026e05a94a3065501b60d88043003a181c75f8f910ba23fda021c01d1b9600dc0d887e91b9e3fc403686ef200e135402190f309421854302852323fa48fc04d846d07061f949108467046e163c21e409b803a373c26a90f31b9600dc2508523247e185430291fd0d823e649118ec703621fa4046819b0c2e52f42da81f9041e082c15b80750a5e22e43f283a502ba3c7a046c2cf018a0c241be845b03020dac56c82031769010e00e81b100da1bbc80387e9040e00748018ff100860234b2b8d5d1e3d023601b801d1b9606c403686ef200e13546e7846d1f323b1c167802f2986282c430821d1de6228413b823b0bf643ca021c1b1003a400c2e68f99016a010a036c01d1fe200dc0d887e900da1b0480389930ee229643609007006e1fa44c98771189a01fc5d6804d0b8231ec1078c2924620ca4a41406d803a3fc40368dcf1b9600dc0d887e9011a066c04d80e309aa185c23694370942163c1c1846f056e01d485395bc81c7007401b81b10fd24094803409b803a3fc47cc80370362026c26a81490941026e01b87e9200e264c1418771104a3132046c01d1fe201b49118ec71f320b3c0d880c50612116c5e581d7018a1fa4867818115c501b600e81b10fd2400c03680b525f6528c06287d70f52116c61590d10b9a31f2036c01d200606c43f48ec700da060c04682070b9a0c44803408d803a400c0d887e9018a1f5c3d4845b04c901b600e900303623e642e680439d8e530c42c91ef009a40ac81a830b0135007600e88c1008602340d8806d0dce038c02180370fd200743608993249a03bc0cd81210f42071c0ed82350fd207e430386f91f6a22e43b88c152a722c845a6813f1df104860d886e7006e1fa43608993046a1fa43038fb50baa4a1c3b88c7b02fa01f4647858f156603b462f40ef8dce08d40d787a70dce1fa43038ea11f6a175417690c30ee205f41f28beb191e103460a406d806e06c43f4801d0d82264c0718fbd0dc21dc452c803703621fa400e86c11326038c7de86e10ee2313403686e10ee23ec4113802302220d8a071c043011a07740d881210f4e1e8407186e9008600dc3f4801d0d82264c077819b038e076c23583b50816423a0eec043011a038c0d881210f4e1e843748043006e1fa400e86c1132607fc077c6070dd21fa47e98ead01de175473682d718f6257c37c830b1172446a090c043011a077407181b10dd2010c01b87e9003a1b044c9924d041a0ba4090860714b21dc475e420d8dd2296c3f487d30f2e1e4c1139117058e0c2c16583e1285d077607181b1003a077440186070dd200dc3f486c113261754a0488f304a23af43b882e90419094686a803705ae1ab42fd90f300fe44420eec043011a038c0d886e9003a1b0415f86071d5a3af422d82ec81df1dc47e940e38362010c00e80ef01c6200c3d087a7054a066c37480370fd2) (q (ReplayFast.packedGroup 6 0x2562e584f311e643548f792550126044c0c3878f012a0b7c71641139bee37a46fa87af05b648ea07dc4eb006503e6613810281e303d407c84f311e644fc86a80f081f3384c6258e0081e31a9407840f59c3a312c70540f1a0a6040a075c3db02b502ee05d94a281cb49d479840e38f4a1b9c6a840db8f623dba06ad3d5077a428442540b58dce3b02049c4e9098e2fec049409b85be04b2049c703098e59ec64a408f85120392046c285080d01fe1728ba9268a0534271407d85ca2ea49a2814d249101be0bc8d4b28ed01b616d828a80a7242c57e404b81b21802021c16d03d900d617382c4803b007404f804b00de00d496784d5099e010c36090f30c2a1814336806d00fa019403f860700a63eda03fc01d009600d42678043013e135487986150c0a19b4036807d00ca00dc25085230cde066c0378d791f6214bc2e091fd0c2e1cf4047837080fb027c26a90f30c0a1854336806d0d82066c967806f0dbe01f4303807f011a3afc74981f31d8102365f3814b1f2101fe30385b50baa36ec30b407d89aa00dc250852321e6181430a809f00fe36ac03e407f89aa00dc250852321e6181430a806f013e01fc679807da3fa52f403e407f811a135401b84a10a4643cc33786050c2a066c967809f00fe373c2e091fd0c2e1cf429783a51e3e023e0a881f92091023696786c100de052436f84d521e617ec016809310c224fc35687a110b240ac026903526da0c2c0d5808d24ae341468d408d89aa00dc250852321e6181430a809f23fa01f639e857309c501b623e87c70c1e178441a876723f9010e01a804b006e227401a84cf009601bc00e86df008601b4047806d0086007401a86ff099e1354967804b00de0232036c035099e010c967804b00de007437f806d00fa04a2036c6df00d9010e00e80350dfe179487d84cf09aa4b3c025806f006e010c7648ea31d8e3ae476187a5029214bc457877904fe0f3c2fd8ba3094a04ec6344043803a00d437f84cf09aa4b3c31f804b00863efc7bb81971f75010e87d806f0292010c04d909704d502363038ebf1d260b44075406d827e16e40364043ab1e3fc47f683331fe500d601a801d01223bac0254035806a25644024035806600d4021804b00de007436f808d011f2bec750408d811a012c03780350086181c07c408d803a010c025806f012200d43f486df03a6181c75f8e9309e216fc47988f921aa226c4598845033901b6303806c806b0234401801d009602440468035011e01bc07a8042811f0234401801d0096010c019808d00de1b7ca1586070c5e3d340b8408d8096007404880331dd6432404680430c0e341c7da408d8086007436f86070b7e01b65f394591f19010e036804b00de010c75c8033100901b60368033008620147d8406d803a0244025806d006a01b4021804b003a00cca31942b27ba1b3436383c522263fc47f68f1105ae0512036c03300860074048804b0dbe43247f78f8b1dd63fc40178fed20e61ff4185800b043a2c9c16483cf1e21010e025801d01223bac025806f008601b4a158e7308460364a5f94d480db012c03780431d863a8c03687788087023402189031df5010e025801d01223bac021408d809600740488fcb0226012c00e80911f96010a037c0b5294501b601996571d8e3b1476181491d2a013414185ff115e14bc2db92290972237c471889b11fe450400240438066012c00e86df008601b404682d700dd023648196191e3501b6a15804a808700cc047806d013602342b0802d011e01b424884a9009a010c4308859229224fc45988a12056225c1ad827d24ae4db481a82831e363c7c68c81c1037e0c3419f80db0bfe1a2434586ad000a1eac9d1409b80862164815936d065a40d2046d0011e3a06f408f40798c0e3aea025c079009501f603280538c0e3a840ab8f7480970234911803300a6007404d804b01361b7c303807d1d41026e01981af1f623efc751804d21860772046c053035e007436f808d25f6595c0af80330136035457d8fb681ab035457d8fb281ab1ebc303865a81373eec7d88d5d1df5023601980530252007436f808d003a014c36f8244811b06bc7dd8fbf1d4616dc86180f080a7014c03cc03301a9014e029801d00f21bfc36f92cf09aa181c04692230d82048404d8049018a0c04756409b806e128428d90f30bf6488c303809b1d7e3b040fa8e928137181c071809b0f4e072a071c1c71f25023600e86df259e1bfc30384d5011a012406285d51fa251644b88ead05962642046c01d0dfe4b3c3eb86df0c0e02340718fff1d7e3fdc2ea80b50f52179452740e389aa4b3c16a80eb25f6595c841815f049e17ec19d408d8c0e06cc046961f1fed023630381e306023fe2029c2a500f213549678037003a038c91186c121e6128413683090bf6185428d837d00a6047474a405386fa0c2413682a50dfe1b7c029807f1f320dac04689f280a700b40498861127e1ab43d380531f35038e03c81d7003a1bfc26a80e3016a4bec841866f066243ec51a40e3a59e0a9407d8037115e3b1c7618ec905aa1e9c071845b0b9a0a8c30c85d30b0231544898367157103c681184dd025901e600e80910066076c03c80f12446181c6778ead1d7e3af473688f310fe226c0ff8e9304062b7473840f180f2076c00e86df0066181c10380b525f6595c83f815f02e2) (ReplayFast.packedGroup 6 0x58bc7318427001502ee07d81511bee397c005832109d6174473380bb032f3f64731415180160c84275819d01f606940a882eb228a09040af800b027616fc27b88f111ea435c014804112b645b4794415181f6002c0cb813b036e16fc27b88f1205605420dbc13b295106c63c68090832f002c07d81a5032e3f9ca538f08834b14240ce417b80160c8427596470cd6034400d817a833b002c07d819d0fee0694768419d81f61fdc0058071033a06dc28581b0836f51c46ef41b18276009c7f39474833b002c07d87f7004e3744115824c832f1bc4111824c83230c847f382b113d905c601381b082a34d8c0f2413b864213ac36f86f3000d03c638181fa81a71e9c5ae40ab807e02aa046c127262901f62298210802b578c32b400b802a0234069807d1c6e13ac08e808d002a01f471b80d30076181c71984eb1c4200cc3fb8e3b1c7234ec37185ff1cda23cc47890d5113640ac35694cb26c606bc6ff925712b6002c0008401047d034e00a808d1bd632ac03e8e37068e181c71980d30a163882069c08d002a13ac0198e3b0c0e38cc3fb8dd51c71023600a80d301e213ac0198607011a3edc3fb8fc902763deca649363035e34dc780413b808213ac019906521ae23d4b04941b001d0236275811d09d600cc303808d1ade35ac7ba80e30509023627587f700664d8c071808d09e253fc478902b0aa504768a282eb236903c6069801500fa13ac0198fc501e23f0c5a1882d061645847bc40f18c0e14247d940d3802a034c275803301e217bc75440f18c0e0474750813b02a203c47da415189d6181c75080270c32049c8728bc12cfa175434f86a114a904ee3038ea102a23dd208ec04109d600cc3fb811d0276009c0718e4121124f0209dc04102763a9a08ec4eb0066047407180270082390427893c1059623bc16e88f1061640ac9368552823b0d1c6718e8f105a1f6475340d389d60054303807d1f663a940198fc501a63de4b17811c81a713ac0198fc51d4a009c41682dd1f8656b4069411d9f8603c6a219089168501fea89878e802b248403e801500fe03c408e860709d64ddc2fd80331c9e394437184eb0066394491680a924aa00ec6a28e3f02ee05b471282db06d62344729870715e1047627580330e06181c9168133015239442eb8123023a0bdc30c93251a3a2d8208ed22d0152048c01d8d451c7e05b471282db06d60b9454140f180fa248400a807f068e03c40548607290a37ba078c607023a13ac01981131bde393c6ea80f0823b181c2758033022637bc08e82dd01e104760168cb90e06234cad68e031ca61784242839b1fad044e3038e5080ff181c7264015924201f400a817109d2212470c8bb311e621fc172934509c62ea403f815f0ab60f144844105835a50ca00ac92100fa0d1c00a810524aa13ac01995d30126044c37185bf032d044e70d84070bae08c2082c4eb0196024c0198113023a13ac0198df71bea17fc6f38df5026604140918707135656746fc401583220674049925509d213ac019878d09c606dc0df8567005a005490a41bf8dc651020dbce63080e399401782dd2b5906762758033012637d4089925509d600cc6fb8de90bfe13ac0198df709d21e342718df90ab6159c2ea95931bca23e447881bd108a23b42d887dd09d20c5c3c686dd1bf2189432a4149802a06040a44197805a0d3c8d4817505ba383a0c8cdf309d600cc72f80931cba49546ea8e2882e300ec6a2922d09d20b9418b8125268a138c5d493af0b16158ca1f8587259604cc425874b0726216a0b6c37d0a4a378a0abc8cd123d05460138a8e80c711e43838062829304b40624145aa2a050e2978554827f181c75f413b86b239b2098c2dd05be3dfa096c2e327c904a63b581b681f3544c07c411f919a254207cc01504e901f603e969d01f213ac0198e3b01c6181c719811f1bfe312c1108e10823f13ac0198e3b01c616e427988f3227e181c71982210322087a07cd69d00fa37ac27580331c76038cb0f408d9b0235f404640e389d61b7c373800e815f02bc50740d380ca02ee37f8130815714a405540af89d61b7c3738130815740ac47680af0b5a0c2caac409583aa292a03ed69d00fa025430380d31c0602ac71f80bb223a02a2055c55f09d600cc72882e5175202ac1e280a91c92050c9f4893281a713ac0198e51196e32cc1b68191015238fc006c17f01c6003204ac0950c0e37bc2dc8e030abe13ac0198e510136034c71f40f1a4aa3892069c1bd2bf6034c09d40958c0e16e404a84eb006639442ae809b19f102563038dee80fb5a741a38095109204b404984eb00fa0bec0c892fd02be03c437181d881e3172c049811f09e623ec44988f511fa23cc89f856f09d603e462581230a42079c2ac945f0b02114c3b68e0d0f4204fa03ec8490b9604b404984eb006601f407886e30dce04a46618cc7001a386a09fc707089104b642484eb006615bc03e8cda823f386c6258e08812b0d1c04a80fb025a044c049813f0dc616e493a811f1c1104fe93a8ad51c15047e0de95fb01a7047c48580d2825b587c096413b89ea23cc47891ef2bf64ee493a83dc825b0d1c04a92750be2379208ed2551bd1025608e80948227024c089411d81f60472094c0c50dc6024c722411d81261334089cdf70dc637d204ac0fb0b9613cc47991ef012a37b406293b92b89))) (q (ReplayFast.packedGroup 6 0x2a4303800505520b8c18b92752baa02d4036400da4aa13ac019800521920014005812100a20034054807902fa1b8c0059275000a0484036cc4b0c0e39c2006c0050016048402884eb226e00cc01b80c1001a0a6c17a90b7016e096418d8319053e1aac38f872919ee063467d8d010fa214843d2877118c1003600680050016048423c80c109d600cc028803705c60c5c93a95c92b362ea41a5822d0dbe1c1c33c83c501d222e42f284ed11e621fc41f80810432086c0d5844702be0ab40a78e7a801b0014005812100a244dc01b8cf7001a132414a82e307962ea2006c0f11d75002e92a80f700a200142759137006641340058093015201e4082813f0c0e33a4676800c801713ac019805101ee00140058ecd1d162ecc30388f11d7e13240e7400b80a203dc002806d099213ac00588c9035205aa037c52106d6048c037416b8bce2c12036c0a900f204143038ebd1d261b8c03641058c0e3ab207bc4eb0066001406080f71fb62a4486440f7800a413402884eb0066181c0028a911d763afc2e592551d5a1ebc75e86e31d260b6c2ff95770d5903c676586e315f503a62e58b8680a34954028406385361b0401b80c1216e018c18d831913260a7c35540b78e0e0d52045c77117ae233c5cf405189d600cc00280dd000a00dc0288d450c0e3a4c04580a909d600cc75f8bb311e623ec8f7889324ea0414074408b800a00dc6a284eb00663afc54880c108f23af437185ff09e223e442282e3062e566c1a5870704ee476c7604051800a44dc01b816b1522135405484a10a36014405b86071d263ab41b5812302ee03dc8c3888f182d014626a82a90e0611eca1b8615006e181454888b52096022c028895323ae0e0c1e083b90d0a1b44078416b800a05ac0548607209a13ac0198ce91d7e3a4c7568ced1d7a175c16d85ff0dc613cc47988f121aa40ac476847f0d5a1374344868b0f5a1e9c0da82a1016216c4295896482d700140bd8607000a488c27580331d7e3a4c7568ebd05b617fc371836b0b7e13c40b588f31d824354adf416b8e0e1784603415389d6001400e815281e703640b580f282f74b8c1be852515cd05c669d8f7505aa3dfa0a9c00f0fd2176c0e24151832a098a0a5cda31fca0412090c0b72c4d03ee1ec8eac81d339c49dc8eec81bf35941688eec80e30b8414d8037044e0ecc8ae40398d721e947cb82cb11e64bf489f966a8017172c2eb8e86800b16fc0058005029601c2002c0051242181c6f785bf1242181c01c8e4d007632e465a807100161bac19084eb281223cc47c88fb21aa226c46588b31126048471f82d5023a38940398e4f1a4e124c2a584e101be06643e092fd1ca60a7419d87a708b60c2c2fd833f109608cc291816b0e7a054c70140df86423854068954f26c2380a01cc5cb0242181c49080df1c7d00164908151007237cc00285c50b8e37e43c68de6800b054449080391be61fdc6fa84e909d6002c19080cd1932327403886eb281223cc47c88f121aa226c45988ed0a16138c6f482b10ab6159c16880730bfe0a0c6f286ad000a0cfc19c89ed037a1d1c21780910b621fa43c340399242054400580710dd603a401c8dec81d30544490807100161bac074946328560c2c18a8de481d30544490800b0aba16e403886eb09ea23c40558df511f2211445988f321aa13a464b8c9b095237a416880fb0bfe0a0c0d240ab89d203a431980ab11b505462df81710fee13a401d8921095201c4005832109d6502447988f911e223ec86a889b11662114449811d2996138c2ad85670aca05ec1658151033a01cc70481bd2a9e246c0d88e1a833b13a427185670ab62484005832109d637f40de954f123606c47074151924201c400586eb064232b46588e231c8a3eb40a880fb0d121a2c356800506721d1c185830d033905c62df84e91242002c190807109d6502447988f921aa226c45984e3032e156c11481b71c8638a42848170836f01c4005940911f2211445988f321aa13a425489210dd60c8406f8cad1962388c28482d11f5a39140a886a7034b0ce435686890d160c2c18687ab033b01c400586eb0cb2189431686dd124e1f7448b852b12c1065e7188eb282e301cc72e41519c8a17fc71140fb801603ec0384095812a003a090ce3100160c842758eb2822739bc068949e80cf00a48d2806681f70b4423f40f586420ac411740df80e2002c375940911e644fc86a80de81771bfc007407180e202ec07d81128177002c19084eb017603d408e800b00e203ec30381b71f2103d607d800b0c0e01c45628ebe8177002c303807101f63fdc05d883d0c0e30647c840bb8016181c07d80711d7e02eca388ffa8177002c03880fb0176186401e86071d7e03d4a1591110c5e577207ac0410c0e04840b8912b08964b1205dc0fb0016181c0388ebf28d644ac42e90d7117a3e42038c00b064213ac05d8071023a03ec0a880bb00e200ec0058e2d027616fc3fb8e6326ba13dc47c88b3299603146da94b5047a38743c68e6680e302ec07d815119a201c46fb850b01f60544716800b0fee065a05dc0fb02a202ec07a8e5f00160c8427582eb0482067207ac1a501f60544005813b1cbe02ec718953f01e9069607d8151001602ec72f813b09ea1424731935d11e638b401d81bb0189067655e8e0a817703ec0a88e5f1bee02ec71680fb02a2) (q (ReplayFast.packedGroup 6 0x64c0e581fb0b65045e08b853883f70df43aa875b2a890366aa594e080cf036403341e1a68e041409185c303c107e62698fea83eb139425f9523002e507a0f9c4d12a0907be9b48ea08167447c059928283db240c7a041e792e605f20f2cdeb2cb63a82002c00507e1078e00290ee83bb00144bc41db800a27120ecc0051975075e0028cbc83ab001468d41cf800a373a0e5c005054907160028ec6838700146e041c1800a36f20dfc0051be106de0028e848363001473941ad800a3b220d2c0051a7d067600290068337001472c417d800a3e620b8c0051fe105ae002900a82c700147b2415d800a3efa0a9c0051f7505460028d76829f00146b9414b800a3b0a0a4c005200505060029000827f0014802413b800a3d0a098c0051e3904ae0028f66825300147b04121800a3c7a08cc0051ddd04360028f1a821700147904105800a3812080c0051e2103fe0028efa81fb00147de40fb800a395a07bc0051ec503ce0028e4a81e300147c540eb800a3fba074c0051d71038e0028fec81c300147d840df800a36aa06bc0051fe502de0028e54816b001472d40af800a385a054c0051c6902260028f76810300147cd4079800a389a036c0051e6901860028f9480b3001474a4055800a3a8a028c0051d8900e665084d31fba28d451985470a8a268ca6e8a3a805b596428c400b800a00747a140098a425872002c005001213ac005801d0059003602a84c9228e420ca118059214a536c06b4009801213ac0198005001600740548607001a3afc0678fb70bae00e4123884102823e4201cc4eb000a002c00e80a90bae00240198607001a522475f400d801213ac005860700663edc09d8039001213ac002800b003a02a43038033001a3fdc625953f1e2d00e600484eb000a002c00e80a90c0e00cc0068ff70bae3edc0628ee327ed003627580050016007405485d7001200cc3038db71f6e018401b81011f2204ac7fd84d50a9650dca1186050a36148c8eb813b024600c48fe814b247e3c5c0c9800d297a03fa006c00b09d600cc0a986cd01d50026004948500a10026004800509d2444c31b800d00aa132409484eb0016007403080392106508c310805923ae149a01cc009001a001402a84c9228e13ac005801d00d90026028860709d60014005801d00c200e403c80092c2e532407886eb13fe3ac203cc03900a2002c27580330012038c03c84eb000a00742b785e71896181c177953f0392037c070407980a2175c27580330016038c27988f10c0e001401b94cb05de54fc97e815f0605002601c80510bae181c275800b00663a84a0488f311e221cc057800100120204b438078810340ac3038151086a39c201cc0510bae181c005800500720204b418089281239b47da40898112014201cc0510bae181c00584eb0066001401b8081016a03a487984a10bf6146c071815321e223cc478913f113640aca3b81af1efe00e44a680490dfe02da078c6071a1903a602886070016001426a938b11e623c489f90d5113640ac07489571efe253405b40e980163ed46dc81ae816b01442eb8607000a002c01b80e921e612842fd851b016a3ecc7c68fd117d2502205ac005006e128487980510bae181c275800b003a00cc0b880e31fba13cc0a980b50dfe19b424583750bda042a074c0510bae181c005800509aa13bc47988f921aa226c45980e91f663e347e880731fe903a602885d709de001426a8607001600dc0b880b591f6224c478902b11e6226c05a83d9016f07bc98140b5835e06d40e1408180a2175c303800b1d42502447d889301f501b698e810d019e00dc87a405189d60014005801d015200b600680550992451c87487ff019e420c08c9422801b001427491130c6e133c26484eb00661fe2005c00d2a0e002a006d25509d600cc00280dd001a02a4a42800a801b001454884eb006643240058607000a0304548800d09d600cc7c88ffb1fee00bc01680211ffe16fc3768149069d00b600284eb0066003400586071f2200bc06080c505b21e3c0bd90df10ba06041b59187136e03cc0c78f1680431c1c121400d800a13ac019925501ba003401695c9045a495400580210152014405486072b92007c93a800b000a13541548703222a572c2eb811b08a658146cb405189d600cc0028037080e0b74028883e8043002c006802d24aa001454880c108f2101cacd802f05ba0572006c63f005a57241169255000a13ac019963b00160034371802d0042588c0544021801615bc1718317000a13ac060847906a21c1c87d9458801b02d4005802d24ea495400680a91baa181c7768163035a4f9c736400d8c0e18fc01695c9045a00841718ba9062e4954005800509d644dc0198037018211e41a58351001a1c1c33c819b117220fc0408dd5042235547c98399297a03f2016c00500da00b205ac00500db13ac01984cf24aa4322028c00509aa1dfc203402d805a02a4005860724aa04c42eb90df00024c12016c0051522002c30380511fa60b7c0168b7680a34954371800b0c0e04c4ac1400d8c0e37547c6400b800a002c09084eb226e00cc0068051012604fa028c4eb00660144002800b02420034766806d1d16447493a8e7880db01b400284e9222618dc02a84c909d600cc664963a80db13ac01980050016048409f800d80a200140068a910016048489b809300f2) (ReplayFast.packedGroup 6 0x159c11d83e903f2134c05c8381071a0ff44c082af1ba50006000813901b20c84003803309ce138c2b380a10076543c332878b1f063eb409a8e42814304e406c8321000e00cc27384e30ace156c064810701424dac98f8e4c8273001c01984e709c6159c2b480070066467c650861b0a4d0366003803301b2311493b81ae81b3000406c80070066139c2718567027223249a38e428273001c01984e709c6159c11d8475068e440c12295f5059638dc7528041139503660038347017300cc273823b08ea440c8cf40a1a6d63aea037cecb28f23b3a02bc4e70a0900fe19080910dd2078452c8a3f05ae1dc42a78bc101f500e603794228027139c74f80b8800f001c02b80a10072004c0508001007e397cb2d8ff68027004c19080c9020e0a6c0008ecc814300040a4406980762504037941e80af004c1908123000e00e4099806901b200ec000803f2852015c050818909a21f7c30294230eae063413e81611de2381c9b98f128143170c9b482610dca3fd202bc1b50b864d1c0508e4c807f000401d8123098a2504a0f87572cb2015c29386230a1a451c01f93272606057c0bb8869293a435ca438e4280d3034403440d98642032406c410789ce45a4262827881b3048c034966d0b8600044d485e90e0a26b48b486e526d23fd2034c5e7020d00e6003803901720034000936901c500e600380a3000205d40a54007800e00e409980690026524401d83210392048ca65828680d300e400983210192001c0998123292201a2003c007007204cc0918013064203441018068800f00e409980130642034409180690ace0364003924904d61bfc2f681078b8626a206cc19b263e0712034c1b503922662003c0070dd226b201cc0d909ce3a7c06c84e700720a1495a8ca080734da406c84e70272467c2698ca11fba00dc0f7883f0bea134cacb8ca1233e1d5c3be803709ce138c95a8039152e01a40838bcf004507be291851b0c1a07bc3948735252d07be7e38ceb19de089209cc4e72902273c3b486371abe4a5c65040d9802604e400680d90246170c9b48465020103660c9812326d254fc8a280d901e10786190809100a207743728a5882730c8406787ff0545004e0f0813903de004c1388d63039204cc091824f050f06d414385dd06ea122c53742878b8606d4539427183c207bc09c824f09ce45ec00941ef802604e40f784e71d3d07be09c81e1001a09c209cc1e102ea04e4b498dea8273004c0f0817500aa139c6718139233e328494b860d050e07ba101c03b26c1078614f904d054a0a7c0998013007635140e5820302ee0782101c03b1a8a048ca6382f726d24d8c10180f0854b415c14fc29f1b4a0a8c038c07101b90a8e0ba936901d10a862978274853f05d4091829f064606fa14fc1230266004ca48829f098a07240da8a70853f05d49b48def239639c212dc317215217dc835421f8f4a1b843b8821e802705d4009800102a63a9405c801300025a4c71b400d801a0372127c0d101524edc84840b989a602e4273902f1722463a0bfd3d5049d02fe01d89410ea2507a051d19f194201be3ab85bb0a4d004e0ba801300de3694826814a80df004c0ba806f1b4a41340e2406f802641340098da524aa01ba050d32326d901be0ba85cf00b201bc0e5812308c649d40d840538f4a1dc462993d5116d004e0ba80130002052482b8ecc802705fc82b801302ea5a4c6f940138e12139c2e78053288a02fca90803b02660284051966d2c9a057c17d80d5268e096c0918521053e2ad45508581092e243c55888fd00250a7e3d784b91c7d096e12d840680a705d4b498053036a173c27388ed299e37bc2629366853b495403c417f82ea05fc14e8001016d0a76020934720aa057c43490d7000205040a5932520ca01820bfc17504f605fc05b888d01e505fe9a3905502be21a4470951501d2038c01d80a702fe0bec0e5429ba6d23fdc6b38e5085273284145c2850b06418a143c4cf071109e65c8850283eb09ec13c85f303e90a1626b8da684fb4ac4831427b868e024a13ac4ad11c623fc2ab40b38166072a139d275039502260ae80a90112277c07e4179829201844ef8140800314840bc812320d200047e04271a6d20382137c4cd1bd509b627f8a3a82eb05d431890f6846308c40e54071853601c480a426b89b2268a016c4c5283e00b42514265a5c60df43ad884a84c708948f2426184c22a5455584fb1359098636f8a9309f213f44d4425b8b9e398c0378e4484b334dc07f42578c96278212ace511aba382a129ce3103950946454801c832301740c8424f807a1c62077c6e501dd07d626281f4801b465400640078642001a126c45f0065074e0e986da848f0d140194245a0ba00ca120cb3b006508fe7a98032847b40c4019423b8df600ca09ec13d0ae908de3af8260846b4f543e8423388d241dc1fc423185be2f02117c55d0b6e026a116cc4f27aa1f4455b8615093d08ae2668f788453178c38a422393c22dec27f80f48443140462093d5116e1f443a9849e843f2964a7c8a5a8307060c25c41439bea3af4a8a8521024e16dc0a1421b8afe4d342be4219800a12040e542179f6a240c77f421383c64b62106c19d1ee60482105c103119a497a103ce33120637fa0fdcf7518663ba20e9c4e7006503660c981d3039607ec101817706d6116406c8aea8407)))) (q (q (ReplayFast.packedGroup 6 0xb742ff93b910c2216449f92df0dbe1c1435687a51c3d00e604380010016003401e9255044e032470886e51c2a386402b83650b6e14bc52184f91489006e006800b098a006c01c89408037006c043800d0016000483180a100ce3a242038f6f05ba0274190827b1d1258647b4401b801a002c31f801b017e0034262801b284625042738bfb0c1a418c8a582eb044e471c287879d081d006e00684c5010e139c005801b093e128c81b8017097a19f4056902f011a4b6c064401b8142006c056c7090139006e31f872100ee418c26284e7205e0324190906b03ea487c250856d003649d490481a911920d0c56340a1a4aa02760648106811b40bc5be80c906861cba043c00d0016028a038c4e7087e4ee2036cf5d0e3a3d7a029c3ef1e92014c032406789ce18cc26584bb285a45aa018c12700cd00be2da940a80271ebcaba8937127a2374488821a801b002c00081290026003401d85090c820134017806d006204ec03880af032e0a040e5825d12e501c60198163005e01b409d82d109aa50dca1185fb0a3609fc05d812a80630004009800d0a1219040058129268a057c25c402fad064954b1e400d8026000400581290066058c07b802f02760034057963d01a2065c146806d0562072c2ff89e90f5e42844f8400d80260004019816301ee00bc09d800b025200343208491009a01c403680ef0062072ca9f82ef12d2040a038c0010066004c006864122164582017c00101ee004c00581290066058c92a812500da08742ff904d015e010414490652086213c16d887303962d9c1c58102802700040058129099a06da005c00b00265244020922510ca047a009c00b024e00a402e802f0076004c068936102ad004e0058001005e004c9b18298802700ec6a28d390395002e017800b013a4be2005c02f00760004005807109ce004c26887df1946329462e942280e3002c3fb802f000202bc69e81a50c8250dc26a94230a463f7491f852f2462239c4378f03039223345a0400b805e0004046800b0026328c65281332922040c03889031c2901c6273803b098a2504a0f959720ee148c94b92b5152e17d408b400b80e200bc00080af02c6002c0068641009a14bc4aa88df11ca239c86a889b116621bc0568193010e45140e5807300d9023607b80131c3501c6017800100e2004c5648e1d02060724466813480e300bc000904d015d00be0508071005e03240ca80010196139cb36808d047645ec90391690206011c06e81c9004e0362046c071005e0324065966d01420654000808d1e8e3dbc90e88592056524408f408d81960284038802f019206540208001021e040c04681ed051a4484690884c811b1314046410f80e200bc06480cb2cda0284087819481970284038802f032a00040da863f019605ba0cac0011c22067c0579491041500be01780710142068c0ca802f00e202840d19491036b000407b87f70531068e00080af1c36139c38081d309a206243fb8e1d1b4e565c7078e1505ba4ee4026852f11a62164081902b11ba159c81a936d095e4ad418581ab0c4a128436b80192b9900be31f80a100e200bc0878195808203e20b7ca770205043ea4880cb8ace01c40658133024e4924135402f800202bc384810f020607240ca8e1d05f20a5c7078e13005e0b640b74195821e23340008103026b00040578709120638542629597168a1b8470f410f8002524405740dd92063d6a06cc8cd0eee274c32989d481430004050810300e2072446680d9036e379c2628133024e29c2050c001292206da038c001006e01c496786c109aa1284050828b020606dc0b1806d019f0b7446940a1806e135425085230a3650dc30a86050bf61b041498d3d036e0694036873d252e071c0e581951ae901c60d180a100e2134c65084e7026a07242698ca11b4a000408180cf1fba037446690b481bb3d040cf88d2819f32848cf80dd0a2a273a038c0010142040c0d18071019e1ffc08740718002040c019807118661902050d49103460004050800b019e067c3ff845d0c810286000856f0142058c03886412462237c8f793b924aa01b20d1c001036e3a2427384d31942565c2348e8d0ee245ec00081b709ce072446685c1256a2d2a0d0c00103da040a06cc9031d05001e11d8245083e1ada000c001000e00cc11d84e701b2138c01d950f25f202740d18123060e5914425941f02ee1af2091c50f0171027601984e709c608ec2c3858d047e027435e40d98002072406c85750342001c0f08133036a048c53241e1a1fa00ca024c2fd0091063617882b482eb00cc273823b0daa1adc41b88310cc60eec5d34139a5c60f8a06cc00703a6000409c8175026600cc273823b031a032411f916909c6462c2b280d90d6d074e01984e7047607cc79c93ba831b011c0b08b6c82ef1f3487193be82c300cc27384e3231605842b18589072905d601984e7047627ec3e185dd240e565c06484972a5a46420b0c03309ce08ec271918b0cbe162425982408273001c01984e709a6328409ad2b5048103663e687e70cbe0e448564001800e00cc11d84e708ea138c2b485670002093401d80b9094e507ca14910281734e2437b8526800300041ef80070066139c27185670ab6001c2e181b50172222c464930c814300dc96780a0817308ec81588ed016216c418587dd03a5028601984e709c6) (q (ReplayFast.packedGroup 6 0x842e08081019e042a038c1d51866037a010c00106420d1c03681cb00c601c429783a502320b7401095db1a1101c607880cf020101b616f90c511a6216452b810080a700040608c0d00a5019e47f806680a7495400080532462237c035d1ef218a09ca033c52f0521014e0c78037132603c407580d70ee204b40e5817b03020dac5794039800200e4029810511a6015e16e829c80a717840c78fcb22f64e9c0e584e91fba060407984d925dd00e600085e10e0e1214ad28321068e00dc0608c0d048611cc0e5829505be431442c88dd002a008646992310201005606085e10e0e1214ad28321068e063c03d9607021249140978014803f000400f84e70e1236949e780c70d0237ccb36964d0a0e3b3c0208ecb1d7616d43b881270541007e0a5801f037e00843fb965b01d1008600f81bf0042077402081ad0b82049c01482a10071007e01081ad0b82000401b8a91018230344c9805103ba03a4370804d0a5e48c413a88df11ca238c08d887f108a23fc46c851b15ce17ec32e82770106007c07680e706ca434c589818f03610086010804b837e049c014965b0073247c07481bd09d245ec0d8402180021c1c2428a9101823034028802101d2072c026852f095a237c44d9255062e01641a985ff05b60dac29f4035851e44aa018c5c1242d00be297802b809a12b4471891d223216b200dcfe72241004e6728e70801b139c246400b949a13f463d40018016000400684e7010e004c11d801b006249dc332950f080e386c7a3802b0502010401789251eb5006e009800d09ce08ec23a8087001618fc00d8031007649dc33284e305620bcc83095890d7a2a343049103005e4f540bb81150e7a068440b881b0a1e144c0e840318062006c0208013001a139c11d8038806300c400d800b00023d649598e828063004c11d8087001a139c26291690a02032418b84952bee00d440d88b88037004c00684e7047611d4043800b0002328c00d802f1c2a41848818903020500be27384e3007608ec091941e8037021c000800b1c3213346f34013810e00342738001003600bc82b80130062014c020804b1ede3d747a48f3b0e024f0c4b9404b801a00bc831801b010e00eca1484e70096015c268870109261f7ca1184751b121854287884680af014c000800d005e006c043803b2852418c82b80130096015c01884910082156c2738d471a86101c7f382d112e6213c42a884d117622cc81588dd25be1a2481a836f12aa1b7c382830f061a14c419f8f710c5211841bf40578076139c7a38d3109a21c043ef94230a1e36243cc923e8097004c006802f20c6006c01d800b0002012c7ad4053802600348318087005e00ec00580011c36012e26887df284618541d04031a0ae418c0c4803080270034017905720c6006c04380010c7e004c020803100963d747a4894b1e75012e0068087003600bc83190570c7e00c400980410002139c005804b00ae014c14686e500ce17fc16889731102410c427884d0616087486a92df05861c74aba87051b15019e00980530dca0a34000800b010e00bc00690570036418c31f80310096015c15880671e7a17343d2806b00da42f427f8b7a80db03d427d8b9880d741fc84889ed093227c2033c087001a1c1407a819109f616dc5cc40538002002c043802f001a415c00d801320c618fc018804b00ae0ac402084e71e5e0a240339065109a4b7c38290bd00a6420a033d0571e5e17fc31f84e7212259040d780d50f5e2e145d284970a422e3a02bc0410c7e2a6479b8f45005617fc16886e5237e410c440884f10aa087418590d5113622cc161807305de3d42025c04109ce3d647a08f33051a1b942ff897305a2213c42a90d5116621140368339011e1c14957403180760bac8b08227238e451418e814d07ce10248a7825f195e09a4306862100b617ac01140138002021c00d863f001a418c2ad802f20ae139c0058e191c3a3854708804d0dca00c470782b10bfe0b44141801311020c2c0258705217a13fc70f85cd16f5012e36c92df0c4a24ba009d0912c82057c0098e128063156c8e39145029a057c0258102805f006c043800d00160004018805700ce00bc035964f1ed501ae000800b001a021c02b8067005e01040358071011a0324b3684071e8e204c57c408d804e139c384906b25be189442c81b915f2220c0c380e480e33da479b870100e100be831855b1eb200bc7ad406b80ae0004005800d010e019c0c48f5b2c9e3da2033d0630ab6386470d802f89a200bc6d34057810e003427380011d063a246f382490e0200e696f96908063006c043800d09ce000431f80311d1638747ae80391e921c2492a80db127100e60cf92a48063000400d863f001a139c00580390062277c02280571e6e3cbc799870920d6096c3128f31030e06e202bc0010072002c92a92b31e8a547c7ac4031803600e4000800d20c6156c2738cd91d0612440188e7d00560a242ff930f0eee213c42a884d1176211481588dd25be1a24345903527be0dbc36f84370a5a14c431382370cb900c6000800b1d0e006c01c9255044e39fc1468057059601ac1638e81079e040c09e85210061015e00092551cfe1b9400d8039051a021c064800b1d0e010400684e711020c2ca318e81195205fc1d88a5b0e0a3a3201cc001010e0034273800b1c32379c70a80391c1e) (ReplayFast.packedGroup 6 0x140168039099a002c7e19491042d002e273800113be015c2ef805300ca002c119917b03f5002e3b886e10b82002c0154057acb63eca029c00d000100e601680010072030c1039491009709bc71b403980021dd403285c10072339c7198e390a5e1b843b88955054210cc46f88e511c6046c6ff913f120e2474a488e370f4a23a4a67881502be06ac03e4039800200be2738051014500b6000801d0c160382010c7f700421334001402b80624862010c4e9005613145fd8021000200140098003005a0b5c0178041243a253c42c885d061640ac86b925b12a206ac02280390096374c79190630ad215ac682826306121f5c7f082b11fce034a025c4e9098a2fec5f1809f0a16049c7f38239080d00e680794911e5500be01682d700da0004009802f0072397401fd49111a6382201cc5c105ae131400080130ee2486404f8039056200fc54c89ef09fe2e6a01fc4e90bbe45ec5cd82831f9d00e627484c517f600f48f2941f0c1a188402a90630a1e4ac41318e0708160804721402f9cc252444698e0c805b01b4262800109d20194016802f006213a47e1917b1f1d00c63b8826d006100be5f192191f8500b6000834709d213145fd80131c6e45ec02b8dff019e3882015c021000200140098003019a0244007802b000a0084048800f0b82000400980cd09d2000c16b86e9012a292c029819104664ad401f402b8122022407e803d0dc24092010c00100421314a064021800a000c2668001002613a4010802b008a12340a0402b891a02da010c153007202a2009c01d241e00b2001c0010096000cb3680c32cce134427387010a02004c11485b7031200142ae802b049200847608df912963a72010c56f0dd21e9411640038026018c0338143000a004c0318067000600bc03580211bde37e46f49231219a0162035c01300c6019c001804b004216dc6f78c9d193237e4918843311be379489f9063088a146c757402f804237aa001c06300ce004c2db855d0096139c00280010bc61c14015802f0dca000c1588b9905063f9c6f4402f805e3af2001c03d0026157402580010bc6018c033800509ce16dc382802b0fd215bc372942900d60a345cc8003195e09a429e8c650a5e39c48318eaf2856069c84d817f107501ae0ef8dee80573a841df802a80cf004c2b780a30095018e00985b70ade012c2738005000213145fd940d005a018c020806700d61ba43d2806f05623f9c11094c101e901be3d2855d098a16dc01e91e5283e17ec28d827f0af20b2c485902b24a101ae000940d0b6e33fc76986e5051a418c0018e7b0ad215ac13182b10445019e2b78ea700ca2aec3b8806b0562019c5c294f9170501ae11991e518a6188411a40638b6e15742b78df51bd637e437287a50ee214842bc8913127e241c40a845b20c637b402c8de9007a50ac20591ff283d0166168833c805b030c9fa809f0059004e02584e70002004c38084d1045259b45f180c31be6073403540518186459a009c04b000a0004028805900c6004c035d65b1d75004e02584e722f600a4093965b0025018e000805100b21314031940d00d601b62349077286901ae7678ecb00de486427f803080c700042ef84e7098a2f8c8bd959700c60ac401490eb0eee2dec0de85c11cf5019e1468b1e80c7027c02ac4c509ce2fec02a405989ce00046f9917b1bca01644818dee80b3177c6f58c991bea327427384c52b2e2f8c6fc85c10ee2015c6f482b10bfe0a0c5cd83ef172d015e26284e700ab00f48f2860d252e507a028c4e70186134c650940f29ae45c47678cf51d961dc40168ebb1fba4bb2016c037005a273a025c0050002015400e81bf0096052c2ae85b700a2010401481272cb603a4b1780ab1fbe0162028c005000200740df80550096052c02b80508007157492d81bd10ce21ac3bb913f123a000c82985b106ae051a02bc28d0dca010400080290a42010c912877703d206c442781ab06163e8468281ca80970014000801d0095007e06386812c9a59b438484e7062e41ac24a85f711720b22002c005099a007a004c0c11819001600f80050e12369400080c70d0259b4b268009004316dc29081270286015c0a28ec0801337d410f8df8800b007c0008321068e16dc0028093152203a40df95150866237c0d8913f24ea00240e54005803e00140df85b70086049c01081b080af11144919600804314842b7925524ea01640e58219265a0022002c01f0b6e15bc00080c1181a03a421981b124ea001425c401f8002007c01084e70e1236949e780c70d02593428385b500ae000422682cb08e2512c24a40579c9a48c421988df1c0e47bc86292751c85008600f800106420d1c01081c30382015c31f80931522038c01a80b680af015c05b925502f1015e00080c1181a038c9188c3311be01ac0864035aa2a237c47391ef10ae21bc01a4021803e018c000801f00422a4438187f701e6075c02b804d0a5e234c0828567031e51a429e806700da12bc312831717a2056a036c8df11ce47bc43790c50165019e697870306420d1c24285e107363f549ed40218042018e02080f9089a0b7c13940398082049c07c80011f9608c2010c0390042015c029c05311a60412029c0fb016a00042b3818f28d24d8c07984d90a7a14bc9188b0300ce238a010c00101823034190834700a601b40e5807100c6))) (q (q (ReplayFast.packedGroup 6 0x213c89f8e310556072a007c6df0dd2003a00fc003000a017400681130396004401d8001003e062c01082d502b20bac8b091c7044e41fc1f386d303d649241b28b2e8043054c02180fe803f451400140118022000c0008e310396001402e800d023a00ec0cc80a70596010412c80210fee007400f80148043096402e81e3008200a40938d3700be0464098884f113607fa008c00326c600040cc8e31000a0174006811d04ca072c01d80a70596010400980150502004400e801f8502049cb2d823901ae215422d86e9256d00461588010803b1fa405d4015acb603c2009d65b01c1003600188490001002e3d387af027d001600180010016003428480f3000a02dc0008e31085a013c0e54005800200340ec850901e614bc0eb81992126152c00980791c62124c0e5816d06d600142b394690a7a34bc39e83db15da54e45fa83e503ee2fe2009c001245a0472006ca910039002e0018001001203ec00580b70b6e004c0828849001a1b9400a80790bfe099c1294015909206f408981cb2af6414a009c0b701f6062c1b6800d228a01e471880ef0395002e07d803b000248b40cc80a7001a0b2c372800b020a06f48a282b103c6364c1858013120603ca009c78d0122327c595400b800248b400582b103c601e471881cb02da4d8c008c36b09b22d8a005d6810001002600182510001001648181048007002427380050082000c000800b2cce1c0426881892cda369c5f180c70b6a004402080130a5e545447188e7123a215c4378851061600542ae898d0b5900567e289731f3d004e7db8f9128d64b1a008cebf1d36252c754400b80120014001800b0022004c00a9491003e3fec6ee8dd91f924feca8a401f8002596c0138fb71fee0a340f48777239a0c2c0d581871a0a031200ac0151e52240c7fd4015804e00547db8f17051a221200ad5151206239c780885723c5004e00f800080230014001800b2cb63afa005c009000a000c00084c5281a01b4005801100260054266900c802b1314000940d00da002c00992b31f8a40443778031250d004e00084c5281a01b42738be322f6004c0188a771e51004e53b8f2c80233b4476a87711d521bbc0188c4c8017031cb264009800a000c00587f7000a000c004800bacb605c2004c005000606740e28027000200240ae828d111207a43bb884f061606ac0de91ef024234140d9912a8013001400181c500124acc0a4400989d2009c92a817d22f60832002c00509ce000c00080090e021344b368be3018600546fb40098006001400484e70002002c008801300420054297800109a632840618fdd14650086273800100a245ec4818e0a802700047288051099a3fda008c001002613146668e3b1cc6503473385c10ee2004400ac4cd1cbd0046262940d00da004c2ef805526ba0ac45cd400b9bee3b448cf84d31942004ca0790771fba3afc61d8ed48013139c00087091b4a4f3c06386810a0e37dc72f966d2c9a399c2da855d1cc639443b8923108662a6c02682a111be382c0d5811b227e3e2406284792ba1001600180010336071400e8a91001205c491888e311fe00140058c330241002e00e8a91001205c406080371b96073c2b3818f28d214f40058707002a1784239829480170674297816b1326022a002c00300020074548800902e207140c181488007002c0108003000a0004008802b05ae48744a78859061640ac46e925b12a254540d5802f09ce1c0426882292cda14045f18205099a3c4c8ee8ad0805f004400180050042002c015921d10b240ac4a881ab11ba545492d82d7129e0c2c02080012bbe040406f84931a0a072c88d83db006a4844088807f005e03c201ac1db01c6157404d402fa49a34bc39e402b8c7e000401584e70e0213440c48be304562be442c88dd2a2a13347d9402b81c2053c0a880348023002c0108003000a0004008802b09ce1c042688189045259b45f180c3005a14bc266804d1c52530c83188590cbe23744c3402d899a3932015c003000a002c00882d70042000400e80cd01e600ac1d58078805703cc297803d044e0d944fe82e903960804082802b045e02da015c001031e06044e0401180020034273870109a259b45f180c30095003600e80a88017008400180050002002c16b802b001a4874022894f10b20c2c81588dd12a254540d580112922418c7fa8d050ab616dc04d8fd2801b00140018021001600ac00682d7000200bc01f96191cb9003600184cd000a000c010800b0056139c000800d005a00e471483ab1c9900e600094910bbe139c01686e520c612342b1853700721b947128e53298617fc141877125ba2182016c0511a15003600586e5000a000c010802b05ae00040068233005a014c7268e610a5e1dc402b89031c0d015e113803d09ce50ac1b28e4302fe1e9c6394053807a467c26980c3010a27e451d8a370496095a016c03d09ce00042ef80512922089c1b2802d007314bc4818e0d0b8230dc63290bd148500b64698e02801b00f400280030042002c01584e700021c14a07802d001a39346608cbf092214bc48192310b42418c1138e0711be50ac2b4856b06ca22ec0bf822518e21a5c635402d800200140018021001600aca0787050bc600f4273848d03be3932015c001003a033426c8213007a00ac90e804510b255ac075402b880603ca005c0210006) (ReplayFast.packedGroup 5 0x9140098001047e030c271865f1612004409184a70ec6002c00c81f10c7a05544e14011800600cc273800727760904262800d0476138c32f85f7161200240bb82450026000411f80c320be16240b09273041219ec5c682c90d9e05cc6c480651fce394a006c00900061f0c019800704821314000823f047600340fe9063001f2c240918762801b002400187c30066139c11d84e30246000c0048007000200cc273905f047e030c00682450596090426284e316121f0c3e293bb047649cc1588b8d15323eb40c281652c32050a006c0330482131427384e316121efc3da87c5277608ec23a861f0c121ad424d84970f9a438c1589429171a110c9588fad23a604e2003c00900060004002c0330bc6177c273823b09c64f54003823d041e081400680050246127a002c03309ce08ec3088004801b08ec32f803309ce11d431b800d024650d2006c61b0d6a42fcad992b1269247fc2898712800f00cc2f1823b09ce138c32f85df098a13440bb800d000e0ad408a863d07224efa006c23b0066139c2ef85e309c613142688177048a003c39d84170019003e01985e309ce08ec26284d102ee091427d84d30bbe0044007400d856a0452004c003047600cc27380010d6e27dc006823f0482131424b87cd21c6138c3cc87e71612002441d400d800600cc00085e30bbe08ec35b89f709ce11d4271800522d2083c10284c50d6e187c091941f002e12f46af85130a724d241c387990f3a429c212800c802b00cc11d80bd0149004e15d88b9048d00469df82b307260e0c09b8210801f063408a400d80ea0264024400b872e569c29e8762801308243b140058f9a438ca2540038002000c00484e7017a59b40068775212601a4a5187d7000a031401d8ae12122002c82b8255001e059a006c0bd21260034685400f8002003c3d485cd08b6570a007d65b1ffd003605e907f2122467c269918f04960cc2005d0111e4a11547fb4009800a00340a48003000200240cd8041001e002c090838b10ee214c42481e702b9002e0be8041007600041b6815d03ce0a04005400f801200140008003033600340a4804311d60482006c00500060004911819b0052049cb2d8171123e06f49b18120800b00140008003017a418c01d8ae121260fec0018001000a02f4b369093001a00ec57080770e4205a2006c00500065044000400b909e06ec1294005803e00440068005008201740018013001e00840e58027003a14242f290fb0fae002c00a8c7d05022e745948c40804f01740f18029024e017c427913f1136013c0a081ff00c100860018e310001004e020805d0002054c2908029024e004c28481e300be)) (q (ReplayFast.packedGroup 3 0xb2c3a481150e6e091c1858d890f86107424787c5105202e425380250016003400880b1035608540af809710ba435c007802c8023219c43491ef21ae025c8ec800f8082006a006cdef1fce07a2005c0030002001c002823f0476090401984e72776011c40b8d890f86417c20e87c5098a030c67381af03ca3dd403f8e32801300cc27384e32776011c12084c5047611d435e86b702ea186c24d87e10f0650a41c383852692016ca0b851700460ae436c4005806608ec2f18c87000a27da003c003000e08fc000800903fa00cc12084c509ce08ec2718011001d00260018009001a00cc273823b000e090426293bb02ee) (ReplayFast.packedGroup 1 0x400180150006001c01984e7000200149dd8047047e030c0048817047609042628b6b048a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43842 : (runProg 6 (evenMask 217) (s43842,get4 s43842 0) p43842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h36 h38 h44 h47 h71 h74 h85 h98 h102 h108 h119
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u47 (R u37 (R u7 Z1973 7) 37) 47)
  have u111 := (R u47 Z2382 47)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s43842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3276,Z7804,(R u1 Z3 1)⟩,⟨Z816,(R Z4808 u8 8),Z816,Z816⟩,⟨Z1519,(R Z5613 u36 36),Z1519,Z1519⟩,⟨(R Z2565 u34 34),Z6768,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨Z187,Z3445,Z187,Z187⟩,⟨Z1001,Z4948,Z1001,Z1001⟩,⟨Z1650,Z5850,Z1650,Z1650⟩,⟨Z2695,Z6935,Z2695,Z2695⟩⟩,⟨⟨(R u27 Z522 27),Z3706,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1138,Z5146,Z1138,Z1138⟩,⟨(R Z2058 u102 102),Z6100,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u119 Z2891 119),Z7340,(R u119 Z2891 119),(R u119 Z2891 119)⟩⟩,⟨⟨(R u10 Z688 10),Z4171,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1378 91),(R Z5378 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),Z6479,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3101 u108 108),Z7514,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3297,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z840 1),(R Z4845 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1547,Z5734,Z1547,Z1547⟩,⟨(R u98 Z2587 98),Z6794,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3495,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1030,Z5027,Z1030,Z1030⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5968,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2768,Z6973,Z2768,Z2768⟩⟩,⟨⟨(R u10 Z576 10),Z3757,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1201,Z5187,Z1201,Z1201⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6278,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2931 121),Z7376,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4740 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1395 27),Z5404,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2383 47),Z6529,(R u47 Z2383 47),(R u47 Z2383 47)⟩,⟨Z3158,Z7561,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4873 u8 8),Z909,Z909⟩,⟨(R u91 Z1585 91),(R Z5772 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,Z6831,Z2648,Z2648⟩⟩,⟨⟨Z396,Z3579,Z396,Z396⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5071,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1815 u97 97),Z6008,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2805 u102 102),Z7008,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z640 u5 5),Z3817,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1230,(R Z5269 u36 36),Z1230,Z1230⟩,⟨(R u44 Z2226 44),Z6326,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),Z7425,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 (R u7 Z744 7) 47),(R Z4760 u8 8),(R u47 (R u7 Z744 7) 47),(R u47 (R u7 Z744 7) 47)⟩,⟨(R u91 Z1430 91),Z5441,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 (R u44 Z2441 44) 47),Z6607,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,⟨Z3196,Z7666,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3378,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z935,(R Z4902 u8 8),Z935,Z935⟩,⟨Z1624,Z5814,Z1624,Z1624⟩,⟨Z2675,Z6873,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z450 65),Z3645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1122 85),Z5096,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1895 101),Z6054,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2870,Z7301,Z2870,Z2870⟩⟩,⟨⟨(R u10 Z672 10),Z3879,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5341,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6390,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7462,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4789 u8 8) u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1501,Z5484,Z1501,Z1501⟩,⟨Z2477,Z6698,Z2477,Z2477⟩,⟨(R u119 Z3239 119),Z7719,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3280,Z7814,(R u1 Z9 1)⟩,⟨Z820,(R Z4815 u8 8),Z820,Z820⟩,⟨Z1532,Z5647,Z1532,Z1532⟩,⟨(R u98 Z2573 98),Z6775,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z191,Z3454,Z191,Z191⟩,⟨Z1005,Z4962,Z1005,Z1005⟩,⟨Z1654,Z5854,Z1654,Z1654⟩,⟨(R u37 Z2706 37),Z6942,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3729,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1147,(R Z5154 u36 36),Z1147,Z1147⟩,⟨(R Z2063 u102 102),Z6236,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u119 Z2895 119),Z7347,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨Z695,Z4271,Z695,Z695⟩,⟨(R u91 Z1382 91),Z5383,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6490,Z2361,Z2361⟩,⟨(R u57 Z3110 57),Z7521,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3303,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u65 Z866 65),(R Z4853 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,Z5747,Z1551,Z1551⟩,⟨(R Z2616 u55 55),Z6800,(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R u7 Z317 7),Z3543,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1034,Z5036,Z1034,Z1034⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6979,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u44 Z583 44),Z3787,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1206,(R Z5198 u36 36),Z1206,Z1206⟩,⟨Z2170,Z6292,Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z7392,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4744 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1401 27),Z5408,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2392 47),Z6570,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3174,Z7637,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,(R Z4883 u8 8),Z921,Z921⟩,⟨(R u91 Z1592 91),(R Z5779 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2654,Z6838,Z2654,Z2654⟩⟩,⟨⟨(R Z400 u71 71),Z3596,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5079,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u98 Z1848 98),Z6016,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u119 Z2840 119),Z7015,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z647,Z3835,Z647,Z647⟩,⟨Z1247,Z5294,Z1247,Z1247⟩,⟨(R u44 Z2233 44),Z6338,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z7431,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R Z4769 u8 8),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨(R u47 Z2445 47),Z6617,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3201,Z7682,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z172,Z3385,Z172,Z172⟩,⟨(R u91 Z967 91),Z4913,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1630,Z5821,Z1630,Z1630⟩,⟨Z2680,Z6917,Z2680,Z2680⟩⟩,⟨⟨(R u10 Z465 10),Z3661,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u85 Z1126 85),Z5115,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6065,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨Z2874,Z7308,Z2874,Z2874⟩⟩,⟨⟨(R u10 Z676 10),Z3886,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u10 Z1321 10),Z5348,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u101 Z2320 101),Z6452,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7475,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z804,(R Z4793 u8 8),Z804,Z804⟩,⟨Z1505,Z5493,Z1505,Z1505⟩,⟨(R (R Z2484 u108 108) u111 111),Z6717,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3264,Z7729,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3284,Z7841,(R u1 Z16 1)⟩,⟨Z824,(R Z4830 u8 8),Z824,Z824⟩,⟨Z1537,(R Z5668 u36 36),Z1537,Z1537⟩,⟨(R u98 Z2579 98),Z6781,(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3472,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1016,(R Z5013 u36 36),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5870,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2754,Z6948,Z2754,Z2754⟩⟩,⟨⟨(R u91 Z554 91),Z3746,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5168,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u121 Z2100 121),Z6252,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,Z7362,Z2900,Z2900⟩⟩,⟨⟨Z705,Z4539,Z705,Z705⟩,⟨(R u91 Z1387 91),Z5390,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z6501,Z2368,Z2368⟩,⟨(R u57 Z3123 57),Z7536,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3311,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z885,(R Z4858 u8 8),Z885,Z885⟩,⟨(R u27 Z1559 27),Z5751,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2623,Z6818,Z2623,Z2623⟩⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),Z3548,(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨Z1038,Z5045,Z1038,Z1038⟩,⟨(R Z1791 u39 39),Z5987,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2792,Z6986,Z2792,Z2792⟩⟩,⟨⟨(R Z612 u74 74),Z3794,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1214,Z5215,Z1214,Z1214⟩,⟨(R u44 Z2179 44),Z6304,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2939 121),Z7400,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u7 Z729 7),(R Z4749 u8 8),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1422 91),Z5414,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 (R Z2406 u39 39) 47),Z6586,(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,⟨Z3180,Z7652,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z4888 u8 8),Z927,Z927⟩,⟨Z1603,(R Z5785 u36 36),Z1603,Z1603⟩,⟨Z2662,Z6853,Z2662,Z2662⟩⟩,⟨⟨(R Z404 u71 71),Z3604,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1108,Z5083,Z1108,Z1108⟩,⟨(R u98 Z1856 98),Z6020,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u119 Z2851 119),Z7031,(R u119 Z2851 119),(R u119 Z2851 119)⟩⟩,⟨⟨Z660,Z3854,Z660,Z660⟩,⟨Z1251,Z5316,Z1251,Z1251⟩,⟨(R u44 Z2242 44),Z6358,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7438,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z4777 u8 8),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u85 Z1482 85),(R Z5466 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2449,Z6626,Z2449,Z2449⟩,⟨Z3205,Z7699,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z176,Z3412,Z176,Z176⟩,⟨(R u91 Z980 91),(R Z4927 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z5833,Z1640,Z1640⟩,⟨Z2687,Z6923,Z2687,Z2687⟩⟩,⟨⟨(R u10 Z478 10),Z3689,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1130 85),Z5123,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6070,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2878,Z7314,Z2878,Z2878⟩⟩,⟨⟨Z680,(R Z3987 u8 8),Z680,Z680⟩,⟨Z1344,Z5359,Z1344,Z1344⟩,⟨Z2341,Z6460,Z2341,Z2341⟩,⟨(R u44 Z3069 44),Z7485,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z808,(R Z4797 u8 8),Z808,Z808⟩,⟨Z1510,Z5568,Z1510,Z1510⟩,⟨(R u57 Z2499 57),Z6723,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3268,Z7773,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,(R Z4836 u8 8),Z828,Z828⟩,⟨Z1543,(R Z5710 u36 36),Z1543,Z1543⟩,⟨(R u98 Z2583 98),Z6787,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z284,Z3488,Z284,Z284⟩,⟨Z1025,(R Z5019 u36 36),Z1025,Z1025⟩,⟨(R u98 Z1753 98),Z5954,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2760,Z6955,Z2760,Z2760⟩⟩,⟨⟨Z560,Z3752,Z560,Z560⟩,⟨(R u119 Z1181 119),Z5179,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2112 u97 97),Z6263,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2904,Z7369,Z2904,Z2904⟩⟩,⟨⟨Z712,(R Z4734 u8 8),Z712,Z712⟩,⟨(R u91 Z1391 91),Z5399,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2377 u102 102),Z6510,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3143 121),Z7543,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3315,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z905,(R (R Z4864 u8 8) u36 36),Z905,Z905⟩,⟨(R u27 Z1571 27),(R Z5764 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u119 Z2633 119),Z6825,(R u119 Z2633 119),(R u119 Z2633 119)⟩⟩,⟨⟨Z392,Z3572,Z392,Z392⟩,⟨(R u85 Z1069 85),Z5061,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1811,Z5996,Z1811,Z1811⟩,⟨(R Z2801 u117 117),Z7001,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R Z616 u108 108),Z3811,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1224 u8 8),Z5231,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2219 u108 108) u111 111),Z6315,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z2943 121),Z7407,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u7 Z735 7),(R Z4756 u8 8),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1426 91),Z5434,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2437 47),Z6598,(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3192,Z7659,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R Z4898 u8 8),Z931,Z931⟩,⟨Z1620,Z5793,Z1620,Z1620⟩,⟨(R Z2670 u36 36),Z6860,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3619,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1112,Z5089,Z1112,Z1112⟩,⟨(R Z1869 u108 108),Z6041,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u119 (R Z2855 u117 117) 119),Z7295,(R u119 (R Z2855 u117 117) 119),(R u119 (R Z2855 u117 117) 119)⟩⟩,⟨⟨(R Z668 u69 69),Z3866,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5321,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6372,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7455,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z787,(R Z4785 u8 8),Z787,Z787⟩,⟨Z1489,Z5474,Z1489,Z1489⟩,⟨(R u44 Z2454 44),Z6689,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3209,Z7706,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z182,Z3420,Z182,Z182⟩,⟨Z990,Z4937,Z990,Z990⟩,⟨Z1646,Z5843,Z1646,Z1646⟩,⟨Z2691,Z6929,Z2691,Z2691⟩⟩,⟨⟨(R u10 Z483 10),Z3694,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1134,Z5131,Z1134,Z1134⟩,⟨Z2054,Z6086,Z2054,Z2054⟩,⟨(R u119 Z2887 119),Z7334,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4027 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1356 u74 74),Z5369,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2350 u38 38),Z6464,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3091,Z7506,Z3091,Z3091⟩⟩,⟨⟨Z812,(R (R Z4803 u8 8) u36 36),Z812,Z812⟩,⟨Z1514,Z5600,Z1514,Z1514⟩,⟨(R (R Z2537 u97 97) u117 117),Z6730,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3272,Z7786,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3277,Z7805,(R u1 Z5 1)⟩,⟨Z817,(R Z4809 u8 8),Z817,Z817⟩,⟨Z1525,Z5625,Z1525,Z1525⟩,⟨Z2568,Z6770,Z2568,Z2568⟩⟩,⟨⟨Z188,Z3446,Z188,Z188⟩,⟨Z1002,Z4953,Z1002,Z1002⟩,⟨Z1651,Z5851,Z1651,Z1651⟩,⟨Z2696,Z6937,Z2696,Z2696⟩⟩,⟨⟨(R u27 Z531 27),Z3725,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1139,(R Z5149 u36 36),Z1139,Z1139⟩,⟨(R Z2059 u102 102),Z6233,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u119 Z2892 119),Z7342,(R u119 Z2892 119),(R u119 Z2892 119)⟩⟩,⟨⟨(R u10 Z689 10),Z4175,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1379 91),(R Z5379 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,Z6480,Z2356,Z2356⟩,⟨(R Z3102 u108 108),Z7516,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3299,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z852 u21 21),(R Z4847 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1548,Z5735,Z1548,Z1548⟩,⟨Z2589,Z6795,Z2589,Z2589⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3496,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1031,Z5029,Z1031,Z1031⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5970,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2771,Z6974,Z2771,Z2771⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3780,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1202,Z5188,Z1202,Z1202⟩,⟨(R u98 Z2148 98),Z6280,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2932 121),Z7384,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4741 u8 8) u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1398 27),Z5405,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2386 47),Z6530,(R u47 Z2386 47),(R u47 Z2386 47)⟩,⟨Z3166,Z7565,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3323,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z913,(R Z4876 u8 8),Z913,Z913⟩,⟨(R u91 Z1586 91),(R Z5774 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z6833,Z2649,Z2649⟩⟩,⟨⟨Z397,Z3589,Z397,Z397⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5073,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z1817 u97 97),Z6013,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u119 Z2837 119),Z7010,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R Z642 u5 5),Z3823,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1239,(R Z5270 u36 36),Z1239,Z1239⟩,⟨(R u44 Z2227 44),Z6333,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2951 57),Z7426,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z751,(R Z4761 u8 8),Z751,Z751⟩,⟨Z1446,Z5443,Z1446,Z1446⟩,⟨(R u47 (R u44 Z2442 44) 47),Z6608,(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,⟨Z3198,Z7674,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3380,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z941 27),(R Z4903 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,Z5817,Z1626,Z1626⟩,⟨Z2676,Z6878,Z2676,Z2676⟩⟩,⟨⟨(R Z455 u74 74),Z3647,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1123 85),Z5098,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),Z6056,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117)⟩,⟨Z2871,Z7303,Z2871,Z2871⟩⟩,⟨⟨Z673,Z3881,Z673,Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5342 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6449,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7464,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4790 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1502,Z5487,Z1502,Z1502⟩,⟨Z2481,Z6706,Z2481,Z2481⟩,⟨(R u119 Z3246 119),Z7720,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3281,Z7816,(R u1 Z10 1)⟩,⟨Z821,(R Z4819 u8 8),Z821,Z821⟩,⟨Z1533,Z5648,Z1533,Z1533⟩,⟨Z2574,Z6776,Z2574,Z2574⟩⟩,⟨⟨Z192,Z3469,Z192,Z192⟩,⟨Z1007,Z4963,Z1007,Z1007⟩,⟨Z1656,Z5857,Z1656,Z1656⟩,⟨(R u37 Z2708 37),Z6943,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3742,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1148,Z5161,Z1148,Z1148⟩,⟨Z2086,Z6240,Z2086,Z2086⟩,⟨Z2896,Z7349,Z2896,Z2896⟩⟩,⟨⟨Z699,Z4299,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5386,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6491,Z2362,Z2362⟩,⟨(R u57 Z3112 57),Z7531,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3305,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4855 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,Z5748,Z1552,Z1552⟩,⟨(R Z2619 u55 55),Z6802,(R Z2619 u55 55),(R Z2619 u55 55)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3545,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1035,Z5038,Z1035,Z1035⟩,⟨(R (R Z1786 u36 36) u39 39),Z5984,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R Z2778 u38 38),Z6981,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u44 Z585 44),Z3789,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1208,Z5204,Z1208,Z1208⟩,⟨(R u47 (R u44 Z2171 44) 47),Z6294,(R u47 (R u44 Z2171 44) 47),(R u47 (R u44 Z2171 44) 47)⟩,⟨(R u121 Z2936 121),Z7394,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,(R Z4745 u8 8),Z724,Z724⟩,⟨(R u27 Z1402 27),Z5409,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2401 47),Z6572,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3175,Z7639,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,(R Z4885 u8 8),Z922,Z922⟩,⟨(R u91 Z1596 91),(R Z5780 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2656,Z6848,Z2656,Z2656⟩⟩,⟨⟨(R Z401 u71 71),Z3599,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1095,Z5080,Z1095,Z1095⟩,⟨Z1850,Z6017,Z1850,Z1850⟩,⟨(R u119 Z2841 119),Z7023,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z650,Z3837,Z650,Z650⟩,⟨Z1248,Z5295,Z1248,Z1248⟩,⟨(R u44 Z2235 44),Z6340,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),Z7433,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4771 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u85 Z1475 85),Z5460,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2446 44),Z6618,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3202,Z7684,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z173,Z3386,Z173,Z173⟩,⟨(R u91 Z971 91),Z4914,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1631,Z5824,Z1631,Z1631⟩,⟨Z2681,Z6918,Z2681,Z2681⟩⟩,⟨⟨(R u10 Z471 10),Z3663,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1127 85),Z5116,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2011,Z6066,Z2011,Z2011⟩,⟨Z2875,Z7309,Z2875,Z2875⟩⟩,⟨⟨(R u10 Z677 10),Z3887,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u10 Z1324 10),Z5352,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2322 101),Z6457,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7476,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z805,(R Z4794 u8 8),Z805,Z805⟩,⟨Z1506,Z5503,Z1506,Z1506⟩,⟨(R Z2485 u111 111),Z6719,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3265,Z7731,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3285,Z7850,(R u1 Z17 1)⟩,⟨Z825,(R Z4831 u8 8),Z825,Z825⟩,⟨Z1539,Z5689,Z1539,Z1539⟩,⟨Z2580,Z6782,Z2580,Z2580⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3475,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1018,(R Z5014 u36 36),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5871,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2755,Z6950,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z555 91),Z3747,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1175 85),Z5169,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2102 121),Z6258,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2901,Z7364,Z2901,Z2901⟩⟩,⟨⟨Z706,(R Z4563 u36 36),Z706,Z706⟩,⟨(R u91 Z1388 91),Z5393,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z6502,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7538,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3312,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z896,(R (R Z4860 u8 8) u36 36),Z896,Z896⟩,⟨(R u27 Z1565 27),Z5752,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u119 Z2626 119),Z6820,(R u119 Z2626 119),(R u119 Z2626 119)⟩⟩,⟨⟨(R (R u7 (R Z326 u5 5) 7) u39 39),Z3550,(R (R u7 (R Z326 u5 5) 7) u39 39),(R (R u7 (R Z326 u5 5) 7) u39 39)⟩,⟨Z1039,Z5051,Z1039,Z1039⟩,⟨Z1799,Z5993,Z1799,Z1799⟩,⟨Z2794,Z6988,Z2794,Z2794⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3799,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1216,Z5218,Z1216,Z1216⟩,⟨(R u47 Z2181 47),Z6306,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u121 Z2940 121),Z7402,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u47 Z731 47),(R Z4751 u8 8),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 (R Z2407 u39 39) 47),Z6588,(R u47 (R Z2407 u39 39) 47),(R u47 (R Z2407 u39 39) 47)⟩,⟨Z3181,Z7654,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3355,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z928,(R Z4890 u8 8),Z928,Z928⟩,⟨Z1606,(R Z5786 u36 36),Z1606,Z1606⟩,⟨Z2665,Z6855,Z2665,Z2665⟩⟩,⟨⟨Z405,Z3613,Z405,Z405⟩,⟨Z1109,Z5084,Z1109,Z1109⟩,⟨(R u98 Z1857 98),Z6026,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u119 Z2852 119),Z7033,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z663,Z3859,Z663,Z663⟩,⟨Z1252,(R Z5317 u36 36),Z1252,Z1252⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6366,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7441,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,(R Z4780 u8 8),Z777,Z777⟩,⟨Z1483,(R Z5467 u36 36),Z1483,Z1483⟩,⟨Z2450,Z6658,Z2450,Z2450⟩,⟨Z3206,Z7701,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z177,Z3413,Z177,Z177⟩,⟨(R u91 Z982 91),Z4930,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1641,Z5835,Z1641,Z1641⟩,⟨Z2688,Z6924,Z2688,Z2688⟩⟩,⟨⟨(R u10 Z480 10),Z3690,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1131 85),Z5124,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6072,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2879,Z7316,Z2879,Z2879⟩⟩,⟨⟨Z681,(R Z3991 u8 8),Z681,Z681⟩,⟨Z1351,Z5365,Z1351,Z1351⟩,⟨Z2342,Z6461,Z2342,Z2342⟩,⟨(R u44 Z3072 44),Z7501,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z809,(R Z4800 u8 8),Z809,Z809⟩,⟨Z1511,Z5587,Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6725,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3269,Z7775,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z829,(R Z4838 u8 8),Z829,Z829⟩,⟨Z1544,(R Z5713 u36 36),Z1544,Z1544⟩,⟨(R u98 Z2584 98),Z6789,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z285,Z3489,Z285,Z285⟩,⟨Z1027,Z5021,Z1027,Z1027⟩,⟨(R u98 Z1754 98),Z5955,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2762,Z6956,Z2762,Z2762⟩⟩,⟨⟨Z565,Z3753,Z565,Z565⟩,⟨(R u119 Z1183 119),Z5180,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z2117,Z6264,Z2117,Z2117⟩,⟨Z2911,Z7371,Z2911,Z2911⟩⟩,⟨⟨Z713,(R Z4735 u8 8),Z713,Z713⟩,⟨(R u91 Z1392 91),Z5400,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2379 u102 102),Z6518,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3144 121),Z7545,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3316,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z906,(R (R Z4865 u8 8) u36 36),Z906,Z906⟩,⟨(R u27 Z1572 27),(R Z5765 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u119 Z2639 119),Z6826,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z393,Z3574,Z393,Z393⟩,⟨(R u85 Z1070 85),Z5066,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1812 u97 97),Z5998,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7003,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3813,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1225 u8 8),(R Z5237 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2220 u108 108),Z6316,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),Z7408,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u7 Z738 7),(R Z4757 u8 8),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1427 91),Z5435,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2438 47),Z6600,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3193,Z7661,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3373,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z932,(R Z4899 u8 8),Z932,Z932⟩,⟨Z1621,Z5798,Z1621,Z1621⟩,⟨(R Z2671 u36 36),Z6862,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3620,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1113,Z5090,Z1113,Z1113⟩,⟨(R u37 Z1883 37),Z6042,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u119 (R Z2856 u117 117) 119),Z7296,(R u119 (R Z2856 u117 117) 119),(R u119 (R Z2856 u117 117) 119)⟩⟩,⟨⟨(R Z669 u69 69),Z3868,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5323,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,Z6380,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7457,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,(R Z4786 u8 8),Z789,Z789⟩,⟨(R u85 Z1493 85),Z5477,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2455,Z6690,Z2455,Z2455⟩,⟨Z3210,Z7708,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z184,Z3425,Z184,Z184⟩,⟨Z992,(R Z4942 u36 36),Z992,Z992⟩,⟨Z1647,Z5847,Z1647,Z1647⟩,⟨Z2692,Z6931,Z2692,Z2692⟩⟩,⟨⟨(R u10 Z484 10),Z3696,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1135,Z5136,Z1135,Z1135⟩,⟨Z2055,Z6088,Z2055,Z2055⟩,⟨(R u119 Z2888 119),Z7335,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨Z685,(R Z4035 u8 8),Z685,Z685⟩,⟨(R Z1357 u74 74),(R Z5375 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2351 u38 38),Z6470,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3096,Z7509,Z3096,Z3096⟩⟩,⟨⟨Z813,(R Z4804 u8 8),Z813,Z813⟩,⟨Z1515,Z5601,Z1515,Z1515⟩,⟨Z2541,Z6764,Z2541,Z2541⟩,⟨Z3273,Z7791,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3278,Z7807,(R u1 Z6 1)⟩,⟨Z818,(R Z4810 u8 8),Z818,Z818⟩,⟨Z1526,Z5628,Z1526,Z1526⟩,⟨(R u98 Z2570 98),Z6771,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z189,Z3447,Z189,Z189⟩,⟨Z1003,Z4957,Z1003,Z1003⟩,⟨Z1652,Z5852,Z1652,Z1652⟩,⟨Z2698,Z6938,Z2698,Z2698⟩⟩,⟨⟨Z534,Z3726,Z534,Z534⟩,⟨Z1140,(R Z5150 u36 36),Z1140,Z1140⟩,⟨(R Z2060 u102 102),Z6234,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u119 Z2893 119),Z7344,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨(R u10 Z690 10),Z4187,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1380 91),(R Z5380 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,Z6482,Z2358,Z2358⟩,⟨(R Z3103 u108 108),Z7518,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3300,Z35,Z35⟩,⟨(R u65 Z859 65),(R (R Z4849 u8 8) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5736,Z1549,Z1549⟩,⟨Z2594,Z6797,Z2594,Z2594⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3508,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1032,Z5032,Z1032,Z1032⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5972,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2774 u38 38),Z6976,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u10 Z579 10),Z3784,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1203,Z5194,Z1203,Z1203⟩,⟨(R u98 Z2160 98),Z6282,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2933 121),Z7385,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z721,(R Z4742 u8 8),Z721,Z721⟩,⟨(R u27 Z1399 27),Z5406,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2388 47),Z6531,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3172,Z7634,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z916,(R Z4879 u8 8),Z916,Z916⟩,⟨(R u91 Z1590 91),(R Z5775 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z6835,Z2651,Z2651⟩⟩,⟨⟨Z398,Z3591,Z398,Z398⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5077,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u98 Z1845 98),Z6014,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 Z2838 119),Z7012,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R Z643 u5 5),Z3827,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1241,(R Z5273 u36 36),Z1241,Z1241⟩,⟨(R u44 Z2229 44),Z6334,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2952 57),Z7428,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z753,(R Z4764 u8 8),Z753,Z753⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨(R u47 Z2443 47),Z6614,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3199,Z7675,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3382,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z954 27),Z4904,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,Z5819,Z1628,Z1628⟩,⟨Z2677,Z6880,Z2677,Z2677⟩⟩,⟨⟨(R u10 Z462 10),Z3649,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u85 Z1124 85),Z5099,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1985 101),Z6058,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2872,Z7304,Z2872,Z2872⟩⟩,⟨⟨Z674,Z3882,Z674,Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5345,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6450,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7465,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4791 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1503,Z5490,Z1503,Z1503⟩,⟨(R (R Z2482 u108 108) u111 111),Z6715,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨(R u119 Z3252 119),Z7722,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3282,Z7837,(R u1 Z11 1)⟩,⟨Z822,(R Z4822 u8 8),Z822,Z822⟩,⟨Z1535,Z5656,Z1535,Z1535⟩,⟨(R u98 Z2577 98),Z6778,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z193,Z3470,Z193,Z193⟩,⟨Z1008,Z4983,Z1008,Z1008⟩,⟨Z1657,Z5863,Z1657,Z1657⟩,⟨(R (R Z2722 u21 21) u55 55),Z6945,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R u91 Z548 91),Z3743,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u7 Z1154 7),Z5165,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u121 Z2093 121),Z6246,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2897,Z7350,Z2897,Z2897⟩⟩,⟨⟨Z700,Z4319,Z700,Z700⟩,⟨(R u91 Z1384 91),Z5387,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,Z6492,Z2365,Z2365⟩,⟨(R u57 Z3116 57),Z7533,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3306,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4856 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),Z5749,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2620 u55 55),Z6803,(R Z2620 u55 55),(R Z2620 u55 55)⟩⟩,⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z3546,(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨Z1036,Z5039,Z1036,Z1036⟩,⟨(R (R Z1787 u36 36) u39 39),Z5985,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R Z2779 u38 38),Z6983,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z596,Z3792,Z596,Z596⟩,⟨Z1210,Z5211,Z1210,Z1210⟩,⟨(R u44 Z2172 44),Z6296,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),Z7396,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u7 Z726 7),(R Z4747 u8 8),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u27 Z1403 27),Z5412,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 (R Z2403 u39 39) 47),Z6578,(R u47 (R Z2403 u39 39) 47),(R u47 (R Z2403 u39 39) 47)⟩,⟨Z3176,Z7640,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R Z4886 u8 8),Z924,Z924⟩,⟨(R u91 Z1597 91),(R Z5783 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2658,Z6850,Z2658,Z2658⟩⟩,⟨⟨(R Z402 u71 71),Z3602,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1106,Z5081,Z1106,Z1106⟩,⟨Z1851,Z6018,Z1851,Z1851⟩,⟨(R u119 Z2842 119),Z7024,(R u119 Z2842 119),(R u119 Z2842 119)⟩⟩,⟨⟨Z654,Z3839,Z654,Z654⟩,⟨Z1249,Z5307,Z1249,Z1249⟩,⟨(R u44 Z2236 44),Z6346,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z7435,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R Z4772 u8 8),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1477,Z5462,Z1477,Z1477⟩,⟨(R u44 Z2447 44),Z6619,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3203,Z7686,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z174,Z3388,Z174,Z174⟩,⟨(R u91 Z973 91),Z4917,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,Z5828,Z1634,Z1634⟩,⟨Z2684,Z6920,Z2684,Z2684⟩⟩,⟨⟨(R u10 Z472 10),Z3666,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1128 85),Z5119,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6067,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2876,Z7311,Z2876,Z2876⟩⟩,⟨⟨(R u10 Z678 10),Z3890,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u10 Z1327 10),(R Z5353 u36 36),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2325 u111 111),Z6458,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3052,Z7478,Z3052,Z3052⟩⟩,⟨⟨Z806,(R Z4795 u8 8),Z806,Z806⟩,⟨Z1507,Z5504,Z1507,Z1507⟩,⟨(R (R Z2486 u108 108) u111 111),Z6720,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,⟨Z3266,Z7770,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3290,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z826,(R Z4834 u8 8),Z826,Z826⟩,⟨Z1540,Z5702,Z1540,Z1540⟩,⟨(R u98 Z2581 98),Z6784,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3479,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1021,(R Z5017 u36 36),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5872,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2757,Z6951,Z2757,Z2757⟩⟩,⟨⟨(R u91 Z557 91),Z3749,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1176 85),Z5172,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2106 121),Z6260,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2902,Z7366,Z2902,Z2902⟩⟩,⟨⟨Z707,Z4659,Z707,Z707⟩,⟨(R u91 Z1389 91),Z5394,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z6503,Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z7540,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3313,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R (R Z4861 u8 8) u36 36),Z898,Z898⟩,⟨(R u27 Z1566 27),(R Z5757 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u119 Z2627 119),Z6821,(R u119 Z2627 119),(R u119 Z2627 119)⟩⟩,⟨⟨Z390,Z3551,Z390,Z390⟩,⟨Z1040,Z5052,Z1040,Z1040⟩,⟨Z1800,Z5994,Z1800,Z1800⟩,⟨Z2797,Z6989,Z2797,Z2797⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3809,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1219,Z5221,Z1219,Z1219⟩,⟨(R u47 Z2188 47),Z6308,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 Z2941 121),Z7403,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 (R u7 Z733 7) 47),(R Z4752 u8 8),(R u47 (R u7 Z733 7) 47),(R u47 (R u7 Z733 7) 47)⟩,⟨(R u91 Z1424 91),Z5432,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩,⟨Z3186,Z7656,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,(R Z4892 u8 8),Z929,Z929⟩,⟨Z1614,Z5789,Z1614,Z1614⟩,⟨(R Z2668 u36 36),Z6857,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z406,Z3614,Z406,Z406⟩,⟨Z1110,Z5085,Z1110,Z1110⟩,⟨(R u98 Z1860 98),Z6038,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u119 (R Z2853 u117 117) 119),Z7035,(R u119 (R Z2853 u117 117) 119),(R u119 (R Z2853 u117 117) 119)⟩⟩,⟨⟨(R Z665 u69 69),Z3861,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1253,Z5319,Z1253,Z1253⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6368,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7443,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,(R Z4781 u8 8),Z778,Z778⟩,⟨(R u85 Z1487 85),(R Z5469 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2452 44),Z6662,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3207,Z7702,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z180,Z3415,Z180,Z180⟩,⟨Z985,Z4933,Z985,Z985⟩,⟨Z1642,Z5839,Z1642,Z1642⟩,⟨Z2689,Z6926,Z2689,Z2689⟩⟩,⟨⟨(R u10 Z481 10),Z3691,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1132,Z5125,Z1132,Z1132⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),Z6078,(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨(R Z2883 u55 55),Z7317,(R Z2883 u55 55),(R Z2883 u55 55)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4007 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1354 u74 74),Z5366,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨Z3074,Z7503,Z3074,Z3074⟩⟩,⟨⟨Z810,(R Z4801 u8 8),Z810,Z810⟩,⟨Z1512,Z5590,Z1512,Z1512⟩,⟨(R u121 Z2523 121),Z6727,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3270,Z7783,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z830,(R Z4841 u8 8),Z830,Z830⟩,⟨Z1545,(R Z5714 u36 36),Z1545,Z1545⟩,⟨Z2585,Z6790,Z2585,Z2585⟩⟩,⟨⟨Z287,Z3491,Z287,Z287⟩,⟨Z1028,Z5022,Z1028,Z1028⟩,⟨(R u98 Z1758 98),Z5956,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2764,Z6958,Z2764,Z2764⟩⟩,⟨⟨(R u10 Z566 10),Z3754,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5183,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u10 Z2124 10),Z6270,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2929 57),Z7373,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z717,(R Z4736 u8 8),Z717,Z717⟩,⟨(R u91 Z1393 91),Z5401,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2380 u102 102),Z6522,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3150 121),Z7553,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3317,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z907,(R Z4869 u8 8),Z907,Z907⟩,⟨(R u91 Z1580 91),(R Z5770 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2644,Z6828,Z2644,Z2644⟩⟩,⟨⟨Z394,Z3575,Z394,Z394⟩,⟨(R u85 Z1073 85),Z5067,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1813 u97 97),Z6000,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7005,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z618,Z3814,Z618,Z618⟩,⟨(R Z1226 u8 8),Z5239,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2221 u108 108) u111 111),Z6318,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R u121 Z2945 121),Z7410,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 (R u7 Z739 7) 47),(R (R Z4758 u8 8) u36 36),(R u47 (R u7 Z739 7) 47),(R u47 (R u7 Z739 7) 47)⟩,⟨(R u91 Z1428 91),Z5436,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2439 47),Z6605,(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3194,Z7663,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z933,(R Z4900 u8 8),Z933,Z933⟩,⟨Z1622,Z5799,Z1622,Z1622⟩,⟨(R Z2673 u36 36),Z6870,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z443 65),Z3642,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1114,Z5091,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z6046,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 (R Z2858 u117 117) 119),Z7298,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨(R Z670 u69 69),Z3874,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5325,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6386,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z2998,Z7458,Z2998,Z2998⟩⟩,⟨⟨Z793,(R Z4787 u8 8),Z793,Z793⟩,⟨Z1496,Z5478,Z1496,Z1496⟩,⟨Z2475,Z6691,Z2475,Z2475⟩,⟨Z3211,Z7709,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z185,Z3441,Z185,Z185⟩,⟨Z995,Z4944,Z995,Z995⟩,⟨Z1648,Z5848,Z1648,Z1648⟩,⟨Z2693,Z6932,Z2693,Z2693⟩⟩,⟨⟨(R u10 Z485 10),Z3699,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1136,Z5141,Z1136,Z1136⟩,⟨Z2056,Z6090,Z2056,Z2056⟩,⟨(R u119 Z2889 119),Z7337,(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨Z686,Z4063,Z686,Z686⟩,⟨(R Z1358 u74 74),(R Z5376 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2353 u38 38),Z6477,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3099 u108 108),Z7511,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z814,(R Z4805 u8 8),Z814,Z814⟩,⟨Z1516,Z5605,Z1516,Z1516⟩,⟨Z2545,Z6765,Z2545,Z2545⟩,⟨Z3274,Z7793,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3279,Z7812,(R u1 Z7 1)⟩,⟨Z819,(R Z4811 u8 8),Z819,Z819⟩,⟨Z1530,Z5634,Z1530,Z1530⟩,⟨Z2571,Z6773,Z2571,Z2571⟩⟩,⟨⟨Z190,Z3449,Z190,Z190⟩,⟨Z1004,Z4959,Z1004,Z1004⟩,⟨Z1653,Z5853,Z1653,Z1653⟩,⟨Z2699,Z6940,Z2699,Z2699⟩⟩,⟨⟨(R u91 Z541 91),Z3727,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1141,(R Z5153 u36 36),Z1141,Z1141⟩,⟨(R Z2061 u102 102),Z6235,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u119 Z2894 119),Z7345,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z691,Z4239,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5382,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,Z6489,Z2359,Z2359⟩,⟨(R u57 Z3106 57),Z7519,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3302,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4852 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,Z5737,Z1550,Z1550⟩,⟨Z2604,Z6798,Z2604,Z2604⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3539,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1033,Z5033,Z1033,Z1033⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5974,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2776 u38 38),Z6978,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3786,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1205,Z5197,Z1205,Z1205⟩,⟨(R (R Z2166 u74 74) u108 108),Z6284,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2934 121),Z7387,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4743 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1400 27),Z5407,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2389 47),Z6532,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3173,Z7635,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z920,(R Z4881 u8 8),Z920,Z920⟩,⟨(R u91 Z1591 91),(R Z5776 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,Z6836,Z2652,Z2652⟩⟩,⟨⟨Z399,Z3593,Z399,Z399⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5078 u36 36),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u98 Z1847 98),Z6015,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u119 Z2839 119),Z7013,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R Z644 u5 5),Z3830,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1243,Z5285,Z1243,Z1243⟩,⟨(R u44 Z2230 44),Z6335,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2953 57),Z7430,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4768 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1469 u21 21),Z5452,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 Z2444 47),Z6616,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3200,Z7677,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3384,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z964 91),Z4908,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1629,Z5820,Z1629,Z1629⟩,⟨Z2679,Z6882,Z2679,Z2679⟩⟩,⟨⟨(R u10 Z463 10),Z3651,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1125 85),Z5100,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6060,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨Z2873,Z7306,Z2873,Z2873⟩⟩,⟨⟨Z675,Z3883,Z675,Z675⟩,⟨Z1307,Z5346,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6451,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7467,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4792 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1504,Z5491,Z1504,Z1504⟩,⟨(R (R Z2483 u108 108) u111 111),Z6716,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨(R Z3260 u111 111),Z7727,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3283,Z7839,(R u1 Z15 1)⟩,⟨Z823,(R Z4827 u8 8),Z823,Z823⟩,⟨Z1536,(R Z5665 u36 36),Z1536,Z1536⟩,⟨Z2578,Z6779,Z2578,Z2578⟩⟩,⟨⟨Z247,Z3471,Z247,Z247⟩,⟨Z1011,Z4984,Z1011,Z1011⟩,⟨Z1658,Z5869,Z1658,Z1658⟩,⟨Z2753,Z6947,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z550 91),Z3745,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u7 Z1156 7),Z5166,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u121 Z2096 121),Z6248,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2898,Z7352,Z2898,Z2898⟩⟩,⟨⟨Z701,Z4327,Z701,Z701⟩,⟨(R u91 Z1385 91),Z5388,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z6498,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z7535,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R Z4857 u8 8),Z883,Z883⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u119 Z2621 119),Z6805,(R u119 Z2621 119),(R u119 Z2621 119)⟩⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),Z3547,(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨Z1037,Z5043,Z1037,Z1037⟩,⟨(R (R Z1788 u36 36) u39 39),Z5986,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2790,Z6984,Z2790,Z2790⟩⟩,⟨⟨Z608,Z3793,Z608,Z608⟩,⟨Z1212,Z5214,Z1212,Z1212⟩,⟨(R u47 (R u44 Z2175 44) 47),Z6302,(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,⟨(R u121 Z2938 121),Z7399,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u47 Z728 47),(R Z4748 u8 8),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1421 91),Z5413,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 (R Z2404 u39 39) 47),Z6580,(R u47 (R Z2404 u39 39) 47),(R u47 (R Z2404 u39 39) 47)⟩,⟨Z3178,Z7642,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z925,(R Z4887 u8 8),Z925,Z925⟩,⟨(R u91 Z1598 91),(R Z5784 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2660,Z6852,Z2660,Z2660⟩⟩,⟨⟨(R Z403 u71 71),Z3603,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1107,Z5082,Z1107,Z1107⟩,⟨Z1854,Z6019,Z1854,Z1854⟩,⟨(R u119 Z2850 119),Z7026,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z656,Z3841,Z656,Z656⟩,⟨Z1250,Z5314,Z1250,Z1250⟩,⟨(R u44 Z2239 44),Z6354,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z7436,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z4774 u8 8) u36 36),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R u85 Z1481 85),(R Z5465 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2448 44),Z6620,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3204,Z7697,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z175,Z3390,Z175,Z175⟩,⟨(R u91 Z977 91),Z4926,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,Z5832,Z1635,Z1635⟩,⟨Z2686,Z6921,Z2686,Z2686⟩⟩,⟨⟨(R u10 Z475 10),Z3670,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1129 85),Z5120,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6068,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2877,Z7312,Z2877,Z2877⟩⟩,⟨⟨Z679,Z3891,Z679,Z679⟩,⟨Z1329,Z5357,Z1329,Z1329⟩,⟨Z2329,Z6459,Z2329,Z2329⟩,⟨(R u44 Z3066 44),Z7483,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z807,(R Z4796 u8 8),Z807,Z807⟩,⟨Z1508,Z5505,Z1508,Z1508⟩,⟨(R Z2487 u108 108),Z6722,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3267,Z7772,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z827,(R Z4835 u8 8),Z827,Z827⟩,⟨Z1541,(R Z5709 u36 36),Z1541,Z1541⟩,⟨Z2582,Z6785,Z2582,Z2582⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3483,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1022,(R Z5018 u36 36),Z1022,Z1022⟩,⟨(R u98 Z1752 98),Z5953,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2758,Z6953,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z558 91),Z3750,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5174,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u121 Z2109 121),Z6262,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2903,Z7367,Z2903,Z2903⟩⟩,⟨⟨Z711,(R Z4733 u8 8),Z711,Z711⟩,⟨(R u91 Z1390 91),Z5397,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2376 u102 102),Z6504,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3138 121),Z7542,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3314,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z904,(R (R Z4863 u8 8) u36 36),Z904,Z904⟩,⟨(R u27 Z1570 27),(R Z5761 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u119 Z2632 119),Z6823,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨Z391,Z3564,Z391,Z391⟩,⟨Z1041,Z5060,Z1041,Z1041⟩,⟨Z1801,Z5995,Z1801,Z1801⟩,⟨(R (R Z2800 u102 102) u117 117),Z6991,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3810,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1222 u8 8),Z5224,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2217 u108 108) u111 111),Z6313,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R u121 Z2942 121),Z7405,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 Z734 47),(R Z4755 u8 8),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u91 Z1425 91),(R Z5433 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 (R u44 Z2436 44) 47),Z6592,(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,⟨Z3187,Z7657,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3359,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,(R Z4894 u8 8),Z930,Z930⟩,⟨Z1618,Z5792,Z1618,Z1618⟩,⟨Z2669,Z6859,Z2669,Z2669⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3615,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1111,Z5086,Z1111,Z1111⟩,⟨Z1863,Z6040,Z1863,Z1863⟩,⟨(R u119 (R Z2854 u117 117) 119),Z7293,(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨(R Z666 u69 69),Z3862,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5320,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6370,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7453,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z780,(R Z4784 u8 8),Z780,Z780⟩,⟨(R u85 Z1488 85),(R Z5470 u36 36),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u44 Z2453 44),Z6670,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3208,Z7704,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z181,Z3417,Z181,Z181⟩,⟨Z989,Z4935,Z989,Z989⟩,⟨Z1644,Z5840,Z1644,Z1644⟩,⟨Z2690,Z6928,Z2690,Z2690⟩⟩,⟨⟨(R u10 Z482 10),Z3692,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1133,Z5127,Z1133,Z1133⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6080,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u119 Z2886 119),Z7332,(R u119 Z2886 119),(R u119 Z2886 119)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4023 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1355,Z5367,Z1355,Z1355⟩,⟨Z2348,Z6463,Z2348,Z2348⟩,⟨Z3089,Z7504,Z3089,Z3089⟩⟩,⟨⟨Z811,(R Z4802 u8 8),Z811,Z811⟩,⟨Z1513,Z5591,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z6728,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z7784,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z833 1),(R Z4842 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1546,Z5728,Z1546,Z1546⟩,⟨(R u98 Z2586 98),Z6792,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R Z294 u69 69),Z3493,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1029,Z5026,Z1029,Z1029⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5966,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2766,Z6971,Z2766,Z2766⟩⟩,⟨⟨(R u44 Z574 44),Z3756,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5184,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u44 Z2129 44),Z6272,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2930 121),Z7374,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4738 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1394,Z5403,Z1394,Z1394⟩,⟨(R Z2381 u102 102),Z6524,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3155 u117 117),Z7554,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z908,(R Z4872 u8 8),Z908,Z908⟩,⟨(R u91 Z1584 91),(R Z5771 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,Z6830,Z2647,Z2647⟩⟩,⟨⟨Z395,Z3577,Z395,Z395⟩,⟨(R u85 Z1079 85),Z5069,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1814 u97 97),Z6006,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7006,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z621,Z3816,Z621,Z621⟩,⟨(R Z1227 u8 8),Z5264,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2224 44),Z6320,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2949 57),Z7423,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 (R u7 Z742 7) 47),(R Z4759 u8 8),(R u47 (R u7 Z742 7) 47),(R u47 (R u7 Z742 7) 47)⟩,⟨(R u91 Z1429 91),Z5439,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 (R u44 Z2440 44) 47),Z6606,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,⟨Z3195,Z7664,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3376,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z934,(R Z4901 u8 8),Z934,Z934⟩,⟨Z1623,Z5811,Z1623,Z1623⟩,⟨Z2674,Z6871,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z447 65),Z3644,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1115,Z5094,Z1115,Z1115⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6048,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2859,Z7299,Z2859,Z2859⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5333,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),Z6388,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7460,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4788 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1500,Z5481,Z1500,Z1500⟩,⟨Z2476,Z6692,Z2476,Z2476⟩,⟨(R Z3233 u55 55),Z7711,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z186,Z3443,Z186,Z186⟩,⟨Z1000,Z4945,Z1000,Z1000⟩,⟨Z1649,Z5849,Z1649,Z1649⟩,⟨Z2694,Z6934,Z2694,Z2694⟩⟩,⟨⟨(R u27 Z518 27),Z3701,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1137,Z5144,Z1137,Z1137⟩,⟨Z2057,Z6098,Z2057,Z2057⟩,⟨(R u119 Z2890 119),Z7339,(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨Z687,Z4127,Z687,Z687⟩,⟨(R u27 Z1377 27),(R Z5377 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),Z6478,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3100,Z7513,Z3100,Z3100⟩⟩,⟨⟨Z815,(R Z4806 u8 8),Z815,Z815⟩,⟨Z1517,(R Z5609 u36 36),Z1517,Z1517⟩,⟨Z2554,Z6767,Z2554,Z2554⟩,⟨Z3275,Z7795,Z3275,Z3275⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43842 ok43842)
