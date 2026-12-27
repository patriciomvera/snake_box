import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s21518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320024813612) (lf 57349) (lf 57349)) (node (lf 1333096279248805926) (lf 9150422825756193669166) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 1794243) (lf 16980599003)) (node (node (lf 95118293082253) (lf 1026943873429831776) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783081) (lf 122054918258696) (lf 106114751783081) (lf 106114751783081)) (lf 15101141145) (lf 3375385)) (node (node (lf 1261038684137005078) (lf 1135032460087623780) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12819325083) (lf 129751902421006) (lf 12819325083) (lf 12819325083)) (lf 134706081079493) (lf 3342673)) (node (node (lf 122606218076303) (lf 9150395794262824747036) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362575905) (lf 8707746011679214305340) (lf 4362575905) (lf 4362575905)) (lf 9298240007367613317292) (lf 117660831580246))) (node (node (node (lf 4630585349) (lf 954870335466537012) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 9371846811632964010042) (lf 59927477755949) (lf 59927477755949)) (lf 2752584) (lf 2089087)) (node (node (lf 927837191354318991) (lf 138554572824700) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8855301943827497320616) (lf 78074720927756) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16846119067) (lf 3408169)) (node (node (lf 50029725442067) (lf 6862945483724127797272) (lf 50029725442067) (lf 50029725442067)) (node (lf 68723570810925) (lf 108862389141536) (lf 68723570810925) (lf 68723570810925)) (lf 15504023721) (lf 3391845)) (node (node (lf 53328528777241) (lf 8486529180390187106332) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 9372026984762365821102) (lf 1026927927625547800))) (node (node (node (lf 10134560903) (lf 954870336271843392) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 9371909869724328706120) (lf 61026184060967) (lf 61026184060967)) (lf 1745093) (lf 8523817025)) (node (node (lf 792721505079361672) (lf 1144001176435408926) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515671) (lf 130851279847436) (lf 1515671) (lf 1515671)) (lf 140202699579599) (lf 3359031)) (node (node (lf 1279055281669775372) (lf 1144046256949018648) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 139101174472861) (lf 103365904662576) (lf 139101174472861) (lf 139101174472861)) (lf 1117024664420122792) (lf 3342703)) (node (node (lf 123705863938201) (lf 8486313008707584557086) (lf 123705863938201) (lf 123705863938201)) (lf 12027664485213765386246) (lf 2056403) (lf 878307491057238046))) (node (node (node (lf 92919001391241) (lf 1135017070347386952) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 1144052859924365436) (lf 11745419407) (lf 11745419407)) (lf 14430150857) (lf 3178761)) (node (node (lf 954862087519223940) (lf 131954281414720) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622761) (lf 87970459942926) (lf 12416622761) (lf 12416622761)) (lf 6913040483) (lf 3547567)) (node (node (lf 52229017165839) (lf 9297915703657241051164) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341871) (lf 122059079008326) (lf 8523341871) (lf 8523341871)) (lf 1941613) (lf 3391869)) (node (node (lf 2751782947) (lf 6862999535715749363752) (lf 2751782947) (lf 2751782947)) (lf 1646791) (lf 16712114357) (lf 1026927928699289640)))) (node (node (node (node (lf 1106053) (lf 900827139535339566) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 8264979113515059462196) (lf 11342766217) (lf 11342766217)) (lf 15906480325) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 1135030264486920288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607919) (lf 103363220307976) (lf 132504104607919) (lf 132504104607919)) (lf 1117010369560772760) (lf 3490073)) (node (node (lf 10805780631) (lf 139654084034686) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026805) (lf 103364428267546) (lf 35738222026805) (lf 35738222026805)) (lf 61029808136231) (lf 3490133)) (node (node (lf 8191075032088930599054) (lf 8264979100320919928860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421857) (lf 130854501072956) (lf 106115691421857) (lf 106115691421857)) (lf 1648378493627318318) (lf 16107724944))) (node (node (node (lf 13221568645) (lf 131954483036212) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 9150611983537613340730) (lf 12685025453) (lf 12685025453)) (lf 6107603027) (lf 69827243663455)) (node (node (lf 97316511015053) (lf 1144052856904466556) (lf 97316511015053) (lf 97316511015053)) (node (lf 169328817668149) (lf 84671790792716) (lf 169328817668149) (lf 169328817668149)) (lf 69825498701911) (lf 3440941)) (node (node (lf 120409073901723) (lf 7379535382582227583000) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187757) (lf 130852622024736) (lf 106115557187757) (lf 106115557187757)) (lf 16711999689) (lf 3359079)) (node (node (lf 10625756967207516209176) (lf 9298194926834138529820) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1613893) (lf 132507192107185) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 1035935129564659776) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1144046260170244168) (lf 61026049777679) (lf 61026049777679)) (lf 1540282755446358038) (lf 8389402689)) (node (node (lf 1269907) (lf 900814493138354220) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 107761535320076) (lf 1515577) (lf 1515577)) (lf 8265145767599913156766) (lf 3506487)) (node (node (lf 10537361549) (lf 7895918118056491204636) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 130853695766576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1117024664285675688) (lf 3506547)) (node (node (lf 106113677861009) (lf 8412553054010376405022) (lf 106113677861009) (lf 106113677861009)) (lf 7896134315035445444742) (lf 8121131109) (lf 1026927928028200990))) (node (node (node (lf 7379382255801213173892) (lf 1026937276360065108) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715618958) (lf 76974940848136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711950551) (lf 3178765)) (node (node (lf 5838675991) (lf 1135017066924834888) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 108861181181966) (lf 12953526425) (lf 12953526425)) (lf 8634112179769926238370) (lf 3342661)) (node (node (lf 86441664369572614550765582) (lf 8412490002516081475612) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575583) (lf 1933420) (lf 12953575583) (lf 12953575583)) (lf 1639370194860933164) (lf 3309953)) (node (node (lf 11745435815) (lf 9150422822457658785832) (lf 11745435815) (lf 11745435815)) (lf 13490495625) (lf 16443547861) (lf 1144021519011135528)))) (node (node (node (node (lf 1204359) (lf 1035935128356700206) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 9297996781644673400884) (lf 828759099802173576) (lf 828759099802173576)) (lf 14966972615) (lf 8389500989)) (node (node (lf 1215988393071165446) (lf 1117018065000661092) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 106114751766673) (lf 108860778528776) (lf 106114751766673) (lf 106114751766673)) (lf 8255168603) (lf 3490077)) (node (node (lf 12416458905) (lf 8264843990133075312664) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 96767358402586) (lf 33539064504349) (lf 33539064504349)) (lf 1612349146650951718) (lf 3473751)) (node (node (lf 1318945) (lf 9298059818845317169180) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 8781713136357328388164) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735783) (lf 878294296514854936))) (node (node (node (lf 1105927) (lf 878307492936286266) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 9298276008120105762874) (lf 15906349229) (lf 15906349229)) (lf 1744981) (lf 140204511707326)) (node (node (lf 88520417976457) (lf 1008892088102420508) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685090997) (lf 87970325725196) (lf 12685090997) (lf 12685090997)) (lf 12913288357932669026390) (lf 3211569)) (node (node (lf 981886983818403986) (lf 8412553050711841521688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399599773) (lf 8191201133424225517600) (lf 103916399599773) (lf 103916399599773)) (lf 16175112361) (lf 3539303)) (node (node (lf 88521357598865) (lf 9298275991627431346204) (lf 88521357598865) (lf 88521357598865)) (lf 125908377247941) (lf 1007733) (lf 963877533110681628))) (node (node (node (lf 7305658333200028598407) (lf 1144021520621748288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 9150621006130030886998) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134471) (lf 1729451534196670528)) (node (node (lf 14295474329) (lf 1026915282704957484) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 8781541968785162420236) (lf 8120639541) (lf 8120639541)) (lf 9371950412022486253726) (lf 3440955)) (node (node (lf 12684894365) (lf 9297870667660967264284) (lf 12684894365) (lf 12684894365)) (node (lf 4362592315) (lf 122058407919676) (lf 4362592315) (lf 4362592315)) (lf 16040960235) (lf 3408249)) (node (node (lf 7084274890716363292816) (lf 9371846796239801221150) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1646665) (lf 8389566549) (lf 1135014319085289502))) (node (node (node (lf 7379454317793767399556) (lf 1135023667417153620) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 84671522357256) (lf 35737416622121) (lf 35737416622121)) (lf 16711868569) (lf 3326221)) (node (node (lf 10671546515) (lf 1008923973939626070) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 130851414065166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1603345246266892386) (lf 3342663)) (node (node (lf 122606352326811) (lf 8264925057125391384604) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 130857722298476) (lf 17114325179) (lf 17114325179)) (lf 139104396091565) (lf 107213659177000)) (node (node (lf 15503515811) (lf 9371846803936382615596) (lf 15503515811) (lf 15503515811)) (lf 1486246157188874250) (lf 206716307144760) (lf 878307491996762156)))) (node (node (node (node (lf 1597587) (lf 1144021519413788718) (lf 1597587) (lf 1597587)) (node (lf 128655344107682) (lf 9150620987438333214772) (lf 128655344107682) (lf 128655344107682)) (lf 14966972559) (lf 139105000128748)) (node (node (lf 96217938927759) (lf 1117019164512288870) (lf 96217938927759) (lf 96217938927759)) (node (lf 132504104607913) (lf 129751499767816) (lf 132504104607913) (lf 132504104607913)) (lf 14967070931) (lf 3326241)) (node (node (lf 1515673) (lf 6862900447727854010392) (lf 1515673) (lf 1515673)) (node (lf 68723570860061) (lf 122056126218266) (lf 68723570860061) (lf 68723570860061)) (lf 15503777959) (lf 3277151)) (node (node (lf 35736342749209) (lf 9371909845535072895004) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194036617376) (lf 130857722298476) (lf 869299194036617376) (lf 869299194036617376)) (lf 140203773452463) (lf 878307490654584856))) (node (node (node (lf 1543626759) (lf 1116999922454822970) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 1117024661869101120) (lf 130304812884109) (lf 130304812884109)) (lf 14295916741) (lf 8523849849)) (node (node (lf 720655664502898824) (lf 963857191340261406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 319511) (lf 108861046964236) (lf 319511) (lf 319511)) (lf 140202833862871) (lf 3424565)) (node (node (lf 33537319477275) (lf 9371846792941266337816) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138589) (lf 122056528871456) (lf 106115557138589) (lf 106115557138589)) (lf 16712081577) (lf 3342701)) (node (node (lf 123705863954577) (lf 9371720695450234617886) (lf 123705863954577) (lf 123705863954577)) (lf 8412670170696942895236) (lf 2056437) (lf 131954482839580))) (node (node (node (lf 9740205143286557491204) (lf 1026930679290298440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 1144046261780856928) (lf 16040468655) (lf 16040468655)) (lf 122609976631495) (lf 3416479)) (node (node (lf 810733705035399300) (lf 1144008873016803372) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825541145) (lf 8781650055176219508748) (lf 3825541145) (lf 3825541145)) (lf 6510338081) (lf 3350935)) (node (node (lf 1302559) (lf 6641584557038233780252) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 122058944790596) (lf 4228341807) (lf 4228341807)) (lf 16846282987) (lf 3506553)) (node (node (lf 159435763007523) (lf 9298167906335885885470) (lf 159435763007523) (lf 159435763007523)) (lf 4899512329) (lf 7852433461) (lf 878307491728326696))) (node (node (node (lf 1155085) (lf 131955758227542) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430824) (lf 103363220307976) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 16711852233) (lf 3260687)) (node (node (lf 18143619768329) (lf 131956428898400) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819341499) (lf 107761669537806) (lf 12819341499) (lf 12819341499)) (lf 130307497681093) (lf 3178833)) (node (node (lf 122606352326799) (lf 6862999529118679597084) (lf 122606352326799) (lf 122606352326799)) (node (lf 1581121) (lf 122057602613296) (lf 1581121) (lf 1581121)) (lf 9298240007368016167084) (lf 107214867136570)) (node (node (lf 8486285992611741450374) (lf 1135039059036438572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925325) (lf 8523849851) (lf 1008913530458210348))))) (node (node (node (node (node (lf 155655) (lf 1144021519279570988) (lf 155655) (lf 155655)) (node (lf 1333096278779019272) (lf 9371846805035894243374) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1925315) (lf 16980598971)) (node (node (lf 112711552868493) (lf 1035951072684589152) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524493969) (lf 129751499767816) (lf 97318524493969) (lf 97318524493969)) (lf 16711950489) (lf 3408153)) (node (node (lf 1261038683667218440) (lf 131956831551590) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16845856923) (lf 130851414065166) (lf 16845856923) (lf 16845856923)) (lf 1099008066820260036) (lf 3375445)) (node (node (lf 122606218043535) (lf 9297969746852769595420) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362477601) (lf 108864268189756) (lf 4362477601) (lf 4362477601)) (lf 1957999) (lf 123158389719136))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 9150548933142830039098) (lf 59926672416781) (lf 59926672416781)) (lf 2752608) (lf 8523735135)) (node (node (lf 927837191354310790) (lf 139654084452478) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8855234388183685070992) (lf 6493893502061884063756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1126021967331868826) (lf 3457321)) (node (node (lf 85232590831888008332066826) (lf 6862999526919656341528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810909) (lf 1310752) (lf 68723570810909) (lf 68723570810909)) (lf 16712081639) (lf 3424613)) (node (node (lf 53330676293657) (lf 9150611967044938924060) (lf 53330676293657) (lf 53330676293657)) (lf 1630403) (lf 9372026984762097385646) (lf 131954482806808))) (node (node (node (lf 11208302727) (lf 963877535526600768) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 9371954905720602493000) (lf 34637904994319) (lf 34637904994319)) (lf 2007253) (lf 8523620417)) (node (node (lf 1204243) (lf 774711504548495400) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 7305703363693911605260) (lf 1564839) (lf 1564839)) (lf 140202699579551) (lf 3408183)) (node (node (lf 10805813403) (lf 9298275989428408090648) (lf 10805813403) (lf 10805813403)) (node (lf 139100905971885) (lf 107763951239216) (lf 139100905971885) (lf 139100905971885)) (lf 1080990369708572840) (lf 3482023)) (node (node (lf 106113677893777) (lf 9150395795362336374814) (lf 106113677893777) (lf 106113677893777)) (lf 12027736542807803314182) (lf 137455329886418) (lf 954870333990141982))) (node (node (node (lf 110511187435657) (lf 1144024269602144328) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226767) (lf 76974940848136) (lf 12819226767) (lf 12819226767)) (lf 16711868629) (lf 3211529)) (node (node (lf 954862087519273092) (lf 963880281084444744) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622745) (lf 96766553096206) (lf 12416622745) (lf 12416622745)) (lf 6778806307) (lf 3178821)) (node (node (lf 52228882915343) (lf 7379472334386467536924) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 129755660517446) (lf 8523341855) (lf 8523341855)) (lf 59930565189677) (lf 3416479)) (node (node (lf 3154452519) (lf 8486313014205142695976) (lf 3154452519) (lf 3154452519)) (lf 13490512009) (lf 16980549861) (lf 131954482937896)))) (node (node (node (node (lf 1204357) (lf 954870335063883822) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 8412553066105004310580) (lf 12416589993) (lf 12416589993)) (lf 13758931085) (lf 16846119099)) (node (node (lf 918828892453732493) (lf 1144037463741677664) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849681) (lf 107761266884616) (lf 132503030849681) (lf 132503030849681)) (lf 1117015867253129368) (lf 3522841)) (node (node (lf 10268893321) (lf 5829873772398985314328) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 108861986488346) (lf 35738222026797) (lf 35738222026797)) (lf 1612349146651181126) (lf 3359063)) (node (node (lf 8191210140627843104918) (lf 8412553052910864777244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 122058944790596) (lf 106115691323553) (lf 106115691323553)) (lf 1648386740300103726) (lf 136352529252472))) (node (node (node (lf 1155205) (lf 1116999922052169780) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 9298185936127558189114) (lf 11879686285) (lf 11879686285)) (lf 14430150867) (lf 69826438225983)) (node (node (lf 88520417992841) (lf 774704907478728732) (lf 88520417992841) (lf 88520417992841)) (node (lf 1387172460931514421) (lf 84671790792716) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 53332690001951) (lf 3408175)) (node (node (lf 837756402579759250) (lf 7822257240352062128152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 96767761055776) (lf 106115557187741) (lf 106115557187741)) (lf 16711999657) (lf 3408231)) (node (node (lf 88521357631633) (lf 1117024659453181980) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 16175194289) (lf 878307490923020316))) (node (node (node (lf 13355835527) (lf 131954483134528) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 9372081006510169096264) (lf 61027123585039) (lf 61027123585039)) (lf 1540278906820018198) (lf 8120967233)) (node (node (lf 1728659) (lf 954857688666898476) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 8191237151226128269324) (lf 4362543157) (lf 4362543157)) (lf 9371954918371161194654) (lf 3522871)) (node (node (lf 12684861595) (lf 8264852999531353325596) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 107764756545596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7449976939) (lf 3539315)) (node (node (lf 123705863905425) (lf 8486340030305348829214) (lf 123705863905425) (lf 123705863905425)) (lf 8486430125394151096454) (lf 8121131093) (lf 1035935127282958366))) (node (node (node (lf 7379454313395251101828) (lf 1035944475614822484) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 78074452492296) (lf 1450033) (lf 1450033)) (lf 15101255833) (lf 3195149)) (node (node (lf 5838725143) (lf 1144024266179592264) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 1163278) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3162439)) (node (node (lf 88521357615255) (lf 9150359765465805717532) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 1949806) (lf 17114341567) (lf 17114341567)) (lf 1639378441399517228) (lf 107212585435160)) (node (node (lf 11342766215) (lf 9297996775047603634216) (lf 11342766215) (lf 11342766215)) (lf 13490495625) (lf 16443547829) (lf 878297596391964716)))) (node (node (node (node (lf 1335431) (lf 131954482987054) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 9371846808334429126708) (lf 102266259734690) (lf 102266259734690)) (lf 16040714439) (lf 14020088513050675347516)) (node (node (lf 1215997189164187654) (lf 1135032463510175844) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 132504104607917) (lf 8191246156226359771144) (lf 132504104607917) (lf 132504104607917)) (lf 6376087579) (lf 3359007)) (node (node (lf 1319065) (lf 8486204919017992585240) (lf 1319065) (lf 1319065)) (node (lf 68723570860085) (lf 103364428267546) (lf 68723570860085) (lf 68723570860085)) (lf 16040911075) (lf 3490135)) (node (node (lf 18144022470681) (lf 9371846795140289593372) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305118384) (lf 129755660517446) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507192058031) (lf 878296495538143256))) (node (node (node (lf 1006706695) (lf 900827140340645946) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 8486511185782886891584) (lf 15906218125) (lf 15906218125)) (lf 1531287650685304900) (lf 140204511576254)) (node (node (lf 97316510998665) (lf 1026906486611935260) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443220149) (lf 96766418878476) (lf 16443220149) (lf 16443220149)) (lf 12913153249393756520478) (lf 3309873)) (node (node (lf 981886983952621714) (lf 8486340027006813945880) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 8707709967489032486944) (lf 139100906021037) (lf 139100906021037)) (lf 16711983305) (lf 3178861)) (node (node (lf 106113677910169) (lf 6862945487022662680606) (lf 106113677910169) (lf 106113677910169)) (lf 8412670172896167502018) (lf 958563) (lf 1008913529384468508))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1144046261109768278) (lf 11879702695) (lf 11879702695)) (lf 14967038151) (lf 3162371)) (node (node (lf 12147957893) (lf 131952939237420) (lf 12147957893) (lf 12147957893)) (node (lf 4362543145) (lf 122055186694156) (lf 4362543145) (lf 4362543145)) (lf 1843297) (lf 3473723)) (node (node (lf 103914654638221) (lf 9371657643955939688476) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592303) (lf 130854501072956) (lf 4362592303) (lf 4362592303)) (lf 15906726115) (lf 3424633)) (node (node (lf 8264866511433774596240) (lf 8265105202209998159902) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4899528773) (lf 8389566517) (lf 1144021518340046878))) (node (node (node (lf 106507) (lf 1144030866671910996) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 87970057289736) (lf 35737416605737) (lf 35737416605737)) (lf 15101239497) (lf 3162383)) (node (node (lf 14429708439) (lf 131955757809750) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 96766553096206) (lf 1531963) (lf 1531963)) (lf 1603345245797105732) (lf 3162443)) (node (node (lf 88521357582479) (lf 8486285986010308657180) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 107763951239216) (lf 12819226783) (lf 12819226783)) (lf 132507057627309) (lf 107213927612460)) (node (node (lf 11745419399) (lf 8265105209906579554348) (lf 11745419399) (lf 11745419399)) (lf 1695949) (lf 2040053) (lf 900827139401121836)))) (node (node (node (node (lf 1597603) (lf 878304193998700596) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 9298276004821570879540) (lf 128655344124066) (lf 128655344124066)) (lf 16040714383) (lf 139105000128700)) (node (node (lf 783713206245908614) (lf 1135033563021803622) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132503030800529) (lf 130851011411976) (lf 132503030800529) (lf 132503030800529)) (lf 16846151899) (lf 3391779)) (node (node (lf 10805780617) (lf 8264852997332330070040) (lf 10805780617) (lf 10805780617)) (node (lf 35738221977645) (lf 129752707727386) (lf 35738221977645) (lf 35738221977645)) (lf 1071983720075411622) (lf 3318163)) (node (node (lf 53328528793625) (lf 1080987066340999196) (lf 53328528793625) (lf 53328528793625)) (lf 869298094524989600) (lf 9372026984762366017742) (lf 900827138058944536))) (node (node (node (lf 2617368583) (lf 1135014320964337722) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 1135039060378615872) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1745107) (lf 8523849825)) (node (node (lf 792713258540826760) (lf 1008893187614048286) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1396149973103722518) (lf 1146892) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123710025162911) (lf 3473717)) (node (node (lf 33537051025421) (lf 1080987066072563736) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 129753110380576) (lf 139101174472885) (lf 139101174472885)) (lf 16174882985) (lf 3211631)) (node (node (lf 123708011454623) (lf 8264925058224903012382) (lf 123708011454623) (lf 123708011454623)) (lf 8412670172895966150788) (lf 2007267) (lf 1116999920441557020))) (node (node (node (lf 9740205152082650513412) (lf 1035937878545055816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 9298276031209849946212) (lf 97318524477583) (lf 97318524477583)) (lf 122609976631447) (lf 3514795)) (node (node (lf 954848893111255172) (lf 131953073455150) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639529) (lf 84671925010446) (lf 8120639529) (lf 8120639529)) (lf 794657) (lf 3375425)) (node (node (lf 18144022454287) (lf 6862945485923151052828) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 129755526299716) (lf 4228341791) (lf 4228341791)) (lf 1958123) (lf 3539321)) (node (node (lf 1368227) (lf 9150611968144450551838) (lf 1368227) (lf 1368227)) (lf 13490512069) (lf 16980582645) (lf 900827139132686376))) (node (node (node (lf 1206980094170578948) (lf 1117010368419266646) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381414440) (lf 107761266884616) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 14295834777) (lf 3293455)) (node (node (lf 31338296188937) (lf 1117015862554853472) (lf 31338296188937) (lf 31338296188937)) (node (lf 105016045559963) (lf 8707745986390446866446) (lf 105016045559963) (lf 105016045559963)) (lf 16443613413) (lf 3211601)) (node (node (lf 122608365609119) (lf 8264952078723155656732) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592289) (lf 129754184122416) (lf 4362592289) (lf 4362592289)) (lf 8855504637150434525356) (lf 107215269789760)) (node (node (lf 1384489) (lf 9372062976718496792620) (lf 1384489) (lf 1384489)) (lf 1695939) (lf 8389615675) (lf 1026927928967725100))))) (node (node (node (node (node (lf 548871) (lf 878300895061114926) (lf 548871) (lf 548871)) (node (lf 10920724719606218145800) (lf 7379535397975390371892) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1925339) (lf 17114816747)) (node (node (lf 774704907479523460) (lf 131956429316192) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030849705) (lf 130851011411976) (lf 132503030849705) (lf 132503030849705)) (lf 16711753881) (lf 3424537)) (node (node (lf 10330428900450345598984) (lf 136355549151352) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004373065261210) (lf 87971265249306) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1892455) (lf 3391829)) (node (node (lf 122608365592719) (lf 7379535384781250838556) (lf 122608365592719) (lf 122608365592719)) (node (lf 96716463925156082222497824) (lf 122058407919676) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 69826438291503) (lf 125357412974692))) (node (node (node (lf 9463472261) (lf 1026927929504596020) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 1080987068354265146) (lf 59927477723149) (lf 59927477723149)) (lf 22549364808) (lf 8523735103)) (node (node (lf 79724190736521) (lf 1135043458626453624) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827497320592) (lf 7305550241306580729868) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1826911) (lf 3506473)) (node (node (lf 102815008792731) (lf 8486313005409049673752) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570745373) (lf 122056528871456) (lf 68723570745373) (lf 68723570745373)) (lf 16175128777) (lf 3457381)) (node (node (lf 10625756967207516225564) (lf 9298185919634883772444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1728707) (lf 9372022478413690945710) (lf 1116999920173121560))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 9371972920119112007752) (lf 61027123601455) (lf 61027123601455)) (lf 1761367) (lf 8389599329)) (node (node (lf 1234031379621265427) (lf 131952670801960) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1564823) (lf 8191147079233580695564) (lf 1564823) (lf 1564823)) (lf 140202699514015) (lf 3424567)) (node (node (lf 88521223397517) (lf 6641539521041959993372) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905971869) (lf 108863462883376) (lf 139100905971869) (lf 139100905971869)) (lf 1117019166727536808) (lf 3391859)) (node (node (lf 123705863938193) (lf 9297969747952281223198) (lf 123705863938193) (lf 123705863938193)) (lf 12027736550504384708614) (lf 2007157) (lf 963877533244899358))) (node (node (node (lf 110512261177481) (lf 963886881576763476) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040452239) (lf 7231754255613330292744) (lf 16040452239) (lf 16040452239)) (lf 14430150809) (lf 3227913)) (node (node (lf 1237015) (lf 1008916277358231624) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 103363622961166) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3195205)) (node (node (lf 52228882882575) (lf 7822194192156302082076) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575611) (lf 130855172161606) (lf 12953575611) (lf 12953575611)) (lf 68726792429613) (lf 3539325)) (node (node (lf 6912548903) (lf 8412553059507934543912) (lf 6912548903) (lf 6912548903)) (lf 13490512009) (lf 16980549845) (lf 1116999921246863400)))) (node (node (node (node (lf 1335429) (lf 1008913530592428078) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 8486340042399976734772) (lf 11879653513) (lf 11879653513)) (lf 15906480269) (lf 9372081034554964132026)) (node (node (lf 918828892453707908) (lf 1035953271707844708) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751766697) (lf 8707745983091911983112) (lf 106114751766697) (lf 106114751766697)) (lf 1117015867118911640) (lf 3162395)) (node (node (lf 1253527) (lf 6420169582758764707864) (lf 1253527) (lf 1253527)) (node (lf 68723839311931) (lf 1261594) (lf 68723839311931) (lf 68723839311931)) (lf 1612349146651181094) (lf 3408215)) (node (node (lf 8191210140627843104910) (lf 9150422815860589019164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171377) (lf 129755526299716) (lf 106115557171377) (lf 106115557171377)) (lf 1648386740300070958) (lf 138551552508028))) (node (node (node (lf 13221601413) (lf 1135014320561684532) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 9150620990736868098106) (lf 15906250925) (lf 15906250925)) (lf 14698602707) (lf 140204578824415)) (node (node (lf 97316511015049) (lf 900805697045331996) (lf 97316511015049) (lf 97316511015049)) (node (lf 1387172460931514421) (lf 87970325725196) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 69825498701855) (lf 3440943)) (node (node (lf 981871590655615122) (lf 7896044216647034552344) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472891) (lf 8707655924293503942688) (lf 139101174472891) (lf 139101174472891)) (lf 16712081637) (lf 3457383)) (node (node (lf 106113677910173) (lf 1135039057962696732) (lf 106113677910173) (lf 106113677910173)) (lf 11953868501719538221060) (lf 16175177905) (lf 900827138327379996))) (node (node (node (lf 13355901063) (lf 1116999922857476160) (lf 13355901063) (lf 13355901063)) (node (lf 11142112670088899641358) (lf 1080987070099095636) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1540282755446259734) (lf 1729451534465302624)) (node (node (lf 12147957907) (lf 963864887921655852) (lf 12147957907) (lf 12147957907)) (node (lf 3825639465) (lf 108861046964236) (lf 3825639465) (lf 3825639465)) (lf 9371954918371161129118) (lf 3359035)) (node (node (lf 103914386186381) (lf 8486213928416270598172) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 108864268189756) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7449960547) (lf 3252619)) (node (node (lf 123708011454617) (lf 9150422816960100646942) (lf 123708011454617) (lf 123708011454617)) (lf 8486466154191170060422) (lf 8121131061) (lf 131954482855966))) (node (node (node (lf 7379454317793297612932) (lf 131955624009812) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 8707502788712033533960) (lf 26941189365801) (lf 26941189365801)) (lf 16711868617) (lf 3244301)) (node (node (lf 10671562903) (lf 1008922874427998292) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 122055320911886) (lf 12416524441) (lf 12416524441)) (lf 59930162520133) (lf 3211591)) (node (node (lf 88521357615247) (lf 6641611578635998052380) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325103) (lf 129757271130206) (lf 12819325103) (lf 12819325103)) (lf 139104396091621) (lf 107212853870620)) (node (node (lf 15503532199) (lf 9371846801737359360040) (lf 15503532199) (lf 15503532199)) (lf 1646729) (lf 16443416757) (lf 878300894926897196)))) (node (node (node (node (lf 1597575) (lf 1116999921649516590) (lf 1597575) (lf 1597575)) (node (lf 128654538801314) (lf 9298167918430513791028) (lf 128654538801314) (lf 128654538801314)) (lf 13893165199) (lf 139105067180221)) (node (node (lf 1215997190170861578) (lf 1144039662764933220) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 132503030833297) (lf 8781541966586139164680) (lf 132503030833297) (lf 132503030833297)) (lf 6107586587) (lf 3440927)) (node (node (lf 12416393353) (lf 9150287705672744402968) (lf 12416393353) (lf 12416393353)) (node (lf 33539064438813) (lf 107762474844186) (lf 33539064438813) (lf 33539064438813)) (lf 15504007367) (lf 3539287)) (node (node (lf 35736342749213) (lf 9298113862040845713436) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305118368) (lf 129757271130206) (lf 869299194305118368) (lf 869299194305118368)) (lf 140203907735759) (lf 878297595049787416))) (node (node (node (lf 2617319431) (lf 1008913531397734458) (lf 2617319431) (lf 2617319431)) (node (lf 130304812916909) (lf 1080987068756918336) (lf 130304812916909) (lf 130304812916909)) (lf 186924762046546) (lf 140203706269886)) (node (node (lf 97317584773261) (lf 131951865495580) (lf 97317584773261) (lf 97317584773261)) (node (lf 134153036562613) (lf 103363488743436) (lf 134153036562613) (lf 134153036562613)) (lf 12913288357932669026334) (lf 3375413)) (node (node (lf 1286173) (lf 9150422813661565763608) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 107762877497376) (lf 139100906021021) (lf 139100906021021)) (lf 16711983273) (lf 3195245)) (node (node (lf 123705863954585) (lf 7895981169550786134046) (lf 123705863954585) (lf 123705863954585)) (lf 7822338331541218279556) (lf 958547) (lf 1026927927893983260))) (node (node (node (lf 22541666164741) (lf 963880284506996808) (lf 22541666164741) (lf 22541666164741)) (node (lf 12819243183) (lf 1117024664016584800) (lf 12819243183) (lf 12819243183)) (lf 14967038103) (lf 3195139)) (node (node (lf 14295670937) (lf 1116987275252531244) (lf 14295670937) (lf 14295670937)) (node (lf 4362543129) (lf 129751768203276) (lf 4362543129) (lf 4362543129)) (lf 794719) (lf 3506491)) (node (node (lf 12684861581) (lf 6346436651858344083484) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 108864805060676) (lf 4362592287) (lf 4362592287)) (lf 16846266603) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 1080987066475216926) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 40136939708425) (lf 7852564565) (lf 878296496611885096))) (node (node (node (lf 122891) (lf 1008923977362178134) (lf 122891) (lf 122891)) (node (lf 1369121227842879528) (lf 87970057289736) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 16711950549) (lf 3211535)) (node (node (lf 7895918115861830975622) (lf 1144031962760986710) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414197357364871227) (lf 8781442890692871716878) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15906676963) (lf 3195211)) (node (node (lf 122606352326807) (lf 9150368772665060474908) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325167) (lf 8781532981377116962864) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 107214061830190)) (node (node (lf 15503581351) (lf 9371909854331165917228) (lf 15503581351) (lf 15503581351)) (lf 1679555) (lf 2039993) (lf 954870334929666092)))) (node (node (node (node (lf 873787397950718084) (lf 878307492533633076) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 8412616119798322495546) (lf 1417261) (lf 1417261)) (lf 22549364808) (lf 139105000063164)) (node (node (lf 927828394321764486) (lf 1144040762276560998) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607889) (lf 8781650052977196253192) (lf 132504104607889) (lf 132504104607889)) (lf 14967070875) (lf 3457315)) (node (node (lf 12416393353) (lf 9150296712871999160344) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 130852219371546) (lf 35738221977629) (lf 35738221977629)) (lf 16175128805) (lf 3342687)) (node (node (lf 53330676293663) (lf 9298167905236374257692) (lf 53330676293663) (lf 53330676293663)) (lf 565315) (lf 9372026984762366017710) (lf 954870333587488792))) (node (node (node (lf 4764852231) (lf 1144021520219095098) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 1144046259633373248) (lf 1433647) (lf 1433647)) (lf 14295916741) (lf 8523849793)) (node (node (lf 792721505079378060) (lf 131951999713310) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564857) (lf 122055186694156) (lf 1564857) (lf 1564857)) (lf 140202833862815) (lf 3506485)) (node (node (lf 33537319477261) (lf 9298167903037351002136) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557073053) (lf 130852622024736) (lf 106115557073053) (lf 106115557073053)) (lf 16711753897) (lf 3285391)) (node (node (lf 88521223381137) (lf 6862999530218191224862) (lf 88521223381137) (lf 88521223381137)) (lf 1630279) (lf 2007251) (lf 1135014318951071772))) (node (node (node (lf 84122371432583) (lf 131954818703432) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015240155279) (lf 1135043461646352504) (lf 105015240155279) (lf 105015240155279)) (lf 999917328870719638) (lf 3547567)) (node (node (lf 954862087519273106) (lf 131953878761530) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120639513) (lf 84671925010446) (lf 8120639513) (lf 8120639513)) (lf 15101321377) (lf 3408193)) (node (node (lf 52229017165851) (lf 8486258964412544385052) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 130855037943876) (lf 8523341883) (lf 8523341883)) (lf 1925347) (lf 3187075)) (node (node (lf 1859747) (lf 9298275992726942973982) (lf 1859747) (lf 1859747)) (lf 13490512069) (lf 16712114405) (lf 954870334661230632))) (node (node (node (lf 1206988890263601156) (lf 1135024766928781398) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106114751783085) (lf 108860778528776) (lf 106114751783085) (lf 106114751783085)) (lf 16711852185) (lf 3326223)) (node (node (lf 10330428900450345598984) (lf 1144037460319125600) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107355) (lf 108861181181966) (lf 12685107355) (lf 12685107355)) (lf 15906676933) (lf 3244369)) (node (node (lf 87421577519247) (lf 8412526031313100505116) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221944865) (lf 130853695766576) (lf 35738221944865) (lf 35738221944865)) (lf 9298240007368015970476) (lf 109964250185800)) (node (node (lf 26940786663433) (lf 8486313017503677579310) (lf 26940786663433) (lf 26940786663433)) (lf 1794255) (lf 17114833147) (lf 131954482970668))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307492130979886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 7896044232040197341236) (lf 11879653543) (lf 11879653543)) (lf 1053962173398220994) (lf 17114816731)) (node (node (lf 918820095555379332) (lf 1117015865977405536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751783057) (lf 8707655911099364409352) (lf 106114751783057) (lf 106114751783057)) (lf 1008923978503880856) (lf 3473689)) (node (node (lf 1261038684137005064) (lf 138554572406908) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1548349) (lf 87971265249306) (lf 1548349) (lf 1548349)) (lf 61029808365639) (lf 3473749)) (node (node (lf 7010483411371519295630) (lf 7822257242551085383708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691421873) (lf 129754989428796) (lf 106115691421873) (lf 106115691421873)) (lf 1648386740300103782) (lf 126456924602470))) (node (node (node (lf 1122437) (lf 1035935128759353396) (lf 1122437) (lf 1122437)) (node (lf 1351139265865973805) (lf 9150593969139103825978) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 5839167571) (lf 8523604031)) (node (node (lf 88520417992845) (lf 1144050657881211000) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 78074720927756) (lf 1482805) (lf 1482805)) (lf 69825498701915) (lf 3522857)) (node (node (lf 102815008776339) (lf 9297969744653746339864) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187765) (lf 129753110380576) (lf 106115557187765) (lf 106115557187765)) (lf 16175128745) (lf 3539301)) (node (node (lf 10625756967207516225560) (lf 9150620974244193681436) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1859779) (lf 16175194349) (lf 1135014318682636312))) (node (node (node (lf 10134610055) (lf 1026927930309902400) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 9371981927318366765128) (lf 61026184060943) (lf 61026184060943)) (lf 52232641372183) (lf 8389599297)) (node (node (lf 1237139) (lf 864785696119324716) (lf 1237139) (lf 1237139)) (node (lf 104465954029718) (lf 103363488743436) (lf 104465954029718) (lf 104465954029718)) (lf 9371954918371161194702) (lf 3473719)) (node (node (lf 103914654638235) (lf 6862900449926877265948) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905906333) (lf 1441840) (lf 139100905906333) (lf 139100905906333)) (lf 1117024664419893416) (lf 3473779)) (node (node (lf 123708011454621) (lf 7379535385880762466334) (lf 123708011454621) (lf 123708011454621)) (lf 8486466157489772093634) (lf 8389599349) (lf 1008913529518686238))) (node (node (node (lf 6198790635083801870468) (lf 1008922877850550356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384938639) (lf 7305541231908302716936) (lf 131403384938639) (lf 131403384938639)) (lf 15101255881) (lf 3326217)) (node (node (lf 2080579607) (lf 131954818285640) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 107761669537806) (lf 12953526441) (lf 12953526441)) (lf 15504007331) (lf 3227973)) (node (node (lf 86441664369572614550798358) (lf 8264916049926136627228) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 1818718) (lf 12953575599) (lf 12953575599)) (lf 1639378441399517284) (lf 3383707)) (node (node (lf 6912598055) (lf 8486340035802906968104) (lf 6912598055) (lf 6912598055)) (lf 1646789) (lf 16980549813) (lf 1135014319756378152)))) (node (node (node (node (lf 1597573) (lf 1026927929101942830) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 9150422829054728552500) (lf 12416524425) (lf 12416524425)) (lf 129756131000460) (lf 2072701)) (node (node (lf 1171471) (lf 131956697751652) (lf 1171471) (lf 1171471)) (node (lf 97318390276241) (lf 8781532959386884407304) (lf 97318390276241) (lf 97318390276241)) (lf 1794139) (lf 3440925)) (node (node (lf 10805780617) (lf 6641530511643681980440) (lf 10805780617) (lf 10805780617)) (node (lf 33539064504365) (lf 129752707727386) (lf 33539064504365) (lf 33539064504365)) (lf 1612345298024710182) (lf 3424599)) (node (node (lf 8191210140627843072142) (lf 8486403079600620503068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171361) (lf 130855037943876) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735787) (lf 139651064135806))) (node (node (node (lf 1613957) (lf 1144021519816441908) (lf 1613957) (lf 1613957)) (node (lf 12684992653) (lf 9298194943326812946490) (lf 12684992653) (lf 12684992653)) (lf 8043744303020015894674) (lf 140204511707358)) (node (node (lf 97317584773263) (lf 954848892573876252) (lf 97317584773263) (lf 97317584773263)) (node (lf 169332575764533) (lf 6493974566855176880140) (lf 169332575764533) (lf 169332575764533)) (lf 69825364418591) (lf 3457327)) (node (node (lf 981886983952629915) (lf 8264979098121896673304) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021045) (lf 103364830920736) (lf 139100906021045) (lf 139100906021045)) (lf 16175112393) (lf 3506535)) (node (node (lf 123705863954589) (lf 1144046257217454108) (lf 123705863954589) (lf 123705863954589)) (lf 11953940559313576148996) (lf 132507124990128) (lf 954870333855924252))) (node (node (node (lf 13356032135) (lf 1135014321366990912) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 1080987070233313366) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14967038163) (lf 1729451534465105984)) (node (node (lf 12147990681) (lf 1008900884195442732) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 8191246158425383026700) (lf 3825639449) (lf 3825639449)) (lf 9371954918370892693662) (lf 3391803)) (node (node (lf 10805813389) (lf 9150296715071022415900) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 1540156) (lf 1564735) (lf 1564735)) (lf 8255299691) (lf 3375481)) (node (node (lf 123708011454609) (lf 9297996769550045495326) (lf 123708011454609) (lf 123708011454609)) (lf 8486466157489704943750) (lf 8389566565) (lf 1116999920575774750))) (node (node (node (lf 7379454317793767399558) (lf 1117009268907638868) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622125) (lf 84671522357256) (lf 35737416622125) (lf 35737416622125)) (lf 14430052505) (lf 3293453)) (node (node (lf 10268893319) (lf 1135023663994601556) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 129751902421006) (lf 16711622809) (lf 16711622809)) (lf 64328745918533) (lf 3227975)) (node (node (lf 105014166282395) (lf 7379481341585722294300) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 130856782774366) (lf 12819325087) (lf 12819325087)) (lf 132507057823917) (lf 107212988088350)) (node (node (lf 11745419427) (lf 7896107278036934131756) (lf 11745419427) (lf 11745419427)) (lf 876635) (lf 2039929) (lf 878304193461829676)))) (node (node (node (node (lf 1335443) (lf 1135014320159031342) (lf 1335443) (lf 1335443)) (node (lf 128655344124076) (lf 9150611980239078457396) (lf 128655344124076) (lf 128655344124076)) (lf 16040845519) (lf 139104664527037)) (node (node (lf 87420906365063) (lf 131956831969382) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 122054918258696) (lf 106114751733905) (lf 106114751733905)) (lf 8255135771) (lf 3490079)) (node (node (lf 1253513) (lf 9297861658262689251352) (lf 1253513) (lf 1253513)) (node (lf 68723570860077) (lf 108861986488346) (lf 68723570860077) (lf 68723570860077)) (lf 16040911047) (lf 3162463)) (node (node (lf 53328528793629) (lf 8265105201110486532124) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305052832) (lf 130856782774366) (lf 869299194305052832) (lf 869299194305052832)) (lf 140203907735727) (lf 878300893584719896))) (node (node (node (lf 4764803079) (lf 131954483085370) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 9371954901322555981888) (lf 130304007577741) (lf 130304007577741)) (lf 186924762046532) (lf 1148555359906676926)) (node (node (lf 97317584773257) (lf 1116978479159509020) (lf 97317584773257) (lf 97317584773257)) (node (lf 466967) (lf 107761535320076) (lf 466967) (lf 466967)) (lf 12913288357932668993566) (lf 3391797)) (node (node (lf 18143888236557) (lf 9297996766251510611992) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557138605) (lf 108862389141536) (lf 106115557138605) (lf 106115557138605)) (lf 16712081609) (lf 3309933)) (node (node (lf 106113677910161) (lf 8264916051025648255006) (lf 106113677910161) (lf 106113677910161)) (lf 8412634141899923931268) (lf 1666398940121808978) (lf 1035935127148740636))) (node (node (node (lf 40134926082057) (lf 1008916280780783688) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 1135039062526099552) (lf 11879702671) (lf 11879702671)) (lf 14430036119) (lf 3326211)) (node (node (lf 14295670941) (lf 1135001673762045996) (lf 14295670941) (lf 14295670941)) (node (lf 8120705081) (lf 130851279847436) (lf 8120705081) (lf 8120705081)) (lf 6510338081) (lf 3522875)) (node (node (lf 846764701413228684) (lf 6420223628153316507676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523358271) (lf 1605700) (lf 8523358271) (lf 8523358271)) (lf 1941739) (lf 3473785)) (node (node (lf 8265006124671624741008) (lf 9150593953745941037086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4899528713) (lf 7852564533) (lf 878300894658461736))) (node (node (node (lf 221195) (lf 1026938375871692886) (lf 221195) (lf 221195)) (node (lf 1369129474381430828) (lf 8781370829800298774536) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 15101239449) (lf 3244303)) (node (node (lf 1253401) (lf 1026943870007279712) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 103363622961166) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15369789637) (lf 3293515)) (node (node (lf 105014166282383) (lf 9297942725255005323292) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 8707755012281399296048) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167116) (lf 107214464483380)) (node (node (lf 15503515783) (lf 9371954890327439704108) (lf 15503515783) (lf 15503515783)) (lf 1794253) (lf 2056315) (lf 963877534184423468)))) (node (node (node (node (lf 872488965) (lf 900827139937992756) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 8486403096093294919738) (lf 33538393350157) (lf 33538393350157)) (lf 22549364808) (lf 139104597409980)) (node (node (lf 927837190414786694) (lf 136355549569144) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7084346957107568115856) (lf 8781713103371979554824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14698569883) (lf 3375401)) (node (node (lf 32437673631771) (lf 9297870665461944008728) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 103364830920736) (lf 68723839311901) (lf 68723839311901)) (lf 16711999717) (lf 3514795)) (node (node (lf 35736342732825) (lf 9371954881531346681884) (lf 35736342732825) (lf 35736342732825)) (lf 581699) (lf 8855513644349823500462) (lf 1008913529116033048))) (node (node (node (lf 9597689991) (lf 900827140743299136) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 9371900862525073948744) (lf 26941189316623) (lf 26941189316623)) (lf 16443416773) (lf 8523817057)) (node (node (lf 792721505079378056) (lf 1116979578671136798) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1515687) (lf 129751768203276) (lf 1515687) (lf 1515687)) (lf 140202699612319) (lf 3522869)) (node (node (lf 1279055281669775386) (lf 9150620972045170425880) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 139101174472877) (lf 8781650066171335786528) (lf 139101174472877) (lf 139101174472877)) (lf 1117024664420122824) (lf 3309935)) (node (node (lf 106113677893785) (lf 8264952079822667284510) (lf 106113677893785) (lf 106113677893785)) (lf 56630687899719) (lf 2056419) (lf 1144021518205829148))) (node (node (node (lf 110511187370119) (lf 1117002671837872200) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221903) (lf 1144050660901109880) (lf 131403519221903) (lf 131403519221903)) (lf 15101255893) (lf 3383707)) (node (node (lf 954862087250788484) (lf 1116994971833925690) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526453) (lf 87970459942926) (lf 12953526453) (lf 12953526453)) (lf 15101313184) (lf 3440961)) (node (node (lf 18144022421519) (lf 9150341751067296202780) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 1622086) (lf 4228243487) (lf 4228243487)) (lf 2056427) (lf 3219847)) (node (node (lf 1368103) (lf 6641611585233067819048) (lf 1368103) (lf 1368103)) (lf 110514274869385) (lf 16712114389) (lf 1008913530189774888))) (node (node (node (lf 1206988891270258698) (lf 1144031966183538774) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849709) (lf 1114120) (lf 132503030849709) (lf 132503030849709)) (lf 16711950537) (lf 3358995)) (node (node (lf 1261025489527685128) (lf 1117018061578109028) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 138001394393243) (lf 122055320911886) (lf 138001394393243) (lf 138001394393243)) (lf 16443547845) (lf 3293521)) (node (node (lf 105014032031887) (lf 8486313007608072929308) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362575921) (lf 107764756545596) (lf 4362575921) (lf 4362575921)) (lf 9298226494919463764140) (lf 116561319952468)) (node (node (lf 31339370061833) (lf 9150395804158429397038) (lf 31339370061833) (lf 31339370061833)) (lf 1925327) (lf 16980599019) (lf 1116999921515298860))))))
set_option maxRecDepth 524288 in
private def p21518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a32bc6d90cad19f636c867c87e31d7c1f840078ebe001a389c71f0e251c2638f87088d231c7c34841d98e860762390c7430e491c6e3b187448cab1d8c32a47178ec61d8237bc7630e411b3e3b186ce818b1d9c06246938ece1a4a37ac71b0ed11bbe3a686ee8d871d7436146538eba194a379c75d0e2d16de3a585b68d931d242db46c78e8e16da1f8c6f507e11b1637b83f08d871bcc1f842bb8d920aea34ec6c705751a6e36282ba8cff1b0c15d41d98d3a076232ac69b03b1031633f80c4800f195400346578cae001a329c653000d2ede03a8bb697830e8461f43cf87460f3a1e3c3a3078d10be1d2842e876b0e841da4b9f8bae2e7a1e6c3a307990f261d183c889d30e9c27443b387420eca1ddc3a107750ee61d083b8876f0e841db4bb988262ee2133c41b04cd1ab61d086ac8e7b02bc025841517811c6639e8718983b104460e425b84b60b1a39fc71b0e7d330627b84ff0b8532fe311858a98bb106c62e4cbd847a162265ac10f196901c605b83ed00e132ee301821883a701d4331867500b2024407b815903a532de0208cb6997302dc0384cb380e632ca65bc043058d32d665a80da8d7f316c02c82d90d7d32d6008806694cf299c1004cb187a6008c65884209967007c65946678db2199a659ccaf19631bec335807a995f0f5c210407182360834037c06f001201c2656c55b04b20852655c03718b52ef615d85b7177a1b0a133c04904ce027a654c2df01b1329e17480d8994b0b8406c417d82fa0b1a651c3ed00d1328610782c68d970aec37086ca98ff157463f44e58a92151c272851a958f2b1c64fcb2f026e2c4a64ec6630cd71d7c3354c9b908a214431f884c96332b4c09d8b189933181c3194c9784c60b1a64ac03f004e019a583c36f06091fae3f5813d02722aaa3f5cab102762c1a3eac7d50fe209c43f54c9386fa09da648c55f0b85320e0a78c82991f156c10b47458e8a16da646c2650ab6321234bc71f0d2d319e0c08c668e6b1cd43af86fa991703dc0eb470f8eaa1c3a644c03f014a027a643c03f004a029403546998db21a620d2c37d0349321610d80130145320e08981d297f70e8401483e9076d1c165fd8704990303dc06d4c7f83ba086a63ec3a70b8531e60a28c79010d31ee173839298f30fdc0964c77801604c2338c6d90ce131d62ad823b042d31ce2ad821b0036101a638c0a1014631be01f80c098db00fc052809c98d700fc055809c98d3156c10d4c678192319624e812c98c7007c03e4c6187f209840ed821498bf02bc62ec25f013d313e0bc8c4e98b7007c02d4c5981b60ce406f4c57808a0f7c1e54bb1976201f262ac11318a7110406d4bb1976215aa628c51707ba0f2a627c26501453136132809e8d671c6c3594c29804630a2625c40d011931266238209058d311e107811500d931160b98177058d1cde0f28b9a899f1c6c39b44cb899e0ff42654c4387fe10142644c418b2a163c2034bf186e22fc261fc02907d20ee2339c6730eba198261ec6e50df530ee03e841f187319c436c8700986f0dac1c946658e9a199261ac75f0e6930ce29c848a9863047c17b41238926058c0914c2f858a0e62616c1c7072d30ae0e183968dcb1d7c3724c2980f60eb4613c6710db21ba2366c11700d11ae63aa86b88d6f1d9c36646598cb21adc15644f589ea170a612c0eb084e112a611c4b90c660b1422e4c2197fa0ab260fc11b00d11a561ad811f05ba039c34a4c1d88a6132260dc3690731304e16882aa97ab0dd42cf4bbb85ce0dac14c83928e17172c5d685f118261c2a35fc20105762eec34f469582ce0aec5ea86948cbb197435f4c198bfa18ba60bc7630e09305660781028d830aec2f886c118271d9c3a74c0d85b63032351c7430d451d4e2b8861c8dbf1b7c3aa875298230414607c65b0eb130361028c0b8be2302635187430ead301e16d8c058b9a0aae2f882ab031b2fcc3a8418983120b140c64c038bce186a600c36b07311a163aa868497ff1c44396c7430e592ff65fa810097f71d8c3414bf98d0204025fbca650d012fd63418bf38ec61ada5f8c6090c65197e32f86c105751ca63b3872897df04045f6c2bb17761a02343c2d9040a041435187430d0d2fae2fe85c28db71b6c1c2468987da046c036465b8cb61a225f4c6090b852f9e08b806c97cb0d645f1c5fb05e92f861f6806c94cf1ca43b3869e94cb1d9c3854a5d8bfa18c230fca6507a6299a30ec61f0b7218721cdc2bb17761b6a1cbc39b057a0e5a51cca3914ba18f452f4bdf819204b25eec02d010d2f6e1b5863297b3053c5ebc02b010d2e8e22983c88dcf1d3437346ad805a2e8a128c25105761ab45eac7550d890f2e1d183ca97a700b420580888d5f1d0c3574bd1880a131a5e7c2750cd61d7c3584bcd813a027c035806901e60dcc1768ba8979709642cf4bc983ba170a17dc2330af505be17d816f02552f1e01e8bc5848e024a5e1c49d080d01f6039807c812701d40494bc184ae027a5dfc2e907312ef63b187448dd71d743754bbb8ece1b025dcc01b0026145c1e54bb7807a024a5dac66917671d74339468d8eba1a325d8c7370e3619ba5d7c35106160bd25d6c42708912eae25e8632975307b41634ba786e218241824ba58836028a5d1c40b076d16662cc8ba183ea146a5cfc2cb06360aaa5cec20b040e0b1a5cdc4e10a19) (ReplayFast.packedGroup 6 0x40221bc0eb1759041e2e8843681ff041c15b80fe9a2b013c68a4d25809a34926edc40b076937663ad85f098f70a5c63d4c0b981608026ebc29d072d375621384349ba71aec1574dd183fa1b02339c033174619cc6dc4bbd89c22ef26e7c04b082a0f226e6c0eb1a6d0f1e20983c69b970a5c2a44dc985d20e526e3c3d9083d37161ec842091ef0a441cb48b381be00445f048af82c62e8a456c8ad115e0eac45948ed91ca23b41d588f69b87179430c4dc1897a0ddc31a4dbf85ba039c34d4dbd895634da6ddcba70b4936e61ec802100b136de011807c8d1b13dc2898d1280071a345d980029b6b19ac37d84209a9b35343a74c278046309a6d9c027005602ea6d8cc3d084136be1118221156936b632e87649b5710141fb808d1b53003410c4da797662eda6d2ccb700d9368e2a586c2896f056422284b69b43012c38f4d9f807a0f0a6cec137044601fa0f4c06900d607a408e4d41804a35026cdc62309690f0601e83c098b730e421146bf803e00cc3b4809118b601641af80e704da078c35f4d9987f20fdc17e8d978262365600b82189b2700dc1e04d91987a0eb26c7c02300f5363606482fd026135062068d409b170abc5fa81028b03079410145798af20fe42c045b580ae3032224c0e9059e0404340868314ca2fcc22485b5055907be00e81ef058d3626073819b020917fe2ff8601080d361e0178d3387b634ca6c2c3e5008a33ea6c1c3d3083d36062e685f09aff071c19c83949afb012c20a809e9af70dd42cb8a5c860b179c3018305057a0ad26bcc5910c6935de2108d6b012535d6336866b0dce35d41d74d679ace32ba6bac0370cc61bb402c805b0786299e16c8a668d771a8c35d4d71840235c42784d73880a15ea6b8c6f70d41337666e86609adf13f46764d6d883205e404e4d6b8cfa1c026b4c6670e01359e37786fc9acb30e403d4d63987201f26b0c6fd08391b5e36b87309abf12740c74d5d88163392623c5eb05691b1662386c49947045c6514d5b8c060c126acc4fd07ce1ab267ec40d19f9355e0548d5684a30d641284d578456095c044809f07f2004c10a4d558056102c6674d538936101a6a8c03d0121353e22b83c8990300841d68059086232026a6c6b705e9352e1f6806e999f0f9c6674d3d888234f2636cc6d06e6322204ac24701291d161f18415008a0f2c3a283c89a9301141d183e30e3d349e0128d269a8f0f8467d4d458096350e1d183e10e3d0dc630483710c610c06099830109a135060598501846e022227cc4a1093e13e428085c29a7f056c5d14d3d87b60ed2693c0b304560222650c2091941047608e8d2684b7027412d809e992f0eac423445984c2325a0c1c183030a0b1a12dc37304b510be0658459085d34ee2a5856882ff011c02482c682fb05fc0be4d39892a125c21a86c98e121b22533c1e514ce1cda69bc427089210d460b870c9a6b10246724d338812333a698c65f0d3e0812180c301060618c2697c5a10a3a1692696c1191a5704341634d2989fa0eca5f3c02717cd349e08582c69a4b013c1634d2382c20242690c44f085d347e01e815b026e2ed60488bb500f534760198058984f309c03d4bc38ab62f0a1b6c215043207a41b682689a33103468c4d1b8056023268cc2330119345e20680b5046e022a68ac5190799344e0ee84e89a23058c04a4d0f81b217b406d4b078c062c1a686c367072531ae0bc841918d5342e055841b04ce31146354c4d8836313262fc41b18bd309e61383ae987f036461f80da9a130f0c11e85050b3d15562aa855319d5341e25083030261314e0178c52979b08b42bd40e38aa2104c2d38bcc81bb038c00580dc9a0b155c11682149a07127c2e14d018e561bdc2784c55805e315267fc163012133f6119808899f7104c3aa4cf98aae08b46704cdf8052337a31bc4f50afd13ee1b886090c6d13d627d84f499ef1c843634cf587e60ffc2bd4cf38e5a1a72678c09d008e0b1a677c3050c0616b42be4ced8aa2169c2bd4ceb887210fc2e14ce988ae03d2673c36d06090eee20485010afe17941dd4ce5805211046654ce38bca186a670c4090b5a13f42bd4cdf87be0114034460b8c162c1a66ecbb30121335e05a822b19ae00340424cdb802201a266cc0b117b1335e1158cac99ab2fc42d243c78a2e0f1a669c3b7076a10e42f484f70b852f0e20b8bc299a3024c33d86b304e9333e22083b4999b08f40494ccb87d20ed2664c453078d322e1bc8c8a998f08ac0424bdd88162f72662c0331789330e20a804b047a028a3b0c1430ec13236006821498a305943654c4987ce0eca623c73f0b1130fe2f682b498530fac0374c13803e01ea5e6c5170b3d2e8e01980908223088c63141098212044416347698066024a3b3c3ff04291d8e20a804b01451d8606480da8e831cec3a0866b0cfa048e03e80010125000e0b18123000602423afc54b048e162a3aec3e107951d5628b83ca8e9b012c370474b882a012c04e47498836323235fc01f0d7d1d1e0138c488e8b00fc5e6474380e630a234ac1930d291c962e68c128e47009c623412380ee048a38fc41117450eb61ce83ac875f0e741d743c5873e0f121e1c39f0785025603a8094812301d404843c1873e0f0203dc07300f501fe039807e8dc3104c62846d78dc21b5a353c6e10d4d1a2e370868a8d371d5434d46d98eaa)) (q (ReplayFast.packedGroup 6 0x2d3c32f8245192536be6f18b5e9a032eb45ff873698c300ac1178155011a037406d8c610562005c0638e10998737ac38a4c7188b2085255ac37d1926330c0d34aad8442332a364c4270d923752554c54b0ad5231e2708d010a1901265598aad157e38f406081e9073a3a6c560854b08421be402483fd08322af46f98aa91b1a08ec6d785af11a501260f48abf1c7a298c74d8ac108421bec37e86650dca322421886f90a9603041ce8e99002200240188047009236e407b80df118e3a2463848c785620b7c11d8daf156a0df44634e999582108437d86ff0e7e008437283af09d61be42a5839d013e027411e82611d1216242828e990eba2ae274cc0211d313a6e71e81e914c6030420d82650ab635f404f8ab9002200240098031195e31a410a86fb0dfa08ec37286650662320274ccdf903f617d42d785409d2f1c6c39587369d2b1ca43a785f09bc700846578df90df61be40fe86e50dd60eb41d78de31b2617545cd8dd50e121cba71ece3d1575042e013810b018e036a749cca11c2d362e2e98d8a9d133a240be807715513a260be8aa91d12060c55e4e91829604c2649c221192504761f6811c9c2f0fb45f340f58216031c07a412781e2049a09cc15d027132f665e8762998705646614139827206926ccc00d18d11cee6d186f88b17152c37d873b0846162c3108e1683d30f4c1ec81e914fa366471ec0a51b5700fc6514d9987a607a455c46c580ee1b1263bc22f05fa05346cc8dab18ee023233fc6cf0cfd1b1624986c49be701dc74441e983d20f641e88df286970bf41a54df38096350c6f9804b082a0f2c542850515023a4453941e987a2012c6a1841503d22af471e841503d2012c1e58505155a3a4626b8e7f0c4612d271ec41503d237cc5604c7188b231c2093c36f024e062a0f4c03f014a00940f445698ad239fa64fc25d01420da415247eb80f21fac64f41579c7a055a747c04904b53a3626a8b96992b043c64a4e8b8046358e6b18420979b155c5e64b3f89aa2cfa6d0cda1152139d61f98e749d13124c3614e878aae095c10b4e8587a61082741c4a11a05307e01f80ab183d3a060118c3c99cf086467382149cff135c2114d619ac20eb273ec4db0845127e6cc849e9cf7316c03d4e79883205e40504e778832028a678cc4519e1399616f8e229c6f008c1e98c3c893f03240a58557093d362e1678d8a99a70f9c6694e33983238da715c5cf1c6537b62e485f09aff0b7c6bf4ccf846239922d1c3690b4531e60538c788d1b17346f6455d8aba1a32197c02f199d0c1619783049b030b446c04d218932348269ec02f1a79376e19d8e2a805b00b46ed4d138aba344a73ac3ff0af930f62108c3d075d39b60228e6c8e8f0d9c134416f8a9616220b5c04507c62f9c08b80270192050c68780d90e460ad40b7874708ae05ac07a4747808a1d1a739c0c902de0e440a18d8d05fa08a42028e3904320d2410b816b0026003415881ee9947009c6514e7184b20a92737c10901b12f5612c8d089793009c08787608af72f542cd449f9b1a0bf42be857b1a0e127c10c85e3179139b61f18be69cd700dc6dc4e6987ae378a0b7c14702dd399e11482f904aa084a732c55705f2085a60fc027183d047608e806c9cc700fc0558c1e9cc305dc6504e5f8036085272ec12d07fa02720e9c03303a5396e066801c9cb3114c1f083c69caf012c6a34c7d874a31f272ac5e71ca70b8c15a4d618dce3582728c569195d393e025871e9c9b156c2d58bca9c9701f4724c66b0df632ba624c4fd088210246244e4788120f6c6944e458aae0852721c02907be0ed2305c1290c15390610e82149c7f135c20f4e3d819204ca71dc453090d168e0d98dc88b3b168c1ff859c9c730324095445588aa132271bc63517e20dac1a54e358bae0ab2563c7eb158d10de25584369c670c841564e3181d20402717c057040938b62e982ac9c570b7c714c5e70569389e2fd82f69c4b0dd431a4e2386d20e52710c2e50bc20ad236fc6df0709387e3c1801c986f0bac61b4c7982da051463c808700220fcc04e46cd804e1b3270ec67d0e390bb617682c69c370cf41cb4e198236384a70bc4d30999385613a82d304ed384e034853b00cd3846163845905f2084a6c6c14b1b19383e3a885f09c1b05245eb4cd599aa31a2705c22f0119382620185a49bf300dc1eb8df9195d12d602586ff096a1cfc1f78586999310446644dfd9bfa024a180c453093a00441804e07880600723b3c22b0ecd36861d18da09a63078c16983531a61381601c815f0121380e08b806e99bb337402c4e0186d6106431a4dff8c4623aa6fec67b0e7e162a6fdc033084237e66b4805a9bef0f5c6578d69195537d61178153010937ce0258cfa98cf052c63344b5882a1bfc37c873f0de612d42588159088a028c1e7823d0a0a16326f8c17908a6028c1e784cb047a1414310858c9ae70fdc6b94def80520ee26f6c2d1055d37ae1ad86ca9bd30794287c4e10a1d355e19f861c9a130bf410b4c8d807a2ecc3758d0901251d9e0548257191a0224004800d0ece027a646c25707e60fe46468d5699df085410c825519dd379e20682390115332e1be827a8e6b00942058cca8ad31cd42b44c8980420f641d641e9991231b40f44de580460eb26f1c03707853786111807c8e3f0e8c1ed871e9bbf0e341504ddd859e) (q (ReplayFast.packedGroup 6 0x363456d46c7883a008c1ce8adf156a2ba426d8e370d8e358427784ed0e761afa327c6111551107620e807119160f4c1ec873d14f9193616d8c0a883b10747458d75191609ac6b68b650ac6340220ece8b1aea36442a58071191606441358023043a08945408623083a135437d86ff0dca1cfc37a83af197e13bc2b2864f0c9a0d4c16b86df0be12a065b08a811a7236860fd8df69b23322c05782571cf135d639e8c8a883b135420e4d6d843a317c0098cac9a7302bc5a8839104ae0a7a690ce331bfd344e12c8229054134060388a8499bb01c453f41e983d219ba65ec013001a01a265cc48d0022147c1e543cd808a0f3264ec17b0991322e64583d119720f6453f4c938a2a344a648c03319b92b966c684011ce52ad61128ae48e77123c6c68d3915b51b1e1358af10ac62ad235fc0730e761082331c6630cea1afa0ecc6c703c20762645ce8b15d601c45fa8a7e98f308a414f4c61845216ac7384c4d87c2239a61ccd8d14dd2fd62108bcf8df21bf45d986650d7d2cfe6318c9d1a392c966c8842095b3008c6ba4ab595d22a7620985171c990f2602583c894ef086c63f8c908eab30e4609472f9b0a2d22383c5050a891b0e38380fb0d460802178c5f505e118ae2e982cf055a2fd407f454f85ba17c2248c54f09221b0a024c049168d15ae03d84a78cd61bec73f42758bc6140a024c0490c560f4c1ec83d10046129c13a8a77009610541e58505153a088c6f0866f0cd6133c39f86fb0eaa108c26a872f0a9615ac559c63b0b0d1d5620a83d100961d5254ec3d107a609d41ec8a8294ef012431583d107a6129c13a8a6987b229f213ac03f0156046c0378275082a0f243a584571cc11ba65e78de084eb07ec055803f00462d8c1118de10cde1acc13a823d013605ce0bb81731941129e024862b07b20f44011807916d23784337866b0e7e1bec25380c10dd2012c20a83cb1afa395c282823d02de29dc73f872e894f01240118b691bc219ac37d866f0e7e19a431583d100e60e7401f86e9082a35241e5850514d22c9421184a71cae352459f4a6980463784533c66b0df639f2253c54b1b46129c2c346e98092008c5b48de10cd61bec31583d31cfa2c82315c62b168d158e039839d1c6e108427786e90ac61bec37c86fd1bca0fc4375866508521a92374c6e30dd21bac3338e691956299c73546a59bee39a473582d903ca080421a87090d491cbe6a28a9c8e0b07fc07481010e0a375238ac2df058d1b1603d866b0df61092315c04900462da4314cdb51bc1109626d84248c3f17d42454459856203721e1c71518f107a62678d3a82f310640bc80a2809301241e181e9005611641e983d907a2029c1ce8c791cc6187c3148a7d009610546be83cb047a141454b8a9b14e2152c36246299cc6368230fc3d907a2398c54c445987b20f4c1e880a70c3e398c053862a83d301241e18459168e00ac5b481e9073a18a421086f918f22dac2a58df3161918a62108b670dfa199437f86b3014e05e426e8d6d1cf218a4018823d043a36e464582768e2b002400580a702da051472e41e9814e187c0538c4d0026012c5af84210dfa1bbc63c841b014e39a428282650ab637d40f4465189d6150222cc04908b20f0a315c2651afa29f222cc45914fd18a6053808907e637d463c817909ba35b4009808907ee0fe426682190c12339a30fc0091899116601283ed1cc50f0e02483c307b20f4430f845914d1187e1d483d1183e187a22cc0ab023601bc3a58d7d041e1162223c2650b3d0f0e559844700962ae40248629157e111c025803108421bf43328db90042016c0ff862b15b20f0a315cab908421bec3728c890dfa199437c86eb0322364c38a8ab4888f18a40248abf073a108437f86f90e7e18ac63083c31582152c6f98acd15561d740b6850519790f0e01084210df61b941d784eb0dfa199437c86eb0dfe1bd439f8191006e37e46c983c31cd607fc22385050e5e152c0fd85af09aa32fc311854104e217bc328472f80421cbc1d74c618c562b6472b8ab895b3160c01084210df61b941d786fd0cca1be43758191006e37e46c983c31cd607fc223872f8e6e1cbc32d81008c57108437f873f0c56318456c8acd157a105426e8df095b32b446a28ad898c3108437d86e519121bf433286f90dd600840c88df91b2639ac55a81ff0e2b03a438a8c4f8d160402315c02108421bec37283af19121bf433286f90dd6160c556862b189d2ab601b8aac8e4300dc21086fb0df21bf437286eb0cca32241d783c30baa2ad427087110e4213c2556c0211559313e72b8ace8ebb10543ae4ab59b2639ac0748bac955b37e46c983c31cd603a4680462b8832313a314c62914c511660b984588c530124259c0ab1b55113e308864e8877152c1f8424186d618d2065c43b019507a66dd8c68809338f40f4804904822d1a122c44f0b8509061208b228197032c690424194fe2da4122842100421bec37283af09da32242ea839d1cae2dac2a587010d321be437986ff0e7e1acc20a804b1a860f845b383c90796135c6f984450a0a2c3425a858918ee18ac314823d04822d3c3b18aad156a05640ff80f909661b2c21485b6848b29fc1228caf16bd091653f8b690df61b9437e86650dfe1acc37c8daf16be00841d78c890baa1bac6fc8e6b1b2607fc0fe80f901ee10c46ea8c610e06) (ReplayFast.packedGroup 6 0x3a4256cc4d715a52ad62f585c284bb05f4163825d01452a6655484cf0dfe32ba284c50916452a2600f8e4a9507007c6b14a738fd613f45414a7189d61faa537ccf9150514262848a63815a29fa471c02307a6358a45ac0ad14c522ce1e980348a131d9c28447438a963942284c50919f22aec28488b3065e11041fc8cb3026a095c3a148b3803e0f5c5a788b516d1078612b81e08fd700bc22083e70771142628487eb156e22cc11a825711c522ce2848ab711662dfa3f5cab70fd6095c11488e380b632cc09b8b14916b08946b147eb8fd62e04459c13d19651fae00f83d70d8a358a3a1c2290cc6085c00b800d03b60be407080db056234aa284c26b00420f542108df90df61be437e86e50dd6199464483af1cd214246c946c3899a117c26845099cd6175428486c31ba91556381855519c11c0e20483e71a51140620685008de3032474846ed80520fa473146e784ae016a371c22d1d0d15ae09b856a8db30fa436646c5844a2d2a354c3f70c42131a352c2571a0919b612b8c788cc708a410a466198b601f22a6ca75026e29c209dcb8702762c6a271cd5f0261127e5c3813d1675124e0ee851a891f32ec67343c187c20f0221ac4d5152d107e26d84d516610f0626e8e3a800f001c74542f187c2114c471419783b6086a003c6d9000e065c011839d15d60bc409e8743184e01ec2ea86690cd62ecc37586fb1c7e381469b8b67078235245af42f18b5a0874591820d091d065e00386d915d6065c0118492832f0c1c09a813b0046065c27586a9075d065e2d6821d004635cc2bc8a7f161a03245ef8d070cc605643728c91075a03dc2188c0301b9048600b800d01b1001e0038aeb05e200d40118121170e065c09a86c4832f16b410e8023032e01ec336866b0dce1bec21a8e3f16262e1468f849e832f064401187eb086a1b8c3738bb30dfa38fc20f8b85032e354424fcd49170510d60648027075e0eb427584310af2038472a80da82430834013821d073a1b642d68121026a1d0c613843109d615e41a286a48243008c2d681210dce1bf42124121843a0ebc1d684eb086235cc2bc8d8d022e0482178caeb000e087410682f1086a16b4597848f804e008c05b810f0546019c11e8031012619d433586e500f60eb409a8431196910d601a807116650fc60188e16800f001c247802315ee1b1421a80230dbe0fc46e3448f95d6008c24784e30d8a16b410e8135026e127c53844e380461b7c20f83f1092701ec335854c891f00d454c80230e750fc60cb81a11921001e5a780071d01096622d84c8800f123c12c8493000e16b410e84eb1ae636341f88b22800f00d45938391006a09ac5728c61000e2dc2249c4930cc216b456f81511169124e275866115c2087409a85ad0af235cc011849284b3096410e84eb09c61b6601a8b688cc300d457744e38b5a33d212cc259091d0c165d9876884b3138c10e807901720e44275803515ca096418285ad07e313ac10e857902a20fc2182c0350cc1096658085ad0af205445818259195a323c6678017001a076c1828e6e8cc32a0c5b885ab153a156c6898b63191a07ec3308caa89c701e405c8151006a09ac2718ae5000e16b410e800709d615e400383f180460fc41d686a98dca15363318a7e87e308741f844e3843a01e405c815109d600d40118b010b5a15e46b984939b1a2c941f8c431022604862ab80dd060a086400b8120844f124c0b18d9a8243003406d400780460e740398227161e2a0c35480330cc61b6437283ad0baa13c4271854d000e04841f846c79b3e0f046a88bb703ce2e6c5ff84368d7f0fb47014035806a3a2a352c117116500d601a8667844a2d3a056c0ad1b55194e1068e6c8ac709541c3829e89df156c5e5448f8046123a01ac03505e3083470b81170026010c0208e67058e0ac41c682f0891f35942104435827a2a22214c32707290d865ce82a283c308a402d41d980fa19ac37d866917662cfc5d1819b083d031619580d880b736342028d0880b3095c3b14035806a016c7458059018a089410e807314f229f42ad8bd514de04dc65840c5818a016202dc03500b62a740118d63018b008c1ce822500e629e455a8a8480b700d402cc41d14e500d674582250d8e023c135805900b600d42b18b65169a08742ad8bd5161604dc6da8c12806b008c1ce86bf08421bec37c86fd0dca1bac33283af075a13bc21486a50069016e112821d083a09ac5908b1f006e016c56c8b291826106c7268cad026a141400b800d1cd21bb437886e50cce320202dc037004601cc1ce86bf084232cc71b86fb0df21bf427784ed0dca19940ec83ac80b32a7413586c7011e0ef42478b6b006b008c039839d0d7e108437d86ff0df21bf433586e50e7e199460983af075a04dc277842900b200d41b08c170869016602d805901f210d43818c17018a0d840f08652891f107459143618a961cac355850f02de161c1b0824c83b310a4247805b1b1a2c14090849703b2194a540c3e111911b1e01186c71502358c20e8023073a089410e8a7314f22b6c542855b153a2f5453e8d1f14dd2b6e0398ab58a96108437d866b07e201ec247813718712a0653586c78046358c5fa86c68e77108436fc6fb0df21bf43358bb30cca304c5d181931a391b1e74586c7083a0e7456f8ab5153a2bc435f8421091e1bec3358c13026e)))) (q (q (ReplayFast.packedGroup 6 0xa2414982e3056a17146ed8e21019e0a8c0f88051083e09ac4cb8481062f168c23781131b920dac4a48955115a22ac4c4831712cd22b64d885bb12ed22ae322896a84a7094c0ed8e070435154e71080cf00a2107c24081131b920dac2a9449385863722151cbd70522034c04641f1932e033c2d18e3882fb0fe410b4051826a22ac028829d03e2265c2d18e3902f907c6069808482fb265c028828911562b1c1c5871503b6084a028c17d05c6311c028417d915604d44cb829701a602144ad8b9c80a3107c02884850a8101464558135083e265c0fa82a30392018c1f080d302fa023405483f307ea0fe40f8896100a2168424986de82fb033409a82e3158e02e471c813102fa10040f848ab822604d44cb88ab07ee22b40668130915b08ac56348ab852204d44558bd7158d22ae09a899705c603345eb895b12c61c52326c481083d16ee0f1864c883f0b8c15a88ab115a16ec2f085eb01a60a4c14e80cf010a0a6414489970b5615142d18e3902262b1c6e482c30426146c0098d4309be107c45848ab915a179c2f580d305260a74067808501aa0ee40668289132e0b8c455895b0e2a23c44b1ce39026206cc4c2898a91e322b42f385eb132e033c06a80d307720a741498289010a22ac0898ac69157258c47888ab193e2592478c969075623c24b2cb5b0d8a2ada478c965130e0c5c4ca48ad9ca617ac2f08dcb1ca617ac06a80d30772033c2f085e7132e15241468b9d0af202144ad88ad132122ee47e88f1095e22ea4c8c61d135a2dfc3088b8c930b0ff474749639322261418b896293170da42714949899625245a8496186d61c520fac36703ea1c52271c4e3030d256e1b4838b1c722b1a4aac98b12b6258418b89549317132c58c89b5064a0c544f5496b899625244b5898d062e2d42271c4e3025525a64d2898b062e25a20f8c1f1133130e6140821a9853100c4cfc01b043526660fb86de932f0d944a9c1131b9125264a48953132e12bc4cf4953895a12ac4cc49499296252425489528dbf034c72d46ab8d9e1aaa30fc11b18510dce08d8d4a80df01bc5d28ca518710bb600f86de84cf042430f40ef804a0294044406b883600fc133806900d60dcc07782ec996b1adc4db4cb1862238d264cc6050c5d03c65f883770312063c64c80f1026132ae1a0861c993f155c10b4c9d81da12f40c549f582aa27d264ac2c3057a084228ac4530822044c26e80cb07c2350c1e08cc90916110c28a85f50b86349424d8c9c992301cc6584c8b9aa235ac6c14745805602943a24a6197661be46e2456b804615aa51cc3f713ef0e846a98cd286c30fe41b049f5881a08e468d49f383c609b410042e185c238a24dcc2e1058d26de1ad8be2936b26d44f989b7095e27da4dac9f5136a12a44dc49f5895612b44fa49ab935628e45308a3c87bf01141ef802919be01ac23285210799320671f8d6b1a452f7e2068bde98f3348c6b58e7e947700a41ef804500d926ae3108a3a8ac708a42b144998bb226aa217c499085d03d602080f498df02ac64a4761882237c2366c02f022611043b046c797661bac36343e387c61b32630c1611cfe35ac04a4c53816a053c0158cc6987f12ac5a84c39974a30fa605c2330afd300e054804897eb10846b48d1c86c31564669404798ba011c12f85ab193e0d820ecc01f03b12f7e11985570112101c006860b04312f563708577801234ca1ffc3ff0aed2f2e10686be974b002c66d4b878cd637825c2c59706ea18c25c1c22316d12d865b08b5a947728e451d8a618c82298251dc639147529863238a6097030a041738d0c96c3088c5a142ff89420bfa5a5c04901752cfe2758578966700ac68c4b31829e3462597c03f1ced2c9e0ad8d509643053c58fc0b117b92c5e0738deb1bb12c3e156813f0d221af24d7c2ad0d76080a4d5c2cf055d266e2708e968aa726bc4d5863f133503be07680ef013913a62a984e896172ecc6664af784ca038a1b9c09f06e60272572c14f017d2b6e6b38e6895b30dac1b2860c9597012c20a83ca8a8f0f8428b854694f3054c6f348b587b210846b58cc48ebb02b402441238df61be43358bb302451d5620d8ba518de028239dc5990a8d1ae620484fd0aed153600f83d70e7514662058d3c89ff0f8402844a787b2001a1e4c137094e304a150c6b90559097602481278472312a092c0810475046609b8b1680b7016c03ec50916bd01ee15f82c30729016e0258d4300b601ec56c804b082a0f741e585050792152c21186fb0dfe30d439f816f0b0e08f4310876301e6146428a802f0a9634f422087eb08a20fdc1fc84eb09fe147429085671a76170c307821d0c1a0a84093836f0e2a062c09280e080f702b453f804b082a0f741e585190fd6147c03d84db08461bec3358c13026e2c3203dc4150792115c220804b0192097408c8c53091a04d4269807a80b7012c6a1805b116a016c03e86ff0e7e012c3ae85050a96161c3118abc80fb39fc21083d9159501ee3aa842280b729e456d8e7d0dfe1cfc37d866b009602b43ae850502de08f4572807d00f6087402d854c94f32b6c73e86fb0cd602b453c8ae5804629ea53cc0ad00fa089453c4adb95b600d400f804b0eba39f428286fb0dfe19ac39f8c1300fa05bc09b821d047a016c58a4adb806a007c73e86fb0cd61b1403e403587b200d217fc0c905fe) (ReplayFast.packedGroup 6 0x1a544c889bf13a60c44224499192d625a24bbc2b903ca079c4b289de927f101c492c019001e0362413c6070f97165c2ca897718e51ede14e836b090e0e4c15f81210b7e181c30289990bfa30ac47b81c9036e258c1648191186e1f2c41385970b2a25dc3db8406904f0a741b58487186e2eec61588f7032207240db83930592258c15f81210b7e181c30289990f9617f412084a50b5e15cc3db84070982106413489251322209c49f844914a124964e0892513c5209e4c88c048f6f1edc44c889b104e0c6460249998b2235e428d83a30822265e20389958ae616ba4c8c311062626a24c5cc110be126263228936930f303c0804947937a27344a389cf06463012395c7370e562fcc346498581d624b2090c29d06d630ac47b81c9170a18c40db89630b1e0dac2438121043525de041857318e92546322895092d70c4460249698c8a2712492c9fd143225fc49281e30d291f2e3e58a0d126628b44b3c0e712cb1734080868317e60aba4b1c60917e22e9c3188c65093a00644b18c408f971f2c4e5860917e22e9c3188bc312c7020c2b9823a890f0b7c19b8392848b123424385f30489017e076805e92b7008c6f0495594aa295c3238a3492a713544a4cc5b1bc105ce0b98372920315f430ac6150c2e31f2130c1db04c2391247fc0a714f11ce6206802b0292383439c80be89b3136411348f583ce16145cd416786b60bdc0b386978d2e1b52478c369031d16360f1827104010f363118cbf0b1a0fbc28284b1088a0f3239cc237189519c61118d3b0e661ce45d98671178a00046f043e5808a0f9403648ef87b236c2247c48f0af923b60a48b3291d3155c206840691bf17ec45848d9867a0e5246bc2fd0432077447848d59ad63a12469c40d046603ba023c41b008d234610680b30d7d22fe45f80c08e37172c213871a8937126c26348cf81d20412466c3391cc9232e02b80fc8337039c0cd8ddc919303a4213844b17ee040a461c5d71ba6080a19ac3351ab522de1f388e68e2b10540258dcf0a4a0f3a378c0a917a51b861ec8dfa8ce715842d7464d807a17061238cd08af31e3c2acc6410f1510ae0a98bdc878f130c1bb80f30c66170422e43b58dc200241ee83c707f215641da83b7085633020f9c3d9004200cc2108d7717ea37ec37c81e305b22ecc0f989f289970f5c219c033084235dc5fa8df90df2078c16c8bb3040207ce048869f01a70d7c073865e819b0f645fa405d944e047c4eb405180a2034c066805d0bd60cdc19381f30e2a0d9c6678c7f042e140c1c3c3f90abe334a171c60d18f90b0e2d6850284271d3c0be41f586ce0a1c1cc41ef86ce0a241cc417d85b617c20adc35905e9046659b81191599017606a805c81430fdc1f9836906d6134202ec17d01a60ee402880cd014215e419b8339064e0b8c55d808d07ee1bc45ab808d07f20fd40428c03039203dc5918b0d15d6056c02e867314fd017602e81ee83d70094042412b81821d7405e40a1825602840be857900a20cdc19382e301a603340fa8061052e07aa0fac337064e084c2a2854903ea323c2d74213870e0a7446f412b8256028403c817d00a20cdc19d82e3042615e406982c30421084e0e688d51192234446b88cb0b920eac31c88d911a611ac60088cd0532109c461843305b6305c707412b8142014419b833b0256235446b8645119d084647a8b46825705f42bc812b01a60ee41618b60825702840be857900a20cec47688e902560da40288337064e1c54069821282570cdc19c832704221594265812f025610146ca44cb86720c9c58d8645116d084632288fe814301440be8483042211c419b80d30772028446488d111960eac5ab40a180a2033406980790af20cdc19388f503e6258438a8369070e132c0508b788423014419b832701a6033432683870421193608b81c900f203020bec48502fa034c161c051019a0cdc1c38327042307cc38a417d80a20cdc19c832705c608440e480d307320d9c0be864c842703340f9421180a20cec19b848106720b0c4b08211168e15e4069808511e9084646b8901119d07ce47781db03e6084a0f5c21103d623ba480c6450c7627ea47acb83157523c637882ff1a0523be0ed8e070431237e46f854891d323bc48083ab11d107be10b836703dd237e5d4853e917f02f402e80a28af301442bc871506ce333a2bcc05106760cdc1618579064e0a2464f48b7916e237c08f88be91830fd4201857e85870b8c1618113073122ee1ec8e8a917307341cc48b186b630c2456c7b5003922ae3d6801c8c9b018c32646df87f63822326c1c90181168e01f809a8aa7302427fc2db03c6080a273c2db13e5124e13685ba883f005c10d4317839a0e5a15acc03017d05f60be808c80a30144089839685470fcc1fb84cc814322ec05088c1095222e20f8c4d516a1028625584ad11e90146171841f090a311c0288289050207d42a0405180a20b0c4a940518546265c1fc8553132e0a8c1fc8051051a085a028c96105460fe41f985a1083e0fd41718051188e121436f854109ce0f8428d405f83660da40c540519156107c02f84850c9a033c0f8805104d6265c17182b51bb6044c2e288ad01420a442498317015213fa050c113092622b420f805f05460fcc2d180a109fd22b61b381f30e2922ae00982a307f2265c61c45538526085a151c5530532)) (q (ReplayFast.packedGroup 6 0x16442c1814108b62f6c2fb8105128a243c4b6897f027e0b7416c89810a72256209fc1e712ee1cc42868b9b0b6625f40cb852d1301041614e8bdb0bee165c2c8809700160dac0a08055067e0cf4183813f020a25344b98913059e065c4d3852d0a7214dc4d0895d131e078c1acc0570241065e1ad8d4d0be1041602a833d067e04fc14e8bdb0bee163c2cb859101fa0e3c0c8809700160dac0a08329060e086c3a481970026003405d82c700a6039408e8539098a0b3c08286810d161adc3ad82f50be20d6422444c5922e24344858915136e0d640f382d10cfd11264ba85390a6e1122041c0831881116e04b80fd039e12fc2ca84c90c5a163c2cb829d06d6121c02a8329067a04bc1c784c51882020c207855d0b86116c0cb82c6898b15cc62044bf86d618c43028241053a121c02a833d012e03f4097838f0b5e15cc11c84070982106405d8cb701eb03d47494449859e255c4b786b112e504fe2eb85d30b9a269429689b080bb0a741b5848700aa0c1c19e833f0016025c07e81cf02820174488894b133a25ec0c78cb50d69017602a80fd039e064404b800b053a0dac0a0833f067a0ca4183848701ba04fc48d89bf13b219cc16785d3031e17ec4dd86b50d7a2fcc1ac86b70cb61d4402e82f6827f0a741b58141090e015407e81cf0322002c19f8307023e112449e8a1501ce12fc347813e897f0b3c236c68502011126005811f00aa03f40c88307056f237c0fbc6d50d2204fa0c7c2cf1c59017608080e913a6118c2f8805c825f0a741b581411249041e08f892681fb0154117829d012e015405e86130b2e1d5204bc055067a0ca41b5829d036e0e6416080fd012e138c4788019097e310404180bc812f03f42cb81b706d60a741cc82c10282015419e8329090e025c0838633097e04bc4928c40825f020c0608d9905ce0afc08e41218bae26ba083c5970c0e18b40c740fd86d60a740a08055067a121c3188925020d002e1b5829d01fa06dc1cc82bf0016165c04c82688017002c07e81b706d60a741cc82c90582050402a833f067a0ca418384870242181c0978241031f062c098801718d104be14e836b01fa06dc1cc800b059201541948307090e18b40838c051035048631984bd098604843928922824330144bc8a09140e0684074812080170dac14e80fd036e0e64175814100aa0cf41948307090e283c49a898d001618cc25284bd0986289c51181a10891002e02a830706d60a7407e81b707320b2417584870652283c19f8a310ba6050419e82ad0d6a1ca441c82e713d20afc16085bf0c0e18144cc8a2d020e160c3168c410e6e063c0c580831452025c09880c10a5e002c03641078c0a181c14e8241098a265a07ec055067e0cf41948307053a0dac243812f020e0adc50789cd131a28c4167819301ce38b435a86bd0cb603f4029846d0b7e181c302867314021a5451685911af2266415f81f70b5e30040bc8239017519ce02a829d0b2e184e11885ae88db2e143188a010b221a5451642b7820e0a741b58055067e0ca4183848708da14b429c85370c260ae415b80e7137a26cc4e389c900ae230a309c2eb0a6e14e4296829d180206441b5876513c228445028a0b05b2015c2e781050d021a0c39487170e6e160c31885f70ce6184a3b2c7cb0f6e1d942eb85d314551ede16787b714391f2e16789e50f6f2ff471a4765859e1ac60f28057135d11b629c85370a46279c50f8a0d139628bc02b80e71b15041e097829d06d6050402a8329126a041c2918932820f0154194829d06d60504097893505d630040e7892f090e248c48c833f126e174c2368929060e1ac4255892d08c6041a358c05506520a741b58141090e248c48c812f126a0cfc49b85d305d630040e7892f08da24a4183876508c626143584765925224dc49181079256041c29c8920820f174c16682ad0d7a14b438489310756041a358c4630a5a14e4496893112420efc6f48bff089911b62368479125a24ac0758dbc82430b740908a110c8a2822097c36b053a0504097469583ce034a0a0c1c9177d04be02a8329053a0dac243812f05a20b74491412f80aa0cfc19e8329060e0a741b58487025e050460289228283050460289bc8283064c0738121028104be3928978824317346104055853a0dac243821d06f223dc1c98c37177630ac0c881cf039206dc1648963024217dc2fe87b7025e01544a386951412259c49746959312039c4b281419422171c4c385f080ab283c49a89e9139a263451881e501ce174c1918e2d16821ad435e865d01a6196c348876504ee03f40a086130d6201545c3412f8f6e0484303829d06d6121c5dd8c2b11ee07240db896307260b2461b8695025e1f2c120412f8c0e17f42fb862d025e16bc2b0856f104e257c4a789a3130224540f284e10bae25dc39384f0904f247c413492781ce059a48fc3190622286a413cb13023e276c4e189dd0bae32c46d686128d2b1edc14e836b1776121c1c982bf0242181c30285fd185623dc0e481b712c60b240e78827048226542528963025e064449f84c1083216bc134856f0d2a254449389711236191448f4971823e2c4a493c3190622249a4a8c917121e0c4c39246958d2a25c44a8835b01ce264432f874f0be236042e4897c932307940f3895692ef039c6f5497192e2252c4bd81e701a61d3c6c0469592ee) (q (ReplayFast.packedGroup 6 0xe84494492b8a5a2282494c5dd0a05249e23a80da924b227c45186391141248e3e687a3113e20a407382d112c9248631f889e923f003c00c80d901c2073423e8604923b006c656491b852223aa043c3f5001e021c148808c92330ca410d48f1852623c248bc293072d24562018e5e8f970fd400787ca9227376c06c49118b2e086a487c0d905d23002486c4bd17e1242e007801901b211dc07049018526100c00d88f185120852475c1f504290cb6201801b042a08640fa8597065a0bac465c8cb11d6222c31c888891d718fc32288a891972294453863b110d209e1938218820f1f1c3d98835020e1e7a3f8c3a116ad1f2e04681c30111164e1d383a30b262e82299c83f0f9614cc30347ed8f96181c299885c8f9714bc29686328b83170443047b78f6e22a432188888f6f192431e888a8dab1b54452864b11111a2600780150d111d9630a8e208eab229c31e88a48e930ddc52e47378daa191c31e8dc1114d1c5e427884d0c7219144288dc110891c2619686f7867e0862374c7e305ce212a36bc1c50f151b563238649110d1af63d286470f311aee00a83fb013e06dc05146b18bfa31f2350c40307f60c5417381ef0b490d365dd831503860d32348c85f10c218e443142b98572201a342c6850fcd19ce339889a8d1f0a2c33146858fb2191c3f246739132191c4244633907e217c32388608c63228c44f8641109518ae201840105d62b641ca46079142227c323884a8c0b22144508645113d1766201801b045a08622ebc8a30c7a22822e0c0570f4d16fe173813e8b2b006c00780150032387a099c401026507b60f6851a8b1f325c420430986121fc4187881c86130c2c18487ec8663100c19845738ae61fbc190883a8ae70c3c18988008abb0fd40078089067a021a262c3f5001e382a260c0211bf607f40ff802111de0eb41d7803d195e2b6c6bb86f90dfa1cdc1218bb30dd61994556873118a22e8a25fc0d30d3e080222dc40307ea08d448044498f5620c418c884e886f0b04617433180360862099c019025a0cc4099441f85fa08c46cb44058446170412380010dd10c56173829918010b8619d82df0512343215cc8170c8e205215bc4bd09bd0aa616785d7055e230c35e82b90cb6232a140c5cb0be104be07383550cbd043616c8dec80a30bac086812f00a2280c1b3827d07310146097810d00a224e417582e113da0b64524852d0a460a4c5228a47072e0e6470d8329066e0da44c98a211426274465886950d6904be170812e827f0d9c1408398825f0bac086813f025e27c4028893913da0b64524852d03de148c5228a03148e27cc15484e10d42292c37b85cf0aca13c20bcc5d302f20ab2154c2d90676284c15481798d7627ca097c12f072d04fe183813f1c42284a09fc2eb060e04341ca836514420c3c09f89f0821b014449c82eb0be6064447581c3036e043415b830702f22884301861a82f30c1c4e880e713260c4418a8a1313e205e414889ed1a1a0b64501810103c6034c34042b7821a0adc6ed8a12856f014449c819111d606dc4e880e7059e04043418bf305510436028893911d606dc4e880e70386264c0c882eb1496066c50982b7021a0c9c510838f86b6020e08f8082821b0bac4758051127206440db89d101ce292429c829d13da0b640868bf8856f0c1c192831913e2288414883650725066e16785d306463082086c3931a1a0d3c50181e30cbd014615b819b14260434028419b83360b844f682cd05d611f41ca8471147e0c1c52085d9055a1af43848dd483370b844f682cd0906290c1b3836906ca280c4e88a2103c611f4238819b147e2904661843685c314e452442b7839223aa0fbc0e91bb9066e07380eb127211c4520417986860b82037c02700dd059e173828d072504fe47b88ea825f292414e88ea812f073c47b408383ee389a02ac36b00aa03f41c7800b0c0e025c5c28083080a0a740a0833d0652121c6d9841f01b103961df8a9080bb0aec389844c801719cc14e805501fa0dac243833d012e04bc02e838f001602ec041c36b02fe1654700405d8472020c2d7400b81fa0dac02a838f196e039402e829d090e0ca419e833f0016025c09781cf028204fc22d81670a7214dc6d281790ae636642d74167860e06440b3819b023e0adc4a18a5b059e175c224445b8ade14c429785af1b323692224c11f161d066e183819102ce014c4ee862b1239059e168896a827f0dac243830706520cfc0c8838f027e32dc1f6817907e615cc2d78d990b06164463f806d0a7214c465081670bee066c4b4840f823e07dc458425985ba37b20cdc9ff143628644e18a17136e079c36b8b9a82f305e42ca8c7282f30dac12086310c0a03d4260840682cf18cc12c85c2827f16e431986310b2a366422a8196820b047c0b340e580ba0a741b5848700aa0c1c194833d067e002c04b80fd025e0e3c0a084bf020a16e4319813f01ca245c0bc86451229039616785970b2a05fc2e280830b2206440bc80bb00a636640cb80e51316269c4ba894f0d2a1a040cd419799420fb46d2417f82fe028a0bcc5a70106165c2ef852d0a6e310420783b91bde00240bc80ba827f17142cb85910b062514487898312da25fc2fd81e7027e25dc0cb873113022e6c296897c827f0b742f98980820b0a741b5848700aa0c1c19e800b012e04bc25f80830b2e) (ReplayFast.packedGroup 6 0x5a46e087d106e220ec0e0845f10f907060758deb03470e9c1d181df0a3619cc0f383bf057211342528e2482d3181c2c185970b220ae433981e71735057e0d1837901aa020c45486070a3a19cc36a88a505ae057c0b48685033e18cc1ba85970c6a370425284b90fa221f41aa83bf01d601720d1c37901aa020c45486070a3a19cc45282d702be05a4342819f0c661fc415c8271038220041ec8205049a160c0d1424d8d4e1d6c34f87290a1a16cc2f841c185ae163416b869f0d4e1adc3ad85f1074e0e942d885c5175e2fa441d41a38ade24b42d7419f8c0e07940f186730b260ae20b4c5310c0d057e06a83790a5e181a06ac0831256020c3f8889301aa057c49a40d58106224c3f880d51112057e23f8861075611d443840d5810622a4291889b11261fc41d383a50a7214dc3f38861075621c423e85df0f4e2fa40d1883b03ca0d4423e87a705aa015c231887d01d22fb44674083874e0e8c324808301aa057c0b487b30f6e24d42cc8b850a5a220c30488810a7220d43ef830d05a6079429b8857129611f43cf80570242035c411416982be020c06a87f108ea067c0b4847f0b2606d423483750b2e2e146e086350bee182425284830a7207040ca835504de1f74435879d049a2192137c3ab0fc222343d08877049b0b4c0f280e9077e01720e0c7db10a621643cd88551066216c16981e50ba203a42138351177905a60cf87f1128605a20cfc379074e0e9429a85dd0a3e120c29685d710da1f8c3d1889708d22fa416981e510f220dc21380e906a20aec389844b077e1fb20afc08301aa1fc40af819f08ea070412685d708fe14b40da424d8fe2100c1fd84691b82253c2fb848308fe093428f852d0b3d09362c1824d10ba1f6c429885910aa16442e8842704d3266c42d424d849e0eac40787e10f42093443b424f90161f743ce8865049b09c402b80e91a61070623f8539128a21720dac863112a0eac439419f8c920e8c3db8935101a0f1c43a8539126a1f7c16981e304e2148c29685371106220442b894b077e11f4287879f0e621a9c717415f81060354324815f126a20343e385390fbe09c449a853710ae252c23e879f01ce015c698415f810603540cf85390106035423a819f02be14b423f87f10a4606d4434880f0f9221643f0888d08d209bc16981e310ee03ac21383bf0896120c38887a10d4638ba0dac5cf0aca06d41d581c0836b1f6c40481b510b5070640587dd10d606d613782d303c613846b8419f81aa0e9c1d285d710261f3423a835310da067c44785350bba1f8c2418be905a6078c13887a3106e0664186812f0db5067e3f883ab02d311fc42e415f810603543f8801b001e005400c847f02be1eb429688ad075611d43d7415f8106035423f801507f6028c0af81690a72067a0b4c7f302d21df20cfc4750fe2067c3bf83ab0a5a1e120cfc47f0fe2067c14a81af8a5a11d43fd83ab0fe9067e0078015129a02fa0cac7c907561f0a0afc1c50eea07143b7808301aa11fc0e081c503221df43b580e70a721dc402b81e304e21a1a0adc85b0a4e1f6a06ac64706f200541fd87bb0c0e1b543aa80d502b620e43048b850146057c3ff86d70f1605a614a80810179057e201801b1c81056e06a83790c8e17ec18681950d7a056c16580cf1055056e0d786d505e60de43aa87cf06aa181c0ad8e25097221ec075815f0ffe09fc17a86d10d3605a41c186131681057e201801b043a08620adc1af0daa07043e7835506f2181c1d383fb07460ae43c5819f0ffe09bc0ad86d10da61b3c35786dd070a057c0ef81e70a3619ca0afc69b02be09320d7c6d503821f3c1aa875506f2181c1fd85830b22165c33982b903ce1e2c0cf87ff04de056c355824e833f0a5404088be832b0c342fd83790c8e1d5406a87cf06aa181c16a819901ce065434d81690b22165c33981e7057105a60ef8607074e0e8c28d867303ce079415c868506ea389414284a504d2023c0b4869705e9065632380d50f9e0c341aa86d117c503563aa86d5035e0ada041c6490c8e0de40078019026a0c7c4ab86070daa1d54486808301b21e9406d893305aa067c41c835101aa1f3c1bb873708be12f46bc859710f619cc15c80e903ce2fba06ac0e711be11b43684083826a19244ab86d50eaa24341bc8607063e191c0da87cf032a020c1aa80d508ca20ac4a8887b059638b441c80eb0d6a2fcc3048bf10cbe1a4c36e8b85094a05a41c2823f0571020e0ca831f026a003c00c80e1126620e41a8808292af255c23e8483090a252c42b4957826a0e9c00783a50032343c06d847508f2118c3db89350f3e30cc43a8be90a460b540cf87df01d220d444181e502020d445f64951863e04d40078019105603641658e2d0d6a1adc46f87cf036b0ddc0da8c9c929f0ddc5d5494d890601b24a5c7f1126a219c2968947875622024a2c7f10a6a14e44a1c88f075621b249fc7b710a2213c31d8844925f24bc425493d801e006449cc0e108fa036249bc5db0d6124d645086491109221e4438c9a9223100c00d891092670e9c1d28ba705662fa2486c401003204c4486812c8eab1d54323864111510d0e1a1861c8397072c3bd43438806006c1a1821892632214325889e910f24c44458641110d24c63258643114d24be45186431109027600a83fb013a027c2cb8dc0925b0a543c64929874e))))) (q (q (q (ReplayFast.packedGroup 6 0x5d422a41078806247413e899f00cf034c48088a3072204143f884010036003c00a83fb00320e8c5d38bf106e205c42778cad025a0a4414681bf00ce041c294885c820f0f4c5344105820e06e415e819b0c8a034c0828594857b0a740e786048373041c0418607037216ac38b41b98106066c3228845057a034c041831910a1041e0cd864501a6020c0838851108a06e418cc4dd17e106e60cd86450106041c422831903721dea18cc083020e066c3228845057b06440dd82a1838a1dea0ddc0830f8220c42fd87ab0892103a083c19b0c8a064406984010036003c00a8019043604d408288cb0c0a387c1b58055036e05043fc87c7025a1e7c1928205106a17ec1ad88df020e1b442528dbf048235e42cb888303ce2032082c645043604d40c88401003206ec0e781cd025a1e243b7878f0ed604141028778820b039c1b587890bf60c641ad88b1020a1b442528dbf048235e42cb878703ce1dd210dc21b038e073c3b6421b8036003c00a80190f66070c70f420583ee2e9a0d9c36505be0c9c1c9419b81a6020c201801b109a229c1b5819b05be06cc2438827072506ce041884d05ea086c302419b810621340cd820505ea020c48f884c833720ac041884d03360c8c150419b81062134415821b033606cc0c787a485431eec102c1c30f1506ce3028083109a034c453836b03220ba40d981bf07261f3c3dd81f7071e20e20fbc403003607da0cdc083109a034c453821b0c0a0dac201801b0d6a1adc0cd87a505d206cc0df83930f9e1eec46f883903ef182419481df970a08520cdc0d3114e0e8c0cd80e701d21f3c1e3887a8337020c426882b03221e2c0e1819b0f75034e041862103be232c49281f70c72213410280d30437073c3c540d38c720bd40698365001e00641cb83990656329a069c639105617e420184010036006441c835d05ea0e5c198833d0f7604c406987e505ce07bc10d40d3886e0c4c2e982cd06aa20540f180d307320da43e788b105421b42069c2bd05d21e9471686b501a60d4c32f4355859a0c4c1b3859303de226417481e50f4a38b435a86b70cbe22c41a9c0e90f9e21ec25d818a840b077c04181f70c72213431089251196100c00d82df040a07bc161821a85eb0a743c542c385be0d94214420585be18e4201801b032206ec0e387cf0f76081441c8365064e23c41c942058bf20c6420741f783be18844658083001e00644278205058612040fb81c701b507de0ef8621124a232c041884f03ee0d4c19c82f518590d4e1a981df0c422494041884f03ee0b7c0f788cb0586100400a83fb0032137c23384d106d2388c1cc8327053a027c271435383be18844928083109e0bd421b42c3840a21c4041884f03ee0b7c0ef8621124a232c3f883a707421a441d588930bd60bcc6bf831f058622e218fc00f0032036a102c1df0106213c3108925040a0bd614e878c840b18840ef8083109e07dc2f682f311960b7c102839885e7100c200836505c50ab61b486c2840b073c3c641f783be2294041884f0c42249441682d10b9a07dc293889b0a62224c6f6874f0ea21ca45f988f5102e2e0418382ac83ef1f9c0fb887103be20b4041884f0c422494465820508e61f9c44988a50b9a0b4446585451bda164c3ab8751102e1a8c5f984e7055a20043c68307012d08160fb887103be229441685cd05a2188449288cb0a3a14bc44d869103ca11dc22f85f10f4e21f43a780e9077e1ca432f86250a2107de0ef88a5105a17341688083109e188449288cb0fe2081444d85f10e9e1ca417987e703ca0bd4297869103ee0f542e0878d0a220ba40e681f50b0a205a17ac8a505a217342f8875117e6151424084990f4d0bce0ef8621124a1fc4298853b11260eac348420583be188449287f10a3a0812165c1cf0731081644983ab0a4a21820fbc1df114a17340be87570d460b442c041df8c42077c0fb82050596093623a824c859707dc102847510da1fc4414846908fe120c43c885d0f46250c16785350a3e1f8c44b828580ae0efc4644205914218ec44241f78a6e14b40fb88930c421fc4200800f002a0fec1d18861075621c410285230a7211f4231888911361f9c03685c110fa131c25483bf152507de29681df0c4218ec0fb888108ea0934241847504ff003c00c80de83ef14dc31d86210802003c00a83fb074607dc100820510ce11f4231879f0a7221d426385230fbe01b4074888300ae0b641df81e51bd22a4c39886270d950816241847508d2219410285390fb908163ce800f002a0e8c0fd805700da29f41df852310d5080642b847510a507de31d81df0c421fc421883ab10ae148c29c885b0fb6093440f81f708d221520fbc2cd03ca18ec3f883ab10ae173c2fc8427040a197435381f7055a08043cd830704d60c5a126c4030802003c00c84830bc231f430683651afe036a102c4e10b6d07de16787f1075619743458e2b031e07dc3f983070322245a0efc62101061fc449f847510962104296847f108e07061d5883e81071fc41bc80830c4218f449f87550bae11fc23a852d02bf218406ac8710756224a041c083115203541bc88a505ae057c44985c903823a540b441c1810622a406a86d506f2229416b815f11260704319846710fa17246e087d106aa03ac3608607033e14ec34241c1914a1fc41d588711bda1d3c3ad872914ca) (ReplayFast.packedGroup 6 0xb6c1b483650fa620f4235887f02fa03ac6f5875a83471fa40f1800f002a1ea403685b504d609b43c78803018215bc15a4169819e019c2018401058617ac171408780a2033c03380d30fe2021c45381b5112a1a443f4810503de20640b4819b88ee1ea20b4c25900ae154a082c895114e1fa417487a904b2015c3ab85450d46164c27f8818810f04140078015019e019c028808705d201b43f8816900aa030446082b482d30e5c183808705be1e2c3928776820b2404067408783de3004149829d0f161dc43b987750b8e124a028c0cf00ce034c3f882eb020a11d4028852d08fe06d4600829d020d01460828475019e0bac03380d30fe20144315839506d631f42ee847f03690146082847f020a11d406780d30fe2021c1268051036a21cc41785350a3e11a424187e9113a21fc3d482cd0509021e183810508ea033c17580670fe20dac600845b0336068c043855d010235fc0fa892902d1068e03380cf020a0bac60087f1033606e423a81a308b624a408341a380ce033c1758105002a0fec0fa80b9033f0adc0514169833e068c1d587f310121f6c0b4881e8373003c00a894c8347203c3f087fb02d220920cfc7dd10161fd40b48820833711d43f88535052e041e3c2877d07561dfa082c10500ce033c06988a305d60dac1ca810708fa177c0cd83a5074e2fa4201801b001e006406c88d90431066e1d283a70bbe2fa4201801b066e0862083c105020e217403380cf05d6034c4518c0106d60e5422d892912861fc20b8c94710cd041e24280cf05d611e403380d3020a228c1b58395001e006408388290672036a083c2a704fd0416067806701a6003c00c810702e20a9c0cd8051090a04120cdc2eb18020a7429b877c82e3033c17581710a6e066a083c0cf05d60f440838171033714b4067806701a61fc42018401036a20bc2ef82c305c505c6067806703de100c00d836b1802198c1ca410787a2033c175806703de14b406987f1020e10c41d581b5101e0dac6008315072a0a4c3f0830702d21fea083c3d1019e0bac03381ef0a5a034c3f8810708fa06d4405836b18020c541ca82930fba0c1c3fa8169859a05e2083c0cf05d6019c0f780d302d214e463e81070c561ea43ca8791060e3004166817905261e4a0b4c3d10a5a1fc41d385b90bbe06d41228bda820f0b3c06782eb00ce07bc29680d30a7231f4291862b060e05a40838895101e30040bc82930ff505a63f48c0102430a743b84107859e015c09080e583c6079440840cf81a6020c3f883a7074a2144067881d01ca212c29685230372211c4248799059e041c1d588410bbe2fa429c88310fb20c4c0f28358820f020c072884b0372033c0078019107e041623c80de81cb020c033884d0c8a211426f8083109a191442280cf103a0b442e980d310a2129425c84bd10861f04075810510620c4c0728799020e18cc0b88bad02d105c6041884d05a21964386416988e62102083c083109a0b440828831020e1c4c3ac8d80820f020c42680eb0c0e034c428844d077e212458b85910345041607580830c0e034c42883a7074a18245f48371170a160c2c882b90ce60d7c0f3869d05761cb43898b9b175a211c2f4884081cb020c0698851109a191442284b9108612f43e080eb094a033c40e82d108ee1c2c42040cf81a6020c42883a7074a039442685c70c8a211406787ab020a31f45f485f710621124083884302d2129425e87c1037622c407581930da21e643878477175a21020b4c08300ce0394426864509be2112083c3a5074e034c0418851020a2fa4072884d0b8e191442280cf0f560e8c1e3846b0f8206ec0c98798820b020c03380e5109a171c322884501a621443f885b90bda17ac4a78841108e1f041d5863308ce137c42184a51b99033e04180d310a2035c42080cf0c66119c42181050b7217ac4a788470f8203ac041884d0c0e034c428853b0d0a0b6c2f8870b0e9e129439481690c5d0416426863308ce210c3038c7d0bee14cc29d8525108e1a1433984e105b61c6c70740cf8106035c4208083109a181c3f883ab108e14c4342817d0eae1a8c08280cf0f31041630385310d0a067c041884d05b6015c10140e58106039442587f10a5a14dc06b81c1108d0396041884b0a6e20fc1e880830f56019c3f8800f002a14b40dc8539108e1e643ec806d0756015c4208475108a068453a406781a6020c1d1810500ce2144083884b0a4621240dc879902e207541e388430a7214dc34487d9107e015c07241718106019c082884b0a5a211c3f8817101ae066a0e0c1c1108105c6041810500ce212c0dc819102e106e629688470fe211f442083ab090a20fa0b8c81d109614b442387f10f3205c40cdc841075614dc41f41718a5a211c23c8539107e1f6402b82a8820f020c03382a100ce020c082847503960c7a033c10500ce071c00c8475001e073406d4067820a034c20083a507f60e8c03382c506d60da41b282f30712222c41e87d3099a178422e882f10fe0c4c61f406780ce04141758393001e00640838171067a121c49c4171820a019c3e5852d1182034c201801b043207dc1088802820f019c08282eb0726100c00d810704320cac201801b104e247a083c067020a0bac1c9833d090e247a033c06701a62404451838b020a0bac00780150032041c31a817104a60b1a0b8c40107f6)) (q (ReplayFast.packedGroup 6 0x19c1d283a30bfa308a0e0c1cb0ab2019c2f181c0840b063c218878901d607b4244418f839603ac23f84670902063c16a82d70f49063e033818f040a178c3c2420583961e2410286410a5e2242102c78900ce1ac42978894839b178c2f38824831f019c0c7878b040a07343584205839619043c7418f8f1617540e5878900ce17c43a88bf3182e2e7c71a831d031e1ec40b487f68407179c2e141f986361fba0e3c35706a220f20c6c3a7074215b428140eb81d6071c3bd818d0f0507de498884a838f019c2ed81c70f0507362f38776839703ac3bd41c781d61dec033864303831ac43c7418d8c961e2a078c709072d03ae03380eb0bca1ac43c7818d00ce03ac00780f1003218fc3c5847d122506360c68782835b2484442418d81e2019c6ed890a81e3019c0788cab0b5a1e22078c0f100ce0d041cb4157868210041b2836902ad03ae075877e81e303c43c441878bca1ac2078c1ad038e019c1a0813501d610041fd877f04361dbc67180d70c0617f43bb87530ef21e3c2668773095a0c3c5a840eb8382019c07880eb0f12160c03385fd074e0e942c885c30f0e178c2ed85e70f0a1e2c395877681e31e3c3c4843103961e0c3f881c103da1e2c16d81870a5e14743be878701e207943a787570e521a8c10183d500ae14443b5858505d207340f78774830f10c40e587830fe21e1408381870eea063447a85250f0d06360c38775086207b43c581c100ce1cc439486a70e9e139c09987730ed60a4c19f8316830f10c40f6878b0b96019c144836705c2061c3bb876b093206342a741ed8fe214b423f810683971fc431f878b0f1214b429b8106838310c43b887890a621fc429d810683770e9c1d28ab483730e9c1d181ec81e70e941d180f308b9068e16e82d51099067e1d083a3168a0f4c5a140838106014442740d380a2034c454419b895621fa0c9c557083d063e2e58dd4830f0ba445c417d85ba38c20b4c3470ea504ce16e8280823f06b446640fd85d63002078c5cb02f903b62048d6e81d70dac52e40518c1e0142067c00d19f903160ff8dd0813b012c3b0405b8322016a043c39f0875019e3c68051819e0144043860500ce0a740624067813a014404386051196033c033840300360e5c075832d06e20862075c051010e031600d800f002a00643c586451c3d02760678051010e232c1b5860500ce003c00c82931c36121c4874087810e120407580cf00ce034c0078019013a03c41cb80ed05860312076c0d300ce033c076809d0f5203ac0788331072e056470d832902661efc08f883c813b03b40ac80eb00a2033c0338169072e027470d80fd065204cc3b58779023e1db204ec067019e03ac0288169013a24520b4c31504d60a74144878b0ee21dd42e385ba81db03ac02880cf00ce03b40b4836b062a24346bf818705260a743c587710ee61ddc1908c06830f24341cb809d065630a20b4c0eb00a2033c03380d3114e1f4c0788369072e0e6418382df0e4a20ba076c0eb019e019c06987f1001e006407687d306d203c421b8399030e012465480cf00ce0e5c201840107ea0e9470d832b0c1a18da078c29d0f1d03b607580cf00ce03b4102809d185103b614e876f0b563702075c087019e019c069801511460dac233816910f203b413580eb10520b0c6bf88370f72243424087a305ba03a408f87cd1b8212f42c180f1011e317412f829710261f8c0f18250823f064c08f8b0481d7021c07584810f4503ae0b480d31146033c033836b031e0e5418380ea831f05a407680cf00ce0ba416f838d0f4620a46c0875117e6063c19087fd11ee1e220bcc049017d0486201801b027d021e043812102d3014444f413f85220852090c0cf01a6014404388a306d6019c04183a70746171c42e80ed04d604841ca8307027e1f8c16d85f10e9e1adc0b4873b102505a63c482910ffa05e45f28829058620da09fc0cf00ce034c451836b0106171c42e80ed04d604841ca8403003604fc3314121874e0e8c17486e90f4616d40f181e51026166444b40ed819e034c451836b00ce0e5c1cc830705d20b7c3d1882901d7068c6c0408780a2033c03380d30fe2021c1738299062a149c09f8399114e227440c836906ca0bcc2e381e70fa620f429881b50bda20bc1688b170335021e02880cf00ce021c07580ed0fca04842e38c01072e0b2417482df060e1e440dc87d681db03b442f82db0efa0a7402a8c01072e02743f982df060e20240bc881e81db14741b587f1003600540b482e908d607bc60081f904d60a7416380ed0f16171c23b80e5033e2994109419f981a0f543c0876f184a1dfa0b4c51d02d21e9416c82f50806006c6008397013a0b7c1838815105605e448c87fe82d3003c00a806d07f6171c16d8169047a078c0dd8c01072e0b7c0e085f10ea22fcc0e5819f017d072e183818f0eed070618382df0f2e05e43c980fd0ed506ee135829d0b6a1daa0b4c5c702d209ac1448795102207942da416985b6171c600839705be0c1c04e880503721e5204ecc01057e100c00d8b850b2e18243a3821901fa0272075c08700a2033c03380d3114e1fa42e382db02d220bc0758819051207bc1cb82e9060e1ea40dcc5f103471d445f9818e81d7034c04380510d221fa40b4882f114e0b6c2e380cf00ce1fc40f181a305d203ac1cc839505260c1c0bc880281d7) (q (ReplayFast.packedGroup 6 0x18608380d500a60bbc068809708060fd4241847100c210041fd83a306821ac41ca8e23072e131c0ab819b1a8204c61e983d91525041e029847d01a2020c2ed84830d6203c4296892e81ab041c029847d00a2025c1d383a50b8624a42ed80d4824f0804029410780a611f402880970b72041c358892901a9041e029848308fa034449480f181a6025c03381b502e2190c4a1858f0682375a068c0d101e10416497810388ea080a078c93d00a503ae2ed83a7074a170c30186150bb20e5a068c05300ce100c00d82e501a2034c041891b01f903460298765074e0e942f085c30c060d0a03dc643036901862bf852d0af901560a6812680a7014c02a8067074e0e8406985e300c218c402f81cf00f60a5c068839680f70154030805300be019c31881cf01a6100c1fd83a301d60e5c1438d2f00f61392075c5e3074e0e84068c6150a0501860298055020e034a029c05500a6221c02a80530c6203ac07885e5074a025c23b845f040a0e9c03085450b26170c3018c2880c318c429383d90205014e02980f100aa019c20183fb00c2073c0c78549036616fc2d0406180a603ac02a806700c203440e480ff80ce003c02f829d018202fc12e839680c3025c029820501e2015402f80ff0f4a01842a287e50b26015c16c881503c6230c6ed882a80c3019c14e83f5001e0b9c29380610dbe16bc30a8571072e30ac04686bb017503fe02f81050c7e1e7c12c874f0e5203fc173852700c2220c47a880c81ff09643ac865b0eae1a8c16e8067053a15143ef859300ae203407f81e309ce064446187f9072e0cdc411410580ce017c14e87a905ba09643a787590cb604c43f4810500ae03fc0ef8191183504c63d48067053a0b9c293889d00c21b7c40c85af0d2a18543e9836918f50186033800f003207bc17081c301b1017e0d688a280a70154029888700a603c407585e5074e0e942e1860300aa019c20083f5001e0fec00c81a308ca034403081c905d2131c098854900be0a740f788bf031a0e5a0d1c0f1001e00540368ddb041a019c00c80d9068230aa029c053040a03ac04b805500ce100400a83fb08be11dc3918be7041a07d42938103039e0b2c15684de8207086c10988a70f4a21ec44c81a301d20efc27081030d021ca4532850b0c461132109c5c905ae19042f8887f04261ea210dc84d10861e6407482dd182a09620fac0150e460154033840307f606cc2d08631039e07d2102c0eb01e20154102889084271d64074865b0205081644a8067080200541fd86410c7e211c440888f031e073c26f829d0e46306c361419b840a222c0cd87d2840b08143e384a90f89081625684af10e9077e44587a904261f4a0dcc3d316c903c602a80d281d701540698097040601540da80eb00ce100c00d86410b1e0a7431f8171039e03c20d9c549037214fa02ac21b036601540ef854900ce020c102836b052e0b2a10dc05503be1812109c2dd1b11081604182e70a91080e4a1809683db0e9c1d2820283bf06cc02a8097030e250a0d9c15b0365072e2cc821483770a0c10a41b380a2228402ac06703960dac14e805103da056c4528055105a0b7c0d981bb18020e4c41d85f7032206dc0e183070fa2103c3de405580ce056c02a84030036081430481de840b0a9c033805500a215cc1a68c070fcd07b60e5805100ce0a741b5814103da1e9c452889304b21d445f982050d1a20b2102c06700aa0a74201801b036608620f6c067039601540e6c403003635ec10a41cb812e020c358818702b6179c075858f039607343928820839b025c0e582d70b8a0eac15581cc8397179c0f683ab10420c6c18e81cb0fe907b60e6831b063a1fec0e5c1690f5e0eac3da415b8bc61ac204bc15b012e072c0f68201926e020a0f6c09702b620fc42b864b10bd072e41f88570c86218a0adc09700ce056c09081cb06d6050435885e50bb612320e5c12102b6025c42b83a7074a218c42e863f10be0bac2ed85230b86180c0e5833b1c41072e41984030036207c37b885b10c6019c00d800f002a00646158d0d1156202436f83110b0a2d4a0e0c08d025504860908066827f0a1c09f4121850e04840334097812e21720adc05110c1025e0ad87db0382217c16d806700a2218408388590b9217c43ab86a3039607b42b885af0a8a16444318641107e0cfc04b41ed90be1f6c3f984e71012164c2a241cb80ce0a2c14a880913e61fca0e0c7db00ce134c1d3800f074a0054241852d08d20804028879b00da216442a85d510c20b6407484270bb61ac42e188630bee180c419835d031e20fc0e0828b052a20243f981e30cfe2eba0e0c05110c20e9c1d285db0b86180c41981c10ae218543f9827306162d020e0c05110c20e9c1d285db0b8617dc29688590b5e160c2918268831f019c1fa800f053a073c1cb80c10682063619f808c82b7056c29c885e82b7149c033829b00a22184083885902b620fc0e783970d4218542d7415b8b92014443081fb02b6019c14d82d70c8217c4431874f0ea235ec358872917e620242f381e7103e2e6c5cf85830fe615c42d741078bc60632075c18f10dd019e3c480eb0382041c3bf80670bca1ac42bc81ca838311d40f6418f90be0eac448410788621fc40c780eb040a120c0e08106840b063c075820508d2084c0e0843103961fc43c281b50756190442f421381d6) (ReplayFast.packedGroup 6 0x13942fa8cb6802f005c0638c70812f155c67740838df23a12040c8d5178d01fe2ab848e808f02a4023407d803e132a03dcadb03ce0f5c6fc8bf505b212fa036c18302fd019e1eb8c3d164a3a1456d8df909c2175437e81e50cca35c416c8e6a80cb12443644063987a2c942ea88c680c300841eb8e851bf230f45928adb0df21bf42ea84e10dd619942788d931cd61c9c07482d9189d017e1eb872080af0f6461e40538b7a128a028c1431c71006e6b28e7c80330b540978bf8802b04f4112807e80171fc400a800b0105003e01080cc801701440058015001e229423c801500f9003e00a800f1112002c2f78053003214ec23d87e70f4e14bc449810d0ea21d645f9865b0036035c3de8461034205f443e401b802a1f9c44985c905b60abc41640198bde015c007c00b08ea11cc029400b86f20054033801906d6002c00781210036073c165839700a20b7c3748307114a301c4164057802a181200dc00f002a002c302400f8032019c201801b027e0dac0338c370282003a005c019002a019c200800b053a014402b852d0a6e057a02bc051002a100c1fa8053114a14ec297857f0b5e165c3f38871102e20042e5849280330054069400f801e006462c4015802a0184032806d00ae0d0403381c302420e5a02bc05700ca018400a800f0032017c23c848501b5015e00a853700f6015c032806100ce0fd4007888700c60a740e0407b80f6005402b806500c2221c1f680fe80f7005429b805700ca018403d80eb125d01ee032806100bd015e02b83f5001e0234119805707ea003c046822f0c39015e0328061002a019c02b81c9090a221a02bc06500c20054007801900ae017c23c80da80af005402b806500c201ec0ea8067001e006414e80bb0d760b8406c407b80ce06dc036c92f0a6e221a032c01508fe0194239848100c2019c007801901b607140b480630c61019600c8065002a1204007847301b50196030801500ce071423f806d01ae10041fd846709be134408f80650c6212941a2861d09020fb429d85250b5a02fc7148099059201ec5a0808101ca2cac1c0884d0f32210c2e58c0d01f21c2a040c7e9012e1f9203dc7d500f602043f480978c821f62040c27304da201a03dc84d04e61f92036c0150902003c00c847301bd0196439886f0c822102031c33f11ed018603085fd00c6370c0f68015001e0064036406380f6018c03085fd03da005403383f5001e0204032853d012e09ac0248b4b017e02340c881bd0356248a04bc097001e018c2fe81ed002a0204033806500c20fd4068804916822d2c05f8c95011a05143e58335016d03460338403003606ea05bc309106207e440d4097802a020429e806700ca01ec0318061012e0a5c0fb409780ce0fd40078049169602fc0a9808c810324dc0318061010201ec20183a700360e8c0e5854081030e9c1d0827480f70734031c06100ce018c14a85af01021874033829500f61312040c067052a2444199823a80f7019c1a3812480c701842fe80630bb61862031c061002a019c03d80630c3a0d1c00c800f0bfa07b406c407b80c201ec0248067017602046ab85fd03da242c0fb407b8bfa07b400a8067001e006414881f7030e01b624080de80c30fd403085ad02b62f32030c187002a10041fd8061090a11bc240806d0b4e30643a484c880db019c0fb836b0281018600c85fd03da003c06f405787da005606a8053002a120c00c80d1001e249c02940158032014c2ed8c7d0c060e8c04b801501a20184033800f00da04c402b892f039206dc0cd846301b5015e04b83a302620344030805300ce14e4296852300ae06dc0cd8463032a06d4256817080af015c0ea84710335015e0c88067036203cc26a879f10ea20d444187df1116015c16c80e9119e0d740f28bec80db014c04b806708020fec24d84cd08c606dc497852d00f50056029800f002a03c403685390a6a02dc0818052816f014c007801501e201b429c840307f614ac2cd806700c202dc05585db18fa180c00d83a5041224bc3a38a7681e3046c03040d580a624dc03e40d180a601f42ed806100ce070c0e280d50a5a034206ac06100ce07140d581bd0386014c03e85db012e1004007801507f60e8c06a806d0d621334098819b08c601ee0b8807b0b1d035602985db0a720346358892e80fb020c200806100ce070c0db81cf0392014c04b801507f60e8c02880d311121f441b5831f08c603d443e84c9095604c2030c05300ce014403080d3010603f414e88a080c3034402980670806006c06a806105d623aa030c127020e014c030800f002a03c429c806d00a6041c07885390a4601f2078c10500a501f608380d101aa025c02985db00c2019c1d383a50a86170c301807d0b1e03c40e381af08d2137c252826f0fba093c139828b033d01f602985db074e0e942e1810701a203541d1809700ce10041fd847508c6131c098819b029a18740bc82ff0b56062403e81b8829b0e8c03383f519da16b40dc80bf033e188c04c87d510a209cc3f4410780c2014c296814d126e24bc23a8106829b18544944107801e006430e876501bd03560298067068e23dc08380d50aea1872083c34708ea338c2fe8753125d03560b4820280c3014c04b847d01aa018408385750ae2250a083c06701a6020c14880fc80c30354029840307ea01842ed85dd0afd)))) (q (q (ReplayFast.packedGroup 6 0x160c31483a900d200b4591813701be2d3c00e8b0c805b04d401483ed0b060f4c06f8b4f18d602ac6908b6680532d1c5ab807700522dac01b8061005a0f5c00f8d6318920842030ca73007b34d45b440378a96018401e807b16460f9c53f803f010e2d9c67287eb0882385c08b803707ee14d4244848d0cd612ec05b4087844629c42b4407b807a1bb403d403d95d6152c111803d178e091c33a8dfd024630d4211863b155100de00a8d9d169e2d9c6338b0c80532d5c0148077010e0f9c5b48aeb0aa2169c381840909fa1ae420d8036810f2d1c03d80d515d501ee53f806187ae007c314403781a20edc675800d01d500a60308b57006e00a4047802d00f62d9a01bc03d18f22c8c26a84230df22ecc2208cff006d01ee1b087eb01ae13dc05e841707d600a401e811b09ba27dc04383f70c5a0a8c263815902ea05ec6508445032e35442fa8677091a1bbc1d887070789018653f808d00c204d46594061811a007c1eb807b005a023c05d809716f62dcc076821d00c102fe00f83d7195e2f3c6b14097803e0f5c6fb8caf1ac61be41368da6811b01ec016808f01760f5c0168abf156e169c45b408799d60912030cc6303b230ec3358061164501ee03d8a7e810733ac1d9407b87ae01dc00f8629168d01de0168aba80d714040068237012d010e1198557019e123a020c02b1a32053c05f403797922c32016c02b00f200b40a78043021e02c403d8079005a010c66c807701e601e4016804319b20fe41f980b100ee00dc0a7802b008233642068b2100d101060208082808701e4016814f005634640354041821e2ecc3758c8d1aa22edc6cf8e1302b208f428280110082010c0e885a512c2036203dc3d100f501de03c802d00de01da042cd0b041e31ba03bc03700f200b40a78cd71aaa00dc2b08583011a2d5a01bc079005a01bc0428077006e03fc54f408580f200b40a7802b020a01e4016808500df053c058810f005601ba042cd5500ee00dc07f8a8d150e01240408a6c80ef01dc0158079005a053c082407780ee158401b8079005a053c0158d5501ca021c1e883d3010a2a3a072c0a700922f6454783f318de31b4107820919e1021e03b8af1169201e4016814f00ee00dc21086ff0df21acc5d98d5102b22a1408780b103d6074410e837904f607ec1b9406f9bea0fb4037407780f200b40a7802b020a01da042c10f016201ee6fa806e80ef00dc6aa8079005a053c03b83d107a62a2c5b98c1f016207ac1b98af9043a07ec32640778a9615841cf84210df201dc57583c3009203f45458df318d62e2a03bc4210df22ecc5e38b46806f01e4016814f0056041401b406189a6074a01bcd5500c203fc03b803700922d7201bc0ff00c2355403b808516ea2bd4010803707ae10846bb8c3d164a01ec37c86c7191502161eb8af109822d7203bc079005a053c01580e5011e0f0c0538049010a08743a18a990b9e2b6c28383d708421bec07e8077010e13cc24a849719ed039603c802d03220f5c21086f90dd6364c37e86650df61b940728af315f200841d683af1cd637e42ea870481cb0f5c21086f9176633140748b7280c303fc6aa810300c21d9c072406180f200b40a78191005601845bd8105816a331a030c3d708421be45d98bc700c22bea081c0ff1aaa03d45c840ff805601e4598802c81eb03d456d40fd95ba012458a40f580420f5c6fc81e500c503ce206840b171902de20c80b681e302cc53d405f8042017a074c08107a603a2072c04916b5011e1c18381168100b6023802d157502ce57380ad168502965ac875d15d901a6577875d16b500b60358b23005a35745b48069007a00945ab8b4707a602cc1068d2704560fe46bb823d042e085414f83650026076c08e4069807a31e4135808f16ae2d9c1e980df1d0a105c6bb86ff0df208f437a8bb30dd6156c5938d9f161a141463b85a5169e18841c184db089d00b6035802515d6029401f875d16ae102c1f58bfb005a321c03485210a62119448188e7077e23ca035c06b1aaa2d5a035c06b01ca0f4c1358a7f01d3008421940e58ece2baa035c06b0b06023602483d314fe2d1c2608aea80d7012406f404780d6011c6a08aba808f01ac55d8b2301d216a4023808d07a615440724047846e011a074c237164603a40788d5915162be41eb84250df22ecc59388ed162903c628486f1171d03a6135856114fe0084033401d804e00fc064801d03b6155c11880c7029603a2077c40d0aae0bea075c51309d103a608582c7022a116206fcb6b168e0204575406b80d602346248ab6811b35645ab406b9646037c0468abb07da169c2a883d300d60396575803d19022d9c20b8c8d010501ae01280a500d502fe05f8cfc81bf2c8c04683ed15762dac5a3840d01023a1457586ff01de321c359821d047207ec6658b4e811b02340108a7e811b2c8c55d89f5157608cc74287010d32158455d8a7f168e2d3c206802b011a017c0a484d702722c3204cc229179608346728e1707f2004c347809881af00a41f3832f08821fac08b86d90d7e0fcc1fc8ba50082010c298852101be15ec4dc40d587d200fc20d8ce50fd62f9c1fc85310a42111a005c00b11d1034e0058bde81a3002c2ff40cd8016101a00ec00b0039031e17c8263042d02de2c5823d165d02a659f8c26813308341f68be70026010c10a8cad04aa) (q (ReplayFast.packedGroup 6 0x25e0a3834a810f0f74208871f08a61374027808702f6099c04f4095819633043f540878822137438f8453183a002403ecc43147101de20985ab0a2e0ed42bd8076807f104401f405f80be345a037ca9d019d00fe1808d428077097c3b1804b083616ac28b807d0b3900060008b46804f365468340018002009c01f806b15d601940b58d49007613545b3403b96ce2c3401d8b6a807f00540008b5f1b0a16ba013c03f0156009c70c40398cde00e43344001800234d4037400180de01946a4800080df2da40378087016210ac30e8b1f012a0fa430f86ad0a6a025c6168098812f0fa435680b10c3e14d408d848b012e26ac1e381d6812f2c7c0df80b117a610ac39a83e90c3e10fc21c8cbd1702059c1b28a76810f2d1c03786ed07d2021c5508015157235246c2809a810f01bc08d8223010e01940228a3b19ca110401783f31782148404b408781fa18445a7406f80de2d1c05d83ed018a36140348d4901fe108c5b6808716e103fe26a8b6c818b00545b140bb818a02ec5644087848e021a05dc0c5017612cc57340bb87da02ec0678d8516b9031606283ed01fe36143ae8aa11a92026e55e8ac109aa091c04d40ff8192031601189530eba0fb40328d491b0a03145b740fd8c3a08ec4fc40f5802a2b42021c0ab008500be1ed81511a7a00bc089844118aa0fcc65c83b881e3005456140398d661cfc5d9803881db088c55b40eb80421b82074c03318f1039600a8aa481c700c465140e189ae2cea06fcd3d07e61fac736852118ad032600a8ab8818b02ec5764095881602c404a40bb880a07ec12382230ce213ac2a185050e8205ba04acbfb07be390a01cc2230a96091c3388405178a1d7c5e380951c2a16240f28de900720d8c679401980322d9a02bc02100ad026e21180878dfe1be439f86f307990066000806b09be2c8c00c862316d5006626a801880f70e5c0238a348033296400c863509f609043178c1907020dec1bb8a250bee25544ea815d03320bdc00a893b0da211c423e870f149e30945264051882a012c31184d50df2014425a86f3047a14143b184b7079d00060008b6680a3105402584d50c461bfc37c84b50e7e1bcc2828cbf079e0fbc03d40018192000403580870c6a13ec64c8c191c4a01440bb876301b200841ec8c3d09d6031464240878192035c26a8623000202ec04d862309aa296404380d9802a29f2043c087084502ee01083d901762c92064c00100d6032431a8e2502ee1d8c067c01516a9032606b800109aa188c52c80150846021c5aa40bb83222964524848108fe119c4a08a5f14a604cc607817c810f12d4282808680a302ac028409b81562422028c6351c4a05dc2d1404382e61d2a01dc163044e1c7433e80948003033c0008233008602c4015401994b2090451a400196ce2bac06780d70c4613540c8806b01362d1c12384230df22ecc04a8bc51a22000401d8abb02ca056426a8b470c4639ec3308135043a087c087801909f638cc0288b088033064452c89091282073c00c8a3c813702ec47c89090c6a13ec1208c191c4a37041a78c9511c2026c46d88bd118a03241698385049205941cd40d780d62daa067c0cf016a010a067c071019d03560368b6481a322bc70e8226819f2d5c55d84a714fd033626a8b8a81932314470827111b503161f983fe809b0134674404394f2010a043c415010d02fe2e480c4813b137404e40b789be2394057c4db09aa2ce204fcd251a9e0b1a04dc8e111ba0c344834099920e241432388e0812f0f3c23383ca811b17945f5408b9d0604b2044c6170b85021e0258acb08ce0f3a015c02b081a312c5728088810b00ac0a48c4a8107012c62f406b80d629fc00a8b5f01062bac0718bd5047a2d5c53087688107005457b8b5e810300c46a3407d89860f3a016c409005a1284041407b888a12c203bcd47009a34945ce85f50a8d01ce11a8dde80db01141f1406b9b0a0192033cb47043e2d3a032c01516bd010e2068233008605140454043881a010a031c30309e901860a3819280bf051403540539b1a235c17f849d088616f415984a30192052c070403d81a2014c30d402d89f2033200ac01500ed00762d6822d0059005600e826b002a22cc0118067003a00541e98a63000d005600e8b57007a00547248c63043a019200ac05f007a00742a683d71b6a318c6098015043a04dc5758b4f0dce2c3201ec01d00be2d5c030803d14dd01861de8a7f14ce005404c8b4e80bf017c591801d017e337202fc061003a2c8c031821d00be01962aa8b6880bf2c8c031822519ba2bac057805f169d018e5448cdc80c300745918061003a09ac031807d14f5018e038801c80c309ac5918ae701e22a2410e806116b616b40164061815e1b1402fc3911b4219b201bc419040e082c036402d815e1b8c352825700260a9404f809b072239d40b68b0680531a0c080401d968e01dc016801d00520f4c011862901ea29fa016c01d00520f4c0118629075200dc10e821f005a01a402f8b2316d62bac5a7855104ca34245868137192100b61e980230c5200b202fc01d16d60214575403791c600a2016c3d31d0a1be45d986eb176e367c11f8062803b00a41e980230c523a1400e86f90dd60f4c0118b251c6e1754039839f14fe2b6c6c9805f0a0e019200ec02907a6008c6b18b250862087c10e8c910102) (ReplayFast.packedGroup 6 0x35dc015c23d19a900a6003801d1509009e00380d880230044010c015000e396453e4011802a001c00e85151529003e00384348017002c016826b009229ac003c00704d6002c008817900420f6401388ef075e00cc01480eb001e108437c8bb301262e8c12180e7017e137c05780b711f214dc47d402987b200cc00a84a501d6003c21081fd03fe1be45d980931746090c073805d05e22d7a008c007004e00a400a801d16be0f6421086f917662e8c0ac80eb03f6012c01088ef075e2aec5b584eb16ce22bc1f085171a8e324c5868545002205142f9808a80531374003802711de322401083d9075e00cc03a800b04d6012401586291aee13b4075800f084208fc0ff86f90e022ecc5d1815901ce013c0648029190500ae00a851516c500a607b8191086200841ce8db3029e036c06186570caa00a2013c007001609ac0248aea803b29fc005800704d6012401f400b94fe002c03240178aae302a005c00b003a005c003821d006e09ac0158034802f00dc00388b5043a09ac0158aa08017015c275800b00a60f64003800b003a0874135803b07b20084592843102a2155c0638261021203741588017188a0134163400b803a002c01b8aba8017015c275821d010a103420a85571a8a002c01e857e803b035c00e8037000e09ac45a8041154d007600e8027000e09ac1ec89f5007703046a2803a803b007401383d9000e108437f86b304d601ac02c823d04ee2d4c1be8b28804f007401b8027006b01ac560401d803a015c2758037046200d402983d900a2001a029c55704621054206800b01de15fc64987150c0210b4044405184d60304540403587b2108447f805300a22b4a00ec01d07b210846a2803480b310546be8763018208cc005860b193d00761ec800708421bfc359805709d6351400e84150aae017c2068233001615fc01e80590ec604a464f403d882a00f202fc26b018235f402cc23d06fe09da00ec03715761054053801c80a70f6421086ff0e7e0272025c04b117500de032800700d600dc01f88bb15e2012e1ec842101d61be41368304807f22d45754037806e035a01dc3e1016d00de1ec84211a8a01445b3403580a22d42016ca7f000f001c5a34027814e23fc20a801d81a61d2a00dc05305fa36a2003c0070ece006c00a8a9d16bd006e575801b000e314c0198096803700340038aeb002a314c25283d900662c8c0328b6b1aee003c1f08453049609240f980fb01f2017411589ee800f003400e804b002a0f640358007006a2e4c041801b006a01ac1ec8007002a00ec5c9401d807e009c006804b005a007402c85ad0752006420c85ad002a0f6412b86a5045a098400981dd0146146c0c081850306046401b85f50ca2309a02cc01d00be16b420a80590dc608b4130836f07c2027c2fa8dcf0582082c2a4845100c6062a02fc3d90b5a095c02c86e3045a09840c08185030600dc0398ac7160e02a2016c0151726017c6a2801b8036032c6e386fb0cd600b46c7405f802a1cf45c9404b807e009c0068ad50b5a0054566804b0752350c00c403f801a0f6401f8007019100fe00683d9000e009c01f800c80b716b400c404f80420f64592800f086203dc1e0403f87b22b5401f80b90b5a313201fc3a90b5a145400c4027801a00d455d400d968e29fc006803f153a00343b3800d004e00fe6aa80ce804f003401380f30a322be45c78b8d007e1ce401f8b35162a34fc33c8719009e13645c5404f846e16b46a180090026312c0aa807e807f02d453c805e804f146457c8c53166a2e3c0198c791716114c20883e11a8608ac66480130a0a009c5d18d3f02b200fc58a40278a9619ec5d9873f0df2161c2c484230c4208f42698bd10429006e59d8b1b07922e52006c00d00de003400a807716bd00365ab8065001a006c013402d83c2127a013c41500960f746e7804f005a009c22b8555051e096a027c73d1c9e2e6459d8061172900b610580278b5a02c200dcb6b00b61cf4591400d80ca00340168027010e007c38f801307ba114c68a8cc919f22cec22087eb0a3e1224696801b1cce02aa016caeb004e2dac04380b9005a0f44229871f1992013c01683d108821fac275851f0a4200bc24486670ac634b2016c42105da2c8a013caa7004e021c56b80b90a9600cc208871f00120e1c4fb804f00260f6c66484530136110404a87eb0b7213ac28e851f005a122469680a10131009e38f857715a900360328027001900be0f48c62805b183c301856714ee2c2c399402795d600cc016802f003e009c05c80af09be198473d821d026a38cc47e8b6718f2188c59e402796ce135421186f91766158445780271619025e5b38c79164500be2b08aa715ae2b4c0198c79156213540688027155500b655d801f0cce318c330866f03e2133c3278e8c801b02ec0068cf9005a2c045ca8b1b115e2ecc37c802f0845003604b801f001a009c016cb01172a03a459d400d85fa08a42ab8219001a07741dd802d015e39ec09a8e83032502ee05d809719f2007c5808b9502762c6c0198163176902ee3668097015e02ea065c0e1172902ee00f8e7b19f2127a04bccf915a901860288e7c805f134c017402d87b600b2013c147072208a417e80970692179c30c855f004d00b62ab82fd00c208641fe81dd005902c61ee8e4709fa118c2a440ab9b0e127a04dc43d085d))) (q (ReplayFast.packedGroup 5 0x31845b8400b800e002413580268013002c0c88007001200140088079002a008c095806d16ed008e0038653004300140624011800a00845bd400b9646001c0388005000e00045964009801a2d6c002c00d000e0014008801d004600244ad866b0df639fc0178d4901490026008802f0012002a017c015003a001c3ae801115d1008e0038005003a008c3ae801115bd008e003841d000100760068b5680230014016801d12b619a45d9866f0d66008c4a4808f00f209ac0038001017a088c5918ca30d7e00c40fd8010803b023c0028079005a09ac0038001017a01b400e402d968e00a60048064803b00540068b54800b00740028029000e1d745754029802a00340038ae70e8a2d52005c00d000e02cc3ae8ae2800b008400e801f001600a40028c61005700540038b6b1b0a2d7a002c0291cfe1be463c8005002a001c015854b1be631dc588402b8e5e2d12005c01f0042001c0058d8500522dac6308b468053001c013c0011645002e003802100022c8c00f816109ae108c38086990dfe1acc63c8031002a0074012800b008e069c07b8b4504f607ec5f0401f803e2d9a010c01d11a2001a00ec00700421d74550801f00420074003800102562af459180e318f1007600380210eba2a84003820d003a009c00383f118f1009e00f8007002a194c567401d803a2c8a010c00d156d007e0038d4900c90076038800680272c8c00380710001004613d819d0121003e6a48b6c801b019406f800680172d141108b4c8013194c003ca7f000e2aec6aa800a800f01e4032800f000e0034004801f12a62d9a004c007001a004c0078011003a104408886691766088c00f871f1cb2114c0048b030cc22e8c269815900fa307200ec3dd001e001c00681110cd61bec337873f0446152c017842309d6134c208871f08a633240048505076e1aa42c3401380260074008874d001e001c006801f12a62dba00ece4f0021004e007854b000e003400f811104462a0c4a48bb10cde0f4439f8acb0a0a2aca008c007002a2d540098007001a003c0768011156e2b9c5ae801f0222358c33483d1176639640154013800e0054009801116a9004e0078007001a2adc5738039022100460078007001a2b2400f89491a8a0332007c00f018a3124003801516aa003e0038b691b0e2d5a005cb57000f001c005800f14ea004454b80151522007454d801307a233ec0188c78802700740038a9b0016003c53a8011152e00545488081190100460108028801f009c00880290026002c00784230df22ecc1e8802b8826156c6a38517177200c401580928027002c0088029002a001c53e84130ab6351c28b80130062) (q (ReplayFast.packedGroup 4 0x1e40008191001e00240094001801e000c003800900022b82007c0070006005457f8d4915f9002625280088017002c00289f50042004400c8e7f0e021a6437f86b3000e00140058d410002003c6a480af09be009468c81350466155c3a2840d07da01ac1c1839700f606a407b83e5186607ec1b685270a7214c4228827903ba28cc24680170b0a023451b4021800a001c005800f0e8a3504000800315c10066003800f1a92002c3a2800315fd0046003800500163504007874500062bca007c007000a002c469800d802a000c57e400b800e0fb4002800d001609ac06480451a92003c5658e170a4e0062007c0070002004a005c0070016352400780ad00862abc0308ac4801f001c6a480108017001c007800a802702f46514011800a000c006805b1545003e05680f080170394001c013002a0644047800500d6001c014800b000601e405e80d48007004c005800f0046008400884230df21c0434c8007004a008c002806b172e058468c81350006069458e80551711008e002806b09ae2e5a010c029001600140358b7c8023002c01480130322023c002806b000e02f403680f4801f002c00a800500d6001c6a48b648017004c003802d18c201946a48b6680130014006805a800b0014003800d00d2001c010800b1b0a00240028007001e) (ReplayFast.packedGroup 1 0x56002c0008003003e39fc37d866b003a36dc10e856b000e02b4002855700ce006c5864003800e000405680268003001c00680450016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21518 : (runProg 6 (evenMask 217) (s21518,get4 s21518 0) p21518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h38 h39 h46 h56 h74 h82 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6377 u18 18) u46 46) u82 82) u110 110)
  have u89 := (R (R (R (R Z6378 u18 18) u46 46) u82 82) u110 110)
  have u59 := (R (R (R (R Z6379 u18 18) u46 46) u82 82) u110 110)
  have u123 := (R (R (R (R Z6380 u18 18) u46 46) u82 82) u110 110)
  have u40 := (R (R (R (R (R Z7540 u18 18) u46 46) u82 82) u104 104) u110 110)
  have u64 := (R (R (R (R (R Z7556 u18 18) u46 46) u82 82) u110 110) u128 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4364,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1011 u18 18) u52 52),Z5529,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u101 Z1898 101),(R u121 Z3137 121)⟩,⟨⟨Z287,Z4652,Z287,Z287⟩,⟨Z1232,(R (R Z6801 u18 18) u82 82),Z1232,Z1232⟩,(R u108 Z2267 108),Z3432⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4892 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u85 Z1487 85),(R (R Z7160 u46 46) u110 110),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2584,Z3696⟩,⟨⟨Z765,Z5124,Z765,Z765⟩,⟨(R u64 Z1622 64),Z7694,(R u64 Z1622 64),(R u64 Z1622 64)⟩,Z2805,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z5671,Z1110,Z1110⟩,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z3211⟩,⟨⟨(R Z350 u69 69),(R Z4716 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1249,(R (R Z6887 u18 18) u82 82),Z1249,Z1249⟩,(R u101 Z2322 101),Z3509⟩,⟨⟨Z625,Z4940,Z625,Z625⟩,⟨Z1518,(R (R Z7402 u18 18) u82 82),Z1518,Z1518⟩,(R u116 Z2677 116),Z3776⟩,⟨⟨Z790,Z5178,Z790,Z790⟩,(R u101 (R u65 Z1692 65) 101),Z2856,Z4100⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4520,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5767,Z1155,Z1155⟩,(R u108 (R u74 Z2158 74) 108),(R u64 Z3271 64)⟩,⟨⟨(R Z405 u104 104),(R Z4783 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1381 91),(R (R Z6957 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2425,Z3572⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R Z5053 u56 56),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1542,(R (R Z7501 u18 18) u82 82),Z1542,Z1542⟩,(R u116 Z2695 116),Z3825⟩,⟨⟨Z816,Z5242,Z816,Z816⟩,(R Z1787 u39 39),(R u121 Z2940 121),Z4212⟩⟩,⟨⟨⟨Z184,Z4584,Z184,Z184⟩,⟨(R u85 Z1186 85),(R Z5871 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2251 108),Z3351⟩,⟨⟨(R u74 Z510 74),(R (R Z4855 u8 8) u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1422 91),(R (R Z7076 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2490 57),Z3620⟩,⟨⟨Z733,Z5086,Z733,Z733⟩,⟨(R u27 Z1571 27),(R (R Z7534 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2753,Z3874⟩,⟨⟨(R u27 Z938 27),Z5340,(R u27 Z938 27),(R u27 Z938 27)⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2976 121),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1025 116),Z5591,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1937 101),(R u121 Z3144 121)⟩,⟨⟨(R Z296 u69 69),Z4668,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1236,(R (R Z6833 u46 46) u110 110),Z1236,Z1236⟩,(R u108 Z2273 108),Z3437⟩,⟨⟨(R u74 Z592 74),(R (R Z4900 u8 8) u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1501,(R (R Z7309 u18 18) u82 82),Z1501,Z1501⟩,Z2613,Z3713⟩,⟨⟨Z772,Z5131,Z772,Z772⟩,⟨Z1635,(R (R Z7721 u46 46) u110 110),Z1635,Z1635⟩,(R (R Z2829 u39 39) u56 56),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4456 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1123 85),Z5695,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u57 Z2070 57),Z3225⟩,⟨⟨Z382,Z4732,Z382,Z382⟩,⟨(R (R (R Z1328 u10 10) u18 18) u25 25),(R (R Z6918 u18 18) u82 82),(R (R (R Z1328 u10 10) u18 18) u25 25),(R (R (R Z1328 u10 10) u18 18) u25 25)⟩,Z2388,Z3530⟩,⟨⟨Z660,Z4992,Z660,Z660⟩,⟨Z1528,(R (R Z7409 u18 18) u82 82),Z1528,Z1528⟩,(R u116 Z2681 116),Z3784⟩,⟨⟨(R Z803 u8 8),Z5185,(R Z803 u8 8),(R Z803 u8 8)⟩,Z1712,Z2889,Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5785 u56 56),Z1167,Z1167⟩,(R (R Z2193 u44 44) u59 59),(R u64 Z3280 64)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4803 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1394,(R (R Z6995 u46 46) u110 110),Z1394,Z1394⟩,Z2430,Z3578⟩,⟨⟨(R u74 Z702 74),Z5065,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1547,(R (R Z7510 u18 18) u82 82),Z1547,Z1547⟩,(R u116 Z2699 116),Z3840⟩,⟨⟨Z820,Z5252,Z820,Z820⟩,Z1813,(R u57 Z2948 57),Z4232⟩⟩,⟨⟨⟨Z189,Z4600,Z189,Z189⟩,⟨Z1199,(R (R Z6725 u46 46) u110 110),Z1199,Z1199⟩,(R u108 Z2255 108),Z3372⟩,⟨⟨(R u27 Z522 27),(R Z4866 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),(R (R Z7086 u18 18) u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2537,Z3641⟩,⟨⟨Z749,Z5096,Z749,Z749⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7554 u18 18) u46 46) u82 82) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2776 u38 38) u56 56),Z3891⟩,⟨⟨(R u91 Z967 91),Z5360,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z1859 108),(R u121 Z2980 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u82 82),Z5596,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z1995 101),(R u64 Z3173 64)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4684,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1241,(R (R Z6850 u46 46) u110 110),Z1241,Z1241⟩,(R u37 Z2290 37),Z3456⟩,⟨⟨(R u74 Z603 74),Z4914,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1506,(R (R Z7337 u46 46) u110 110),Z1506,Z1506⟩,(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨⟨Z777,Z5155,Z777,Z777⟩,⟨Z1646,Z7766,Z1646,Z1646⟩,Z2837,Z4060⟩⟩,⟨⟨⟨Z88,Z4472,Z88,Z88⟩,⟨(R u85 Z1130 85),Z5705,(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2117,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z390,(R Z4761 u8 8),Z390,Z390⟩,⟨(R u74 Z1345 74),(R (R Z6940 u46 46) u110 110),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2403 u39 39),Z3546⟩,⟨⟨(R Z669 u69 69),Z4996,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1534,Z7439,Z1534,Z1534⟩,(R u116 Z2686 116),Z3792⟩,⟨⟨Z808,Z5190,Z808,Z808⟩,Z1755,(R u57 Z2915 57),Z4160⟩⟩,⟨⟨⟨Z139,Z4552,Z139,Z139⟩,⟨Z1173,Z5829,Z1173,Z1173⟩,(R u108 Z2198 108),(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨(R u74 Z498 74),(R Z4807 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1398 27),Z7007,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2434,Z3593⟩,⟨⟨(R u74 Z709 74),Z5071,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1554 27),(R (R Z7517 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2729 101),Z3859⟩,⟨⟨Z824,Z5276,Z824,Z824⟩,Z1818,(R u57 Z2952 57),Z4248⟩⟩,⟨⟨⟨Z193,Z4616,Z193,Z193⟩,⟨Z1206,(R (R Z6773 u46 46) u110 110),Z1206,Z1206⟩,(R u108 Z2259 108),Z3380⟩,⟨⟨(R u91 Z550 91),(R Z4876 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,(R (R Z7093 u18 18) u82 82),Z1446,Z1446⟩,(R (R Z2563 u18 18) u52 52),Z3651⟩,⟨⟨Z754,Z5108,Z754,Z754⟩,⟨(R u91 Z1592 91),(R (R Z7564 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2794,(R Z3988 u8 8)⟩,⟨⟨(R u91 Z977 91),Z5472,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4420,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5644,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1999 101),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z334,Z4700,Z334,Z334⟩,⟨Z1245,(R (R Z6871 u46 46) u110 110),Z1245,Z1245⟩,(R u101 Z2313 101),Z3475⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4925,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1510,(R (R Z7383 u46 46) u110 110),Z1510,Z1510⟩,(R u116 Z2630 116),Z3754⟩,⟨⟨Z783,Z5171,Z783,Z783⟩,⟨(R Z1657 u128 128),(R (R Z7840 u46 46) u110 110),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2850,Z4080⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4504,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R Z5747 u56 56),Z1141,Z1141⟩,(R u108 Z2145 108),(R u64 Z3265 64)⟩,⟨⟨(R Z401 u104 104),(R Z4776 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u27 Z1374 27),(R (R Z6950 u18 18) u82 82),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2414,Z3566⟩,⟨⟨Z674,Z5020,Z674,Z674⟩,⟨Z1538,(R (R Z7474 u46 46) u110 110),Z1538,Z1538⟩,(R u116 Z2691 116),Z3817⟩,⟨⟨Z812,Z5221,Z812,Z812⟩,Z1762,(R u121 Z2931 121),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4568,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1178 85),(R Z5849 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2207,Z3331⟩,⟨⟨(R u74 Z506 74),(R Z4812 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1402 27),Z7029,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u64 Z2445 64),Z3613⟩,⟨⟨Z724,Z5075,Z724,Z724⟩,⟨(R u27 Z1564 27),(R (R Z7526 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2740 101),Z3863⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),Z5296,(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,(R u40 Z1831 40),(R u57 Z2956 57),Z4272⟩⟩,⟨⟨⟨Z247,(R Z4636 u56 56),Z247,Z247⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6795 u18 18) u82 82),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u108 Z2263 108),Z3386⟩,⟨⟨Z570,(R (R Z4885 u8 8) u56 56),Z570,Z570⟩,⟨(R u85 Z1475 85),(R (R Z7131 u46 46) u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2573,Z3689⟩,⟨⟨Z759,Z5115,Z759,Z759⟩,⟨Z1606,(R (R Z7673 u46 46) u110 110),Z1606,Z1606⟩,Z2801,(R Z4004 u8 8)⟩,⟨⟨Z985,(R Z5504 u56 56),Z985,Z985⟩,(R u101 Z1892 101),(R u57 Z3106 57),Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4368,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1013 u18 18) u52 52),Z5550,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,(R u101 Z1899 101),(R u121 Z3138 121)⟩,⟨⟨Z289,Z4656,Z289,Z289⟩,⟨Z1233,(R (R Z6803 u18 18) u82 82),Z1233,Z1233⟩,(R u108 Z2268 108),Z3433⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4894 u8 8) u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u85 Z1493 85),(R (R Z7161 u46 46) u110 110),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2592 u82 82),Z3707⟩,⟨⟨Z768,Z5125,Z768,Z768⟩,⟨(R u64 Z1626 64),(R (R Z7699 u46 46) u110 110),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2806,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4444,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5684,Z1111,Z1111⟩,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R u64 Z3219 64)⟩,⟨⟨(R Z352 u69 69),(R Z4720 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1250,Z6889,Z1250,Z1250⟩,(R Z2325 u110 110),Z3512⟩,⟨⟨Z640,Z4979,Z640,Z640⟩,⟨Z1519,(R (R (R (R Z7405 u18 18) u46 46) u82 82) u110 110),Z1519,Z1519⟩,(R u116 Z2678 116),Z3778⟩,⟨⟨Z796,Z5180,Z796,Z796⟩,(R u101 (R u65 Z1698 65) 101),Z2857,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,Z5773,Z1156,Z1156⟩,(R u108 (R u74 Z2159 74) 108),(R u64 Z3274 64)⟩,⟨⟨Z406,(R Z4784 u8 8),Z406,Z406⟩,⟨(R u91 Z1387 91),Z6973,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2427,Z3574⟩,⟨⟨(R u74 Z698 74),Z5054,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1544,(R (R Z7502 u18 18) u82 82),Z1544,Z1544⟩,(R u116 Z2696 116),Z3830⟩,⟨⟨Z817,Z5244,Z817,Z817⟩,(R Z1788 u39 39),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4220⟩⟩,⟨⟨⟨Z185,Z4588,Z185,Z185⟩,⟨(R u85 Z1188 85),(R (R Z6717 u18 18) u82 82),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2252 108),Z3352⟩,⟨⟨(R u74 Z511 74),(R Z4860 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1423 91),(R (R Z7083 u18 18) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2497 57),Z3632⟩,⟨⟨Z739,Z5092,Z739,Z739⟩,⟨(R u27 Z1572 27),(R (R Z7536 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2760,Z3875⟩,⟨⟨(R u27 Z941 27),Z5347,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z1853 108),(R u121 Z2977 121),(R Z4300 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1033 116),Z5592,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨(R Z297 u69 69),Z4672,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1237,(R (R Z6842 u46 46) u110 110),Z1237,Z1237⟩,(R u108 Z2274 108),Z3439⟩,⟨⟨(R u74 Z593 74),Z4904,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1502,(R (R Z7311 u18 18) u82 82),Z1502,Z1502⟩,(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨⟨Z773,Z5132,Z773,Z773⟩,⟨Z1640,(R (R Z7754 u46 46) u110 110),Z1640,Z1640⟩,(R (R Z2830 u39 39) u56 56),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4460,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1124 85),Z5696,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u121 Z2093 121),Z3231⟩,⟨⟨Z384,(R Z4753 u8 8),Z384,Z384⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z6926 u46 46) u110 110),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,Z2389,Z3538⟩,⟨⟨(R Z665 u69 69),Z4993,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,(R (R Z7428 u46 46) u110 110),Z1529,Z1529⟩,(R u116 Z2682 116),Z3786⟩,⟨⟨Z805,(R Z5187 u56 56),Z805,Z805⟩,Z1726,(R u116 Z2892 116),Z4148⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4540 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5788,Z1168,Z1168⟩,(R (R Z2194 u44 44) u59 59),(R u64 Z3283 64)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4804 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1395 27),Z6996,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2431,Z3579⟩,⟨⟨(R u74 Z703 74),Z5066,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1550,(R (R Z7512 u18 18) u82 82),Z1550,Z1550⟩,(R u37 Z2703 37),Z3841⟩,⟨⟨Z821,Z5253,Z821,Z821⟩,Z1814,(R u57 Z2949 57),Z4236⟩⟩,⟨⟨⟨Z190,Z4604,Z190,Z190⟩,⟨Z1201,(R (R Z6734 u18 18) u82 82),Z1201,Z1201⟩,(R u108 Z2256 108),Z3373⟩,⟨⟨(R u27 Z531 27),(R Z4867 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z7089 u18 18) u46 46) u82 82) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2541,Z3642⟩,⟨⟨Z751,Z5099,Z751,Z751⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7555 u18 18) u46 46) u82 82) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2777 u38 38) u56 56),(R Z3976 u8 8)⟩,⟨⟨(R u91 Z970 91),Z5361,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u116 Z1860 116),(R u121 Z2981 121),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4408 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5616,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z1996 101),(R Z3183 u46 46)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4688,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1242,Z6851,Z1242,Z1242⟩,(R u37 Z2291 37),Z3460⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4916,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1507,(R (R Z7347 u46 46) u110 110),Z1507,Z1507⟩,(R u116 Z2621 116),Z3722⟩,⟨⟨Z778,Z5156,Z778,Z778⟩,⟨(R Z1654 u128 128),(R (R Z7784 u46 46) u110 110),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2839,Z4064⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4476,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1131 85),Z5733,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R Z2138 u44 44) u46 46),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z391,(R Z4762 u8 8),Z391,Z391⟩,⟨(R u74 Z1352 74),(R (R Z6947 u18 18) u82 82),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R Z2404 u39 39),Z3550⟩,⟨⟨(R Z670 u69 69),Z4997,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z7441,Z1535,Z1535⟩,(R u116 Z2687 116),Z3810⟩,⟨⟨Z809,Z5196,Z809,Z809⟩,Z1759,(R u57 Z2916 57),Z4164⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨(R u85 Z1175 85),(R Z5834 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2201 108),Z3317⟩,⟨⟨(R u74 Z499 74),(R (R Z4809 u8 8) u56 56),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1399 27),(R (R Z7022 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2435,Z3594⟩,⟨⟨Z711,Z5072,Z711,Z711⟩,⟨(R u27 Z1558 27),(R (R Z7520 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2732 101),Z3860⟩,⟨⟨Z825,Z5285,Z825,Z825⟩,(R u40 Z1819 40),(R u57 Z2953 57),Z4252⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4620,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1212,(R (R Z6779 u18 18) u82 82),Z1212,Z1212⟩,(R u108 Z2260 108),Z3382⟩,⟨⟨(R u91 Z557 91),(R (R Z4879 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,(R (R Z7112 u46 46) u110 110),Z1447,Z1447⟩,(R (R Z2565 u18 18) u52 52),Z3661⟩,⟨⟨Z755,Z5110,Z755,Z755⟩,⟨(R u91 Z1596 91),(R (R Z7646 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2795,(R Z3992 u8 8)⟩,⟨⟨(R u91 Z979 91),Z5481,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1889 101),(R u116 (R u108 Z3092 108) 116),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5650,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2000 101),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z347 u69 69),Z4704,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1246,(R (R Z6872 u46 46) u110 110),Z1246,Z1246⟩,(R u101 Z2316 101),Z3479⟩,⟨⟨(R u108 Z609 108),Z4930,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1511,(R (R Z7385 u46 46) u110 110),Z1511,Z1511⟩,(R Z2646 u123 123),Z3756⟩,⟨⟨Z784,(R Z5174 u56 56),Z784,Z784⟩,(R Z1658 u128 128),Z2853,Z4084⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4508,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u82 82),(R Z5748 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u108 (R u74 Z2147 74) 108),(R u64 Z3267 64)⟩,⟨⟨(R Z402 u104 104),(R Z4777 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z6953 u18 18) u46 46) u82 82) u110 110),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2415,Z3568⟩,⟨⟨Z679,(R Z5038 u56 56),Z679,Z679⟩,⟨Z1539,(R (R Z7476 u46 46) u110 110),Z1539,Z1539⟩,(R u116 Z2692 116),Z3820⟩,⟨⟨Z813,Z5228,Z813,Z813⟩,Z1763,(R u121 Z2932 121),Z4180⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4572,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1180,Z5860,Z1180,Z1180⟩,Z2209,Z3337⟩,⟨⟨(R u74 Z507 74),(R (R Z4822 u8 8) u56 56),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1403 27),(R (R Z7054 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u64 (R u40 Z2455 40) 64),Z3614⟩,⟨⟨Z726,Z5076,Z726,Z726⟩,⟨(R u27 Z1565 27),(R (R Z7528 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3864⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5300,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z1846 108),(R u121 Z2973 121),Z4276⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4640,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6796 u18 18) u82 82),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u108 Z2264 108),Z3388⟩,⟨⟨Z582,(R Z4886 u8 8),Z582,Z582⟩,⟨Z1476,Z7134,Z1476,Z1476⟩,(R u116 Z2578 116),Z3690⟩,⟨⟨Z760,Z5120,Z760,Z760⟩,⟨(R u64 Z1616 64),(R (R Z7675 u46 46) u110 110),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2802,(R Z4008 u8 8)⟩,⟨⟨Z989,Z5507,Z989,Z989⟩,(R u101 Z1894 101),(R u57 Z3112 57),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1014 u52 52),Z5588,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1901 101),(R u121 Z3142 121)⟩,⟨⟨(R Z294 u69 69),(R Z4660 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1234,(R (R Z6804 u18 18) u82 82),Z1234,Z1234⟩,(R u108 Z2269 108),Z3434⟩,⟨⟨(R Z590 u44 44),(R (R Z4898 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1496 u89 89),(R (R Z7293 u18 18) u82 82),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2594,Z3708⟩,⟨⟨Z770,Z5128,Z770,Z770⟩,⟨Z1627,(R (R Z7718 u46 46) u110 110),Z1627,Z1627⟩,Z2824,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R Z5689 u56 56),Z1115,Z1115⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R u64 Z3220 64)⟩,⟨⟨Z380,Z4724,Z380,Z380⟩,⟨Z1251,Z6892,Z1251,Z1251⟩,Z2382,Z3514⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨Z1520,(R (R Z7406 u18 18) u82 82),Z1520,Z1520⟩,(R u116 Z2679 116),Z3780⟩,⟨⟨(R Z801 u8 8),Z5181,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 (R u65 Z1703 65) 101),Z2858,Z4112⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,Z5778,Z1157,Z1157⟩,Z2170,(R u64 Z3276 64)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4795 u8 8) u56 56),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1388 91),Z6977,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2428,Z3575⟩,⟨⟨Z699,Z5060,Z699,Z699⟩,⟨Z1545,(R (R Z7503 u18 18) u82 82),Z1545,Z1545⟩,(R u116 Z2697 116),Z3835⟩,⟨⟨Z818,Z5245,Z818,Z818⟩,(R Z1791 u39 39),Z2946,Z4224⟩⟩,⟨⟨⟨Z186,Z4592,Z186,Z186⟩,⟨(R u85 Z1190 85),Z6721,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2253 108),Z3353⟩,⟨⟨Z512,(R Z4861 u8 8),Z512,Z512⟩,⟨(R u91 Z1424 91),(R (R Z7084 u18 18) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2516 121),Z3633⟩,⟨⟨Z742,Z5093,Z742,Z742⟩,⟨(R u91 Z1580 91),(R (R Z7537 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2771,Z3879⟩,⟨⟨(R u27 Z945 27),Z5357,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u116 Z1854 116),(R u121 Z2978 121),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1034 116),Z5593,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1941 101),Z3155⟩,⟨⟨(R Z298 u69 69),Z4676,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1238,Z6845,Z1238,Z1238⟩,(R u108 Z2275 108),Z3441⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4907,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1504,(R (R (R (R Z7314 u18 18) u46 46) u82 82) u110 110),Z1504,Z1504⟩,(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨⟨Z774,Z5135,Z774,Z774⟩,⟨Z1643,(R (R Z7756 u46 46) u110 110),Z1643,Z1643⟩,(R (R Z2831 u39 39) u56 56),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1125 85),Z5699,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u121 Z2102 121),Z3251⟩,⟨⟨Z385,(R Z4758 u8 8),Z385,Z385⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6932 u18 18) u82 82),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2392,Z3539⟩,⟨⟨(R Z666 u69 69),Z4994,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1530,Z7431,Z1530,Z1530⟩,(R u116 Z2684 116),Z3789⟩,⟨⟨Z806,(R Z5188 u56 56),Z806,Z806⟩,(R Z1734 u38 38),(R u116 Z2898 116),Z4152⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4544,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1169 u21 21),(R Z5798 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R (R Z2195 u44 44) u59 59),(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R u74 Z488 74),(R Z4805 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1396 27),(R (R Z7003 u46 46) u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2432,Z3589⟩,⟨⟨Z705,Z5068,Z705,Z705⟩,⟨Z1551,(R (R Z7513 u18 18) u82 82),Z1551,Z1551⟩,(R u37 Z2712 37),Z3854⟩,⟨⟨Z822,Z5255,Z822,Z822⟩,Z1815,(R u57 Z2950 57),(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z191,(R Z4608 u56 56),Z191,Z191⟩,⟨Z1202,Z6745,Z1202,Z1202⟩,(R u108 Z2257 108),Z3375⟩,⟨⟨(R u91 Z544 91),(R Z4869 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R (R Z7090 u18 18) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2547,Z3644⟩,⟨⟨Z752,Z5102,Z752,Z752⟩,⟨(R u91 Z1590 91),(R (R Z7558 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2790,(R Z3980 u8 8)⟩,⟨⟨(R u91 Z971 91),Z5381,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2982 121),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5636,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z1997 101),Z3193⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4692,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1243,Z6854,Z1243,Z1243⟩,(R u37 Z2294 37),Z3463⟩,⟨⟨(R u74 Z605 74),Z4918,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1508,(R (R Z7356 u46 46) u110 110),Z1508,Z1508⟩,(R u116 Z2623 116),Z3724⟩,⟨⟨Z780,Z5163,Z780,Z780⟩,⟨(R Z1655 u128 128),(R (R Z7834 u46 46) u110 110),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2840,Z4068⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R Z5734 u56 56),Z1136,Z1136⟩,(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z393,(R (R Z4764 u8 8) u56 56),Z393,Z393⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6948 u18 18) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R Z2406 u39 39),Z3563⟩,⟨⟨Z671,Z4999,Z671,Z671⟩,⟨Z1536,(R (R Z7447 u46 46) u110 110),Z1536,Z1536⟩,(R u116 Z2688 116),Z3811⟩,⟨⟨Z810,Z5214,Z810,Z810⟩,Z1760,(R u57 Z2917 57),Z4168⟩⟩,⟨⟨⟨Z155,Z4560,Z155,Z155⟩,⟨(R u85 Z1176 85),(R Z5847 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2203 108),Z3319⟩,⟨⟨(R u74 Z501 74),(R Z4810 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1400 27),(R (R Z7024 u46 46) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u64 (R u40 Z2443 40) 64),Z3595⟩,⟨⟨(R u74 Z714 74),Z5073,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1559 27),(R (R Z7522 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2734 101),Z3861⟩,⟨⟨Z826,(R Z5294 u56 56),Z826,Z826⟩,Z1822,(R u57 Z2954 57),Z4256⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4624,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6787 u46 46) u110 110),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u108 Z2261 108),Z3384⟩,⟨⟨Z560,(R Z4882 u8 8),Z560,Z560⟩,⟨(R (R Z1469 u21 21) u25 25),Z7116,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u116 Z2568 116),Z3663⟩,⟨⟨Z757,Z5112,Z757,Z757⟩,⟨(R u91 Z1597 91),Z7650,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,(R Z3996 u8 8)⟩,⟨⟨(R u91 Z980 91),Z5487,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1890 101),(R u116 (R u108 Z3098 108) 116),Z4336⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4428,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1095,Z5666,Z1095,Z1095⟩,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z348 u69 69),Z4708,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1247,Z6876,Z1247,Z1247⟩,(R u101 Z2317 101),Z3483⟩,⟨⟨(R u108 Z611 108),Z4934,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1512,(R (R Z7386 u46 46) u110 110),Z1512,Z1512⟩,(R u116 Z2674 116),Z3757⟩,⟨⟨Z787,Z5176,Z787,Z787⟩,(R u37 (R u1 Z1666 1) 37),Z2854,Z4088⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5749 u56 56),Z1148,Z1148⟩,(R u74 Z2152 74),(R u64 Z3268 64)⟩,⟨⟨(R Z403 u104 104),(R (R Z4780 u8 8) u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1379 91),(R (R Z6954 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2418,Z3569⟩,⟨⟨Z685,Z5040,Z685,Z685⟩,⟨Z1540,(R (R Z7477 u46 46) u110 110),Z1540,Z1540⟩,(R u116 Z2693 116),Z3823⟩,⟨⟨Z814,Z5235,Z814,Z814⟩,Z1765,(R u121 Z2933 121),Z4184⟩⟩,⟨⟨⟨Z172,(R Z4576 u56 56),Z172,Z172⟩,⟨Z1182,(R Z5869 u56 56),Z1182,Z1182⟩,(R Z2222 u123 123),Z3339⟩,⟨⟨(R u74 Z508 74),(R (R Z4845 u8 8) u56 56),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1404 27),(R (R Z7062 u46 46) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2468 108),Z3615⟩,⟨⟨Z728,Z5083,Z728,Z728⟩,⟨(R u27 Z1566 27),(R (R Z7529 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5310,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u116 Z1847 116),(R u121 Z2974 121),Z4280⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4644,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1229,(R (R Z6797 u18 18) u82 82),Z1229,Z1229⟩,(R u108 Z2265 108),Z3390⟩,⟨⟨(R Z586 u10 10),(R Z4888 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u85 Z1481 85),(R (R Z7139 u46 46) u110 110),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u116 Z2579 116),Z3691⟩,⟨⟨Z761,Z5121,Z761,Z761⟩,⟨Z1620,(R (R Z7676 u46 46) u110 110),Z1620,Z1620⟩,Z2803,(R Z4012 u8 8)⟩,⟨⟨Z995,Z5516,Z995,Z995⟩,(R u101 Z1895 101),(R u121 Z3132 121),(R Z4356 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1022 116),Z5590,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121)⟩,⟨⟨(R Z295 u69 69),Z4664,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1235,Z6826,Z1235,Z1235⟩,(R u108 Z2271 108),Z3436⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z4899 u8 8) u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1500,(R (R Z7301 u46 46) u110 110),Z1500,Z1500⟩,Z2606,Z3712⟩,⟨⟨Z771,Z5129,Z771,Z771⟩,⟨Z1634,(R (R Z7720 u46 46) u110 110),Z1634,Z1634⟩,(R (R Z2827 u39 39) u56 56),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4452,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1117 u18 18) u21 21),Z5690,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,(R u57 Z2067 57),(R u64 Z3221 64)⟩,⟨⟨Z381,Z4728,Z381,Z381⟩,⟨Z1307,(R (R Z6895 u46 46) u110 110),Z1307,Z1307⟩,Z2385,Z3515⟩,⟨⟨Z656,Z4989,Z656,Z656⟩,⟨Z1527,(R (R Z7408 u18 18) u82 82),Z1527,Z1527⟩,(R u116 Z2680 116),Z3783⟩,⟨⟨(R Z802 u8 8),Z5184,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u101 (R u65 Z1704 65) 101),(R u116 Z2886 116),Z4116⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4532,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z5782,Z1158,Z1158⟩,Z2188,(R u64 Z3277 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4802 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6986 u46 46) u110 110),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2429,Z3577⟩,⟨⟨Z700,Z5061,Z700,Z700⟩,⟨Z1546,(R (R (R (R Z7506 u18 18) u46 46) u82 82) u110 110),Z1546,Z1546⟩,(R u116 Z2698 116),Z3839⟩,⟨⟨Z819,Z5248,Z819,Z819⟩,Z1812,(R u57 Z2947 57),Z4228⟩⟩,⟨⟨⟨Z188,Z4596,Z188,Z188⟩,⟨Z1193,Z6722,Z1193,Z1193⟩,(R u108 Z2254 108),Z3359⟩,⟨⟨(R u27 Z518 27),(R (R Z4864 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),(R (R Z7085 u18 18) u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2529 121),Z3635⟩,⟨⟨Z747,Z5095,Z747,Z747⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7552 u18 18) u46 46) u82 82) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2774 u38 38) u56 56),Z3881⟩,⟨⟨(R u27 Z954 27),Z5358,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2979 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1035 116),Z5595,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R Z1957 u104 104) u110 110),Z3158⟩,⟨⟨Z300,(R Z4680 u56 56),Z300,Z300⟩,⟨Z1239,Z6846,Z1239,Z1239⟩,Z2276,Z3454⟩,⟨⟨(R u74 Z602 74),Z4908,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1505,(R (R Z7317 u18 18) u82 82),Z1505,Z1505⟩,(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨⟨Z775,Z5152,Z775,Z775⟩,⟨Z1644,(R (R Z7757 u46 46) u110 110),Z1644,Z1644⟩,Z2834,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4468,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1129 85),Z5700,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2112,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z387,(R Z4759 u8 8),Z387,Z387⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),Z6934,(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,Z2401,Z3540⟩,⟨⟨(R Z668 u69 69),Z4995,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1533,(R (R Z7438 u46 46) u110 110),Z1533,Z1533⟩,(R u116 Z2685 116),Z3791⟩,⟨⟨Z807,(R Z5189 u56 56),Z807,Z807⟩,(R Z1735 u38 38),(R (R Z2909 u104 104) u128 128),Z4156⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4548,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),(R Z5819 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2197 108),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R u74 Z497 74),(R Z4806 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1397 27),Z7004,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2433,Z3591⟩,⟨⟨(R u74 Z708 74),Z5070,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1553,(R (R (R (R Z7516 u18 18) u46 46) u82 82) u110 110),Z1553,Z1553⟩,(R u37 Z2714 37),Z3858⟩,⟨⟨Z823,Z5256,Z823,Z823⟩,Z1817,(R u57 Z2951 57),Z4244⟩⟩,⟨⟨⟨Z192,Z4612,Z192,Z192⟩,⟨Z1203,(R (R Z6765 u18 18) u82 82),Z1203,Z1203⟩,(R u108 Z2258 108),Z3378⟩,⟨⟨(R u91 Z546 91),(R Z4874 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),(R (R Z7092 u18 18) u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2558,Z3645⟩,⟨⟨Z753,Z5105,Z753,Z753⟩,⟨(R u91 Z1591 91),(R (R Z7559 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2792,(R Z3984 u8 8)⟩,⟨⟨(R u91 Z973 91),Z5465,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1885 37),Z3052,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4416,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5640,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z1998 101),Z3202⟩,⟨⟨Z331,(R Z4696 u56 56),Z331,Z331⟩,⟨Z1244,(R (R Z6869 u46 46) u110 110),Z1244,Z1244⟩,(R u37 Z2296 37),Z3465⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4919,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1509,(R (R Z7364 u46 46) u110 110),Z1509,Z1509⟩,(R u116 Z2626 116),Z3750⟩,⟨⟨Z781,Z5165,Z781,Z781⟩,⟨(R Z1656 u128 128),(R (R Z7835 u46 46) u110 110),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2841,Z4072⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4500 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,Z5737,Z1137,Z1137⟩,(R (R (R Z2143 u10 10) u44 44) u46 46),(R Z3263 u123 123)⟩,⟨⟨Z396,(R Z4765 u8 8),Z396,Z396⟩,⟨(R u27 Z1365 27),(R (R Z6949 u18 18) u82 82),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2407 u39 39),Z3564⟩,⟨⟨Z673,Z5000,Z673,Z673⟩,⟨Z1537,(R (R Z7455 u46 46) u110 110),Z1537,Z1537⟩,(R u116 Z2690 116),Z3816⟩,⟨⟨Z811,Z5215,Z811,Z811⟩,Z1761,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4172⟩⟩,⟨⟨⟨Z161,Z4564,Z161,Z161⟩,⟨(R u85 Z1177 85),(R Z5848 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2205 108),Z3327⟩,⟨⟨(R u74 Z504 74),(R Z4811 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1401 27),(R (R Z7025 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u40 Z2444 40),Z3596⟩,⟨⟨(R Z721 u110 110),Z5074,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7525 u18 18) u46 46) u82 82) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3862⟩,⟨⟨Z828,Z5295,Z828,Z828⟩,(R u40 Z1825 40),(R u57 Z2955 57),Z4264⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4628,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6791,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u108 Z2262 108),Z3385⟩,⟨⟨Z565,(R Z4883 u8 8),Z565,Z565⟩,⟨(R Z1470 u25 25),(R (R Z7122 u46 46) u110 110),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u116 Z2570 116),Z3668⟩,⟨⟨Z758,Z5113,Z758,Z758⟩,⟨(R u91 Z1598 91),Z7657,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2800,(R Z4000 u8 8)⟩,⟨⟨(R u91 Z982 91),Z5493,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1891 101),Z3105,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,Z5667,Z1109,Z1109⟩,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z349 u69 69),(R Z4712 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1248,Z6881,Z1248,Z1248⟩,(R u101 Z2320 101),Z3508⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨Z1516,(R (R Z7400 u18 18) u82 82),Z1516,Z1516⟩,(R u116 Z2675 116),Z3763⟩,⟨⟨Z789,Z5177,Z789,Z789⟩,(R u37 (R u1 Z1672 1) 37),Z2855,Z4096⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4516,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5760,Z1154,Z1154⟩,(R u108 Z2157 108),(R u64 Z3270 64)⟩,⟨⟨(R Z404 u104 104),(R Z4781 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1380 91),(R (R Z6956 u18 18) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2424,Z3570⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z5048,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1541,Z7481,Z1541,Z1541⟩,(R u116 Z2694 116),Z3824⟩,⟨⟨Z815,Z5240,Z815,Z815⟩,Z1773,(R u121 Z2939 121),Z4188⟩⟩,⟨⟨⟨Z176,Z4580,Z176,Z176⟩,⟨Z1184,(R Z5870 u56 56),Z1184,Z1184⟩,(R u108 Z2250 108),Z3341⟩,⟨⟨(R u74 Z509 74),(R Z4846 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1421 91),(R (R Z7068 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R (R Z2485 u104 104) u110 110) u128 128),Z3616⟩,⟨⟨Z729,Z5085,Z729,Z729⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7533 u18 18) u46 46) u82 82) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨⟨Z936,Z5327,Z936,Z936⟩,Z1848,(R u121 Z2975 121),Z4288⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4648,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1231,(R (R (R (R Z6800 u18 18) u46 46) u82 82) u110 110),Z1231,Z1231⟩,(R u108 Z2266 108),Z3401⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4891 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1483,(R (R Z7158 u46 46) u110 110),Z1483,Z1483⟩,(R u116 Z2581 116),Z3694⟩,⟨⟨Z764,Z5122,Z764,Z764⟩,⟨(R u64 Z1621 64),(R (R Z7691 u46 46) u110 110),(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2804,(R Z4016 u8 8)⟩,⟨⟨Z1006,Z5518,Z1006,Z1006⟩,(R u101 Z1896 101),(R u121 Z3136 121),Z4360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21518 ok21518)
