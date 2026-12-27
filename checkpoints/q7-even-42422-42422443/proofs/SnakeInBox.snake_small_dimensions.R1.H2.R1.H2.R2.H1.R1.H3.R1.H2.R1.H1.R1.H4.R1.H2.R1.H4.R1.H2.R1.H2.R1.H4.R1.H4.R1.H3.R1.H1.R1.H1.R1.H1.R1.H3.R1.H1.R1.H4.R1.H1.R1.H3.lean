import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s24382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 9150593972437638709312) (lf 3020201997) (lf 3020201997)) (node (lf 1712329) (lf 114358605185036) (lf 1712329) (lf 1712329)) (node (lf 2023669) (lf 8117450201319434911804) (lf 2023669) (lf 2023669))) (node (node (lf 110512261243017) (lf 9150548914451132366872) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564851) (lf 1112473779751305228) (lf 1564851) (lf 1564851)) (node (lf 68725718605853) (lf 8707854071681992327180) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 9445777922907221852254) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85232590957989897477251082) (lf 8265105201110486532124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899516968988) (lf 882803944261713956) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 103364428267546) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700928)) (node (node (lf 88255274378863047984037892) (lf 1080969475228434476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 7305541231908302716936) (lf 14295834821) (lf 14295834821)) (node (lf 136904835899561) (lf 8560181047596826542106) (lf 136904835899561) (lf 136904835899561)) (lf 3309881))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 1135030264822464608) (lf 4228243499) (lf 4228243499)) (node (lf 6241820755) (lf 738667307521572876) (lf 6241820755) (lf 6241820755)) (node (lf 8121131061) (lf 8191291225207982391364) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961593105864873598986) (lf 9371657643955939688476) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 990868890009886732) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 120955809267726) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527037)) (node (node (lf 6241624093) (lf 9372062967922403770396) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 882808893070671932) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678058756990325784612) (lf 14764703786) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178765)) (node (node (lf 8412526040113757855906) (lf 9150548925446248644652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200121478) (lf 129751499767816) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 1062939679261016100) (lf 1941613) (lf 1941613)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 8264843990133075312664) (lf 1006706695) (lf 1006706695)) (node (lf 4362461225) (lf 1080987070099095636) (lf 4362461225) (lf 4362461225)) (node (lf 118211661586583) (lf 1062926485121482764) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 8560226107782356140102) (lf 16443416757) (lf 16443416757))) (node (node (lf 10109185075051814371347) (lf 8264916049926136627228) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 33539064422427) (lf 806229005224329230) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051153) (lf 7305757407988951777294) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943)) (node (node (lf 87421577519247) (lf 9150449844055423057960) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 990900781685899334) (lf 8523341855) (lf 8523341855)) (node (lf 57731273252903) (lf 129755526299716) (lf 57731273252903) (lf 57731273252903)) (lf 3211553)) (node (node (lf 7046766629) (lf 7084387489496965791790) (lf 7046766629) (lf 7046766629)) (node (lf 647179) (lf 8191237149027105013768) (lf 647179) (lf 647179)) (node (lf 1135039063399366828) (lf 882808885621522474) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 9150368770466037219352) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950966136882) (lf 1144050660901109880) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 9445615748240659480588) (lf 8120967193) (lf 8120967193)) (node (lf 141303956185273) (lf 8707854109065387671632) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 8264979100320919928860) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 13959299123) (lf 33539064504349) (lf 33539064504349)) (node (lf 794705) (lf 8191291195521168441358) (lf 794705) (lf 794705)) (lf 14167680482238421270592)) (node (node (lf 1297071879068287000) (lf 1144046258022760488) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1056833) (lf 999920075568562268) (lf 1056833) (lf 1056833)) (node (lf 1908841) (lf 127558113624156) (lf 1908841) (lf 1908841)) (lf 3522863)) (node (node (lf 1044936279962468488) (lf 9298023803242437673012) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449747535) (lf 639588115719241740) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363565) (lf 1153030364848504874) (lf 141303419363565) (lf 141303419363565)) (lf 3539303)))) (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 7315234829) (lf 1117024661869101120) (lf 7315234829) (lf 7315234829)) (node (lf 16174948553) (lf 129751768203276) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 8191246184813662093372) (lf 2007219) (lf 2007219))) (node (node (lf 221195) (lf 9371954879332323426328) (lf 221195) (lf 221195)) (node (lf 1564823) (lf 76969236840460) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 8707863078881247084556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889361469)) (node (node (lf 86871888846994) (lf 9150593952646429409308) (lf 86871888846994) (lf 86871888846994)) (node (lf 139101174472891) (lf 990890335318802468) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731139264581) (lf 120956614574106) (lf 57731139264581) (lf 57731139264581)) (lf 9482761497348356702400)) (node (node (lf 99517413499043) (lf 963880282963492908) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 78074452492296) (lf 15369543813) (lf 15369543813)) (node (lf 9150666052579048063144) (lf 8707800036183045177370) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3309953) (lf 872488965) (lf 872488965)) (node (lf 4228243471) (lf 1117018065336205412) (lf 4228243471) (lf 4228243471)) (node (lf 7852433477) (lf 8117306059743079727116) (lf 7852433477) (lf 7852433477)) (node (lf 7852564565) (lf 8191345268403510935620) (lf 7852564565) (lf 7852564565))) (node (node (lf 95668115988614) (lf 900812294920142876) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953526453) (lf 999876091076919308) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 7231817309306648477710) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445872513899808129212)) (node (node (lf 121508719730843) (lf 8264916051025648255006) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 936856486645727300) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644005) (lf 15972810794) (lf 134705812644005) (lf 134705812644005)) (lf 3293453)) (node (node (lf 8412526040113757855876) (lf 9298167914032467279916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912455614601) (lf 7674539163777948139528) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639378441399517284) (lf 8707745998485074772004) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342663))) (node (node (node (lf 1543626759) (lf 7084324427007554584600) (lf 1543626759) (lf 1543626759)) (node (lf 167130062766124) (lf 1080989269927690336) (lf 167130062766124) (lf 167130062766124)) (node (lf 1108003719927611542) (lf 7305757406889440149516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 8191345269503022563398) (lf 1040503) (lf 1040503))) (node (node (lf 945853788618670227) (lf 7084333436405832597532) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 882803942785318926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 8191237152325639897102) (lf 8657838175) (lf 8657838175)) (lf 9445881518900173848766)) (node (node (lf 122608365592719) (lf 1035937876733116456) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 1071965574978715718) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563297027211302) (lf 120959567364166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173)) (node (node (lf 7046766601) (lf 954873083842953262) (lf 7046766601) (lf 7046766601)) (node (lf 1810641) (lf 8117504215927661133832) (lf 1810641) (lf 1810641)) (node (lf 13503584176538449985582) (lf 891820483057057834) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293533))) (node (node (node (lf 1188972292462395396) (lf 1080969473886257176) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702859460773) (lf 630578718045208584) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 8560181039900245147660) (lf 6376104027) (lf 6376104027)) (node (lf 1121531563521933496) (lf 8707863116264642429008) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 204809) (lf 7822284264148849655836) (lf 204809) (lf 204809)) (node (lf 68723570860061) (lf 15839158380) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 9445669792535699652622) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969585)) (node (node (lf 1335331) (lf 900815594528817196) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 1071977665580089436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 127558247841886) (lf 66527500738601) (lf 66527500738601)) (lf 3309873)) (node (node (lf 90068884478223274941366282) (lf 9371900851529957670964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302181903) (lf 8117206980551277395980) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363537) (lf 1062963868517138474) (lf 141303419363537) (lf 141303419363537)) (lf 3244397)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 9372062987713613070400) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 693631311247785996) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 8781713131959281877052) (lf 2056419) (lf 2056419))) (node (node (lf 1206988890263601156) (lf 9372062965723380514840) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653869361316282518) (lf 882803942651101196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 8781713105571002810380) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 1080989265364287516) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 1153019921904435236) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930430971973) (lf 114360215797796) (lf 59930430971973) (lf 59930430971973)) (lf 3318163)) (node (node (lf 95119098552453) (lf 1144024268058640428) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 90169080578056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052578913616040) (lf 8781641055673546145818) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 131956428505099) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1144040762612105318) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 8781388846397831544844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 9445723865418042146884) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026907785) (lf 1080956280014962716) (lf 14026907785) (lf 14026907785)) (node (lf 12953526441) (lf 1112516660705427468) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 8560027918612425900046) (lf 140202699579551) (lf 140202699579551)) (lf 70927023726687)) (node (node (lf 990895282651873420) (lf 131954818400286) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401632412) (lf 999906881429028932) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 120958896275516) (lf 134705543946405) (lf 134705543946405)) (lf 3244303)) (node (node (lf 11745435815) (lf 1117024660526923820) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747652) (lf 7231970428395444469768) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823917) (lf 8707755005684329529380) (lf 132507057823917) (lf 132507057823917)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 8264916047727113371672) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 1144046261780856928) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 9445579719443640451084) (lf 8120885333) (lf 8120885333)) (node (lf 2089207) (lf 9445723866517553774662) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 7084360458003596869660) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 990869991333789710) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838175) (lf 9445615749340171108366) (lf 8657838175) (lf 8657838175)) (lf 70927023841345)) (node (node (lf 4362330141) (lf 1144024267790204968) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 1112511167710609488) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 130855172161606) (lf 131407277777063) (lf 131407277777063)) (lf 3375401)) (node (node (lf 128104447402121) (lf 8265096203806836424750) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941701) (lf 8707854069482969071624) (lf 1941701) (lf 1941701)) (node (lf 140203907735727) (lf 1044942872669356074) (lf 140203907735727) (lf 140203907735727)) (lf 3318163))) (node (node (node (lf 13490004103) (lf 1144024266716463128) (lf 13490004103) (lf 13490004103)) (node (lf 1098979476296319140) (lf 98415417835528) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087635) (lf 8117504218126684389388) (lf 6376087635) (lf 6376087635)) (node (lf 8389615675) (lf 9445795929609149972560) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165338640520) (lf 1026930676673052700) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221912093) (lf 15972884590) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668572) (lf 8781641049076476379150) (lf 140752589668572) (lf 140752589668572)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 1071978769118249054) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 140753058660456) (lf 128108608659625) (lf 128108608659625)) (lf 3424565)) (node (node (lf 1417261) (lf 1008916280579457088) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8781289767206029213708) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837160) (lf 1044956066809085994) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129753983254668) (lf 1144030867007455316) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 7674539165976971395084) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8560181070686570725444) (lf 1728691) (lf 1728691))) (node (node (lf 1417357) (lf 7822131141761518780444) (lf 1417357) (lf 1417357)) (node (lf 8120639541) (lf 1112497969007476748) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 103363622961166) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221)) (node (node (lf 33537051025421) (lf 1117024659453181980) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 120958292295722) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 130852890460196) (lf 64328745918533) (lf 64328745918533)) (lf 3211529)) (node (node (lf 99517413499013) (lf 9150539918246993887276) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 114358336749576) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 882795691481841700) (lf 7315742763) (lf 7315742763)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 6346382606463792283672) (lf 13221568645) (lf 13221568645)) (node (lf 130853629116558) (lf 1144050658216755320) (lf 130853629116558) (lf 130853629116558)) (node (lf 6376054855) (lf 936825693676060684) (lf 6376054855) (lf 6376054855)) (node (lf 16980549845) (lf 9445732872617296904260) (lf 16980549845) (lf 16980549845))) (node (node (lf 13959807112) (lf 7084324429206577840156) (lf 13959807112) (lf 13959807112)) (node (lf 16711622825) (lf 1112519959240359948) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621446814) (lf 990869989521440782) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985967)) (node (node (lf 6375596059) (lf 8412490009113151242280) (lf 6375596059) (lf 6375596059)) (node (lf 4362592303) (lf 1153029268759904324) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 114362363281476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227927)) (node (node (lf 8486285992611741450374) (lf 9372062976718496792620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044949476249731208) (lf 8781496930589865377800) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 8781587017975575740452) (lf 16980484325) (lf 16980484325)) (lf 3293521))) (node (node (node (lf 13355786375) (lf 9297933715856727310360) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 1080990369707769956) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 8191237151226128269324) (lf 8120885273) (lf 8120885273)) (node (lf 113643749955258445950943288) (lf 9445777909713082318918) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 9150395794262824747036) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 1466410) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 8707754993589701623822) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590881)) (node (node (lf 6510092319) (lf 1080989266169593896) (lf 6510092319) (lf 6510092319)) (node (lf 532543) (lf 1062963869255565392) (lf 532543) (lf 532543)) (node (lf 9076870068535266394278) (lf 129756331606096) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195179)) (node (node (lf 128105521160329) (lf 1135039059170656302) (lf 128105521160329) (lf 128105521160329)) (node (lf 1941645) (lf 9445732839631948070920) (lf 1941645) (lf 1941645)) (node (lf 139654084812974) (lf 990900775847247914) (lf 139654084812974) (lf 139654084812974)) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 9150539907251877609496) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564857) (lf 9395658764) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 8781587004781436207116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 9445732885811436437596) (lf 16980598971) (lf 16980598971))) (node (node (lf 32437539397651) (lf 1135017067730141212) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570810925) (lf 846775146571595802) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 8707908115977032499214) (lf 6913040483) (lf 6913040483)) (lf 141303956250817)) (node (node (lf 55528894275619) (lf 7084387488397454164012) (lf 55528894275619) (lf 55528894275619)) (node (lf 1459221260487139394) (lf 1153052358504087662) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608430249) (lf 7305793443383040573466) (lf 128108608430249) (lf 128108608430249)) (lf 3408183)) (node (node (lf 7315234859) (lf 1144024269400817728) (lf 7315234859) (lf 7315234859)) (node (lf 184724396580942) (lf 9395585036) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011597586640) (lf 1044957166320730154) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3473779) (lf 90117) (lf 90117)) (node (lf 7315234853) (lf 9298167925027583557696) (lf 7315234853) (lf 7315234853)) (node (lf 1843409) (lf 120955675049996) (lf 1843409) (lf 1843409)) (node (lf 2056437) (lf 8560172059089269456956) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793297612932) (lf 1080987066072563736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466535) (lf 738667308125552652) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 8781641047976964751372) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019261) (lf 8781713150650979549278) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85232590957988797898440714) (lf 9371909845535072895004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187765) (lf 891811143516471332) (lf 106115557187765) (lf 106115557187765)) (node (lf 126459139874978) (lf 107762474844186) (lf 126459139874978) (lf 126459139874978)) (lf 9482770506747171569856)) (node (node (lf 88255274414894044227608580) (lf 9150449846254446313516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369576645) (lf 7674476113383164837896) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803273) (lf 8707755000186771390490) (lf 136905372803273) (lf 136905372803273)) (lf 3359035))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 3154468879) (lf 1144037464077221984) (lf 3154468879) (lf 3154468879)) (node (lf 5704933445) (lf 7231862344203410636812) (lf 5704933445) (lf 5704933445)) (node (lf 8389566565) (lf 8560226106682844512324) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723245044522893318) (lf 6346436651858344083484) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639529) (lf 990890333708189708) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 127552879132686) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104127525053)) (node (node (lf 51131384569869) (lf 9372080982320913285148) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 891816092325429308) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108474425509) (lf 14898937898) (lf 128108474425509) (lf 128108474425509)) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 9371909854331165917228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 130851011411976) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478821) (lf 7305793448880598712356) (lf 68726792478821) (lf 68726792478821)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 1080949682676662296) (lf 1543577607) (lf 1543577607)) (node (lf 4362444841) (lf 9150593983432754987092) (lf 4362444841) (lf 4362444841)) (node (lf 122609976533143) (lf 1071933684510441484) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040562678857908) (lf 8707800060372300988486) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10403111059) (lf 1080958479038251036) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 806234502782550030) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329693) (lf 7305793436785970806798) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106334)) (node (node (lf 105014032031887) (lf 9371810772940340330536) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 990900777659367494) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 130855037943876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)) (node (node (lf 57727112224777) (lf 1080966176827719726) (lf 57727112224777) (lf 57727112224777)) (node (lf 876635) (lf 8560172030501967134728) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 891816085010481194) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 9297942723055982067736) (lf 13356032135) (lf 13356032135)) (node (lf 11363716797751741530148) (lf 1144052859924365436) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549304248956272724) (lf 7674737324360576057356) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410315284712) (lf 8781641085360360095824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910025) (lf 1080966175619760156) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860085) (lf 13960110160) (lf 68723570860085) (lf 68723570860085)) (node (lf 1056865) (lf 8560226076996030562318) (lf 1056865) (lf 1056865)) (lf 141304359002361)) (node (node (lf 1297089473536049180) (lf 9298275998224501112872) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 141300197728441) (lf 1044956071842349148) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500755045) (lf 129757136912476) (lf 66527500755045) (lf 66527500755045)) (lf 3178801)) (node (node (lf 1044936279962452104) (lf 131954818580532) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436465167) (lf 7231763265011608305676) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107217) (lf 990906273405468714) (lf 132507192107217) (lf 132507192107217)) (lf 3309929)))) (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 1135039060378615872) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079633) (lf 130851279847436) (lf 16175079633) (lf 16175079633)) (node (lf 2056439) (lf 8560181066288524214332) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 1117024659184746520) (lf 352267) (lf 352267)) (node (lf 2023615) (lf 76973800243212) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 8781650055176219508748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727329366109)) (node (node (lf 102265185861787) (lf 9298167905236374257692) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916399665325) (lf 999897534573559844) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162520133) (lf 140747824168986) (lf 59930162520133) (lf 59930162520133)) (lf 3162371)) (node (node (lf 125905692565667) (lf 1008916279237279788) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276696404100) (lf 7674485120582419595272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8855486620552901755048) (lf 8781587012478017601562) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178813))) (node (node (node (lf 2483101701) (lf 1008900880973791243) (lf 2483101701) (lf 2483101701)) (node (lf 7449468943) (lf 1144039663100477540) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364932) (lf 8191093036038052151308) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564533) (lf 8560280149878373056580) (lf 7852564533) (lf 7852564533))) (node (node (lf 9597722761) (lf 8264898035527627112476) (lf 9597722761) (lf 9597722761)) (node (lf 12416622761) (lf 1112511163147206668) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862871) (lf 7231862345302922264590) (lf 140202833862871) (lf 140202833862871)) (lf 9335178535360133824700)) (node (node (lf 120956816408716) (lf 9371720695450234617886) (lf 120956816408716) (lf 120956816408716)) (node (lf 7084401006900703232156) (lf 990899676335603763) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474179749) (lf 107764756545596) (lf 128108474179749) (lf 128108474179749)) (lf 3326221)) (node (node (lf 3154452519) (lf 9371954890327439704108) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 882780298319052808) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639370194860933164) (lf 8781532974780047196196) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 900814493674995736) (lf 2617368583) (lf 2617368583)) (node (lf 167130062749736) (lf 1080990369439334496) (lf 167130062749736) (lf 167130062749736)) (node (lf 1108007568553853078) (lf 8117414146134136815628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 8560280150977884684358) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 8264925057125391384604) (lf 1237015) (lf 1237015)) (node (lf 138001528627387) (lf 882783600276701198) (lf 138001528627387) (lf 138001528627387)) (node (lf 794719) (lf 8560172033800502018062) (lf 794719) (lf 794719)) (lf 2105473)) (node (node (lf 855771350710796430) (lf 131954818482216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 990906273405468723) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 122059079008326) (lf 131407277777123) (lf 131407277777123)) (lf 3227941)) (node (node (lf 89464347826474012186542088) (lf 131954818531374) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1941713) (lf 8560226073697495678984) (lf 1941713) (lf 1941713)) (node (lf 13503584176538181550126) (lf 936856480001851434) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342685))) (node (node (node (lf 1188972293469052934) (lf 954873082366558232) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 846777897163571364) (lf 630578722608611336) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869907) (lf 8707754992490189996044) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315186360) (lf 9445732879214366670928) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 466969) (lf 8265006121918684200988) (lf 466969) (lf 466969)) (node (lf 35738221977645) (lf 15838666860) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490641) (lf 8191345238716696985614) (lf 141302345490641) (lf 141302345490641)) (lf 141304358969537)) (node (node (lf 2885984291) (lf 7822203208151649861676) (lf 2885984291) (lf 2885984291)) (node (lf 140750441922748) (lf 1153042459476590643) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621353597059760168) (lf 129757271130206) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3326257)) (node (node (lf 90068884532267570048622602) (lf 9298023806540972556346) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 8190993956846249820172) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347177) (lf 1071971067906097194) (lf 141303419347177) (lf 141303419347177)) (lf 3260781)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 9372081002112122585152) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 6936669403027247153164) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 7674737355146901635140) (lf 2056403) (lf 2056403))) (node (node (lf 1206988891270258698) (lf 9372080980121890029592) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1515577) (lf 882782500765073420) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 84671925010446) (lf 16980353181) (lf 16980353181)) (lf 114852675792889672121417788)) (node (node (lf 1946378253) (lf 9150611967044938924060) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021037) (lf 107764152565802) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 120957285662756) (lf 59930430971941) (lf 59930430971941)) (lf 3547567)) (node (node (lf 125905692598437) (lf 7896161321232462676012) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 9127149576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 9445723842328297963546) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 131956428505155) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 136355549610104) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283844) (lf 846753699786473484) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114389) (lf 8560289157077627813956) (lf 16712114389) (lf 16712114389))) (node (node (lf 9530605704) (lf 9150341751067296202780) (lf 9530605704) (lf 9530605704)) (node (lf 12953526425) (lf 1112518859728715788) (lf 12953526425) (lf 12953526425)) (node (lf 139653010940118) (lf 8707601871202370748430) (lf 139653010940118) (lf 139653010940118)) (lf 115457138711704186634747998)) (node (node (lf 120958896808076) (lf 1135039058096914462) (lf 120958896808076) (lf 120958896808076)) (node (lf 9298010295745849426076) (lf 1044942877702815812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229124) (lf 122058407919676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293455)) (node (node (lf 15503532199) (lf 1135039059036438572) (lf 15503532199) (lf 15503532199)) (node (lf 936859236700815496) (lf 7305757404690416893960) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980517101) (lf 8117504231320823922724) (lf 16980517101) (lf 16980517101)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 8486276976612030644248) (lf 9597689991) (lf 9597689991)) (node (lf 417811) (lf 9298276029010826690656) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 7305793435686459179020) (lf 5839167513) (lf 5839167513)) (node (lf 2023655) (lf 8560289158177139441734) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 900818891990007836) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 1062947927880466446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 7674737325460087685134) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)) (node (node (lf 6509813789) (lf 1080980470076440616) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 1044949469739221043) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 120960238452816) (lf 128108608413863) (lf 128108608413863)) (lf 3457321)) (node (node (lf 101716168319113) (lf 1080980470479093806) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613965) (lf 8781641045777941495816) (lf 1613965) (lf 1613965)) (node (lf 140203773452463) (lf 1062957271447273514) (lf 140203773452463) (lf 140203773452463)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 7896161310237346398232) (lf 92919001325703) (lf 92919001325703)) (node (lf 417831) (lf 936823497270362120) (lf 417831) (lf 417831)) (node (lf 8255168603) (lf 8191291194421656813580) (lf 8255168603) (lf 8255168603)) (node (lf 8523833435) (lf 9445804936808404729936) (lf 8523833435) (lf 8523833435))) (node (node (lf 101165338640520) (lf 1035937875927810076) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311917) (lf 17181335680) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564942032) (lf 9445723835731228196878) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224686305)) (node (node (lf 1017911383462019235) (lf 7822230229749414133804) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 581699) (lf 1153049059969204328) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 130857722298476) (lf 132506789404873) (lf 132506789404873)) (lf 3473717)) (node (node (lf 3020251173) (lf 131954818678848) (lf 3020251173) (lf 3020251173)) (node (lf 184724396580942) (lf 9445372553860781031436) (lf 184724396580942) (lf 184724396580942)) (node (lf 1085498367919587536) (lf 1062970465587003434) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 129754989961356) (lf 1144031966519083094) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134419) (lf 8117261023746805940236) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 8707755023276515573828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 936847138179645452) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 107761669537806) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719085)) (node (node (lf 51129237069837) (lf 1135039057962696732) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472885) (lf 122057803939882) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918501) (lf 13153894442) (lf 64328745918501) (lf 64328745918501)) (lf 3227913)) (node (node (lf 125906229502117) (lf 9298113870836938735660) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661167575174) (lf 120955406614536) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449960491) (lf 936838887815594020) (lf 7449960491) (lf 7449960491)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 7084252369413516525592) (lf 11074117765) (lf 11074117765)) (node (lf 130854635823246) (lf 1144052857240010876) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839052823) (lf 990868890009813004) (lf 5839052823) (lf 5839052823)) (node (lf 16980549813) (lf 8781713136357328388164) (lf 16980549813) (lf 16980549813))) (node (node (lf 13959790728) (lf 900814493943431196) (lf 13959790728) (lf 13959790728)) (node (lf 16711622809) (lf 1153019920293822476) (lf 16711622809) (lf 16711622809)) (node (lf 139652943757470) (lf 1044913185855193102) (lf 139652943757470) (lf 139652943757470)) (lf 141304358887647)) (node (node (lf 2080563215) (lf 1080958479843557416) (lf 2080563215) (lf 2080563215)) (node (lf 8523358271) (lf 936857586157355078) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 120959433146436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162395)) (node (node (lf 1384489) (lf 9372080991117006307372) (lf 1384489) (lf 1384489)) (node (lf 647235) (lf 9445579717244617195528) (lf 647235) (lf 647235)) (node (lf 139104127590573) (lf 8707854084876131860516) (lf 139104127590573) (lf 139104127590573)) (lf 3342673))) (node (node (node (lf 10134610055) (lf 9371720692151699734552) (lf 10134610055) (lf 10134610055)) (node (lf 1466515) (lf 1117024664285020260) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 8560172032700990390284) (lf 8120967253) (lf 8120967253)) (node (lf 141303956283625) (lf 8781713137456840015942) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429708439) (lf 9297969746852769595420) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026781) (lf 12617932860) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321745) (lf 8781541969884674048014) (lf 6510321745) (lf 6510321745)) (lf 70926889590849)) (node (node (lf 6509797401) (lf 1080990365681238056) (lf 6509797401) (lf 6509797401)) (node (lf 532541) (lf 1112518864292118608) (lf 532541) (lf 532541)) (node (lf 9076843046387410583718) (lf 130855843250256) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309867)) (node (node (lf 828755251310133384) (lf 7084387492795500675124) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472298741900) (lf 9445777875628221857800) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1144046262788341934) (lf 999907975236206634) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408231))) (node (node (node (lf 11342651529) (lf 9298113859841822457880) (lf 11342651529) (lf 11342651529)) (node (lf 1515687) (lf 12013633548) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 9445669791436188024844) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 9445777921807710224476) (lf 17114816699) (lf 17114816699))) (node (node (lf 50031738724379) (lf 1144024266984898588) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 882803943590625306) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181492323) (lf 8781713106670514438158) (lf 7181492323) (lf 7181492323)) (lf 141303956119745)) (node (node (lf 29140078370853) (lf 9297996777246626889772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463387459588) (lf 76974940848136) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803301) (lf 7674728324857902694426) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)) (node (node (lf 59926403964965) (lf 8265096213702441074752) (lf 59926403964965) (lf 59926403964965)) (node (lf 184724396580942) (lf 103363488743436) (lf 184724396580942) (lf 184724396580942)) (node (lf 974965) (lf 1071984262045827114) (lf 974965) (lf 974965)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 4094009357) (lf 9371954901322555981888) (lf 4094009357) (lf 4094009357)) (node (lf 1974481) (lf 122055186694156) (lf 1974481) (lf 1974481)) (node (lf 2007267) (lf 9445615774628938547260) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 9150593950447406153752) (lf 106507) (lf 106507)) (node (lf 1466519) (lf 738667312688955404) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 9445723834631716569100) (lf 68725987057693) (lf 68725987057693)) (lf 70926889492573)) (node (node (lf 102815008792731) (lf 8412724189696705167388) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187757) (lf 936838887815667748) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 108861986488346) (lf 1876069) (lf 1876069)) (lf 9482770506746634698944)) (node (node (lf 95119098552483) (lf 9298023798844391161900) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377215173) (lf 8117197971152999383048) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789159081) (lf 8117504225823265783834) (lf 132506789159081) (lf 132506789159081)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1035953272043389028) (lf 7449468971) (lf 7449468971)) (node (lf 6241820741) (lf 7305649320498383061004) (lf 6241820741) (lf 6241820741)) (node (lf 8389566549) (lf 8707800059272789360708) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671480967) (lf 6420223628153316507676) (lf 10671480967) (lf 10671480967)) (node (lf 8120639513) (lf 990868891822161932) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 129751902421006) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131228)) (node (node (lf 103914386186381) (lf 6420241643651337650206) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 891820490371940420) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 15570108458) (lf 130307497681061) (lf 130307497681061)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 1080987067414741036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514274869385) (lf 140746616209416) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 8117450188125295378468) (lf 68726792478765) (lf 68726792478765)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 6346391613663047041048) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474180087848) (lf 1080987070233313366) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1108007568553951430) (lf 1152998479011069964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 8781587036667273412678) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 67623924883483) (lf 98415820488718) (lf 67623924883483) (lf 67623924883483)) (node (lf 6510338141) (lf 7674728318260832927758) (lf 6510338141) (lf 6510338141)) (lf 9445881521099734106302)) (node (node (lf 122606218076303) (lf 1008916278968844328) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 1044943977214443590) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 140750642741316) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293473)) (node (node (lf 3825541129) (lf 8412580084404233699374) (lf 3825541129) (lf 3825541129)) (node (lf 12175328519692063621130) (lf 7674737322161552801800) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538450182222) (lf 1044938474622779434) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195229))) (node (node (node (lf 1122313) (lf 7822284261949826400280) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 135799081689100) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054145634328) (lf 8117459182130410602508) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445854497302812360888) (lf 9445723872015111913552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 204823) (lf 9297996768450533867548) (lf 204823) (lf 204823)) (node (lf 33539064438813) (lf 13959618640) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838161) (lf 8707800029585975410702) (lf 8657838161) (lf 8657838161)) (lf 141304359002337)) (node (node (lf 1297089473536049176) (lf 9372080988917983051816) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 106115624304824) (lf 1071977664975962163) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498665) (lf 130856648556636) (lf 57731273498665) (lf 57731273498665)) (lf 3211569)) (node (node (lf 58827831894059) (lf 1135017069340753972) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 7305550241306580729868) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363561) (lf 999913472794427434) (lf 141303419363561) (lf 141303419363561)) (lf 3178861)))) (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 59927477723149) (lf 1144046259633373248) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 140746884644876) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8707755018878469062716) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1135039057694261272) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 135799081615372) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 9445732841830971326476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68726792364093)) (node (node (lf 102265051635858) (lf 9371954881531346681884) (lf 102265051635858) (lf 102265051635858)) (node (lf 103916399665309) (lf 1044933530847346724) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930162520101) (lf 11006197796) (lf 59930162520101) (lf 59930162520101)) (lf 3195139)) (node (node (lf 125906229436579) (lf 131954818514988) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8117206978352254140424) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 9445669799132769419290) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 131952938606636) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810447) (lf 131956832010342) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960574963908) (lf 8560027917512914272268) (lf 120960574963908) (lf 120960574963908)) (node (lf 7852433461) (lf 8707854102468317904964) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026924173) (lf 8412471988117571960860) (lf 14026924173) (lf 14026924173)) (node (lf 12416622745) (lf 1044912086343639052) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 7674584203072756809742) (lf 123710025162911) (lf 123710025162911)) (lf 9445872510601273245884)) (node (node (lf 120958896808090) (lf 6862972508620426952734) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298023808194401697964) (lf 990899682174271556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 108864268189756) (lf 134706081079461) (lf 134706081079461)) (lf 3162383)) (node (node (lf 6912548903) (lf 8486529189186280128556) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035269) (lf 936823494652805128) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441399517228) (lf 7674737337554715590692) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195211))) (node (node (node (lf 4764852231) (lf 7822194189957278826520) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 1117024664016584800) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 8707709956493916209164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 8707854103567829532742) (lf 974935) (lf 974935))) (node (node (lf 5838675991) (lf 1080959578549895196) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 891811142040076302) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 8707745986390446866446) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841401)) (node (node (lf 999903581552459926) (lf 1117002670025932840) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325087) (lf 990906279244038224) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 127556637229126) (lf 128108608643271) (lf 128108608643271)) (lf 3309861)) (node (node (lf 92919941079177) (lf 1117002670428586030) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712269) (lf 8707800026287440527368) (lf 1712269) (lf 1712269)) (node (lf 140203907735783) (lf 990899676335603754) (lf 140203907735783) (lf 140203907735783)) (lf 3162463))) (node (node (node (lf 1188972293469052932) (lf 1008916277895102488) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 9002857885867424759972) (lf 9127223304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255152219) (lf 8781541968785162420236) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 8707908152260916215888) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268885128) (lf 1080969474154692636) (lf 10268885128) (lf 10268885128)) (node (lf 35738221977629) (lf 16577822828) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942032) (lf 8560280120191559106574) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358904033)) (node (node (lf 2886000675) (lf 1080959579623637036) (lf 2886000675) (lf 2886000675)) (node (lf 140750441922744) (lf 1153042462899437660) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621361843598295080) (lf 130856782774366) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3375413)) (node (node (lf 90068884532266470469812234) (lf 1135017069743407162) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989263) (lf 8559928838321111941132) (lf 6375989263) (lf 6375989263)) (node (lf 132507057856721) (lf 1153035862406725674) (lf 132507057856721) (lf 132507057856721)) (lf 3309933)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 130304812884109) (lf 1008922878186094676) (lf 130304812884109) (lf 130304812884109)) (node (lf 102157552558725185994768402) (lf 7231817308207136849932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859795) (lf 8117459212916736180292) (lf 1859795) (lf 1859795))) (node (node (lf 9887652997285959254020) (lf 6420178592157042720796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543157) (lf 891789696731340812) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 90169483231246) (lf 1826911) (lf 1826911)) (lf 114852675792886373586534460)) (node (node (lf 4093878299) (lf 1080990364875931676) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021021) (lf 108863664209962) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328477483077) (lf 127554355527716) (lf 64328477483077) (lf 64328477483077)) (lf 3383707)) (node (node (lf 125906229469349) (lf 8265096202707324796972) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504384708614) (lf 107761266884616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742819) (lf 9445777885523826507802) (lf 7315742819) (lf 7315742819)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 131956696973379) (lf 9463472261) (lf 9463472261)) (node (lf 104465350049934) (lf 138554572865660) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 882782497342308364) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 8707863109667572662340) (lf 16712114357) (lf 16712114357))) (node (node (lf 114358739894408) (lf 6641602571436743295004) (lf 114358739894408) (lf 114358739894408)) (node (lf 16711688377) (lf 1071933684510515212) (lf 16711688377) (lf 16711688377)) (node (lf 123160269340830) (lf 882783596853936142) (lf 123160269340830) (lf 123160269340830)) (lf 115457138711704186634747966)) (node (node (lf 1302559) (lf 1144046257351671838) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 1062957276212330564) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041039229092) (lf 140750105870396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326223)) (node (node (lf 15503515811) (lf 1144046258291195948) (lf 15503515811) (lf 15503515811)) (node (lf 8560226109437932765320) (lf 8117414143935113560072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091565) (lf 8191291207615796346916) (lf 139104396091565) (lf 139104396091565)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 1080958478769815576) (lf 10134560903) (lf 10134560903)) (node (lf 1482931) (lf 9372063005305799114848) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 7674728317161321299980) (lf 8120967255) (lf 8120967255)) (node (lf 2023639) (lf 8707863110767084290118) (lf 2023639) (lf 2023639))) (node (node (lf 10268893319) (lf 8264952078723155656732) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 11006271524) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 8117459183229922230286) (lf 8657838173) (lf 8657838173)) (lf 70927023808577)) (node (node (lf 4362330137) (lf 1080987067146305576) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 1044949470746050640) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 122059750096976) (lf 131407143526599) (lf 131407143526599)) (lf 3522857)) (node (node (lf 128105521160357) (lf 1080987067548958766) (lf 128105521160357) (lf 128105521160357)) (node (lf 1941725) (lf 9445723832432693313544) (lf 1941725) (lf 1941725)) (node (lf 139654084813030) (lf 1071964470836232234) (lf 139654084813030) (lf 139654084813030)) (lf 3391845))) (node (node (node (lf 10268778629) (lf 8265096191712208519192) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123072213014) (lf 990866690986631176) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 8560226075896518934540) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 8560289170271767347292) (lf 8523833403) (lf 8523833403))) (node (node (lf 12349284488) (lf 131954818383900) (lf 12349284488) (lf 12349284488)) (node (lf 68723839311901) (lf 806234503587856410) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668560) (lf 8560289127390813863950) (lf 140752589668560) (lf 140752589668560)) (lf 141304224686273)) (node (node (lf 1351717) (lf 1080962878158569516) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1071986461069115443) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 990876586591207450) (lf 136904835915977) (lf 136904835915977)) (lf 3522869)) (node (node (lf 4094009387) (lf 1117002671636545600) (lf 4094009387) (lf 4094009387)) (node (lf 184724396580942) (lf 84671790792716) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731837136) (lf 1071977664975962154) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 131956429357152) (lf 1433647) (lf 1433647)) (node (lf 117661972979858) (lf 8559982881516640485388) (lf 117661972979858) (lf 117661972979858)) (node (lf 8389599349) (lf 9445624786226239815748) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593097067773902854) (lf 8264852999531353325596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543129) (lf 936825696293617676) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451415) (lf 108861181181966) (lf 69825364451415) (lf 69825364451415)) (lf 141304224653533)) (node (node (lf 4093878285) (lf 1144046257217454108) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 127555362160682) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 13288128554) (lf 59930162274341) (lf 59930162274341)) (lf 3293449)) (node (node (lf 125906229436549) (lf 9371900847131911159852) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457260597382) (lf 122054918258696) (lf 126457260597382) (lf 126457260597382)) (node (lf 7181459499) (lf 990882084149346340) (lf 7181459499) (lf 7181459499)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 900805697581842456) (lf 13221798021) (lf 13221798021)) (node (lf 3154485289) (lf 8265105231896812109908) (lf 3154485289) (lf 3154485289)) (node (lf 122609976631495) (lf 999876089398771724) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 8117504250012521594950) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 9150449853405299277976) (lf 1153057303689166860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1843297) (lf 1062927584633110542) (lf 1843297) (lf 1843297)) (lf 141304358887615)) (node (node (lf 4228112399) (lf 8265006128515753967656) (lf 4228112399) (lf 4228112399)) (node (lf 4228341807) (lf 1112503470458011718) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 122058944790596) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 2751782921) (lf 7084360467899201519662) (lf 2751782921) (lf 2751782921)) (node (lf 745551) (lf 7674728314962298044424) (lf 745551) (lf 745551)) (node (lf 15906676909) (lf 8781641061171104284708) (lf 15906676909) (lf 15906676909)) (lf 3162451))) (node (node (node (lf 11208351879) (lf 8264925054926368129048) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 1117024664419237990) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 8707745985290935238668) (lf 6510256153) (lf 6510256153)) (node (lf 141303956283577) (lf 8191345275000580702288) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 7084387479601361141788) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 13154803780) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838173) (lf 9445624756539425865742) (lf 8657838173) (lf 8657838173)) (lf 70926889394241)) (node (node (lf 6510092317) (lf 1117024660258488360) (lf 6510092317) (lf 6510092317)) (node (lf 8657575997) (lf 1153035862406725683) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266164902) (lf 140751448047696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 1044936279962468516) (lf 900822192135553076) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465223) (lf 78074720927756) (lf 5436465223) (lf 5436465223)) (node (lf 139654017630382) (lf 1044943972181000234) (lf 139654017630382) (lf 139654017630382)) (lf 3424615))) (node (node (node (lf 13490135177) (lf 9371900836136794882072) (lf 13490135177) (lf 13490135177)) (node (lf 1515671) (lf 9396215820) (lf 1515671) (lf 1515671)) (node (lf 68725987057755) (lf 8191345237617185357836) (lf 68725987057755) (lf 68725987057755)) (node (lf 139654890217658) (lf 8781713149551467921500) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570745373) (lf 891811142845382682) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 9445795893325266255886) (lf 15504023779) (lf 15504023779)) (lf 141303419248833)) (node (node (lf 55528894308389) (lf 900825490133614636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259480481796) (lf 630578717441228808) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789388489) (lf 7674737332057157451802) (lf 132506789388489) (lf 132506789388489)) (lf 3473719)) (node (node (lf 59927477723179) (lf 8265105220901695832128) (lf 59927477723179) (lf 59927477723179)) (node (lf 22549364817) (lf 107761535320076) (lf 22549364817) (lf 22549364817)) (node (lf 1007733) (lf 1153049056546455594) (lf 1007733) (lf 1007733)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (node (lf 7315365933) (lf 1080989267780206656) (lf 7315365933) (lf 7315365933)) (node (lf 15101206729) (lf 127552744914956) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 8117459208518689669180) (lf 2007251) (lf 2007251))) (node (node (lf 122891) (lf 9298167903037351002136) (lf 122891) (lf 122891)) (node (lf 1564839) (lf 1112479277309526028) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 8560289126291302236172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889492541)) (node (node (lf 837756402579759250) (lf 1080987066340999196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 936838890433151012) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930430972003) (lf 114359544709146) (lf 59930430972003) (lf 59930430972003)) (lf 9482770504547611443392)) (node (node (lf 125905424130211) (lf 9371810775139363586092) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369674949) (lf 8707493781512778776584) (lf 15369674949) (lf 15369674949)) (node (lf 9150666052579048063176) (lf 8560226083593100328986) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440955))) (node (node (node (lf 89070240841860) (lf 3441023) (lf 89070240841860) (lf 89070240841860)) (node (lf 3154436111) (lf 131956697792612) (lf 3154436111) (lf 3154436111)) (node (lf 7852499029) (lf 7674584201973245181964) (lf 7852499029) (lf 7852499029)) (node (lf 8389566517) (lf 8781587035567761784900) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745353871) (lf 7084306414808068325404) (lf 11745353871) (lf 11745353871)) (node (lf 94300641436780481642561560) (lf 999876089398845452) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 105785658228184424664121374) (lf 130851414065166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345000124)) (node (node (lf 121506572230797) (lf 7895981169550786134046) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 1112497972765573188) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132901) (lf 15838576682) (lf 130307766132901) (lf 130307766132901)) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 9150593961442522431532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 7305604282303086018568) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429613) (lf 8191237164420267802660) (lf 68726792429613) (lf 68726792429613)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 6346436649659320827928) (lf 4764803079) (lf 4764803079)) (node (lf 167128854790184) (lf 9150593984532266614870) (lf 167128854790184) (lf 167128854790184)) (node (lf 1108007568553951382) (lf 7231970430594467725324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 9445669823322025230406) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 9297933718055750565916) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 846775145766289422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338129) (lf 8117450176030667472910) (lf 6510338129) (lf 6510338129)) (lf 9445881521099733975230)) (node (node (lf 122606218043535) (lf 1026930677478359080) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 1062958375723958342) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 114362497499206) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326241)) (node (node (lf 7046897705) (lf 1080969475362652206) (lf 7046897705) (lf 7046897705)) (node (lf 1712325) (lf 8707754990291166740488) (lf 1712325) (lf 1712325)) (node (lf 13503516619794991923246) (lf 1062952873400696874) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3277149))) (node (node (node (lf 1188963496369373188) (lf 8265006119719660945432) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702591025317) (lf 135803645329459) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248956256280) (lf 8191246158425383026700) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153058410315284664) (lf 8560289163674697580624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410057) (lf 900825489059872796) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 16577593424) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212113) (lf 8781587005880947834894) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002305)) (node (node (lf 1297089473536032792) (lf 7084333445201925619756) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1153027620231151800) (lf 1071977669606621276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500754985) (lf 140752253354076) (lf 66527500754985) (lf 66527500754985)) (lf 3244337)) (node (node (lf 90067113590792198824411146) (lf 1144024268595511348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 7674485122781442850828) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 1044949469739221034) (lf 132507192074449) (lf 132507192074449)) (lf 3195245)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 103915460010125) (lf 9298276011418640646208) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 6051225687487578062860) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 8781641074365243818044) (lf 2023603) (lf 2023603))) (node (node (lf 1206980094170578948) (lf 9298275989428408090648) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023575) (lf 882782497342382092) (lf 2023575) (lf 2023575)) (node (lf 15101304989) (lf 8707908114877520871436) (lf 15101304989) (lf 15101304989)) (lf 114852675792889672658419772)) (node (node (lf 102265185853586) (lf 8486529180390187106332) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021045) (lf 1062947929356861476) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745951333) (lf 107763145932836) (lf 64328745951333) (lf 64328745951333)) (lf 3252619)) (node (node (lf 99517413531813) (lf 1117002670294368300) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 84671522357256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579047833768) (lf 8560280126788628873242) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 123158724870211) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 1117019164847833190) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134155184283858) (lf 8707601870102859120652) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980582645) (lf 8781641078763290329156) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026924169) (lf 8486258964412544385052) (lf 14026924169) (lf 14026924169)) (node (lf 16711622837) (lf 1044912087350706188) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 8191093037137563779086) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 990895282651873420) (lf 1080969474288910366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697948) (lf 990899678147739716) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 114361826410556) (lf 130307497435301) (lf 130307497435301)) (lf 3211535)) (node (node (lf 6912598055) (lf 9150611975841031946284) (lf 6912598055) (lf 6912598055)) (node (lf 128106595131529) (lf 990866690986557448) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 8117459195324550135844) (lf 16175177957) (lf 16175177957)) (lf 3293515))) (node (node (node (lf 4764917767) (lf 7895981166252251250712) (lf 4764917767) (lf 4764917767)) (node (lf 483379) (lf 1135039062526099552) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 8781496932788888633356) (lf 6510272597) (lf 6510272597)) (node (lf 2040055) (lf 8781641079862801956934) (lf 2040055) (lf 2040055))) (node (node (lf 84023517438318590189256710) (lf 6862999529118679597084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221082) (lf 990869989521514510) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338129) (lf 8781532962685419290638) (lf 6510338129) (lf 6510338129)) (lf 70927023841377)) (node (node (lf 2080612377) (lf 1135017068535447592) (lf 2080612377) (lf 2080612377)) (node (lf 17114325179) (lf 990906275217506384) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 129755660517446) (lf 131407277777095) (lf 131407277777095)) (lf 3326245)) (node (node (lf 128104447402149) (lf 1144024268192858158) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810629) (lf 8560280116893024223240) (lf 1810629) (lf 1810629)) (node (lf 132507192058031) (lf 999906875724562474) (lf 132507192058031) (lf 132507192058031)) (lf 3277151))) (node (node (node (lf 11342520455) (lf 131954818351128) (lf 11342520455) (lf 11342520455)) (node (lf 1098981675520925874) (lf 9127780360) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869851) (lf 9445624755439914237964) (lf 6241869851) (lf 6241869851)) (node (lf 8389615707) (lf 8781713142954398154832) (lf 8389615707) (lf 8389615707))) (node (node (lf 12349284502) (lf 9298023790048298139676) (lf 12349284502) (lf 12349284502)) (node (lf 68723839311925) (lf 15972810803) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095056) (lf 8707854072781503954958) (lf 123709958095056) (lf 123709958095056)) (lf 141304358904001)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 140750441906360) (lf 1153042459476811868) (lf 140750441906360) (lf 140750441906360)) (node (lf 132506789404901) (lf 130857453863016) (lf 132506789404901) (lf 132506789404901)) (lf 3391797)) (node (node (lf 90068884532267569981440010) (lf 1144024268998164538) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731087) (lf 8707502790911056789516) (lf 7449731087) (lf 7449731087)) (node (lf 141303419314385) (lf 999920069864292394) (lf 141303419314385) (lf 141303419314385)) (lf 3342701)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 103365704188044) (lf 131955624050772) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 7305604284502109274124) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8191246189211708604484) (lf 1859763) (lf 1859763))) (node (node (lf 11611119757) (lf 7084261378811794538524) (lf 11611119757) (lf 11611119757)) (node (lf 3825639465) (lf 891789700019830796) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 9529802766) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768237)) (node (node (lf 6241361947) (lf 9150620974244193681436) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138605) (lf 135803645329450) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731139018789) (lf 129753378816036) (lf 57731139018789) (lf 57731139018789)) (lf 3178761)) (node (node (lf 125905424130181) (lf 1080980470344876076) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 108860778528776) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255283307) (lf 8781713113267584204826) (lf 8255283307) (lf 8255283307)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 5829873772398985314328) (lf 11074084997) (lf 11074084997)) (node (lf 130854635823270) (lf 139654084493438) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839151175) (lf 891789696731267084) (lf 5839151175) (lf 5839151175)) (node (lf 16980549861) (lf 8781650085962545086532) (lf 16980549861) (lf 16980549861))) (node (node (lf 13959807116) (lf 6862963500321660567580) (lf 13959807116) (lf 13959807116)) (node (lf 12416524441) (lf 1071933685114978316) (lf 12416524441) (lf 12416524441)) (node (lf 139653010940062) (lf 936826793187688462) (lf 139653010940062) (lf 139653010940062)) (lf 115457138711704186634616894)) (node (node (lf 2080595983) (lf 7084324435803647606824) (lf 2080595983) (lf 2080595983)) (node (lf 4362592315) (lf 1071964475467087940) (lf 4362592315) (lf 4362592315)) (node (lf 8707908163813707907236) (lf 108864805060676) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391763)) (node (node (lf 15503581351) (lf 9298276000423524368428) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747592) (lf 8707709954294892953608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175177901) (lf 8707800041680603316260) (lf 16175177901) (lf 16175177901)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 9150359763266782461976) (lf 11208302727) (lf 11208302727)) (node (lf 1532083) (lf 9372081019704308629600) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 8117450174931155845132) (lf 6510272537) (lf 6510272537)) (node (lf 2039929) (lf 9445732873716808532038) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 1080962877084827676) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 12013830180) (lf 35738222026805) (lf 35738222026805)) (node (lf 794717) (lf 8191246159524894654478) (lf 794717) (lf 794717)) (lf 70927023611969)) (node (node (lf 6509813785) (lf 9298167911833444024360) (lf 6509813785) (lf 6509813785)) (node (lf 1581121) (lf 1062963868517138483) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 127557308317776) (lf 131407143297191) (lf 131407143297191)) (lf 3162411)) (node (node (lf 128104447385737) (lf 1117024660661141550) (lf 128104447385737) (lf 128104447385737)) (node (lf 1810573) (lf 8707863076682223829000) (lf 1810573) (lf 1810573)) (node (lf 131957436235950) (lf 936857579513495594) (lf 131957436235950) (lf 131957436235950)) (lf 3457381))) (node (node (node (lf 13490004101) (lf 1080980469002698776) (lf 13490004101) (lf 13490004101)) (node (lf 1515699) (lf 990866692798906376) (lf 1515699) (lf 1515699)) (node (lf 6107586587) (lf 8707800028486463782924) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 8781650099156684619868) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 1117002669220626460) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 98416625795098) (lf 33538661785629) (lf 33538661785629)) (node (lf 140752589652176) (lf 8707863079980758712334) (lf 140752589652176) (lf 140752589652176)) (lf 141303956250849)) (node (node (lf 55528088969251) (lf 9297969755648862617644) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613893) (lf 1071986461673111660) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1044919782924959770) (lf 136904835915945) (lf 136904835915945)) (lf 3359031)) (node (node (lf 3020251149) (lf 1135017070146060352) (lf 3020251149) (lf 3020251149)) (node (lf 22549241934) (lf 90169349013516) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731804368) (lf 1153042459476590634) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 1117015866312949856) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 8707556834106585333772) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 8117504248913009967172) (lf 8121131109) (lf 8121131109))) (node (node (lf 9961593105863866925062) (lf 9150296715071022415900) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120705081) (lf 1112503466565697548) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 114358739402766) (lf 69825364451359) (lf 69825364451359)) (lf 141304224653501)) (node (node (lf 6241361933) (lf 9298275991627431346204) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472877) (lf 140749501890602) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280612) (lf 13959299114) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326217)) (node (node (lf 6641602578041397330052) (lf 8265105209906579554348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 127552476479496) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8255266859) (lf 999889283538305060) (lf 8255266859) (lf 8255266859)) (lf 3342661))) (node (node (node (lf 1105927) (lf 7895909108658213191704) (lf 1105927) (lf 1105927)) (node (lf 4362461229) (lf 9150548947436481200212) (lf 4362461229) (lf 4362461229)) (node (lf 122609976631447) (lf 1044912086343565324) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 8191291226307494019142) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 7895981168451274506268) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 12013649934) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 7231970431693979353102) (lf 6510338141) (lf 6510338141)) (lf 140204578824415)) (node (node (lf 6375596047) (lf 1080969474959999016) (lf 6375596047) (lf 6375596047)) (node (lf 8523341883) (lf 990900775847247923) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 127556503011396) (lf 61029942616135) (lf 61029942616135)) (lf 3178785)) (node (node (lf 2751766537) (lf 1080962878292787246) (lf 2751766537) (lf 2751766537)) (node (lf 876623) (lf 8117450172732132589576) (lf 876623) (lf 876623)) (node (lf 16980484269) (lf 8781713118765142343716) (lf 16980484269) (lf 16980484269)) (lf 3227993))) (node (node (node (lf 13355835527) (lf 1080959578281459736) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 1135043461646352504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 8781532961585907662860) (lf 8120868889) (lf 8120868889)) (node (lf 136905641238713) (lf 8560280156475442823248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7895918115861830975622) (lf 900822190524940316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 13288128563) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 8117504219226196017166) (lf 8657838161) (lf 8657838161)) (lf 70926620958785)) (node (node (lf 6510092313) (lf 1135039058768003112) (lf 6510092313) (lf 6510092313)) (node (lf 532537) (lf 1153035862407045200) (lf 532537) (lf 532537)) (node (lf 9076870067985174806694) (lf 122060555403356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943)) (node (node (lf 1044928033423917192) (lf 9297996781644673400884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 6051171644292049518604) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107241) (lf 1062958370958917674) (lf 132507192107241) (lf 132507192107241)) (lf 3457383))) (node (node (node (lf 13490266249) (lf 8265105198911463276568) (lf 13490266249) (lf 13490266249)) (node (lf 2023609) (lf 16577036300) (lf 2023609) (lf 2023609)) (node (lf 68725718605909) (lf 8560280119092047478796) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 9445804943405474496604) (lf 2072701) (lf 2072701))) (node (node (lf 85232590831888008332066826) (lf 9371900838335818137628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714830349899919622172) (lf 936833392875012122) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789603) (lf 10335109146) (lf 15369789603) (lf 15369789603)) (lf 9482770506747171700960)) (node (node (lf 88255274414894044227608610) (lf 8265006130714777223212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 7231754255613330292744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 8117459189826991996954) (lf 132506789388457) (lf 132506789388457)) (lf 3522871)) (node (node (lf 59926403964941) (lf 1080987068756918336) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948553) (lf 108861046964236) (lf 16174948553) (lf 16174948553)) (node (lf 111830139851395718072385586) (lf 7305793462074738245692) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p24382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7c6a547438fea1d0a3b8c7711ec2330409a81451b062e9c08a8e08974f02ac5d34f6f8eca0922704c3bf1c1216b40558bc69c130d6c7044d8386b6330409a8f611b06047408a8c169b070f041df8f6f182e3cc46c14f6f87820efc7b685ad18d633760498cdd0e453db61e083bd0fca3c1c409873b02023dae1608c369ebf20543e24f4d858237623b8ccc107c60f847b083bf0ee234162d68d4e8ee3051409a87e70fd620543fa87410eca1e341ad8249049606ac0e281bf0ee20454682477182c20bfc18080e3049e0cf42fd880f0ebe08bc1608d048bf71dec3b882750bf6098a704c7e719bb20543a08cdb89c2058a660c3e307c23d841ef83bf1e9a382466d8cd919ae33746608f630b5a33543f587f50f8e0ef47af4e099c1234b272dc655089138261ef8e5b1c121f9c40a8f678f6a3d3e27083fc9cb73d847a683bf077a3d9c6a785ad0fd61fd43e38e5b1ebe394272dcf611cb63d3c7a04f5f89b63d7a7a7cf61077e12f46a785ad0fce20547a74e5b87c20efc1de8e5b1c9e16b426d81211ed31fac756848a9ecf3d841eb83f106b63d7440a8765049208747b2c0a900a602ea7aec3bf0fce16b47ae4f638d7613a425b4f619bbe38340fc8dc29bbf081c0fa8dde9ebf04842454f4d877e353c2d687e7102a36c63da84de8f1f00a47a641199c1a31ac7ae88150eca0924125821d037602a4010801b0046014c5e38029037e02446d887290fa21e3c7af8111023204246c14f5f8602097410d819e89bf137c1fe4f5d98d60f043918f5b823a024a7acc72b0f221eec1fe4f57812e2612704c3bf1caa382410385ac9eab00a40484f5387fa092c7a8ce790f713d3e3da83fc9e9b0efc79a4f4b8caa194425d4f498caa19442594f478506185c2ac4f45805a145c0e1879d8f3a0df232fc65f0c353d0e01480689c37314c70d820d01261c84409873b02020b046e44f418d7612da79fc03901053cf602c83a507393cee0e08eba9e7321c42308a389e6f06dc11b4f078fca1fb440987d10e761ca47834f359e5a0242799c68d041a048c798c5ad1d1e024a797c25b04b2009a796ce8f0b593cae3e887ed0b593ae601481c91d710e8e2a783a3073939e63e8876889ab132426a84c709a639e226ac4c91cca12fc73544c98992137c26a8e5c9e5306b42a14f2789b60ff2792c7d10fd93c8e01e838a9e430adc0794f1f81b2111a766c651069e3b32363c6510d8d3c7615c81e09e370954156826e859f095c16747b18f620f1278cc7970f693c5e01880911e2b0fd4789c72b0f221eea167c34d059d199e32786668cd7202438d45838c9e0ad42c1866a9dc7193c33548219dc62082788c8150fcd3a7e3278e9e9e1f0d24377836c9e1b034c07742c9849e0b22411c82310413c2e32782b90cc93c26144836c9e0f023c00280fe8f2f20543cb4f059d8a0df2781c3711dfb00c477e808e9e03105c2244eff86e2024477ec37b1df71cac3c8879e9df31e9440487309def1f3440987b29deb203c3b8478390461e0a779c35104693bc615581e09ddf2ff40898d029d97193c15c8eca9ddb193c2c086649dd7193c7654ee9868e0db2773c3530bad1dd61a483668e271c4c3ba4261849a0982361c6510cee1b0a772c25506360aa431d826e9dc7208c40547538ff61d4a770c2570cf60b4a76fc255055209ba76ececf10193b6e3918ed9902a1d0276bc6110d493406680811b1a613b5631d86a69da70d241b64d8f9b1e044c63f47df8ff61f7a3fec64f0c6a0abc33247158e2a1ff42ff4ed189fa156a767c81b0edd3b3633d86c68eef1c543bb82748fb3208c3ec455d836e173c2ae4ecb8c5e1992764c2570ca219ec30d426d84aa09b2138c25504e10b1e338824f058d1b160ff85990b5908ee33b86c4847308e4143823a8d5b0adc3564ec790ae116c42646ad81ae03c20dcc16f037109ae12a826a8d531ab430186a89d83195406b8417088d2986327863110fd250e12b82ce9283193c530453b8c9e3b0229bc653036a14042ac436f8c06184c21740f58a6e181429d40ed81ea09f4076436b86de09e41b5493d928624f4369894094c30ae431986688fc7282452f86d114c11e763ce856b0e231c443f14ec58fd22206404879888671d7c407877a885b193c15c866a885710b4303843283c7180c309842a83bf077c13d81e290ff0ae4334444f90fe21e4440844f11093b0e15d866a9d830aec334487f90e621fc228887490e7115422d88729d7f18c43314ebd81b612c41aa84470c261b1a75dc02f04023ae60488eb7848e3ad639188150ec907a604581e88eaf204c3ab4eb386e21444016837c8e1f0244392870f0f320df2758c5110b553abe3938ead8fea1f1a755c3710a3a00cc1be475b8e221d6a754c79d0e9b1f443a64ea7902a1d62752c22b013d3a4674887588e9700bc3a58091810a0242751c04700d13a862cd822503d13a7e3178666813f021c04f4e9d85660db274dc81b0ffd1e8640987a09d3316642d54e978eae204c3904e95809a027a396c8130e593a4e409873a9d2320543974e8f8fda1f44394474b83021c94404874a9d1b144c2d54e8b8ca606cc1484493862a124c0994197830e065c0134081856e035c22480f100b202041ce4e89856603ca743c6510ba606dc2af4a5d94ba15944ae4e8581ae111a2a1c4f90a8506460c28191004d) (q (ReplayFast.packedGroup 6 0xf746ad4b5d9af626025acc3e907ba0efc5ae8b5917ce339467482090d0e3cb46604b5d87ca0f741df8c731cd639a410486871e5a2e9a5acc3e707d20f741ad8a9d16af2d5c5ac8c77040a330439487d10ed2092410e8f65026a05141508d88953b0d6c1f383e907ba0efc1038e09026a05145ae86870b5a1f943f387eb0fda204c40a87f50fa21cec3b2878d0e5233041258249153a306408a843383560f9c1f483c1077a0bfc180824f052e0cf407f82c1017e10ca5aecc7b16be2d741508d8c9c13081c1ad83e707ba0efc7b284b7043a382434385ad0fce20547b74e0986d63dd47394d878782024a3ccc11907ba1e646ac42a1822a0d6c1e083bd040a330439487210e461f4440988150ed21cec3a08249049603fc080816103560cf405f82c1054210ce13a8433045d1e6608c83e907ba1e6464f83e507ba35541df82070b5a1fac3fa878d07ce0f746ad8f63028a38241ad8d869c1304546834d8785fe341c1608d1e9af7025c4764ba787ca0f746608c728fd33304600479987ae046433f820707ce0fa41f283dd07820f3c3cc8ce117ce339c66286bb023a024c704872919c61f442f287691c191e661e7867f040e0f941ee83c107761e646398e2100620d6c08e80910e521c8c3e888150ed21d04124821d1eca04d40b0816308ba3bf23ccc3cf040e0f9c1ee83c1077e0ef41dd8ba718f231547b18f4d026a05142f28c1918ea04542888eb10fca1fa440988090e761e6407f800506f92e9e1e783e707ba3e1435d8f631e9a12cc09a81450bca10d410383dd07820efc1de83bb1b0e35ec711835b023a33045d387290e561c842d587d10f22204c3b487a90e76092c07f8565001a0e526c3c20707820efc1de803101221ca439087d110261fb439d8eb11b0e047408082c11bcd3d3635d8f4c9f0b081c1e083bd06b6047466087290e421f4440987690e76092410e8f65026a05146c581011f070b046f54f81806214443874f7f89ae12227bec3610816101c4f94f7b83923de6074806a9eef0ef421283fd09123d7c3da4119823234b27b8c7e7102a1ed27a6c7050dfe0ad41b28149096d38363828e0d0bb135f610e82488ee300c47ac80908e370724036411982321dc46be8d4e80db0d6c074824b0ece202438d806b80da00040354f05828a04ba781c4251e053a2674482b31e030a241b24e459d6214447824e1b8e4e1d0c0b34e0987820efc0188eb11d1e02526bcc7050dfe0ad41b2477187921dc266cc7970e8131ae12b82d08ee31dc46a34bc785760a423b8c11907c631ac66c8771015635f47268bc706b6136c09080e91af23c9a6bec68d1a9135e60b387bb19bb1e443a34c6b87ae1dc23c7c6551e011dc608c878f0ee2390c3468e3c8ee304643c78c6b1c120f041de83e306b6047466087290e421c8c3e88813102a1da439d87410492087466c87711eca04d40a28cdb09b635fc7a6810099b333643468cd498d731ac3468c6499b70d6c0b14c178036008c10d81a28ee338241ef877118cd1e3e70480b701761e3c60b8c630ee304743b84c179c120f7c633811d19b51e3e05b83cf1c1204641e083bf0f1e305c7218c631c261a1c7b88e450126391c39486bb1ec61f4405387ed0bb23ac42f28e40982f02dc3c780bb00a638241e08d7d07c202dc3c78d79079e382408c86871c8a386c09a80a7028a305c1ad8e09077e337270dc78f1c123d8c1ad8d8186d6086c45c4d799c1204446bc8771816e02ec02983c119b6318c71f809306b61ca439187d1102a1da43a08249043a02a409a877099b7014c1e083df19b6319a6bcc111016e02ec0298e09078235e47218d7d98d6336e1ad8cdb012535e608880b701760f3c70481190d0e3dc47228d791c8e3d8c09a80a7028a35f460b8e1a9af30464343848f0222014c1e78e09077e3ddc09a80a7028a305c1ad8cdd99ba1aec70d85d91af217947588d8099bb0f0466e8c6e9c370efc1e083bd0d76386c2ec8eb10bca31a4049872110261cec08082c11bb93dde7048f63096e02a41ad836b1eeb17447b9c21b13013dc61e083e118c6024c1ad87290fa21da412482251bad391605b80bb00a63914636835b1982336e39487230fa220543b487410492087466d80a8823304646964f6d8d8212da7b5c5e91ec31aec2ec4ddf8bd2341610d88c28233377c1ad8119193a34741df82231a093d7633c82d09eb7135c2454d0584921d9440a87e71a093cc615983649e57130c2454f078eae1f92706c21d06ae092260bc3c10fda3db43e88c170e52024a5c0c67b05a11dc62658162823304643b880ad1a8d046608c8d2d0f1f04745ff411987820efc08c8e0d1892082479841198ee20efc704835b023204d43c78c6318d616b43f388150e82058407480af17011e3e704835b0ee20f041df80930e521c8c3e888150fda1d042d681611c8603a40578bc6823338241ad83bf1eba1e3c40a87650492087405480210232305c635810f0b5a0afc3f582ff0fea1e3208cce091eba20543b28249043a02a402983c1077e024c08c87291e562f1a704c207040a31aa3c7c3c1077e3d7440a876506b6092410e80a900a61e3c5c08f31178d1e3e1df811918d616b43f587f50f1a3dac17f41198f1e04626c1c7910e551dc63b883e31939336e09a8cda99830f047ad47718ee234b25d3c3c1077a044c78347718ee2) (ReplayFast.packedGroup 6 0x2bc3a344e7840e0d6c1df87ed0ed216b434384e68e8f0f946448bd7040a361c02380290df71c8c40a871905a1139e5ec87471d01112601482d181d2019a150c06d02320f9c1f482a10ed6139c37d82d1015a1e2a168c1110eb21dbc0a28f4b0212042c010825b018e030c0548449046612ec35f82d08ed70f2437d876b0f170484650476f823a04845f4476b82221c6c0568759823a04540908c1a8e370514084810b096e3db412d8b808df71bec056812119e11bee08e812119050bfe1df83bd0d1a0bfa150c06d079a1bec036811907d20a8439d871b17de33bc1028d8706b61ca439587d10f221da43e58249043a1d047b58cfc8e830ef434484dd89ba122a38dc73b05421bec1ad871b00da1d040a2812f1bbe36023a0c74106d61d642058f728e3707d41028c4085431bec036811907ce0fa4103835b0e761c6c150876b023201b437d873b0e360d6c10384eb0bd21aec7b984b3068e0d9432a80db08920ad430386130d561bfa150c13506b6081c0a2812f1bbe0dac35488ef0d0e1a345b78c8516d60a846c9471b86b6081c1f4871b0ede13ac3b5c36b0d521dac39f476f896e1aec1b586a90ed61014505476b8d0e1a34679471b86b602bc3ac84eb06d61aa41ad82071ee61cfc2f386870d1a39ec38d8bd48eb33d041b58401080a27ca3a0c4eb1e811cfe10d89848df701b408c83e70df61cec6b983e907ce1cfc1df83bd040e02b43a08cf08e7f04d439f8b7519f632445bb81450eb11cfe09a83c1077e1dac0a2873f17e11dae10383bf0ed61a342d687ed0fa21ca46c38c0a8ed72da45b28c83054236423afc27b046d1d661508d968df701b408c83e707d20efc1de873b0df602b467d8cf1040e1d0634685ad0e821faa3a3c1c904951d161ad82488df71cec08c83e707d20f041df86fb17e233ec39fcf3319e11bee39d806d02320f9c37d8e7d19220f9c1e083c71e0638ea37dc73b00da04641f3873f040e0efc1de85ad0df61fac64187418fea1f1c7ad473f840e02bc1f383c1077e1a346418bd306b6024c39487d10fda1da42d582490496141410e81bb037e02a460b8dbc8e770f2403646fb877e16b43f687d10e52361a2fdc57d034912f640787dc891f048c6a9448d8f221daa219c01b0fd10e5620b861a860303a40b242ff9ed216b2036c11907ba01b469742638ffe17fa036c11907ca0f746aa8799091e04641f483dd04c63984672812106b638240368135028a362417f8d7b07820ef43c542ff82320f7413183e919ca123c3cc806d028a362409a8e0906b63984090867f0d1239c46bd83dd07ce39bc1f48ce507820ef408080ab0e762f3440982ff0e7e07240b18e6d097a17947a6406d87ba0fa46728e0906b6398409080ab179a01b41b586a91ce21a247ab88ee80db011c1ad83dd07ce39bc1dd86bb096e12ec25e843501d2059c03687450e8e07243e887911cda1da43d485e504920e5410e853d0bb50bfe1ee83c1077e0ef41258765102a1cf43ac8103002607b46f442638f32123c08c83e907ba327c37d83dd028a098c14bc11502423612131c6fb028a04d41ad820707ba0efc1de8b5f16ae16b43f287e70fd6204c40a87f50e761d043b2878d0f8e0bfc5a7848d06b60c0431682ff07ce0fa41ee824904960584055826314e610cc5d44263852e0cf40d5824d01c606fc13185fb0ede203c40d875f0ef208bc13a82c115fd2d5e1ad820707820ef433f86870d1a39946c28b4f02021cec40987630e7e2d5c72f85e51e9a12f40b14b57849607240558bc88df7081c1f383e907ba0efc1de8a9d0df6337c673868d0b5a1fac3fa87c7091612f426e8f4119d12a760908d528df70d6c10383bf16ae33841ee83e701562d5c6c5835b040e0efc1dd86870d1a2a747328bc9097a1aec02384bb01d201b421a8167037607243a087471cbe20543c885e50fce1ea45ae85ab072a1bec282853d0b11362e1ad8207077e398c3468ce18b5a1f9c3f588150fea1d943c6824905fe330610e82bf174f02a4010810e96af0d6c10383e707ba0efc1de8ba716ae0f741f38ba7025a02ac1ad82070d0e1a347328bc901d201b40e48e5f0bca2d747448842953b02ac1ee868d17921a1c732867f15392e9e1ad8207077e398c6c5868d0b5a1fac3fa878d1f060bfa5abc5ad0fd61fd43c687c705fe2d3c24584dd16ae12f47a04b579b1a0b046f64b4f9b0a0b046f14b4b8046068a54ec20707ba3d342f2871b1cbd1fa6011819e8f33123c08c83e507ba0f041df87991cba31cc7998e688f33123c08c83e907ba0f041df879917ce337c7998ce48f3304641ee83e906b60f9c5ab811907ba123c1f483e7077e081c3cc8135028a2a7434685ad0fda1f4439487e8953b2d3c5a58c71054236123ccc11907ba123c1038ba706b6086c3cc8a9d06d61aa44c286870d1a399254ec13311721bf4461479987ba0f9c3cc8f4115392e9e08e812118e11e661e083bf1cc63ccc63c448f82321e641eb80b7097a0f741ad848f18ee081408e8e0d1981123e1ee84bd174e13a41ad8207091d306608a8c18891f0dac247811d1801123e10d848f11712e9e1f483e507ba31cc7348ce1041204741ad8ba71c1b1ca439187d1102a1da43a0824902c62d6610e81351ec91e6608c879916b138260fa8de88f170bfc0808e930f1535ee1608de896b30f5c5ac4b5f87ce))) (q (ReplayFast.packedGroup 6 0x10f420e418d831a009a6f6c2c91bd31e242ff4ddf8b3607a26e3c05b00ba0a42439c3e710e51e360a1878c8ff70dcc3fd4d97804606922b7c5d90ade17726c9c59903fe07b474b80929b1b12ec25a8d8b8d7613da39fc73f0f8d3626220841c9b0f018c1484d8587da04fc04e4d81869a31aa6bdc34d0f21070e0e18ea2858b33f404742c385860b143e24d0584020242672c63519c933ee67d86f88ff710943fd4d018062080428b809119fb3bec1be4cfb8e5e1c8c0484cf78726087429e85d699e739e41234cef88720e42674c5df10353396157866699c300940d14c8d855e09ba644c3931df21be2628c34b0f21313e34d861a90071ca4390875b0e5a200a626c00f013d30ce017816b012a3a5c32c4c1b84461be260cc6e30d4d09d63ef827496df0fbc5b74c178c823c6a609c44301bd2ee62348bb897e3360c0474bd98a2e0df23e7c7a107251e9e25287cf0f4d2f5e00381e8979b1aec2594bc98e5e0272051c0a31d2207a25ddc16b03d12ee625f8488976f01640134bb58d0a16b25d4cec107352e061118b770e5e027a5bbcea7010e166411183c5002e07a238bc7170f420e425bac1e90eba1ec25b7c0411d49148e0b8852296d7098c3ed4b6980be08740544b6580622d7e212837a96bb05bc0134b578b5a0f0c2454b4f875e0e2a00ace9308de03fc00a873890e714fc1c948298872201240dc54f0bad152e1048f548a47148c2a585029033017c054481580fa0e6a1a7c67b069e31aa409c22b0df1203e006809c9013164c11585c8900f153c1ce43a380be0e8a402c04d0721200e04f800f03d120063ed87c30d211e761b8879c8ff7021477e47f589a63dda040c41701011fc61ee83f68faf021478147d586e23e023e9c64b1e511f46230887283cf022c0f341ed811607b22a1c64b0a85151632585448a8f192c2a345498c9615221bdc37106f507be04581ee83d7022c0f5465981163a821bfc37106fd0de61b8837886fb0dc41be46478c8e196235bc6490d6d1ace32486b28d6b192435a40fd811203f2081c089020504060448100871f0dcc1c7439386e60e4a3c9c563146503fe04480fe8143021c050425f849a097a051c08701450276043809c87230dcc1c8408f810a023a049c0850125025604280948f23095c7ae47898f261e223b0c7930ec11d563c987548efb203c3be4737901e1cda3aec7910eb91d3e3c8874e8e6b1e4439a43c5902a0f1200cc81500311d2640a874888f31f4c23c47cd8ff61f5a131c81b04c5030640d80c08f87206c40c47c190361f523c2c81b0f090a9e3e882a68f7f1f4441447bd8fea1f02067c809019d1ebe40487be8f4b20243d244159026105239cc8130e711c2e409870a8f5b204c3f847ab90261f322ffc8070bfd1e0640285fe8efb20042ff477b900617fa23cc7c308f110563de8414878b1eb41e247798f5e0f1239cc7ab07890a9e3c082a684eb1df413a47378ef609d2386c77904e9033e39c80ce81831cdc06040198e1a0062385c70b00311be61f480871d29160e37c858295ff106c78f423b8ca208ea539c2b91dd91576329855c94c3194c76849658ca23af24b1c64f1d85255e3278ebe90ff193c43f42d384ae0b4a334c64f0cd1199632786648cc7193c33146c98ca21b22064c25b019109be12a826e8ab7194c2ad455f8ca6157a2acc6530ab105ce12c81728fff195474244458caa1112226c6550899111e32a844688971954225460f8c1e3d1a3fbc58114c11f3e3fa87ce8e331e5c38c47a388720f141c887ad102a1e8a3f6c7d10fed1fae35885c880af015402b82908fcf164c2e447dd9d8a16aa38fc7910e3d1cae39587910f760fda3e4c68d0915059e07484d702cd1f1e02382d08f8b09d42ff8e9b0ef106a61f28d4683430754148401f8352007c0d0478d82820a42387c0310e1d1dfe0ec82908edf047460c473d84ea1e4c3bf473b902a1cf238dc2b106c90f0676c87c4854316442c784fd0abd046601b81d7035101b608c83e90542326415081190ede01b41e08111054204641f380ad0e761e343cc84030e351e666808c13022e312a3c6cc4f023e383a1e0c2a102320f941e08d328f170724035476f87ca34ca39fc7190e47205439143c180da02b41e046fb86c234d2224c2090f150f0639d82a100da046422483c1189631343b786fb06d61aa462883610d0a1cfa37dc4eb0df50f0608c806d05421cec1e0478b83ee371a37dcddf1e0a3d021e0c0af07821e2c37d8bb68f1711241e0820901261c8c40a8719077e1ca43e887ed0b5a19fc05783c7080610042028f4d06d61e34018878b17761a145da478b808e1e2a3c6ce010d0a38123c5ca1d13e6057c033444987ce384462782091b0e1c8c40a8719089202bc5dc4449808e112237dc04700521bec047476f83f230ca3b4c7c70fea1e6a3a3c68d0b591d0601481c901223ad412544e792c6255c369896485ff3ad412442a182320fa41f282a10e76139c6758cf7040e048417f44e78e760a84036811907ca139c08e8121015a31f2273c06d015a0464150806d0e8e081c08c83e507ce0a8439d806d0ed20d6c057874106d63dcc2f384e68e83081c08c83e507ce0a8439d806d0ed217a4682873b0265139e27387d10e521f246c38c7d0e8232323b5c6bd0466176217fc4d705fd1da61e083bf1cee3a0c7998c8a8e8f) (q (ReplayFast.packedGroup 6 0x40360d6900789f21512801c05f0aaa0e72751c02d0f6a1ecc3db87970f4219ac751837ca0030f841fc480587d220127f5c1f701213f5641386b69e8b3bfc7f54cf7809a1cb43d08cf7013d3c7e0d1801f02e209a430d4ef186b6092a3d4c829009a3c7c3d44d6f88de045c07f47c98242131423487c89adb07e42cc8d1987f23dc42d54bf1805a0dea402c7a10e5a0134402809d086a3f52578cfab0a851616023839287770eec6ad83c90b092bbe10480908f3b1c8c3ce809090b7149c2e04853823e2ee22c2cd650b0a35cc42d8c0b0776356c4298a47884a291a42dc3bb079a356a42ac48b17e21f2a429c3c71a85212e21e8847818e10722c2c3bb0796356a1ddc3bb0b0a302c3cec1f71a5116162c283f10f3a400401684e107fa1ed43cb837b084a0f5c6b2479d87c6400a1ddd00718160eec2c2c3d31a8515ce074806b0cd6151e3db8f4e8777401c60583e3194e0f746a883f107be35b45778af106ee02ac800802d201a0eec07684e101d2212c1fe885510a20e5c1dc87b70b0a12b425588530ac219ac423884510b606b42a382d1038a0d043f080430e790eee80683e3194e401c60583f1015640041ee8d5100be0e841cd83bb0ae603b40748854877714f41f89001005a0eec6b7853703923d143ce8d190a0a00ec0d181a703663bc2806d0070132302a805c69f0b81402608f8eaf9d5e024a803d0091746401c6a184e107fa1ed43918093023e0f3c6b25009805202447b3c7231ecd401e1f18ca709c202ac3b88c0aa00b13843b850038156329a800cb9907c22e8a6b6cd5507c235b26c3c0611b0d3c8603d8f209fff05140874ffd91c223ac16b88d49ff7269c22f89949ff3025c10d4ff78e5a027c1118d269feb017c1cd4f478036365a6c0c3930f4a0fda0b0ce0902c133e60868d81021132c601281a499570fa4402499b933632ac65885111965266e4cd85170a3a33e24cdcccd0a26332a4bcc39d1cb525de17882f705ca276a4b7c96f12e222d416b88b892e325bc16d82e112e125ce2a785d7046a017c22383a092df22dc4b782ed12f118b6316899b0c4e25ca316c62d0c4a25da4bdcf47130a25dc16b897a9e8f3d1c4bc82e312e13d1e16e82ef12dd1d860458f46845f08bc3b087e081ab035406880269fe700b40334ff1806202427f7c7b307ed3fb628e851318b53fae288837c858b00c41624fe9809a3eca7f3c0d9004d3f9632986510bb93f8e320827093db0f8c05042fb85f60b844f64fe1898e0fee1ef83fa9fbf0f8c1fb4eff9e320fda768cf1906f1291e10487d0948718847684a3f8e26207a48ac567122928f63c188168fa300c477f44578ca619442ea444f889e1f4451e845708a6290a51eca3f08ba291a3e8c45f0fa2116451e4fdd80ae020a7edc94b144e15a45194fd98b260f8439c44a9826a10d42544fd7841216b27eac13509693f4e08d846f01fd3abe75784889fa31ed41fb4fcf88d20f7c1e24f0581163c127e6c46f022e3a6a7e5c04d07253f26089820901253f1e0188fa28ed30dec3b484889f8b1ca43998091000202727e1c59903d93f0602383909f7f134c21283f51f7b3c641bd4fbb835a15940e545598b9e06dc2ac45818b0207727dcc2bb01e53ede00d8023034d3a3e11281ea945f0eac02c880692831fdc4a0838a945300bc2898e8e8e1f0dc438746758cea0b2235ac66d0d690a76312829d05de0982512c3271e35252631d8f1a928f28944a689490ac6251a512ca290ad2159c5124a29945e159451443f387be0fcc77b84a29f6b0efc3db83f69f670f8c1fb8f99013d3ec633b86c69e5711a47954faf87c20fda3a5c5130e9521ce4398fad8f4a1fc27c5c11f1f163e527d5c16d035e07a23a9c7530ee53ea62748bcc9f4f3c4c7ca4fa580523e8e08f808e9f430f7427087c71f1a0fd276ccea70e4616640ff8091000e3b640864f9f9d4e1c8c042859903fe0f14049809101f6001c0f64f9d8c9e16227cdc7b507e93e6639a87ba9f2f1ce43d94f9383f63e4a7cac4db07e93e4e2cc85130b5606043a7c74f0fdd3e463d983f29f1f00ac0e187f11f1b1c7c3dd4ea39d460e4a0c0c16b03011e963d287b69f173c4c0474f898b563dc43f84f879e4a3e163dc83f69d1f16ac74780909f071fc47c0cf1301213dfe23783c49d4715947514f7782a209227bac72d0ec53dce111872d0eae3a947b6c00f1df53dae15680ee9c8b0dc47224f69805a2d7a7aec00f00d13d6e10e81ea9eaf0874704477984061de274ac43909491de62c987791d293aa675481809cf707e473d4f4d8e3e01a27a3c59903f216ac3bccf250ef13d06019851d06fd3cce2378e9a9e5b166439c4f29809a0fa404e4f1f8e6a3612782c59907893c0e35d85d49dfb08ac0504efb8b3207e40f44eed8b3207a276cc2bf03d935ee0868d7b02113a961f78ea49da30a643234ec3845a1be275fc28d046d3af620b842e9d432ee46c287350f952f260448373009a04dc00c8bc89d3710947bf4e97836a14040b94e958a3a3a0a744c439133d3a1606d844a9d07164c2d5477f81de020a0e8c1d10efd3a0631b85349cf716647584e7387d61ce2738c41d0c3539be1a58c6a9c7708cc05483550bb91fee08f87fa9c4708c411982909c43051c708c1490521383e20d8e5a8e2f1f1c02383e508721c5a706c43f0839382609a80a89c0b) (ReplayFast.packedGroup 6 0x16b428284e101f6086c0d181691f862fec1748cda81f70f741fb87b51e223a64282859901161ecc1b880fb034a095413281b917ea11d47108c0481f70f741fb87b509c23c442cc81f90b5a0dc404583c51d32142c28c87bb19ba3a9c01281691f86093c15f82d50cde04d453e90d117ea11dc23780fb0e2a058c40b83610f3143460a2810d180a04a47e78c028e8b081c3a2440d881a2ffa3e7c7b300021f3a77fceab07ba3bfa867cc07219e1fc43da8f111cf62fe2867cc07081a3d3c3da8f111cf630da866c6af0fcd3c1e24e8390881b02ac2064c2d8b3207ec5dd47dd8a2216640fc8f07000e1f72206c40d00a630b46178547191e28bc1d58c91073a0f847d7853d0f131ee43f687888a8f00cc28b854706f930b62068053185a28bc1d5839d0a7a3d3c3da87b90f2e1fb47558c3107c21a1c6104c2d881a30b428890cd1e9e1ed47888e9918414336288803304063d141df87dc985b30b47daceab0066147410188811f6a1f72863cf4f0f6a1e5c854ceab17ed1036055840c9e0f39ec7838efa8a8f22042a3434b869608da206c40d181142562778a1c8f133104343c59b2151103620687b91e9d103601b80531e4a431c84a83ab03ae020c2068bf90736035c1ce85530b3207e474c85ad0a0a19fc077827905760acc11b8591103217d425684b10e051036029909507560e6c01b81d70106035c863875b1e4a111c2068bf907362bfc013816906e2022c2cc81f91d3219640f685ad0a32142c55b8ab5191619c413185ff09c20f7c7f088250f121ecc3d584750d0d432e1248b69826a2da2864c025033d425684a8bf8a18f2fe4517909482930524862c233103142567928e7b180d1a1e0fc859907362bfc01381691df607b410e8221212a0b2434386b4a1873c9474c4fbb95fe009a74cc1f91d31208e2c987ed1cf23c940fc82251d0616b42e485c7048e092481a86b710463eea2a8c46f0aa1430611285c88aa3045c24441b98f1a15440dc50bf8466052405450bd8ec230e23bcc3710ef142ee1b084d102c506e63c680a7037142e6044846f1f2a42de7ec87b28343073c0d040159f2a00543d950b58186043a859c551037142c67888764a15f0d6c16089c0a15b083c84050ab8a3a080c2d550a9844a171a3e4c36104950f0609084c50f920f0466d50a7806e0862852c7ad0fc9428e02980371e5d0676089811f1a1106360ce818c99c3007467050a184aa09640d34ba7828a2e9a84fc6530caa017c1d0509d87c20f7c73b509b80623e067c083f6a13305ac5e450978ca60e826efc16b1bbd425602f839b09522062849c0471d45424683a8fe088eb0f7c23a87389ce711a42cd8e72a11f096c12b810ca11b0f841dd5089a1121762845c4250fa1422635784a6a10f0dec842cf1907f93f1e1ef8fbe8feb3f1c08f87230f6a1fd47ca50838f6a0fea31dc63b04dd4206132801ea0ff195406d8290820b0cb408283349f3b194c7ce507d8f5a1eca3f5c3eb0fd541ee83a87f09d530df478c83fa979300cc7544b7787d22f224bbc1f916ed005604480148f530fa43d4497192ee25c280bc3dd1f2928a61058a28986707dc6194edd805a0b42040c6550101304e14c8edc90530fa4414441580662f62030c0611825030612980c086eb0dd420a500d806e405a35bc33b0d6d3f2e1f48fca9f731594806467581ae3ee219fc33f0ce91f4e2b287d28fbb1f741be507982920d4c0544fe3855a3f8a512c63b14491e3e06b878e95ff195457f4a738c6229ca83bc3f720eb3c641be507386c20922838cf191f5d41be23484a49dcf3b9c2ea506d87c63efa791c52b1e453fce0238ff28b0b0f742c2506b899610e41f284a4a0d31814318855f0b153c4e7ca8f132071419e0188fbe9edb1ecc39687b51d4e088c7b69014a0cb047c3eb506388e2418638a88170d21417e10487d49e9b07247a68eb2a0bb1c5440b505b802201a2015c02b037e3e3282cc37308d20f9439c50578d5e175282ac0470e421e846774ea99d520df2829c3e31f293d367a6879ea0a3105c222504b88d239ca189c31318a13b768258edd14852d760318b5c99df0f94677504f81ae03ba3ccc6710d211d663ac87988c3f187c2b4904d8546191a825c62104bd09b631d826c8cc718bc33150498ce20b2235bc6d10cda1ada823c32f208b0d2c169463f86961762138c7571d2607ac0f383c30026040a0cac2ab0c7e06541385043874e201a157c635055d1cde024804b0e6d0abe157866899ef0fa467b50419ee216b2411c8230ea140fe0ff80948eeb0ad437587749d6b092c75a8092a07b06cc0ee503b863a0daa74ac4691d2940e608f8092a06f00dc13281d3033d40d6123829b049140ce0b586589a0b00bc682503184ca07540cf4fef8e5a3fba7bacf75048d40be1ad812102cd3a3e2cd8e8ea05b0adc0ed502b80561f1a7c6c0471f1940a614681da9f1b3e343f8502782e6009a2e5c05f0f72172c3f683c30b8904ee024813b0139409636b89f49697006c5a54537804614dc1ce41c38056070a3aec5c70eba1fe2811c3a9204301641ce4f8d9f1a01a280fceb701254076155826aa037048466d501980be201a80bc1cd02de067a80ac223013d404e29685250c35172e3dc87b30fda1eac25384a3026a10d405483a1043a14f42e543fb89820fea808c3e107be38da807c0390715)))) (q (q (ReplayFast.packedGroup 6 0x10946a947d782461f5a87bc4cd1e2d08b62cd822ca10b117c462447987560e6a1bed08506f910de21b8478a1eb04fc79450f3857603ba878c3490bb1193e329864f0b1d08b6018822ca1df047c5cd50ed821a031c30d4edb9db6023a859c05d2165437686d87ed0f723eba86cc6370d4942ee6c38443074142de28e85111a29419e85b8fae861f0c3c086505d8246359a7dec4251a9127d636689f49c230e5c2274cdb83fe347a626c3dd20cd08b61f7822d1007200c0484ae78b32347a436c0910e521c843ad872d189a3bb23a8c67316d51c3e7de83f68c931e441a787048b8b0f7c2608f16843f087c31b859089bb10946f1421f8b22163c27e853882c3047c07240eb822604e485d40e58d0a1372067c86f081621b205fc6490c961712036c0eb00da023405d406da1b203ac018806d019e02fc6db8cfd1a09033e86c8d5921b201b428e8d1080db03ac87682090e1e03ac86c806d21da00c457787290eb639e4792850b0a3208243e884250846356c68f8ae115ca0894362874501c901b607590ed041201b438740bf84121c3a036d0ed01d6144401b805321b2355c51781d71a3e00c4577872511022b945708d4704121f4439387430e421e843948e791e4a142c28885c30d8a02fc697806d02c21a0c2298750817f00c4577872511022b9457082090fa2108c21287210f561e84394875b1cf2142c28c85110b860b54072821d015204d405f80cf21b903962cc907320ba07aa05fc03115de1c944408ae515c208243e884230e421eac3d087290eb6142c28c85110a0a170c09a80bf1aaa033e1f28cda817f04d45738ae515c62b841048145028e341c708829304ca06940b48eed1b26087c161804f017e039421d80cea1db43646ac4161823a0d6c0b08744a1d71ed47f050d981d600c486c8f6715dd43a61ef84c71e2d439e0e98e8aa1b303ac7a787b50e464362872c1f71a4d436601890d8a1c7164c75850e18f1a206286fc171004d43760898d55028a341a488c56912213ade75b8aeea1b70f847ae505d8f3219c482e50d99fd6349a86bc20103ee3682865c2bf0cfe0cba84cc5d10ba616227aec5930b8d3cb621a813520dd1e967f087a519dd3a6e28887609ce708942cd816b16e92f2628b81f321312a760458f2c8e3f1a14559465f8b32310a2d1c2910342197c2c441b99e0a11fc5594167884a134c1b88fe10f6a1e5c2d1837b00063f3a0b2c5051d322fe2075c0eb02ca06e46ac8b990e3e03b468880e906ee0f5c2158bc90f361d0c7398d2f06b62a740b34e73841e354c2128d1f03f221320b3c1671aa52f267b48d528f3f164c1f387388f03164c1f383c48e3f00b4755851d040606fc3cf8bc90e3e3d72364c3490d9105960758165037111e623c87809c1300b47a24e059d360ef47df4b578aae0e823e2c3dd1f7d0b46702861a8583081c778416585821f147a783d70f6a1e5c0b28f691a41059601687b70cd61ed475380e905a201ac0078efb043a09040b24abd8bca13da55cc6610b112ace2cc81f90b59058610e81609563022c739447786b611da555c1bb03490b063e283d71e9e1ed43cb82c0953f432c80d42c19ed2358a08ac2c1022a23720b2c7bb19ba1edc33580e909c20b440b2803f1c112a662a783a0951b081c3468a818b2616b23e2cf4f17421f145c983df07ba0ef43da87971d4e3d7c1eb8a8106f6001c77d821d17362e5c5ce84db0912206408b8145171d2a062128b9a8f8b1f14003800315022e4a543c2070d1a04845ab45a387861e5c7af83790b46121a540c7b51d4e0dc42cc81f91df63f0c1e2821d057e0f5c5cd8fcf08de2e745d38b8e94cb1afc33e47c597261ed404583710b320f143cb837b1e2207e42d6847f07ae2e6a23bc22503ea092223ac2630fb61f4a0dcc0eb017503ee0168fa081d703ec07580ab153d03ae05580fb213e01945598a9907ba0fdc3da87b90f661e840758ab9151a1e5c7558f1106e2089473d847481d7427c54c83dd07ee1ed43cb8eab0f661eac3d087b91cf23a9c7888a650c8a014c03285c3151a39ec74c81b901d6142c10e8aab015204d466d40eb8b86427c54c83dd07ee1ed43cb8eab150e1eec66e87b30f421ee473c8ea71e22299432786450ca6014c0328371011616640fc8e7b1d3206e439c85ad1562141428c850b043a088410f866f03ae162405485e5026a051455e8a81219e11dc07280eb0f8903ee05580fa9c23388c05490b31c2103ee07d8c00a17b11a485e50d58646069275fc2891d7d434e1778c12a1a3030c01350cf86c213940b250c784aa09640d2426b831e0aac191826a81f702ac07d506b80663efa29fc53f0d0d3c661fb8f079ea2091a66dd06b087211cc3a848238fe23c6420a4817851a09ec07740fb81f630223a8c38f07220004028837d06f6150c314842316d51c361d880828b93074c0e68290881b087c110870c81f7431c1b88065219e158420683dd02ea0fdc3da87b90f661e8407d821d17f211d63f68e791d4e3c4404585991df606e41e2800f10463c1c2e441b98b3207e474c8efb048e40d4007816d03960e4c3a887d915e103ee5fc80fb081a01941ee83f70f6a07e43d987a11d4e1ee40ba8c0b0cb2208c0078cee81f703ec5fc40d381a60a4207dc053219e075c85980a9026a10341ee83f70f7633743da8ea71e2200dc2cc81f91d32) (q (ReplayFast.packedGroup 6 0x2da038c06f07e202dc03a87230f6a08dc0388077211a0fe42728b1f044a2de203bc28104ee0db403a87230f6a1ca43ad8e79046e049c07c825704aa41cc58f8b7907c2377c14e8b110d460844196407180ea1c8c3da87291cf208dc09380f900de0fc412b82550d3e01c42f5860f0fe201e4124824706ae0cb4108853300be3cbc1ce8077017501e61ea80750e461ed411b8f2702bd01d608c812701f2024c68281010222044c892913304222bd2038c1270d3e08dc08c807101f2168403783f10e521c9c3918e790eb63ab43da8fe105c201d41ea815f1f2a0f841ee807916922cdc02f91110175057e5b38225163101d6365825704aa09241ab80bb065e014c0888f2f034e01d4274885f02be2752170cb71163608946ef896d04222c2a11bc071024e01bc1f882e10bc216ec7b28237224a051408087230f6a3f847938b608b770fc403780b68863026c05b42e188620a0413b836d04ae095409386a3065e044457980f902320b84049443182021c8c3da82e11e4e2db2170c7231b610a761fc8f9509ca2db211bc281050a3d942ec86bb029901e608f80311c0901ce03c8073004d040608c812701f204020d3c2d50c12186412b8255119a26fc4e189d912da02ec05b86270ce20c74029868f138e3cbc888881d00ea3bd442f8431053a274a038c06f14f603e410e81a720e61d94391812700e21a8c080c0931a0a044408082112265069e09380710d461a7c33f80f900de2aec5b684db023e40e439387231d5a1ed424583bd1f2901c61418127050208dc10e806f04ee095c12a80710bbe17841b6832d0422069c5888abb1e762dca0d3c21d01f2069a038c119024e03e412b825500e2024c682811102260ccc108908f15e901c60388127043a03e412b82550e521c8c73c875b0f6a09241238357065a08441ea82e103823c9c58442e1963a2c341708bbb077e3e52299cb4503822c0a038c07107aa14ca0d3c4e520e63d441fe4071850201bc1f88277034e1b2c1b0836d017601c44f941a789b60a0c140823707a203e403785bb16722a440d39039164a1c8c1ee8f9a8b7703e40378a7b09b61dc2299c283050208dc1e8821d01f201bc5518b2d006202443948e7920e62db40d38f83168110863958d0485c30f545b142c1884a15420d3c2830502186414281a6842f10843be412780de049c10b83f104b2428c05b425980de09161f880ba824f049c56d41a78a9e3c0c4b9412787e201bc07c828104ee0d941ad8969017503e607c811980de29ea08ac3bd0ed103e60fb8ad881470844293811880df3e34895806f162a028c0558ac481470f740268fef04ae096c04e912d12cd01be7c680a301f22b5c01a825904aa084c0cf806f1e5d03e61e98f8d014602ac8958035050209dc08a80f906ca069c1418281046a095c5a38acd16460f8c1118f6d215e3e5457e81271681069e12c825507ba44bc5698ac707ee1ed43dc8f111cf23a641608505155504565818b0f21862b0a07cc0350c2e182412c8255041e069c0cf81d70a65028e7c680ab05060a0411a83d31f1a028c122803303e605ac8958925022a088c07c80970b7503e6140827706ca0a1412b8255211e052c07c835b138226f417088c881f3095c5918af9026e2ddc49680f911290456140827703e6028c7c6892506ca2b1c1ad8969012e095c8478115158125a6038897c924b0a0c14082351f1a085455f82230b7701c44b4424583e644ac1418281050a2c940558ac9046a088c89486f90e6639e41228f85042a052c4924245850209dc12a836516420d6c12289bd02fa16ea051cf8d22560f4c89a8b35164a16641ee80a301562b22051c1f302d6088c894804d014544d61f8806d1f6a2d1c8978ad29f1b0fc405c83d91f1944ce140827704ae095419583330d3e0db27c6c3d31f1944c61ad8114a1870f8c7b687f09f1b0fc456ec06d15b93e16092908e95ef3a4461649c587ba430c7c2483b83923e320a7c83b02ae053c475483b90ce054c41d4967a02a027409b8af68b77095c12a8967138227144de80970b760b84477512f84463fa2896c135021d203e40790538f66414a895c035176d203e3968e93101d44a612b825b026a04dc0878afa976f096412d8bb6824f049c847512780a64442477c8ef05c62372892c129211d01c603880771e5d409e04b81328aa7017c7fa839d15fe154c8134fbb80be3fd429b8fba802b045c00a4529801600447ec426784ce14a400f51238e56024a890c1ff0121447e39290838cd63b727e7cfcf21053e4626d8f90a23b0514054511b9e0a2fe288cc145096933060b58c2d19823f0a88bc1450215444e0a281089a3307ec2cc85131a31444601c8f2e8ebb166c3ae8dde8417082c8888c228417082c88949398a2624e2522c4391489445606b844aa22707ec61a511183fe3662887c02f1a1d41c67b88e8295db07ec0c04ae995da2ba41484eaba0e23aaa886cab117f126be2128c02935b0f841ef8c8a927326b449c8567135d442e19a8105025544265dd83bf2135441e08f8d52a20b23ac48586d11219440e881894312dd440e45a810d11721e4417788c68203047c58440fd946628b42b3894a802703f40808013078607b2880c11f1ac535be2128d62861f007c670830e901f04dc4078d6ea1ff10946b050fd860e043a87dc3dd07e934c608f8d30a1f3) (ReplayFast.packedGroup 6 0x2c6602c83ab01052c5621e83a092432c5449086d712112c5636a86df1219203e020880e8fbb088c3ee406380c6155c1ce45e38bc617623aec2250eb90cee11587e50fde3c9419d87ad091a1ee440482490dae40023a3c0d501dd07f62cc81fd0e8d04060fb81011fd52c4e34c861a962313bc27b8b0f8bc23d82371c6e31f61199615a866481a70d440694b0d8c4e0bbc12f4af5864e3b5249ec2b715ea01ec7908175051a304c2b081e08c6b18d464640dd81ba3f9a429c41712f11ec6045859b07ce1ec2408c59307de1ec212bc25704b63ffa3aac0291e69139e49e84e70da21b6c36e8a548e6f101457146738b2616ac3f287ef0e5a360c7528001012106ae30e81ab0d9a1d54408904c8a5308ac1f7885286770f842c987e50f5a02fc3f7848d0e5a08ac4048ea50142092481a833b0a52127c39b86731fa92c2e01b90c68f8313e4290c7db0f8214823b8c04d0ee12c2673c87c8926f0d8449b4adda24e2b72571c06f15c52c0e3b28ea717752c061f18f6d07ed2bde1118af718352bf652786cd14a10e161c2842a95f707e41048c3491e7241c479891895f30d141b642a3854608040fb8d9c94bb0d24375836c944f06744878c028c1b18342174563806e158a395c5990e55259e057806c921f045c5fa45678406159a47bc11f1a7522be03680b6915b259c64082031851159e0fc8c208ac70734454449b9b1e126c08f8c1c8937045c6c7411b9ace046c60642a3985207cc61d41cb8396126c48941cb839622b42b188ae8397159c2b4890e83570a8c0d581ca91e31b643678920913b227447b489b913623c2482c909120a15a445547938f26289a52dc3470299248e3698922924f242448586cd121924560318b569207246c366891c91e71b6448d48a982de068a3b7c76f1a5d228648c8915116112e625c84971a652276454856711e50ffe33e861a87b716bc1c183ff07b51e4e3c98a2c913722a42b488f689434174606449b922e15944594499924e297452d4497892e126448084a11219126624d84991205125e44e889b092e228257ac2b71e4201ec814458185721602307c13f098a11a43074af3806641b2576d06d00022b62574c11f02292b6e3428f2a94b3173c40c4a0da0e23eba4efc02d0e2d276e0168cfd1ea9268e7d2811f1c3504de1f18f6d07f102761f18137013a256e396905292b33a9c78282251257005c77d426d827e26fa0c1c18f04d9045621281151f7d05fe0c1800702fd13fe27f8172925312b47424927924e25642b1895a924f15a42b38a5887332bfc013839901ba112a079c06501e5203e0168f4c8e9f2bb43a78e988d2b0f8c40746939e523e6487d45fd8bb217540db855a85fb00047a242f9a0e2400217bc23301510b26338868f147a0b22155c56902fa16ea136c2ab04d90b9e34985fd0d290b9617282df05f20bdc47242e585ca233c17e89de85cb0b9c17288da924b0be417389da91bb23744cf8929094226aa46ec8dd124e125c49548dd8932126c4d142d985b20bcc17589de8fc724943f188dd14192b666c28f991fc12b5e01c83a500b2020a569c1bf03923452224c20508912496357892491931b544644acd839e42ca404c3ef10112b260f990328a071494281426783aa099a563c031221d2b1606c8e0e8587093c1614ac381162dd22e5c3eb0b952b068638f1e957f07e45c04abb8b9a12ca555c4d71d5d1e9e1ee87a710252a8e02686bb0bb2175410e853d19112a462c983eb0b8d1e7e1b9879e94f700c47c14a71874a01640eb852b1e7e298e5d4900e86fb00cc28b837c940707242b9450382e2155428149d9837e15ca4e9c22b1f6514d630a8534938f3b9c11a49c38b263f5a4e0c6150c0a10ba4dfc3ef1df926f61f18f4500023eca4b8c20921ad032630a80c892df3be4655496da1aa068a4b4cfed1845259e10082091b7524b64d78bfc924b1f8c49288dd8daa2372492c6cd1415237636d8a62919b1b3c50048c98d9a1b4c50148539eea027a398d0830e611f2e429811f1d421f2c0008d831f4522562ee85d70d7617e2436c10b03f20afc747485f8412088c436481d8266042a3d3c72d1f211dc63968ea48ed339e41244753828a12da39fc4db1f2a1ed47af8f11150d058610490390e521c9c7928ead176a0f0c0b0472b83f2088c5da90b120e51a8e014873f15dd19fe1f08f948a03014c05441b5836a14042ad4619826e3ca230bc1f31ce5183e1f684390f4e32aa304c6331d7916ee36d90d28a670acc827447584be1d4c0e5432f8c9613e423a42e192de25c417088cf05b22342170c2eb05be237214ec8d505be0bdc4704283808e0f7475183f68503358408f8c0684b300dc6cb808284ab106c06c80c8846f07dc81c422d80de2ca20d3cfad0b09057e391912100123e7a093c05f073904667d787b51f023a9c080c0070cb103e6333858880f307045e4407783ee08b2038c1c1048d01be141828104ee0a140388ae900e20fc42dd806d00de096489390a3160101be03783f10176046468287230f6a01c41f885bb00da449c03b8b130b3228a45998a2f0fe22c9203bc11900e20fc42dd806d224e341439187b51fc22cc403b80530152051457d8113166e30cc589407782323414394875b00e20fc42dd806d043a30b403b9127162501de08c821d1d7606fc68287290eb630b4538407587e2))) (q (ReplayFast.packedGroup 6 0xcba2a9c6d9129d094e12882530e1505460d9857114c1053e0a7815902aa054442043958c7a0e522a6c1270a9a154a14dc29b180120861ee8d8081fb3f6c53080fc8f470dcc23487a28f9f28143844627874a3fd2177c2ef0c4d1ade3f887cf1f05083610687b681bf029c06f420d8cd640aa08ec11d041a024a323c4db026e375219dc593067616aa14fc61d053d04b6096812b012e0cb214fc29f0c8e208435b4987863a409a0d8c1b10bad0b1614082c5180d25465808d20927b09f47804925809a0b9c5d6468f9a5e3c5c5fd46278c4e1df451f868e852f0a5c697491784f60a1c1b24913981207e45fc4901845600c467d48fb80f640b2477cf411d8a42aa191c3231ff10cde1588ed2851719dc3178c1884ff09fc145836485930cdc164481f84fa0a340f04285850a207a3d8c3730f61239602c839a91b30bcc49248c1856a2972459c23115991176317845c914b0b54881487187d22a8a41fc1fb1981185e0458616903f09f485d42a18c9e0a823c0c3730f0120360868a2686d301b405c434385520d0c181836890170a1c13d836c8fb30c441a747d38de2346a3e6cd411a3634e409b8c9a8f870d148784799881613da3c1cafb1a811d7e1a2875f15f10d9e1b38987044a32d23bec29516191dce0fb8de08e2707dc018822319f51bc61f4885e8ddf07d462246ad85622be231ccff10e4a19ac01887c683330f744dd418983120664013462b84fa3c2223cc05908f1187e7618c3a8bf704dc61d45b191de0b5c17788e488ab262c4c48455131d169e44087b721f51516215841c818f031c67c45299026096e7cc8fae818f096c06390128a3f07dc68f429d853a230225ec527180d12460888d7b0eb1121609988f504d709ac08e8121180511d659c8a610ba91176378866488b743e469c4367930e333a189c2051a690c2e4d889b50da6269217ac13105e31d6447a42ed850e156c77342e787da11a455f42db841214a411580011d6d09ce27c84bd0efa09cc2a142c79d8e11742308998855707dc690429b99b63562135cd31166e312a02ac05521a109760ff8bd72241060e159834501a60a4406b84ba82fb0ebc1d2855a82f70b9c51f825e81e31664581408193f202044f3817b02fa264407882d5030628ec17a82dd11f627bc78d826b0c0625441208e6f139d060e512818311f6254416d836681e305f44c8808113ce05ec51c8a2301e20c9460b825c81e305f44c88a390102279c078880d0f8627e451186df14761c0c30e8d3506160c8c4f788fb090a1e620bec17b147202044f380f1101a1f0c405878313f2288c36f829b02fa28ec381861d1a6a0aac47d830d13de0cdc33882c703f21a3a155c48505ce090c2d38951032a28aa0beca2502f90a6e17982f11476289447d417b9e72288a078ca23055627e451186df02f625440788243132105ee22a817b1435020651c8a230102097622d8a1882f701ec3564081947227e4511846110e21b7c0bd84551436035c52182ed0c420a7c0408713103e057426b88fb05363c8451d870312a21e6469a824313de0c444c840818ac2097c0ba81c112a20adc81e808082f727e4511817b02fb057447d417b94720a7c31082ed101a3b3c12f817508c221c412e86df127a25440be817b146e28ac4c885b1012e0862176c2ed05de23ec51d829b88b6286422a84910c720a6a078c45b0c3e2864515819b1fc501ce15b80d500e603c20c1c32503050bae0c7901c85571184438429b885e105c50d417d93ce05f451c8569055628ec1758c130d961b7c5118a370536090451889cf0b9e090c4c885b5081617d2175c2ab14760b5c17589ef13220c4c12089ce87cf0aa418b836486cf09044f78313139d0a6e14d84f9035a05f4315825f0eda1dcc3ec87cd0fa6151428f82410b260f9c12187e7214a16b2182cd87074102966e380a881330264052840516922d1a052c0a5080a026405b40a5968217441a486ef06da0ac413e8e9d168a0c741828367014a17ec36384af09622e9c23a8405013216dc2fc80bb115e429c041883f075e3bba41fc901107d11d65a085cd014a0d243778367168a0c1418e8e9d06da09f415885fb0d8e17445d382d5080a02642db85f9017622bc85380650ac20ad41588293010615f41d78eef122e22cc48988a511b218ac0be84748bf71afc0a6810d003a009420280990b6e02ec2fc82190bf6020a5a0c6ef16812d2637785d116812d1e7b280b6968b1bbc1b5483f907e1154420490188c22402452c1ad035e2292480c45912012d0620285b70be90d9e154831706cd06de32981b705212ce62ea81b70bb12cde0908bfa966b06d40134b338bbe1752598c35b023a3ad242fc2090446217c2cc8007000207a47489014965b08040f98c34930f088c1158dd492e3261c4b88c4103e630ba45ac2e31169261e4b885669307260c4c34b2980622bba592cf591a09293e5268a4f0db627fa52bcf151a0929562638738940b1734381478b84123e0239ccf1515dd004639685930e72004475247198e321e2a4ddc2011f0126e652a8a570db628124dbc69f0bd617024c1c9b7130a1b344c149b78daa1b444db49879376261c36d89b896470aa415881a496072c0c123475d83e61d72590c28704f207820c0c51703012c7e2cc81f91c892c762c98a288ce7082433944a7894e087458dc6af0bb1) (q (ReplayFast.packedGroup 6 0xfc41ec806d1a8105de1e981770b420fc40bc806d1c523f843da87b90f661fb43d0837b01562efa1bdc3dd06e63f046e682251e0a12743f3417987e201b4717417787a60fc41ec806d1c5903060608c0702f2136c0bb801901820f741b982a7181642e480087b90fda0fc4295803d01760ebc02981d7201e020c3c78bf5028a140425d821d21990a9e2d0825387e201b45fe41798182300a0bbc0c102f200640608c0309b60f741b9817704a6317c62e8c5b16fe12f40eb8c3507fa166c3da87b9144a39e460a8477028a311c28082110ac633841a5810e84a700640608c0307e201b425e8c071816405c3dc8e790f6a01bc129847717f1094e75383dd06e62dec53f8bfb006e075c0518211115233845fc82650346166c1128e2102d228940f78bf5057e043a0bbc0fb17f9030601583d3018205dc1ee873f07ba16841f8806d1f2a1ed475383731a8642e40f38d0301560514092886d1755079e0558bb082ef0f4c01585a107e201b469d40c18056030480b87b51d4e0f4c2d083f100da3e840038d431502346a060c3d307ba138407d8fa107ea38bc00387b51d4e2a046e6402b80560f641e98d4080570fc43c0401983ce1434415801900560f3c62d402b8a1a01d40f3850d105605dc00c802b079e13841ee83f50f661e843da85c318462a4c5478c5908720e3c5518c3480570f3c27083dd07ea1eec66e87b91cf2308c0158b7f0406094c0608c6084a717947b180a71ec105e61e88c0882ef0f54604413d84322692060c36120e608742808135028a3bbc0b140198fe21ed43cb90a90b860fc4456885317ba1fc43da879700660dec211847d0f661e8439687b909c20f741b98087009a1a4c30c86f9027632ac7e58253027a19342298451035e150c3ed87e101821cf400c817702f20d7c15348ad87aa30ba429c3d500d91d763ae8c34905714345fb8c0b0a1a1fc43da8ea715922fe2009c73b1d4e004a3c0c3d900d91abe7828d1a8acf0f5468b450d87ae079a23ec03320f50cbe34290411f29079e0f38a3b065e083604d807483cf28ec19783dd03ce22b426d820d1a2a2abc556873f157e30fa106ca3b065e2f741068a2b075e22b426d81e714760cbc23e8aa9075e136c1ee83f90f661ed439f837307e2159c10c86af09de29a4535882b0a1a11a43c046af89b60f741fc87b90fda1ed439f805306e60514280821d1d7e2fdc28682f921b61f9c282853d0d5e403c42984ba88fb136c1d7847d15530fc42b38b6688fb2aa426d83dd07f21ed439f83730a1a42e423e8c108a1b2ad455b850d18852aa61ee8373186242e46074aa7826a4222535caa9154e143461e4a69986230845588c2a945722b40f38a3b065e28ac5ef8a5d17c528ae1f88a3b065e22b426d81e707ba01b46118a93151e1cfc55f8c34841b22b40f38a3b065e136c1ee873f17ee08345348a6b157e2df2456ca3b065e0fc45f48c7f16c62e140368c57115a0ebc51584e116cf086455ec98b157a26325b1c02b1851079e51d832f17de323c5868c5d16c632445b38c81185e00ac5c383af09b60fc4620821912e205ac5b58c8109b60f741f881451eca08747ca898b0f6a13dc75386bb03ce12ec15f8ac5021d2dae277898a96cf3204617802b170e307c4b88117075e086409588ba96c7320461784db07fa1ed47538ac918812c361f8806c95e737f46fd8dc51bf2049435d8109158a12ea56ac4db026e35da197c3d3065d2b2e0558cba865f2c3456a832f15e62b2a5b0c3c30b5928165028f9495e7136c09b8b4115e6346a5a0c4db026e343252ec51d14b92b2e26d83dd0e7e0fe43da8b411f6a346c7da82031d4e0f741b9816b1f86093c28680ab15952d5e0558cb4969302ac6544b4187e22d025a2cda700da32ba5a0cd0f00da3252586cad512b62c3259bcec31a4d256e4ad8c1b1a4d2c361978afb8156329257bccb300da36a256acad507a6358c57d8fb515ee3732402c3dd07e20fdc3d98cf7157a201257dcb011b392b561978acd8156328255fc3dd06e60fe428687b4947f026c05c451b87e202e2197ca3f065e2afc5c883dd0e7e136c1fc851b0f691a06325864d071d146e1ee837314da29bc5c9850d9d4e3c44101816b0b323a645598c2d1e0a3f0c512850d0a361a04110846b1bd92afe51f8ba1065f00ac55f90170f6e19ac3d987a10b0a1ed41ee8373159a03a40358ad5065e3432578c24f03d92b3680b87b51d4e3e840038a811a192afe0158d1695470f741b98f0508e23a9c788820307ba0dcc6b68ab30b323c14578850d0a3619bc5b54a81844a3bea2cfc59f0789297680b803320e9187e3f887b30e5a187a51dca3b07b20f445fe4a4386c227fa51fc4e11a260ff43db866b20562e6a51dc3dd14760f646014a3b87b241ac5fb4a3981563252515cc29190628ac7d746fb86b61bea106c20d202d28c65648c3494571ed47538ac9187528960448f7e8fcb176405384b68eaf13fc06e46178d7613ba078c20301e111f610183dd06e62b2430b875b0eae1ee43f283f908fa2a0250dc06f07e238847b24a19841229ea502cf7103f927be1468f6b2019279e87e81089323084442d4989884a0de24a7c4f70969096e12d8c1a90e3179443848419e0a3f42385cd8b097518f61a486e71f6115c671080a48a4313e42908af0865f3c142358f111e0a2acc74c846d0d16) (ReplayFast.packedGroup 6 0x1e2a0f4c3dd1b4a134c1fa87b50e46070a0f3c199079e00141ee83d109c20fd43da872303ca36ec4b8903883cb082481c8d12838708dc6cc4199805e06620bcc00517ed05de282900e824b0e3400c410387ba082489140ff800a2dea066c1371b9d030639982230ed100161eb80c1000a2b341ec80ff000a07a2060c3d9019a0b0407f8005018238b2066c0ff000a033207fc5a107e2040c03680fe820700141e98d3a81ff00146508b011a42001600281c30205001608183d301fe02341c6802b0fe200143da879702ee1fc43da856102f20f7403283f106e60e3439f81e5041e04940558cb5076209820f2c1e7197d05e63f887b30f421cb42b0809b21ea3fa47e5821d0a7a0d9c2d083f1160222546e7410387a6040c0bc851a82070f4c07f808d071a09cc00281e5071a405c3da83f10ac20ed42d083dd06e61cfc08184f9041e04941308d1a83cb0f745808d1b1c122e4a0e1c25b0505069e36085d881ff069c0e18ca10156070c07f82c083870f4c0d382c103ca070c05583dd1f2a1ed43cb841502aa0f6466641c383ca0f747ca87b50f6e1e5c335841503862e520f2ca3907ba3e540f28b9085070f6457d41a7811a0e34015828307a60f640d34283811a0e3401583d30506344c77f8d3a8507136c02688210a7a3ecc10e887315b20f745a08a5d1a32373c32385a10ac20fc444a41fb84063a320f2d0931a1d069e3f88fe90f6a088c3cb8da1082a374a0bfc59903f63a320aac3dd07ee1ecc3d087b90e2239e43da8749040605fa081c5a107e234ac0368c9881ff2e6c7c78d1281cf33cc38e40cd87a2358a035c1f303ca091a002c00505320a9c3f887b507ba0dcc23783d90a1a3c1457d4005850600141e98d02800b0b043f887b51ebe0f741b9846f144a0f6426d8551022e122c31280ff0fe21edc33587b30f421ed439d83dd06e63c142ce8ba115d620ec0e481a71f8200140358541081e040c06680e7058503fe3f887b70cd61ee473c87b50e762e4c693883b03921694002806b0496055407f42c1811a0e3401542a78156324a141c2a7011a0e3401583dd1a120a0c1fb8b9b0f6602ac396861919410a9e1ee8f9505321ed47af84db054e02ac1608c92854f02341c6802b07ba3e5484987b51ebe3f345c7429987ba3e543d9872d0d2a1be41118cfe84c33c440fc8f051566120445d417f8a260f740e08ef10ad605fc2b6824b048e192c2a0824d0c420a6413083390eda1ddc027843b072107a67f482231be5030614183f100da0ddc5c680c117a105de288898881f717841b540c1960203ea04ec21d223900ae00c80c1005605dc13981e9180e0fc405b852b075e403c20f83d103ae014c79f80e1202e1edc3d784db08ce244c32b809d0b22179460641e984e605dc00c80c10056301c10683dd1f2a0c9c2e182a717c607a45f04327893a12f4193449d97de259c62e4327893a177c0eb84db07e2148410880a3132226dc193830f09e6243c483452189b60fc4099826b085613bc49688fc893b177c3d987a103ae136c1ee83f1093a2f8c7df8001072614f42c48b3311821aec5f984f7148512760eb85df1f3a148c03788b3093a0844051899119c209a413286990c36286c711843f0a8912763d987a103ae136c1ee83f1026609ac24e853d072600043e28bfc893b177c2c48b330eea1aec27b847d8df623aa139c019018200ac1224177803203040158c02813b1eec66e87b91cf20fc48398b59219d00ae0bb802b04e6136c23e8137009a027426d85a10b860f741f8873f15aa0fe456c87b90f661efc39686f91e52087409a8af30d961a141b085f916361b8223ec47d09b604da23fc5d30e0111f60268ad9100a348a139c3d302ee00ac2e1827308fa2b2c0f480ab199511f61ee8f950b8605d423e81e9093a2f0a23ec5a11ba20fc40368cba84e705dc1ee8f950f6a00ac2e1837308fa14342cc8f05144a07a43da8f110e7e2acc0fc868509022d240558cd1197e17941078125118507a61b983dd1f2a1ed4782846b08da166451287b30f423a9c78884db0e7e3a6455981f90a3211fc843800700023f0c0f48393067a412432582730f0d14360558c9688fb05dc1ee8f950056168423e8a0509f2136c2e1817507e207e424e8bb1041e0ecc55e44f987e20da224ec37307ba1ed478285991e223a6455981f90d1611fc3d987a10f6a1e5c753858517e2148223ec5a107e2346c0368c9682ef00ac4a8817688272c046f840fb9b9a03ec5d7417787a600ac566817686f705a401341778b860f741b98177165e2cac5df87f11b9a069c3da87b30b3207e47888ea71e0a1e847d585ad1f123f0431184f90a861f7c33784130ef505de2d083f100da03ec5c6402b805605dc12dc3d912b500ae01583d9194905de1ec8d62818303040bb847d07a6127412d87a7093a096c80b87b30e5a0dea12dc49d1aca096c690449d9942329c64d84db20021ed464b8ea71e220f741b98a811e0a2acc003847f0e1d05de060817708fb11f45ee87a7181511f6641861f17d105de0bb83d91ae6405c3d9872d166e32921bdcc1b1a5105de0bb8529194105de678912f1be903061b980c102ee0dec26d8c0b20021ecc8868c0486f70304601817782ee00ac1e985a106e60fc480b87b306f601b469e8ab11a350dee80b87b50b420f741b98b0d1c6e11a47828dd482f3))))) (q (q (q (ReplayFast.packedGroup 6 0x7045968013186901ae160841517fd004e09c83df022e00547ca87b50f72004c73c806a8057108416083d502d600cc0f481451eca08740f98a2f00560c9c1518ff10e521c943ad888117b244246f841f3843a0f540f98bff1a0a1ca43ad909b21160efc5dd8dd883d305ac1ea8201145e0b241de8e7518fe0f7c0f443bd8066136c5748a2f00663f1c64342c98066145c5ec88810f6e34048488f2718f908061ea816b059208041608377064e39241ef8418864f136c0198ae885930f540b582c10066319c7e38c6482d710841ea82c102d605141e88f65043a0b245178d3f049f07045968f3b049e091c62b83bf08d90b261e88d3682d710841ea805308fa28bc1e8816b18b6109c21d8e2a82d70f5407b85a103820c9c0178d0504021ca43938723166239e43ad8ead0f6a092c3e48fe11c52136c08f8f13077a0efc6e78855091205ac31282c903d90c9e1ea81c118ae316426d83df08d20fec3dc87b31cf21eac193447d87aa0b0423e8d050e461ed47f08f271c9111f61e88c5288e7136c1be446d9ea23e52233c21d161e318221dc02f07be3e2a21bc4b7069e2072213c3d11c6510861ec80b68833319484d8e14882b138459241f3840207cc61b437f86d613d423e4181838208040188d050e521c943a688810a2e060426e837e881f245414843dd9d822b5c0ee827d088d0e4e1ef83e319ad00ae0158c0680af015c0628026842f109c10b4391842242021bdc02f1a210dce35c86fe85830f540028d5305820cbe002832f06cf0f4469c432f800a147c8454323898631ea160c00507b230020b1c11f20721ca43938e790e860d841248f5702c50a9e08f8aaa850305040a185630f1a1724840425f96121ca2129c1f7130507964c18243141e233450841b98dca3ec2060c0c1202906764e385d682070f9c1b282b5034a06d424c407986c2229a015cbf900f22fda00cc28714c23b9a002c019000a091200cc25303ca040c00c852b075e403c0eb83cf005606e410487f104be1ed429e858d0c6610bc20c81110056067408f8ed91a41097e01583dd0d6d07967a7802b037208243da8723012200041298103079e00ac08f800505021e940f28d2084a7097c12982a68557217c68d42a78206097c08880051dde0a9c64d41018e463a9c08042a7805606e410483dd0f161fc400380010f6a3a9c15381450f4a34f2153c10b057e3f0c68d425f8372286401541038372040c015411983ee04620dcc1b9079e06e41e8802b07ba44046b18d2703ee3e9c0494251924223aa0dcc2511a820f540dc4251837209441ea802b0e26349a128c1b907aa0942129d12f1a35094601587f10f6a1c8c1f8803100da3fac65e41b984a200ac3f887b50e4606e2128c02b189a0aac53d41b99a3608dc69d4199960230f2092ce7b17c100ae015800507e20f3c05b800504a60f54015c199000a2f740028c0300560fc40328005017500f62f085d4805700f4002838d00562fe41ee8f950f721fb4002853f181500f600c8367007a04941ee8f950f6a00141b98b7b05820e3401583dd1f2a1ed47af84db000a06e420f855118122fe41ee8f950f6a014c7538005071a16640fc832f17ea30340a286bb0a0212ec10e8ac506f63bea0dcc00517f20f747ca87b51ebe136c1b98005003205d46048f11150e06e424a85c30f661e8434087b91cf23a9c04581551e0a16646b681f9156611ac153832f04a2141c0e384810e2a098c3b6882504be1acc60686bb13d223fc191899c83733c440dc8bf886cf0014129812587a20e340158005024a136c2b083f106ee0ec4215892d142a285c1afc5e109ed0b066028c0908d2446a153c68b0a1e16a2128c25115e1071e0e3835f04950a0e04584730b3d096e108825a84e714442128ed0833300148978bf882f3007465840ff8b36430200cc019033205e200cc0191f1e03fa0aac46d0b3d03fe00283f108620a0c07f8019054e0f7426983f50f7239e41608155033200140e0839104e60d9c6308c59161e087459682468507006415383dd09a60fd43da8ea705820664002828307230f440aa40ff833203fa1b3c155054e066400c800507ba130423483fb05821ee43d98be31cf21eac02981c1064f0c9c2f0827318c10c9e5968247043a2a9c05442c18b4e1052153c155003200140cc882305330f441ea8c56850728c462f4273965a1f22127cc35165a2c0a0aac24f02aa0062130cf631f5204d421a896f1e51093e00281991811079604283dd06e61fc40ff85990f6a1ecc7c083c51e223a9c0af87a1000e000436285ab1f860e4c1c8866f0a1e141c127864b086d06660cc87f10f6a1c8c11b8260833306648978260833307940cc8d130b42159a0f2c26103321fc43da872304e607946dd427383320f7400c800512e23e043f887b30f4200041c884350f4a09cc10c856107e20e341418fa90bf226341e783b085070f3c5a24273800a08644b880190ac20fc42f98199003215841ee83f1071a1fc47c0898d0f6a001c00083b700fe3a9c32c8821127636fc2b289c484c30664686425b8bc2402a0f3c35505ed04960028bfc80330e3400c8261024a096c1ee803103cd098653d812484b7049412d83d507ba00c43c5837707e22bdc3898da084b70f7409281e9806226ea0f3cfbf000a0a8a092c12507ba108409281e707ba07a41ea8da9158e) (q (ReplayFast.packedGroup 6 0x41421582fb1a3e0bc40ab817b048607dc496895282f718b44d9897502f6265a17dc4e105e327fc4d2824312a90af600980fb018e09940e985af09aa255c15e807d143905ee241817a82af21a40ab892e85df115c2e086a116250bae1a886c109750b961588390858b04ac198414b820a052a14cc7fd085a007a13bc90712321b7c47642558ffa3c2c00f411b86ce046c48341e589b213346f781f718f9067e1a690c48337260c21384e703ca090c46486d91425060635c86bd2026361c01380c50836103a08dc11b1a1503ee1ec80ba818f0f640cd80fb03361f0c7988013030214b476f80bb00b200dc29785050a0604cc1b5893d06ca02dc2de827703a60ad40cf8083070a031c4a182d109de053440c82550dce38442ea4255826609ac17286ff0ba622841628e02818f004c05b805908320954063850d06e5066e0c085af002604cc135818105d618d40cd82ef09ee16e4127829885df16e416742eb830216bc135813311ea02dc1718013026609ac05d818100fe0bac4ab84f70b7a16e4164824f1a6a0c4c45242eb830216e40c080b705c604cc13585bd0a1a192448382a309c234ba170c059083200dc041839b030e03742e442df85c234ba167c7090c2e1c02164c01d219106c659082b103610a6618988c284a3018c14c41818026060416480bb00f609442da8949003d09460c08251059202ec02c807d12c613dc81085cd0b9e018c009807b083204cc13580b7168e0b7c167836b1136119c69a8d95226237f216fc73721c20ab417742c9830202ec03e848484a3060400985e10592094434d8f1b017601ec16c42518bc2115c00980bb006e01645db807d2042018c1cd80d704a20a7212ac5e10026140c05d803704a90b26798876b016d0a7638287090d7a2f1a128c0d70bc214cc879847f1621060609981810b660b240c082df1d9602ec05b805900fe0e6c810801303a618ec0e690a305c63a2c83f836b04d61e4422180d9087613547d88191053a094216bc8ed11c60b5c46b42df859206040098503017600dc03f82f104ab2edc12a42c9830216cc0c082c90cc60b240098181017600dc1e88059010610ac1758ed50cee17541cb84f7089d0b2600980bb07a2016401b808303022c2c164875905d618d431d827904fa3b9422b869b0a061a5c30d842b016e16fc670841d0a1a053c21e814d05bd0bae00982d903010b262df8ce105910b662df801e84ab115c34d869703e643b20c0c13304aa17841b581810c6a09542f080bb05f60bac03f90210b9e173416c898306be27dc4fa847286bf08fc23986d513990b6616c8d3485f7060431a82550bc202ec02c8013006e020c17d835f091209ac5a385d108cd1226244826b08cd0bee69a8d710942072c2e6839709ee241425984d485d3129c17d89dd05d227920c0c013017609542f0873706d609ac05b851709ea074c03f90210b9e17340c08b4709e60b3c24e8d2f1a6a13948824517816e1cdc02c8419002613d40e9807f039a1e3452c902089eb004c177c5b7003d095612a85c10176004c1358133016e0bbc31a818f064e35c427b824e85df0b8c1b58013006e0164797841909ea0fd424e84f71a5e34d4272890685c70d4486242558266095400985c103e202ec01b80591e5e10641e8826b016e24f43b583650b920f9c15a808309ea0c9c28683f503d21aec17184e11aad0b8e48588d511c20b8c177425584aa02ea1fac34f0c7e250a177cd2f1a660f7c1fa87b50e46024c3478c4684ab170402c8013006e09ac05b82550c6a063c384850d010509563b586cb0026170401b80591e5e10640ba85a109ea250c24e8d2f04aa1434270890b11d62354470867105dd095602c82591fea09540c8450d89de2c4435d80a705e513d625e834f0bb21754053810902f2030c87344bd821604340a085c902f1119e2339104894f23e446f82e311a512762d888cf11b60b74468449b9352269c36d897e8913016424441ab9156242c484890d120a06ac46544898b9a25941d0447d9072421445e4473939e08fc4fc43139a6a0c4c377446d924e119e4788923123d10ee03084ec8287050c17b44279372232452986d11401106632a909684a309446974235967208d42ec43bd8e121ae462741b1903e06c40f0435186aa0d442ec41b19d1606c2191cc71064631ca172c2e5118e22d445b436794a2293436a89fe864f22c4488891884a334cc69a84cd04a10b4622b80250b72299416842f38baa0e5c25d42df906e226422f889e85b3128416c42a3854625ec46c89e105be27aa16cc8f911760bcc47342c99af61702151c35705b225ea14cd07f1b0e0e6a127c26b026623ca100ccaf0446367a009c3d9002507ce1a7863f18d507a62f0876b1af1070e569894a8303052484f85570b9e15c20b5c19d051a111c48a41398fae34ba08ac7d9021d01ae21a84a28027004c05d402b87c61cb43d584a713d9004e21080ab07aa0454035802b0026344451781811aad04560098c0080d7004c1b3402b8582351c009c42101560f54009802b17ee1fd4151900480570f541e88da51ece070c6114013884202ac20a806b145e00ac00983d5022a151c63f41158066136c239849b0229004e0358a2f00260f541e88c5b18ae3c9c3dc8e7903822cb412787c908cd004e015806b053228bc00983d118b5004e1e88c1518b2) (ReplayFast.packedGroup 6 0x3e40298013006e041414c83d500320b0403081f1042608441e8819f02f22cd401e9027069e0ba214ed0df1ce10a662de8018818f004c063801881f303e400c42819fb609566348e4b2116386207cc013042602ea00cc1050bc2018400982c107aa17041ec81e508ae006435c901301f6015c07c82810dd60d9413d8a6104a90a0600981050bc2170422b80610032079435c901301f6015c14040f9802604142f085c108ae018400c81e50d72404c07d805707b214141e883d505820a643758363076200dc7ee80f913de03f207cce4118d2392c72980f91c31015e01b81d3030e015c2e4429980c20a061e883b1002603ec01b81050bc217041ec83d5016e014c04182cf002614b429d425584d604cc4508d4c820b0f5408242438ffa0ec4216896304b104161ec8013020a08441b583d1020a1354160806103e2004c10881b909e6090c1ae85b713fd090e6ff8d2f18921fd4703410782f2041a082c0fb016e014c082801304860dac1728af906da0d1c05442438582018408283d1016e03ec11684d509e6004c02985c10486194476685d101520d54363860304aa126c0fa8331050204aa121c22d09aa13cc21387fd003e01fc1b089f083eb07d4121426998de1dcc0dc4243989207dc6e141058b7a090c76680130a5a14bc292850501f600dc03082c1020a02dc02984f309aa08b42d782ed149e0db474e81d30e1909461d880371fba020c15487e883eb07d41028c3684870184009852f07620184009852f0582255c27984d5021a08b67238e5118de1fd470e4139883604e20f2c5af08e906e67238c6f1c3a43a472b4107820e1d620d5ce4109b2392a0cfcd2f189234cc8748dfe8337382c6248eb9176505ae00983d9016a2ce42ec8f1d014e05e408782f48297020408688c9204904365118a210d9a287a082c7fd0cca0434196810482730374226410d8ffa199415141059a5e31247038d331bfe03e60188ea880c3004c03080f915c6153c59986770bbe3b9c22b85270a06041414286bb03421624672862f1e8e2c5430d41058bbe153c7738b3308ae149c67485031f6206e437186e721320ef40ea81a108820c1207cc0610bbe004c1ec83d113220f5407c806f045a2a6c09c8b4c81f301842ef80130a4e153c5998ee708ae0f64517850301f20a1435d86bf034216246728f47074210f42d188b3016903e603085df0026149c42d854f16663b9c22b83d9145e140c07c86b9016a153c02f88b307422bfc0c885890cc2196c14884410c3503e62a78ee70d8e184c301816b0a9e3b9c02f88b3074225cc57f827d032203e2063c213016d01861ea8013018e03ec082825b021a13dc03082e506da0d241a384b680c3004c12d84f7006e084485080590832140c03086c103ca052c30d843d0965052e10882690d420cb41a684b680c3004c12d84f700c2074c01b82112142158c02c841907a2140c1488443050a052c3508699053a186a0a5cabb0b8101860098037042242842b1839119c20f6402c8419016e0524710829100c2110c40a410d8026031c082814b07b20b9412d84d509e603ec0328af9021a09441a38b46821b0b9412d821102ea007c67087fd1dca0c0c18c83d90b8204347878a270355052e063810501f6066c0a5807f2042067c2d982e30841067e00982110b82173c00980370422428402c841907b202dc5a38281033e0b120a5c013018e066c08282790512090c12d80fb07a20a64215814a8533004c01b8279051201643bf8059072e0f6471d80b68337031c08280fb0336094600980370422428402c84190b92074c281807f20420e6c128844105de173c1ec8b468337004c063821101f604142b18059083200dc85083910522066c06b88148337004c07d83d1020a031c01b8211214210ac2b1805908320e44148824304b613cc22781050026031c108801f0486096c26a84f301f600dc85080590832140c06d844105de2b0434c83d9168e17440cd867d1ae20c341668a271209090e00980c70422041412d829883cb1a641658a648307079419181f71bca130c6f141579ff621420a5c4f301de113a082c0130a5a03ec02c8419006e16bc2dc8f2f020a055c58884f70d762ce40a58669059e1f0c0c182e105e63884779414b820a03ec0ab8013018e16bc2dc803700b23cbc27b86bb042209f413c826506c60b3c15d82e105e614340a5415781f604140ab8242853b110c06285448487004c01b80591e5e10642d783d9002602dc3f286bf202610f448a8e210969055e00980c701f6041401b80591e5e16e42d783d90a5a0f44108850304f2074c81b82650592055c05b81810fca1afc169842b05a106060a289e682af0cd4196842b221604ac25b884b1d91041627780130a5a055c07d86690b5e04143e1803700b23cbc2dc841907a20db437f81810d72090a0abc10507a2031c15a83630566055a149cafd1499055e26a84f30b5e10ac5268a4108be220a082c01301f600dc02c8f2f0b7216bc296841907a20414334815709da1c040c086b90d7a090e215802502de404c6c4829082f703742274157802614b408280c701f619a42d785b90e12135402c8157032e2bfc03f839a82af0844178410589de004c07d80c70b720844132832d03a60a4c13c827b04fa00dc02c8f2f0b5e0f6420c83d105aa05d42d082bd0d961c1414e867b05a6))) (q (ReplayFast.packedGroup 6 0x28e00c801300c20b0402b842107b2149c040825b0bbe00f43e1845707aa216c1b2893d0e360f9c15a8f4709de07a41a79099015202ec0a689870979020600c85df007a004c29380f8807b03142df80190842018416080570bbe115c1ea8013018a149c040825b0a460f4407d805303ae00f4145909901523a1434d86970c3633842a2403d8032108403082c100ae177c22b83d5002603ec0eb80810a4e13bc01b80c50d361a5c12d81f30ed622cc1ec803d0bb21c1c33085751fba06dc069911501a23c6c099849109723ff424b84e11c7d0206062801908420f5400983d901f61354279816b010204cc135837e8103075c2ef83d90a4e084434c808101462bd4187811a818b004c00c85230842018416080570bbe115c1ea83d111660f64293885b1322031c3b580fb00a6075c16784ef0cc2196c382864905221ae430d80c5031204c412c85750bae029c0998107093a34b2098d1150261031e00984210032177c4c8819f10b607c403082c107aa0f441ec80c700a6135427986fb03ce1b1c309860303c6040c22289fb13fa293c33382bb08a6219a063c0190bbe01841ea83d10766031a0cfc0130032177c42d81f100c20b041ea83d107b2067c3f18102833f006459985750bbe0f540634155a13e438209cc08b02a903f62b080fc803b007409c419d8caa0e520cdc6d5053d00460438010830b006444a41838b3209720b1c0871021052e1c98e3f07da334a098c635085605e420e4105820a2ffa081ce5118de422c70e40818a4e177c1088081132102d60628e0c8103339474f81d5003d00661e8842101020b0403080570032040c373869f0bc2004c3b584750baa06d405a803716460d9205ac06101020b0402b801902061b9c2f0847508ba0ed405a8d4c82070f4400982c100c2015c04085e100321a7c081869703e60f640fa869d076226340c78d2d026609ac16b4103820604c40a583d1002602042f082c100c2015c00c869f07b207d434e8255006e12640da82a30345052e1e882c100c2015c00c80810d3e178408183d903ea04c434e83b5050104c6160806100ae0064040801302061a7c31a82d88103004c160806100ae006404085b90b6603e63e180f8816b06c47ed408187b20f441ea808102060b0403080570032004c05d8037016e014c05a822d0262052c2d981cd03a6014c85f80b5006e115c2e48e210ae201fc3c981b50ba6037425d414b8b6612640da85bf034504c66ee8c6903ee058a082cfbd0fa102d63fe8ecb05b102061ec83d107aa0b040308057003204147658013010207c410885b5037202d4279814a816b06e40cf80b506ba01fc4f9408189e602dc09881050582018402b801904d213540b582c100c2015c00c8ecb00fe02020a5c4d502d60d9a098c2c100c2015c00c8269020a3b2c5908fb109da0ed409881830103287c4f886d501010416160806100ae00642d9810482630ed44c5898f0dbe25f2082c1030582018402b801900260f641e881050262052c0b58b390baa156c302861107aa1a9a0b5cfb106aa0d4c7b2414b87b208441ea8699003e08b42798af5061e289c13b413180260f64160806100ae00643fe8eeb02f23d1c13c8fb10baa2cd401b80ba820b0f641e881050206018400982c1016a04c40f882110372067c0a5835d140e28242b4893e829739047298e1918d20e4c87b4131806e33845a58563166a0672082c2c100c2015c331801882070b0403080570b720062063c4f309aa287202bc06f1675006603080130582006406380570bc22c3c35d87c3043a11d459c85d507b20f5412d85c1036a156c0f8861118d61c6c1f381a5026600dc1db82e90335015e07d80c70032004c02b842100a642fc07cc36b05ca0db202bc3d1002603ec063801900c207942de86510d821afc809805706da0acc12840c78032018400980c70bc21aec382870108ea2ce42ea84e9055e096c2ad83d10c0a18441d8853b10fe07cc12c816a818f004c07d80f9039a074c00c842107aa13dc02990bf018e04141ec806105820f447a481030ba215c2081c4f7076208b4121814a81f3006421083d501f613dc02990bf0026031c08283d9006e018416083d10b6e3d241d882430ac6007c04180f9055a15c2063c013020a0f6407d80370032018416084570b820f54108813100a642fc06381850b92015403f83f50205031e030810501f60f441d880c682c731a472581ab02c5031e00985c104220f541e880610582031a098c2c100c2004c08283d907a2170400c80fb08ae0f5410881310d820d3c1d88037018e06142e480550205031e1218fdb018d04c60308b390baa08d42ad828905d6185472d410580c2004c29783b10b5e006421080fb00a642fc1ea80130a5e00dc03082c108ae11d41ec86bf045a404c02b8083102e255c27b80fd0356293a081c1311a5a1d6446f88f905ba239a07cc55d0ba2251c6348e5904a63772063ce591c16392c3448a348033018400982c1020a178400c81f10426084407c803705320f541e880c70f861c6c0818e4118d2394c70c85c51c95031e1e880610762031a151c1f1204e09ac1938254853b05e4321829c818f004c07c810507aa006406385e10ed60b0403081f1042608441e8819f08ae00dc1518185031e172402a902704d6250c24e42a3818e04142f083d5059e004c00c82110c6a) (q (ReplayFast.packedGroup 6 0x4fc0508de6819b06a464f403381f632b40198ce3145e339c1f580cc8067147401981c10e9e32da07dc469010e0fb409e8a2f01f60dc46dc814b81f209b207dc77901f637aa09ec0f5216e13bc25f8a48820f354c036809708d2041c0a58cd3027e375c050c97704461cbc0504107812e01b43078c9e81f714741b88760819b11a41b88cad0a3a04f2030c0fb00c2031c0668105800a34da066c0fb012e018403680cd06e200146328be50982021c1008c3681f7018404b80fb00da06ac10480fb00da018404b8ff10e421e840828a4701f7018406380971c3e31547098209010a40e439090590b32372a030c10701f601b4030809702ae2fa426385fa82af03ec030812182ce025a083c0fb00c2033404b40fb80c2025c06380fb18ae0fec3da84c107be30d423481e481f7018404b80c71a760f7c260846907f61ce43da80090d5d03361ef803114a9018603080c7012e03341d58a2f01f601b460082091fe21ca439087ed0e5a356c64f83eb03e2004207dcc551c3e389c1048469016e40e426281271fea1c8429e84350311033606380971a7201b41b8810718ea2f9c638851107da42f2030c0c7012e033403081571705018607d806115de1c9444081211ed205aa07dcc55198a0fb442f8dca819b031c0368d38818f033407d80c7000a353a066c3d3019908060028599026e3f3c66a41f58c0218320f9c00300123f3a07dc3d301f507c6404849f137d03ee06380fb019a079a0f4c83110663f620f3c00517fd079678281cd89de20ca066c0bb012e0f3c1d280cc81f70f3c04b80c701f6079487587230399079610483df1e2503ee063809701f608241ef8f1303c700141e78d4881f702dc05d8a71074a08240638039012e189c09384c707320f3c27780fa83ab001468e40b9874a016401c80b883a73fd47968818839b341468941b9882e239207dc9a501f6062c80740c7818e35620cfce5f19c6067c6f341b79aa6327c0cf8d1e82af2f9c02081568243337c1f681208363181c29a41ab97ce318c026815798e2055c5f34121824231c2063c3d3018d06a609f83c0818f02ec1e780c681f70e9402c89a5016e189c07d8ec1082e2bfc0318ad703220f72063c0c7074a025c066c4ef09962872063c0bb079e025c06384ef20a2033425f81a9148a318a0d4d051019a107c1048198818f031c04b84ef1aa612fc60081ab08d200e468f8d570352403c524807f12aa15a42b28a4d14960abc0d6c1b5034906a6282883303521d820d5cd47010a0dec577872115ce41620d3c32b05bd031e1e980c6833f0104173419988d20a9a0c4c3eb0f561eb42528b69152105ae5c583ed02d5031e06380ba82d7217c5d641218242337a0b1d0550a95055e1738c38818f0f4c06340cd89de033209ec761196d048642f8de2820f327c1f6885f1a3d041671e882919bd031e04b80c7016e0ebc295900f03ae29c41e7803900a6020c76084ef075e033425f8a1c819b38f42658a44818f0f3c063809709de132c09e40c78406082461340b99e7a0e6c74b8398812f35ac06381571aaa02e408380cd09c20f5c27781051a66081c4d28097120e048467581371bdd041610789a503f2373c28883fd0f6a1e5c1bc84251abd033608384e1019a0df46578201137903360668cc88173055c6aa80b91c6601b4082415787a6031a082ccf509c204dc6fc40c79ad604146aa80b9018e08240ab905f1a79031e0cc80c682af40147194105817604146aa40fb874a00e431380fb024d053e10481c10e95041608283a509c20f3c84a414d843a206a083c06d1a7904160028d4a818f31640368bea817302e41eb80c68173041408380b88237080c28e833a820f3554082811b020d04c611590da82370eac27784e11439041e0028e491caa335c26d81371bb5041606383d700da031c6aa81051c6a38a40838da70236404439f8d33041e38a426d84ef134a07e46e7411b8076001470b80ab1782017c71484db0a9e13bc1d08dcf01d215cc57f81f9110606ec01389a50cea062c2c44107815627645e0410587a6031e6b58d55020a02dc03680bb000a385c62c8a2f018d04161e780bb016e355401c8105075e29c42a64105800a3924633810389b608247ac9038809308242c9822b07de19cc16d8ea51012204c4df90350b8e06b47dc8049068209d207dc537073103e639a816281a708940fb81011edd01ae02f86b107be13343d9806b0b961eac10e853d103212a41d040c7a02238dc08c8dce80d7017c26683eb0d621ee43d985cb0fda1eac29e87eb07420f0c03540a3840a0bfc7f84081858e055a030c02900622ef202bc4d509da0d9a01eca33146e1b3451a401993e61b7451a40138582018400c80130a4e00f41ec825b03ea0f541e881051a6d00f601e842100c20b041ea83d9010207d41b586fb09ee015c05180c5828a10da051c12f0eb216fc45c40578032177c009852708420184160805707aa13dc04086fb06d60f640fa803d07a202ec081824f03ae1f9406284571166148c67280a300fa0aec2c58e870ae1028e0eb82590aea175c053843702661d640a78896810300642ef8421007a031403082c100ae115c1ea80131166148c293821105de028c04040c58466069a051c147087e253a040c527052206841c8403d8032177c0098527007a1f0c040825b01460d9415882a905b1) (ReplayFast.packedGroup 6 0xf1488e84811b21055e6188f131b7900ee14c821300762e52082c21d125503ee1e980ba807700ec12240f59602349201dca0307a600ec1098d3e807700ec12240f189aa269201dc51b07a604141eb80f101ea017c54c8aff086a084c1f8826d0b420f4c0f885c305461ed43d987bb1e223a9c3d58cdd01f600ec013816902ae084c13680e902da38c46e690cf16d23bea0b6c21304da080409a8819043a3bec68d41579c52373c38f8e3881eb0f5c07a40f1848a0f5c078413d87e2055a078c0f107a6084c1f8826d0b4213843e641219e223a9c3f6816c81f70f4c4ec81bc81e3096c109826d00be427c03783d301ea153c403814915320a1407888b303420a4407d813d1c0213841fe87b90f7639e466e8120827b084c136813d0a9e138479387b50f721eec7888e7919ba07f412e8dc083fb16640fe8e99176a141469a85e5157103ee291843d041e42b4133857d04a503c607a83d304d2084c0df826d04b6017c54c854f01f603c410e881909621772134c3d3037b084c68740f587a61584109800504da03d40ba81bd07c209a427083fd0f6a1ee47888ea70fda05b46e6426987c205d42b08213000a09b433f87b50f723c4475387ed02da09a20dec2131a8503d607a89d9042636940de80fa81eb084c07a41bd8426089413681f907c200147938a0d1e3243743da81bd054e3c443118ab282db3a64559862315021a1c0b682a684b7096c082c2130209096e1e9825b03cd0a9e3e0900685470fc415181f109aa0ff2151ce2f07f638da136c2a304da2e82151c3d904890a7e1128cb884db09b414cc3d30489015e00886cb09da015c7d88a4e8517349c0fb8c0885033c1c1fe42538c361afc129426d842635041ec821304da350213ac3e1023109b61f88013042609b462f8dd500523d9c7f5426d84d20f84109811917f909ae10e81d284d3346c109c21309f1021e0fc896a809708ac4de8087000a0f841b88faf13a6419c86e87b90002012c3f690770e1e202428c850b200e10443a840a386b6028a103c20707f5094683e868684270f641348251042509a6134825116f509a61f0825102322e4a128c3d507e2004c12883d907c200b4387825b135d09461288d6484bb0d6c54f425b811a0912128c02d07e2004c1284259a0f23cda12acf871d61094e2a785d484a342347df424f86e23ebc2cd8f9684870f8c1f08cf0846b0afc7ad40978caa025a116c4cf18f901ae03584de8447181476b422188f643ba109c3f100262e8a103cef704030f7c260906e83e72a3411587ef091a1d120f8c6cb0bca0042024c04919a907a654e8721207d079621185fe83af009c0e6c61502e506de3438c348093393457787210e5a1ca43f68e79167e012472640f7841203dc04841ab922a2bfc5ae41a98bf2004c2fb40f78e5203dc390419f83823e4a019c0331a35062652b8d9882d700145f28b01186d059e0028c9c80932d0c024415789a61f32024c0491c9d05363b887948297001472740f9800a31b2063c7b50202346a019c22b07de166c0fb810110061cbc01940978ca60e7a008c0c701f2350400883d7012d04f610381f91b8104861ad8745043a206409a830081ef39e43f6872d0091025e090809701f20044063813d098e03dc5fe83df07f21ed439182091dde024a07bc4c717fa03dc1ef83f90f6a3a9c788872305aa11ec1048739000e002468d8d6d0d8a0a0c0c18fc30c461a441108a3d209104fe84f8b26827b048404b80f9018e0f7c26383f90f6a1c8c5fe811d1a5504860638d3901f322bc1eb8010813f04945f6406183ae2c62015c59311dd004606380111a8200446b1806d0022329404b8aed005500ce0008ea480573564008c0c7013e34ec04f8033018e018404b802b08d213041ef83fb0f6a04f40088121027e07341fd87b30f6a001423484c107be3c146e4805f01f237542a783a1086a415c1f9413f87be0fec3da873f08d204fc1078d1b03f220b4782413f87f61edc33587b508d20f7c6e08bb11c06166478281c903e6416a09ec3fb0f6a11a41ef8011015604867888cb503f23c140fe882d041e32fa083ccc3026e3722015c09708d200cc260809f018e0f7c030802b07f61ed427788331e0a2eac07dc9d91b3103e623484c109de07a207ac9d91b5500ae015846907be00141fd87b5002202ac65a8cc312b20282015c46907be004405580f480230fec3d9846909820f7c09b80111baa04fc01540f581ea32d44cd88350ec102860558a2f199d027e019809700da027c1b4837107be001405080f9159e2b4466a84cf1fc228bc3da87b919e23c4473c8cb91ada3c141418ab308ee142c28c906281f32c040028dd91fc228bc3d98df50e5a09b2050cca116020f7c0508df0819b33545808dd881430bf456c409f824200ce0638d391aa601b40198097013e06dc5c5409f812e11a41b8803307da028407c80fb175a01040668deb1ed21e54396814d013d03ee1f684690b3207e41118ac3001e0b9a07cc06d0066025c0db8925178903361b880f916dd028604b83ed08d201b401980a106e22f2c74d8bac8143203c0cf4033818e34e46a9810700da018406380970066033469780a1098a083c65b81f909de2692050c469029603ec51783ed027e04f40508dea82970fb423483710a221d8426284ef09ba10ac520413d86e2052a07dc3ed08d2)))) (q (q (ReplayFast.packedGroup 6 0xde1ec8004806b0f54002c3f1006a00dc00283f1006a01b4652804b07ae0f8c00280351ac63f7c83687b300023fda025c005181100d600280091a81001601a800507e200de04688ae800b13847ac803500c2028402580cd0412024c0888aef000e40e408e803b00a60024002813f020600dc037808d1a8634ec7778d2b012e3d3c0a185990f6a3c447538e99013a060c7e185050356087415f815504ca12f2066c03504ea025a025c035000a00ec08180e1145e033402584e10776295a070c03501c2105468a40e189c200d400481651a1d033601a827507c200d400484e1031102860048c9a80c300d404d808d00e901660048d428097002401d8da3145e36aa01ac3f1009603d4050806d007601640828035019a11e421a810700c2038426d80f91e4d041e7da8b41192903360b384db029501661f8804b01ea0284036803b019a016451783ab073a090c29e810719e20a7c86e410796020fdc3dc87ed026237d2066c0050199041607a83f1009622bc050c03b020a134c05080ab0012001401d8c53145e0eac62f812707c2400429e87b90fda06da050c03b09a6002403a810700b228bc1d5839d0a7a046c05083e120021ee43f6868700122d5c01d411b80120f8c09b83f90f721fb40988dd4820b00ec0048c5709c2001470a8059145e0eac055839d1c5e331c29e900120fa04c207ac10502360fc4036812101ea328a090c2731e4d046e025810507e201b408d841319d9046e27083fd0f6a3c4473d8d20820f00140048106820b041401d80ab00d504160258105001204f2082c0091a75040e00280091a6d03e63db87af013f1094232404b87ae012c01d83f100d601b4489816b145e027c5f68f4f0f6a3c44092409f807628bc1f183f70f6a1ee43d987971cf21cb409d8b0115122a2c61f8511137a09540e383790452089c2ca85970e7a10a40f2409da23a04a40a282350215025e0048d1a80970f5c00483f1012e05d407c838d0096158445784e118be0ff41f087b50f72048461a404b98160fc41f08593023601b47d787b50f723c443f680bf013e08ac4de804a812f002404b809d0206317c7da8c3082070fc4081806d1d56041204ec009013a138462f896904160be2025caad0095046e00484e118b6057c61a40f980120fc407c800518a62a5454b806d00962f92082ca851506012c5ef410387c200ec1d590210a7a00243ae8c22813b0fc4457409780120fc407c8005184a314c54a806d02362f92035cbfd001300241f8806b013a025c0098f4f0f6a349c391823680d7002404b83f10076004c03580ab1811027604b83f10012004c1e78d62812f040c04b8209013a00ec1f8816d079e3cf402c83a5073600e427084ef07322bfc4c581910316041456b410382da00ec05c809d813a040c04b416594520efc52b409d812e138401d816d00b201ac1e783fd0f6a1c8c7538fc91a42342404e818282af1f3c0d4409787e200ec004816d00d60f3c04b84ef015606842708f3d0aaa01641d2839b086a28bc1fe8a1d0f6a15647888819026a036c1038447187a06e40bb8e98812f05b401d8059074a025c037815700120e6c221806b217e172456b80e10156138421a83fd0f6a1edc78887af08ca107c0b2900e83430fc401d816d00d602ac004801300de0f3c2708157145e0e945508aa518fe0ff43da87b71e221ebc0d08c7d09de30ec1ef8a1d105e07e46b68283156621040d4898b0a1e141c23886cb04360b5483041a1815601641d2839b086a025c85f84430b922b5c0708465083e403c2828e991875055e01d800902da28bc03580ab180e00ec03580ab09c23d3c3da8f110f721c4473c815717ed05fe10b882682db05b408181e282db05b40f34157800a055c00485c30406144c0e0817f03f63d4c123856b0b2a0d640d0416d82da00140ab8c9c837b05143859118834306bc117854882af0f4c106414b826e0752080cfdd09fe0352004c3cf0012055c0a5800500d604040b6c0ab00750406004815718ca13841fe87b5020237620abc00502ae0014004816d07c2136c1fc87b50e4608dc68e416d80d6002401d80ab17fd057e1fe87b90fda0f84112868703f235b42b2828082af3544004c00907a60f440ab8e7d19020f8427083f90f6a04046f9415780120f446b9800907a2055c1f090e51e25055e1e8803b07a6138479e853d001232441f0878907f9041602c83a514c50026004806b87e20f4c05b40158d960042004c03b0156002400a89ad0206427200ac03b074a02ac0048015041200ec1d2800901560fc400a85a11e26041413a8def099e01ac52b80111b3a29c42f94105801200ec1d28039015600547898e77099e295c0ab8a711f750056093853d002a320c61d822d04a2400200ac1270a7a136c1fc87b90f661fb43d580150b261a1c2e3826b187900561fc87b30f561ed47538c431916022c2cc8fcf020a074a004d08d00760f4c79e853d00b200240af82091876310c7ca85930f721fb409885c717c20874280911d026a0054608415f87a60fc427080b700120fe43da87b91ebe1fb40af8f131a41057e01d83d31e7a14f402c83a51876310c2c982f90b8e141410e900f223a107c2a88c1080130f4c1f880b709c216640fc808b00760f4c79e853d00b20fe43da87b90e463c4475387ed0b5a1a1c605873902be024c0c18009043a) (q (ReplayFast.packedGroup 6 0x21d408e85f50dfa1bcc37686f709de1584432887b10fa21e424a819a8113080c23780891f922c7475787290e42107c792879f1d06141480783a5075e025a08bc3d1022e04e4001842b09ae03b41068875023a13dc2f58876823b0ee4435411787a20912070c12500da048400283d303aa04f40708117023904960908125027302ac002412583aa0494004902f19b23da2090c1d503ce04840ea844901261ca4792824302510486090832f014104961e8813a824307540f3820501261c9c7568743011a04cc1e8842b09ae0d6c80d813b026a000c799881911d2041448b834b0215046e11281ff01a6024c1ab87290e423c9413890cb1385045e54690b108ed03de1d78f228183045c08240bf97b605845e74049805200c45ca402b80920f6402483d1009202fc06083cb0056074c08e9065023503061ea8048817f085c024c0bf079a01240158d290776302c42f8d72817f00ac024812881371b04202840306a212da043c20903f206da024c087079a021c1e380bf010e012404d8d4117fa0f2469d84d702c235142f484eb0fa634dc05983a9143902fe04383c7009235045fe8d3d07da0aaa043c04904cd01de4bc84ba809b132c26b8154809301341e68048809b28fc02480b1009a001c0b68077010e06ac12e8871024a1cac09b4087814228bc0d5404d809202c40b68077035628bc05083e9009a1ea40988261024a04dc1b081f9018101de3ee81368093026c03b80b3010e012451780bf1ac61fec6a740bf8412422c6a486f11a4101261bb842b009202dc10487d51ac2135c21281610f9635c46b485e909d6290205bd0651ac5021e1bb842b000a26bc60184d701ed01de04d80b300ee28bc1e480a1000a05b4378813680ef01dc1e4804880ef301c60487dd17f101260b6905f035500ce0748b7a8057021c0248207006601dc01583d51a410126024808787b200aa024c03306ee11ec21584250456170c04d8239016e135c4e8840713910106205846c80570104024802b016205b2020c02b00822e82024c02b181200ac01980771a4d00ae02483d7009202fc01580b1017e01045cd402b80660ddc215822b0b86026c001802b00b204840ea820f0472021c07c412184561d143b18f7301f102fe024803306ee10ac1e68033084a00ac0f980490456170c04d81d50096083c11c896b014707e409b40498066164c11583ef009211ec1038031165219cc10482db01463cd448082530e5214647ae88091cf23ee4336907310010126019822b00820fbc2e1809b017e081c0038031041224041298049044d02fe01983770856135c2128255017e001407bc0f7080e102c50b40f79482102450a40bf8066164c11583ef006204e410482531eba02fc090853d01ee408c56f404980923d7429e9022806700cc133825b008202c45ca403384b600cc5fe42678276096e1e9825a84bb04c4307800684b70f1c21842538fe61fe43f68723091a3f147bb80928083010412d825d04a60f5c69d425384a603a403284d701da033a127c24f10e909761e3825284b7019412ac09b0165094e0328a3e84a30d84123424f880e21aa123c0e909ae268a0afc4e309ae057a122d0650275033e067886f080e220a067c409019d090e546816c846b431c14e422f87ca3a52116c5e3002508a61f287a2829b164c32f4139829a2d92090c16d024204e407b422797a229dc53a80f6842f0f2c00942139086102441e420d81d20022105c0e917110106020820a840f081c601420b8e622dba103c3c90009000e001845a834f000c0d3420180060a6a0fec003052d07ee001851e83e3000c88341ef80061dba0f3c003091d07960018b5483c7000c5ad41d5800634ba0e9c00318f1071e0018c768383000c58241b980062c1a0dbc003187106ae0018d568343000c5a84191800639b20c4c0031b6d060e0018e4282ef000c734416d800635620b5c00318e1059e0018e6082cb000c72f415f800639920aac0031cb9052e0018c72827f000c735413d8006389209dc0031a7104e60018ae4826f000c68f413180063552094c0031ab504960018d5c8243000c570411d8006389a08dc0031cc504660018a66820f000c58b41058006341a081c0031ccd03fe0018b5281f3000c6f140f58006375a070c0031b9503360018de4818f000c6f340a18006351a04ec0031b59025e0018e4080eb000c631406f80062cf2035c0031b6901860018d9a80b3000c6d9404b8006344201dc003184d00de0018c74806b000c64f400980062e62003c0031aa5001660080038012001c00183f1000a004c035400980120fc400280130006350a003c003006a0fc4002801300c1000e001805900620f840034003807600d4055803b006a0f8400184e107f21ee43f681e70756049c29e868717f100d601b80748007000c1f88005002600d4025806b806213841fe879d0f69012e1f880030096001201ac00307e20014009803500c300ec0558c0a806b000c1f8800500260184653400387c201640018031000f00d47c581191a41000e1f08059006a01ac01d80ab09c23ebc3da8f5f0f721fb473c87971d4e0dc44d78c070e1e0de45fc8a7d14f2300c00380030a1214542cd822501fe11dc12781390aa207bc2358de9067d01ae01b806a80b3002402c80c71e9d01ae5ee8061800a0f641064059806e01aa025c01300b1) (ReplayFast.packedGroup 6 0xd40018055075e0e9400084af09621aec055802b0006004c10c897102be267c4ca845308a221444b189a6800300ac00180130b8600d4277844b015608644b88071000203d402680cc8003022c00081c10372016404e806b0076047c08d8236800316640458001033e00d405081e501fe025c01b8103023e0252000c001005e05ac03a8229029501c60c18177009b01347444055805600d41e7800300260054055821912e2015405c844b00560f3c2778003002601c436580110dd21152038c4d5131501560158035003a00e41e780030ca2449c0538013015608641c58355002a014c0a284b10d763b84313805501063a74077812b055a069a030c185102e298202ac1d102a2061200ec02b079e000c00a83cf007200d40298013015202ac10c823112e200741c583af074a015c6c684ef00c201540084061843a174446e807080af2b140eb8e5a803b00d40558013043225c402980a9046213fc1c1801c80ab1b2c078401d806a014c01c802700aa02a417b8013002a0f3c893808300c20e8c00e864f1c460acc15d8ac51b1a015a00ec03500a602a417b85e50af6174427b8e9d096e007426a88dd1356269c4bf86d5027d018601a8053015208740558013036201842e785d100ee1ffc03884ef11b901c6081814b1e7601aa030c03500a602a417b801308ae388c15982bb00ae01c46c640578022132402b4055806a014c054823105ee004c00a83cf224e00e403d807f0716160402a81d9056206c403080b500221b2c27980f0816b00d402980a9079e363401c838b002a0f3c038c013036200d402989790ba613f43f28e81059e13da030c03500a602a400a83cf0b9e01844bc8d8c80c313bc0404055852207742bf8456802b00ac1e7803500720a3400a80030186051c02a807f07161d5c6c640558056035401a80ab079e000c0098015043225c4068828d0072018427f8055023a04ac23e4061805600d400a83cf000602d41d780d115ae035406180ab0026051c10c8971051e09f48938289051a15c410e803900a6363406c80dd166a05a40388061006a02ac0a3811102120472038c037038e24e401d406181261ca473c875b00c20644038818880c33bb4063814f00c103560158035079e000c0618147002a0a3413e803901aa02d41d786690c0a05cc06e8d8c81ab00e43fb807f0715030e01a8015079e0344146827d007202e427780c3089e03543fb8b4f03b9035601583cf006a13bc01c80150006004c05c80c301a2113c146827d016a0ebc15786691dc6180c302862f0d96156c00885830dd217740b98055208a03ea068c07d00f602d2061c28d01ba073422240b5851e0a34144827d224e00e4080838a802b00ac1e78003079e00d400a81471b1a005401a9127028e030c14680ab016a03dc1e883cf0072014c06c80dd0886437c0b4855b01a201fc1c180d501b6042408e81cb0355036e06d90b50255036e147828918d60c4456040d5851a156c01a8147015609f435f85fd096e06a4379867d01b60afc301826f059a0c3406a40db857e007c10d82cd0622035608e81cb032200dc6c980c681a3035c06c828f051209f401c838b032e3f72061c0f704fa00e43348ee30c0a14c435d838b096e0e9437b85fc802b03dc01c8015018614ec03e85310715030e00a83d1006a03dc146827d0072014c15786691dc6181c30285310d960e2c00883a502fa1ba422285dd01be01fc0bc4015879e00e4277801501ba048200ac3cf09de030c1e8803901a20e2c1d2807d089e0a2401a805301b6111405486130ba2005436340d1879e00d427780c301ee0a3413e803900a60e0c0c3808303563c3406b80a90c4e174407e40c387a200d41e980f7079e03440a080c3216a04240998493060e1c0c26a81a9149e0042068c3d107a603dc144827d079e03441b2821b03de250c09781a7025a06a431d870281a30f4401a83d301ee0a3414483cf0072014c06a811d02560344169867908da00440d48703060604a41c181250106035c47281ab14c22272092c07b030e05ea068c3d307a200d4029811d024a04f401c838301a104961958125066503460ca818d01a2020a09ec0f700720e2c0d583a500fe072c09cc1b5034504b613b8010824b18ac37a801481ab0f4c147828904fa0f3c01a9127007204ac092811d064a04a41c180d4825303dc01c838b03560e9403f81ad039504961e980f707a20f3c01a91270072014c08e846d002206a43818317024a0e2c03f817903560e9459a81ca824b0a3c144827d07b603560c5819301aa3f72090c0d5089d04760028113020900d60158034812b021404a811b87ca10e425f84690e421c9c3d590591d5a08bc25185950b2e2ee456d848b068205fc35a41178056004c00140fb825a411c0ea81fd093903865cd80c1015e00ac2e18002818300ac65040a1815e0592044c167041202ac0b54017931a101c4d24003806a001c00180ab0252045c070806d000602240b6813b0072021c2c98005026e021408f8093044a30cc3948721203e012c792875b037616ac32c8e8f0a0a005c0b482bf209625b488b81308113000c0558129022e0384036800302da04ac09d84d7010e00e40608005026e04147e48089044a046c23787291b06012c80f82650f621d6c0dd80a10cb22b5c0b487468007045c07d80ed0856000c26b820d10ee))) (q (ReplayFast.packedGroup 6 0x3fcc7de40018016085c00080af07920f1c1e680270f0603b42158031005626bc1048d6e8057100443540278002009c201800b000200ac01781450ea6446456281152225009e0058001015e0f24015802f079a00c40768145080644640628027158a0602018c0e9001100be005802f0802049a017c00b0ba6100c3a9402b80160514054802122260004056805b00ba008c00d8ba710320f2410b8f4b04ae100c2028401013617642eb9119018a02943ec8e5b0c2a156c81889711319009e428884502b22122000c00b042e01b409d83cf0016085c036813b07a6002c0128217028a3d9400081c7043a021c01b80110392039c7bd4025811a007605d8065002100060058217037a01b409d801d0c12000405d401d801605147b281bd042e01b409d83a3158a444c0878025003a1d4c27b85e50e02279c0994025862a314200ec00b037a085c036813b07462b148898145021e3d94100823109561f642e885d3003a161c2c78387071214ac27f8073010100761d7838101da0202006c00b015e0022005c01d00160024012802f001a009a005c0650015007600e80c0804b0f1c01a401d879200d200ac2411295002e01280b28013005403d806b174201840188b9300122c7c5cf4009801200745ce803b173611a45c9806100620dc40158ba307d607a2004c00914da00745ce8a6f00762e6c030800b00b22e5a01dc3c9001100ae110802a803b01840378209002201d400e83ad172a01c48458b9a803b01d4008803b009213ac2f783c90166014400e802a809301bc024816100ed0126008806f078e2e545948725110201241e48b5f17a901de00883c9173501d6037801100ea047c81c87290e4e3c94756807709d62e943428b6101c901de00a8077002201f42f4805080fb01c4037807d0faa01ea03ac07100de00445e787d500e901f605f806e80ef01dc5d1407b972a0f1c008407780de2e7c00880770e523c94871807480ef004481c83c9005501d61e38b9480e30f24008406f974201ae1e5800880c7282481d891880c32dec01dc015015a0022019c47b09ae00cc4968874804f00ec21287d103ee009a02cc05f2085002e0058b6480af246c505903b1365014635d87e4809f0194076404d92c22574366895e809702b4012402b81c22f4a012c03500560034076802480731c64759402b87ae0302012c4d70056033a006c0b10069002e21c83e5084a12fc23487950f361e843d587bd1d5a33bc1c7822f0946118c04f8487001600340278051068219b430e82a520b20dd439e84fb0bfd007626b8a1c8023002401a8025003a004c036813b079e00d4029804d0286004c036813b00722b74008841f13820dbc0fa81f1000e05b4104809303321ca4098875b028a06f488e8137082e067410e883f085e012c3208056809b01340098011083e001c082816d09ae11bc1049008809b00d4009804c803b002400e813b004a004420f81fb0fa10096012800880af16640f58efb057e05a485a85c90349015602a83d502d9015601a85a1009b01b41e7813a805700ac105403b80562f72017c02b1935009e0158c96802b00ac5c44011800200d400a800300020f540088034804b00140558034802b004c008c06d0275000e0158002800300d4055800101ee06ac0028039005e14141c583a5003a000407b83d1002a0f3c01a9127007600440ea821b0892048c01380250c02182c0f1827f0d561a341ad8984804f014c17b823306aa177403f8138804b172400f81a3055e06d409981ca802300d400a800101ee0074017850500720e2c012803b010a0e942e183d1023e004432281071fca078c08c806f046e046c0d080a71e9500961d2803900a60a1c17b814304660d542ee8b35019205f2008c03b007200bc282838b074a007400080f707a200541e78035224e05b402a80870072000401a9127002a172408f838b074a007407b83d1079e014c0b080930e523c943ad802712da00940b8816f0522099400f831d06520c440878145002213bc22581a9108e0134374865d07fd013611a86b90e05009e2e4803500a6013401381a503462b141578325062e06f40e5832709de055a02ac12b010e172408f80930e521c84792875b1d26013401a8053004e069405e82651c4602a409a8fd3020901360b4816f036a0a440e58265056a04dc2cc8ab3219607b201dc3cf000d00be1e883cf006a00bc0b5808902ce03e474c87ef1b0607c4049402f87a205b4043800520721ca47928e99026d007601583cf00050006015802f003a0f3c01a8039000600041c5803b014e15ba01dc02b0072000401a83cf0006004c1e9897104320e2c017801d224e014c01d80a7009a17742ec80b90c4e400c0a48063035212b483f8e8101020acc3e7404d805600d401c801d079e000c00080a700a60e2c01d801303620f4c4b88219002a396c22a804d00c213ba01dc039128218c429d808280030f3c00e8015006a0ebc1d2803b028a000201dc02b006a0f3c1d78015003a000c00980ab12e208641d280a700fa00ec13d800100aa0204494804c80ab3b8c33486071cb62f3437b8f60807700ac01a83cf002a000c00980ab12e208641d2803900a6015c01d404d809a213c4d0845f13250136026884d08b22662026c45308a2215a01dc11d025622fc45e845308a220e487988c4805f00ac00e8015079e) (q (ReplayFast.packedGroup 6 0xf2c003400580c2013a001c01d002a01b4365801300060c8418d831f061200740028009001a18dc201840500ca042c25b830b002e29cc219806e801b3edc00f86ad0069002602a8013063e0c6c03680030d9619dc19b8082800b015400e8013063e0c6c03686cb00063ba404682b100ca007c31b86a50cee0022001c003042e000c00e80050096004c00685e70432019400a83211185003600e8013000a012c008803315a6003400c832900f10066009801d00960014008803315a600340328936801b0c8401340058006085c002801d00960862002c00500ca085c0014005800a015400e804b001a289a00bc0550d96004c3528677080a00243e18084801b1b2c009830902220034046810a801b004c00e8309022200c431e80098806101418540038006003403d400380aa000c1e58401002e002436585f10385005e00b86cb078e004c00484050802087c00a880b011a021402083450091005e02a80130d96088a004c0130d96005c361823b00760a1c13c80590011005e00880170026015c0258019079601942018405134a260436b89b4803316fc10c40178d960ac440580590021004e009800505621b2c405836b06da004400b805900320f644c885ed00b9006600c86cb000a004c15883571dd2004435681bb00a2019402e824b078e1d943b380350e463c44335803f00363d0c034802d18b9006e02a854b029a2ed462b802d00d10066365800500260ac4008836d002e1ab419b822d00a201742f385db0aee15e401e4005802a009403b80150009005e143827900b5004e00880570032004c000c0010039004e00e804b0022004c36580230d9201c401480230d961b240088013003600bc00e86cb00460dac00b875f006a0084364804b002608442198343063201f40154029805e007400b80230d961b2440580130bda1d7c02482a1080e018a011c217002d006e569804c802f015400e804b009e015403f86cb06d600bc035806506ae004400e804b078e005c7168ff10e5239e400d8e4d1afa012200dc38d010d005e02a80290a961ca43928e790cd641cc10e8049002e1f1c724401780aa152c3948e7920e6087401a802106ae01d4014807309a2006c6f88d750bce042418e8016803700a4039854b0e5239e4839821d1e4a014c0df8e990a0a1c5c02a80350046006c01080491b5e35fc4b6810880ff007404580550096013a035c6cb0d9200740258011002601ac038c40b00e2138c086406b80aa1b2c364801309e2018e2718292805f004402a86cb005e1e64017806b0026018c01e406b80aa1b2c257840309e5018e2038056805f1b2c77482b3002601ac047807f01221b2c017835701261b644eb823d1362056c031409388c2297a03fc02f012228744ea823d134a100403f4091880a015a047c02f011e221c42e8885047a1b3442888890132220a047c02f011e223c43186d3111a224c04c823d10b1023e36786d9111621844488099047a215a035c06b00ee100402e406b802625342a9894480af01dc02e401d80d60072009c05500ae000c02b8013003b014400e407f8d96017403f836a811b0ad47744019880a3df4200801881170944006408780aa393471686391901015e2028401080628741e5840508060194043805701130d5c00a40578796019420286cb0112015c50582b51dd2054c4994089880a1b2c3678015056a2304774903b126a054c48e40879366269436e86cf130223044da4085856a0db2000c0550001020e86c801e810301546e6407f842a014203ec05502222032003c055022e0154003816d00a20584002407b80aa000a03bc3d900a101d610487408083157c02085390b1501ce0898edb01d501561e4805480e3102402e406f8c561d7c52d803480db0f2c035c3d900390146025805107a604ea032c0650096028c0b6406592260824145401580ca100c2008405143a27cc0ac8931005e0052033c0d7057603ca032c40308021014032802f00cd006600c8a1c80cf28744f98159126101962018401080a0f2c006804b143a27cc4e58065047e26340ae806b11e901964f989cb0672019c5198065145a192c0d7823f131a086451a89f302ea063c4f1824d052a1df43b687770196038c790886e80cf28d450e89cb13e6195c11f898d00ce06cc036803303261e4c037406d939608fc4c681cf0431019e32b8a3513e601b42b0806f11f6019a037c175031e16ec4f1406d80b60adc033406b8652086a032c57700c9019e4378461146500564e5801513e501960d982b900b5013e0328005001a03a4002800d078e10ac496804f049d019626b84cb18f90186002800100220f2402e4011801a004202fc22503f2092202ec0650175016e03281e080b301940ed403380ca077a004c0330011010683482a08057010401540318062042a01bc3a7006d014e12f854a80173fd4005405180da002a024c819001500ee83c800a806f406400540358152002a019c053001500c60a2800a805f029c005402b92062462013c21912e2228a000c00b015a002c00080af001203a4076812b144e084a000c00b015e03b41e483c7079a10ac20180010066300a000c00b0002100c3a98401028a009c02f881904b2049a013c00b015e0024076803100520f241e3842b079600ac01388f7011e1c943358067008e34da013c0291ade082404887250cd6) (ReplayFast.packedGroup 4 0x11002e168400a801900ee000400b85a10006006c07480068007004c0008017001a082401b87d0800300040018023002e01dc00080270a961c9433587290eb6082401a8033002616643e88edd1ef2276c3148423001e010c02281c50a163bb47e1840d067a0b0c3c282630eaa1a0c8244003802e1684032801f0016000c0108077002600142a587250cd603a47bc89db037614140048590800701dc00080250006007401d803f0055004e00b85a100a200040148017007a00342a5802d0e52007473c8039008200ba000c017000201dc351803c8003005c2d0801300a2011c0008031223e152a009c9df002e01dc0b1803c800f004c003400d801a01d2020c00d00bd00de02a90fe803b00dc00e403f801a034a01ec0550026315a001c0550006321201dc00300aa39fa01cc055002638ba01ac055168500ce02a8b3e8063015463e402f80260202016c055002638aa015c055000637da014c05500263852013c05518c9009600180551ca1008e02a8dd8804317bc00e401f874e007200dc05518fd005e0368016803300341234017802a005c02a80b6802f004c6a0401580a20012009c3c700390036044801c800b0154002400980ce21ba003c05518ae00e4640400380aa004c36580030d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24382 : (runProg 6 (evenMask 217) (s24382,get4 s24382 0) p24382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),Z5735,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 (R u72 Z2050 72) 102),(R (R Z6909 u10 10) u74 74),(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,⟨(R u121 Z2930 121),Z7691,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z187,Z5033,Z187,Z187⟩,⟨(R u91 Z1383 91),Z6040,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2339,Z7024,Z2339,Z2339⟩,⟨Z3166,Z7845,Z3166,Z3166⟩⟩,⟨⟨Z642,Z5165,Z642,Z642⟩,⟨Z1526,Z6362,Z1526,Z1526⟩,⟨(R u121 Z2529 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3312⟩,⟨⟨Z906,(R Z5460 u56 56),Z906,Z906⟩,⟨(R u102 Z1749 102),Z6722,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2688,Z7366,Z2688,Z2688⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1150 24),(R Z5772 u36 36),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u44 Z2118 44),(R Z6946 u85 85),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2950 57),Z7743,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z324 u8 8),Z5072,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1402 27),Z6077,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R (R Z7047 u10 10) u74 74),Z2401,Z2401⟩,Z3202⟩,⟨⟨(R u16 Z687 16),Z5191,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1542,Z6494,Z1542,Z1542⟩,⟨Z2565,(R (R (R Z7221 u10 10) u74 74) u85 85),Z2565,Z2565⟩,Z3372⟩,⟨⟨Z931,Z5485,Z931,Z931⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6761 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2753,(R Z7498 u85 85),Z2753,Z2753⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4914,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1206 24),(R Z5798 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2211,(R Z6968 u85 85),Z2211,Z2211⟩,⟨(R u121 Z2982 121),Z7772,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z429 u10 10),Z5095,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1455,Z6106,Z1455,Z1455⟩,⟨Z2437,Z7119,Z2437,Z2437⟩,Z3257⟩,⟨⟨Z761,Z5370,Z761,Z761⟩,⟨(R u27 Z1572 27),Z6578,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2604,(R (R Z7254 u10 10) u74 74),Z2604,Z2604⟩,Z3470⟩,⟨⟨(R u24 Z1002 24),Z5521,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1881 37),Z6843,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2801 u117 117),(R Z7578 u85 85),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4976,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1330 u10 10),(R Z5870 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),Z7000,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3096,Z7805,Z3096,Z3096⟩⟩,⟨⟨Z565,Z5131,Z565,Z565⟩,⟨Z1506,(R (R Z6201 u10 10) u74 74),Z1506,Z1506⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7147,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5414 u56 56),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z6654,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2647,(R (R Z7279 u10 10) u74 74),Z2647,Z2647⟩,Z3543⟩,⟨⟨(R Z1040 u88 88),Z5606,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1961 37),(R Z6888 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2887,(R Z7604 u85 85),Z2887,Z2887⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1111 24),(R Z5747 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u72 Z2056 72),(R (R Z6914 u10 10) u74 74),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2934 121),Z7700,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5041,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1388 91),(R Z6049 u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),Z7028,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3174⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5175,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1530,Z6378,Z1530,Z1530⟩,⟨Z2544,(R (R Z7182 u10 10) u74 74),Z2544,Z2544⟩,Z3316⟩,⟨⟨Z914,(R Z5465 u36 36),Z914,Z914⟩,⟨(R u102 Z1757 102),(R (R Z6731 u10 10) u74 74),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2695,Z7374,Z2695,Z2695⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3891,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1156 24),(R Z5776 u36 36),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u44 Z2131 44),Z6953,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2954 57),Z7754,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5078 u36 36),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1421 91),Z6083,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2407,Z7058,Z2407,Z2407⟩,Z3208⟩,⟨⟨Z707,Z5215,Z707,Z707⟩,⟨Z1546,Z6538,Z1546,Z1546⟩,⟨Z2582,(R (R (R Z7225 u10 10) u74 74) u85 85),Z2582,Z2582⟩,Z3378⟩,⟨⟨Z935,Z5492,Z935,Z935⟩,⟨Z1851,Z6771,Z1851,Z1851⟩,⟨(R (R Z2774 u38 38) u56 56),Z7528,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4955,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5839 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R Z2220 u108 108),Z6983,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7782,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),Z5104,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1470,Z6130,Z1470,Z1470⟩,⟨(R u44 Z2441 44),Z7132,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3262⟩,⟨⟨Z770,(R Z5377 u36 36),Z770,Z770⟩,⟨(R u91 Z1586 91),Z6594,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2620,(R (R Z7259 u10 10) u74 74),Z2620,Z2620⟩,Z3489⟩,⟨⟨(R u24 Z1008 24),(R Z5542 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6857,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R Z2830 u56 56),(R Z7588 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5008 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1351,Z5953,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z7005,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3102 u108 108),Z7809,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5139,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1510,(R (R Z6222 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2464,Z7151,Z2464,Z2464⟩,Z3295⟩,⟨⟨Z830,(R Z5421 u36 36),Z830,Z830⟩,⟨(R Z1655 u80 80),Z6667,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2662,(R (R Z7283 u10 10) u74 74),Z2662,Z2662⟩,Z3550⟩,⟨⟨Z1065,Z5624,Z1065,Z1065⟩,⟨(R u37 Z1971 37),Z6895,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2893,(R Z7609 u85 85),Z2893,Z2893⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,Z5751,Z1139,Z1139⟩,⟨(R u57 Z2070 57),(R Z6919 u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2939 121),Z7730,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5055,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z6062,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z7034,Z2374,Z2374⟩,Z3181⟩,⟨⟨Z671,(R Z5179 u56 56),Z671,Z671⟩,⟨Z1534,Z6398,Z1534,Z1534⟩,⟨Z2553,(R (R Z7207 u10 10) u74 74),Z2553,Z2553⟩,Z3326⟩,⟨⟨Z921,(R Z5472 u36 36),Z921,Z921⟩,⟨(R Z1787 u36 36),(R (R Z6750 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2699,Z7386,Z2699,Z2699⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4657 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R Z5782 u36 36),Z1193,Z1193⟩,⟨(R Z2168 u74 74),Z6957,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2974 121),Z7758,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z392 72),(R Z5084 u56 56),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1425 91),Z6088,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,Z7091,Z2427,Z2427⟩,Z3219⟩,⟨⟨(R Z722 u74 74),(R (R Z5273 u36 36) u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1550,Z6550,Z1550,Z1550⟩,⟨Z2587,(R (R Z7242 u10 10) u74 74),Z2587,Z2587⟩,Z3385⟩,⟨⟨(R u91 Z967 91),(R Z5503 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1865 u108 108),Z6829,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2792,Z7536,Z2792,Z2792⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4959,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5849 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),Z6991,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7786,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z5116,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),Z6147,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u16 Z2445 16),Z7136,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3268⟩,⟨⟨(R u16 Z780 16),(R Z5381 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1596 91),Z6612,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2627,(R (R Z7263 u10 10) u74 74),Z2627,Z2627⟩,Z3508⟩,⟨⟨Z1025,Z5552,Z1025,Z1025⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6871,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2841,(R Z7593 u85 85),Z2841,Z2841⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5020 u36 36),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1357 u74 74),(R Z5978 u85 85),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2287 37),Z7010,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3112 57),Z7816,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5151 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1514,(R (R Z6227 u10 10) u74 74),Z1514,Z1514⟩,⟨(R (R Z2484 u80 80) u108 108),Z7161,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3303⟩,⟨⟨(R u65 Z866 65),Z5432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6682,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,(R (R Z7289 u10 10) u74 74),Z2677,Z2677⟩,Z3566⟩,⟨⟨Z1095,(R Z5710 u36 36),Z1095,Z1095⟩,⟨Z2011,Z6899,Z2011,Z2011⟩,⟨(R Z2907 u88 88),(R Z7619 u85 85),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5760 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6924,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7737,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z5064,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u27 Z1398 27),Z6068,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R Z7042 u10 10) u74 74),Z2389,Z2389⟩,Z3193⟩,⟨⟨Z679,(R Z5187 u56 56),Z679,Z679⟩,⟨Z1538,(R Z6426 u85 85),Z1538,Z1538⟩,⟨Z2558,(R (R Z7213 u10 10) u74 74),Z2558,Z2558⟩,Z3352⟩,⟨⟨Z926,Z5478,Z926,Z926⟩,⟨Z1811,(R (R Z6756 u10 10) u74 74),Z1811,Z1811⟩,⟨(R u37 Z2710 37),(R Z7491 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4906,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5787 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),(R Z6963 u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2978 121),Z7762,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5091,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1429 91),Z6096,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2433 u103 103),(R Z7101 u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3239⟩,⟨⟨(R u16 Z728 16),Z5321,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1558 27),Z6566,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,(R (R Z7249 u10 10) u74 74),Z2592,Z2592⟩,Z3425⟩,⟨⟨Z985,Z5507,Z985,Z985⟩,⟨(R Z1870 u108 108),Z6837,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u102 Z2796 102),Z7544,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4964,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5853 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),Z6996,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3074,Z7793,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z554 91),Z5124,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R (R (R Z6182 u10 10) u74 74) u85 85),Z1502,Z1502⟩,⟨Z2449,Z7142,Z2449,Z2449⟩,Z3276⟩,⟨⟨(R u16 Z787 16),(R Z5404 u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z6619,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2642,(R (R Z7269 u10 10) u74 74),Z2642,Z2642⟩,Z3519⟩,⟨⟨Z1035,(R Z5582 u56 56),Z1035,Z1035⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6877,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7599 u85 85),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3784⟩⟩,⟨⟨⟨Z181,Z5026,Z181,Z181⟩,⟨(R u91 Z1379 91),(R (R Z6033 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2299,Z7014,Z2299,Z2299⟩,⟨(R u121 Z3138 121),Z7836,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z624,(R Z5155 u36 36),Z624,Z624⟩,⟨Z1518,Z6250,Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z7167,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3308⟩,⟨⟨Z892,Z5443,Z892,Z892⟩,⟨(R (R Z1733 u36 36) u38 38),Z6710,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2683,Z7353,Z2683,Z2683⟩,Z3574⟩,⟨⟨(R u24 Z1099 24),(R Z5716 u36 36),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z6904 u10 10) u74 74) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2911 u88 88),(R Z7623 u85 85),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1108 24),Z5736,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 (R u72 Z2052 72) 102),(R (R Z6911 u10 10) u74 74),(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,⟨(R u121 Z2931 121),Z7693,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z191,(R Z5038 u56 56),Z191,Z191⟩,⟨(R u91 Z1384 91),Z6045,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,Z7025,Z2341,Z2341⟩,⟨Z3167,Z7846,Z3167,Z3167⟩⟩,⟨⟨Z643,Z5171,Z643,Z643⟩,⟨Z1527,Z6366,Z1527,Z1527⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7178 u10 10) u74 74),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3313⟩,⟨⟨Z909,Z5461,Z909,Z909⟩,⟨(R u102 Z1750 102),Z6723,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2690,Z7367,Z2690,Z2690⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1151 24),(R Z5773 u36 36),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2119 44),Z6949,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2951 57),Z7744,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z326,Z5073,Z326,Z326⟩,⟨(R u27 Z1403 27),Z6078,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R (R Z7049 u10 10) u74 74),Z2403,Z2403⟩,Z3204⟩,⟨⟨Z691,Z5192,Z691,Z691⟩,⟨Z1543,Z6498,Z1543,Z1543⟩,⟨Z2571,(R (R (R Z7222 u10 10) u74 74) u85 85),Z2571,Z2571⟩,Z3373⟩,⟨⟨Z932,Z5487,Z932,Z932⟩,⟨Z1847,(R (R Z6762 u10 10) u74 74),Z1847,Z1847⟩,⟨Z2758,Z7522,Z2758,Z2758⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4917 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1212 24),Z5799,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2214,(R Z6969 u85 85),Z2214,Z2214⟩,⟨Z2998,Z7773,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z443 65),(R Z5098 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1461,Z6114,Z1461,Z1461⟩,⟨Z2438,Z7128,Z2438,Z2438⟩,Z3258⟩,⟨⟨Z764,Z5372,Z764,Z764⟩,⟨(R u91 Z1580 91),Z6579,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,(R (R Z7255 u10 10) u74 74),Z2616,Z2616⟩,Z3472⟩,⟨⟨Z1005,(R Z5528 u56 56),Z1005,Z1005⟩,⟨(R u37 Z1885 37),Z6844,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R Z7579 u85 85),Z2806,Z2806⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4977,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1331 u10 10),(R Z5871 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7001,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z3099 u108 108),Z7806,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z570 16),(R Z5134 u56 56),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1507,(R (R Z6202 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7148,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3291⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5415,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1645,Z6658,Z1645,Z1645⟩,⟨Z2649,(R (R Z7280 u10 10) u74 74),Z2649,Z2649⟩,Z3545⟩,⟨⟨(R Z1041 u88 88),(R (R Z5613 u36 36) u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1962 37),Z6891,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2888,(R Z7606 u85 85),Z2888,Z2888⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R Z5748 u56 56),Z1114,Z1114⟩,⟨(R u72 Z2057 72),(R (R Z6915 u10 10) u74 74),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 Z2935 121),Z7701,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5051 u56 56),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1389 91),(R Z6051 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),Z7029,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3175⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5176,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1531,Z6382,Z1531,Z1531⟩,⟨Z2547,(R (R Z7187 u10 10) u74 74),Z2547,Z2547⟩,Z3317⟩,⟨⟨Z916,(R Z5466 u36 36),Z916,Z916⟩,⟨(R Z1762 u97 97),Z6740,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2696,Z7375,Z2696,Z2696⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4341,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1158 24),(R Z5778 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2164 u108 108),Z6954,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2955 57),Z7755,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z380 72),Z5081,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1422 91),Z6084,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2414,Z7085,Z2414,Z2414⟩,Z3209⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5221,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1547,Z6545,Z1547,Z1547⟩,⟨Z2583,(R (R Z7238 u10 10) u74 74),Z2583,Z2583⟩,Z3380⟩,⟨⟨(R u27 Z941 27),Z5493,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1854,(R Z6808 u85 85),Z1854,Z1854⟩,⟨(R (R Z2776 u38 38) u56 56),Z7529,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4956 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5843 u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R Z2221 u108 108),Z6986,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7783,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z512,Z5108,Z512,Z512⟩,⟨Z1477,Z6131,Z1477,Z1477⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7133,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3264⟩,⟨⟨(R Z771 u80 80),(R (R Z5378 u36 36) u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),Z6605,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,(R (R Z7260 u10 10) u74 74),Z2621,Z2621⟩,Z3491⟩,⟨⟨Z1013,(R (R Z5547 u36 36) u56 56),Z1013,Z1013⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6859,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R Z2831 u56 56),(R Z7589 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5012 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1354 u74 74),Z5955,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2281 37),Z7006,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3103 u108 108),Z7811,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5141,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1511,(R (R Z6223 u10 10) u74 74),Z1511,Z1511⟩,⟨Z2469,Z7158,Z2469,Z2469⟩,Z3297⟩,⟨⟨(R u1 Z836 1),Z5422,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6669,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7284 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3551⟩,⟨⟨Z1066,Z5661,Z1066,Z1066⟩,⟨(R u37 Z1972 37),Z6896,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2896,(R Z7610 u85 85),Z2896,Z2896⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1140,Z5752,Z1140,Z1140⟩,⟨(R u57 Z2076 57),Z6921,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),Z7733,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5056,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1394,Z6063,Z1394,Z1394⟩,⟨(R u102 Z2375 102),(R (R Z7037 u10 10) u74 74),(R u102 Z2375 102),(R u102 Z2375 102)⟩,Z3182⟩,⟨⟨(R u16 Z673 16),Z5180,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1535,(R Z6410 u85 85),Z1535,Z1535⟩,⟨Z2554,(R (R Z7209 u10 10) u74 74),Z2554,Z2554⟩,Z3339⟩,⟨⟨Z922,Z5473,Z922,Z922⟩,⟨(R Z1788 u36 36),(R (R (R Z6751 u10 10) u74 74) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2703 37),Z7387,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4659 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,(R (R Z5783 u36 36) u56 56),Z1194,Z1194⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z6960 u85 85),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2975 121),Z7759,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5085,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1426 91),Z6092,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7092,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3232⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z5308 u56 56),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1551,Z6554,Z1551,Z1551⟩,⟨Z2588,(R (R Z7243 u10 10) u74 74),Z2588,Z2588⟩,Z3388⟩,⟨⟨(R u91 Z971 91),(R Z5504 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1866 u108 108),Z6830,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u102 Z2793 102),Z7540,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4961,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5850,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),Z6992,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7787,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z5117 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),Z6158,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2446 44),Z7137,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩,⟨⟨(R u16 Z781 16),(R Z5386 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1597 91),Z6613,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2630,(R (R Z7266 u10 10) u74 74),Z2630,Z2630⟩,Z3512⟩,⟨⟨Z1029,(R Z5555 u56 56),Z1029,Z1029⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6872,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2850,(R Z7594 u85 85),Z2850,Z2850⟩,Z3763⟩⟩,⟨⟨⟨Z175,Z5021,Z175,Z175⟩,⟨(R u27 Z1368 27),Z5999,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2290 37),Z7011,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3117 57),Z7817,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5152 u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1515,(R (R Z6230 u10 10) u74 74),Z1515,Z1515⟩,⟨(R Z2485 u80 80),Z7162,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3304⟩,⟨⟨(R Z878 u85 85),Z5434,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6698,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2679,(R (R Z7290 u10 10) u74 74),Z2679,Z2679⟩,Z3568⟩,⟨⟨(R u24 Z1096 24),(R (R Z5713 u36 36) u56 56),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6900,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2908 u88 88),(R Z7620 u85 85),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5767 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z6926,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7738,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z300,Z5065,Z300,Z300⟩,⟨(R u27 Z1399 27),Z6070,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R (R Z7043 u10 10) u74 74),Z2392,Z2392⟩,Z3195⟩,⟨⟨Z680,(R Z5188 u56 56),Z680,Z680⟩,⟨Z1539,(R Z6430 u85 85),Z1539,Z1539⟩,⟨Z2559,(R (R (R Z7217 u10 10) u74 74) u85 85),Z2559,Z2559⟩,Z3353⟩,⟨⟨Z927,Z5479,Z927,Z927⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6758 u10 10) u74 74),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u37 Z2716 37),(R Z7493 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4910,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5788 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2179 44),(R Z6965 u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2979 121),Z7766,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5092 u36 36),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1430 91),Z6098,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7103 u85 85),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3245⟩,⟨⟨(R u16 Z729 16),(R Z5323 u56 56),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1560 27),Z6570,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2593,(R (R Z7251 u10 10) u74 74),Z2593,Z2593⟩,Z3441⟩,⟨⟨Z989,Z5508,Z989,Z989⟩,⟨(R u37 Z1878 37),Z6838,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2797,Z7554,Z2797,Z2797⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4965,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5857 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),Z6997,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3089,Z7794,Z3089,Z3089⟩⟩,⟨⟨(R u91 Z557 91),Z5125,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1503,(R (R Z6190 u10 10) u74 74),Z1503,Z1503⟩,⟨(R u16 Z2450 16),Z7143,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3277⟩,⟨⟨(R u16 Z790 16),(R Z5408 u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z6620,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2644,(R (R Z7270 u10 10) u74 74),Z2644,Z2644⟩,Z3524⟩,⟨⟨(R Z1036 u88 88),Z5587,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1957 102),Z6880,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2857 u103 103),(R Z7600 u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3786⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5027,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1380 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z7015,Z2329,Z2329⟩,⟨(R u121 Z3144 121),Z7839,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z628,(R Z5156 u36 36),Z628,Z628⟩,⟨Z1519,Z6254,Z1519,Z1519⟩,⟨(R u57 Z2499 57),Z7170,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3309⟩,⟨⟨Z894,Z5452,Z894,Z894⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6714 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2684,Z7354,Z2684,Z2684⟩,Z3575⟩,⟨⟨Z1102,Z5718,Z1102,Z1102⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6906 u10 10) u74 74),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2914 57),(R Z7628 u85 85),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1109 24),Z5737,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u102 (R u72 Z2053 72) 102),(R (R Z6912 u10 10) u74 74),(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,⟨(R u121 Z2932 121),Z7696,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5039,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1385 91),Z6047,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,Z7026,Z2345,Z2345⟩,Z3172⟩,⟨⟨Z647,Z5172,Z647,Z647⟩,⟨Z1528,Z6369,Z1528,Z1528⟩,⟨Z2541,(R (R Z7179 u10 10) u74 74),Z2541,Z2541⟩,Z3314⟩,⟨⟨Z910,Z5462,Z910,Z910⟩,⟨Z1752,Z6725,Z1752,Z1752⟩,⟨Z2692,Z7371,Z2692,Z2692⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1152 24),(R Z5774 u36 36),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2128 44),Z6950,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2952 57),Z7745,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z331 72),Z5074,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1404 27),Z6079,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R (R Z7050 u10 10) u74 74),Z2404,Z2404⟩,Z3205⟩,⟨⟨Z705,Z5208,Z705,Z705⟩,⟨Z1544,Z6534,Z1544,Z1544⟩,⟨Z2574,(R (R (R Z7223 u10 10) u74 74) u85 85),Z2574,Z2574⟩,Z3375⟩,⟨⟨Z933,(R Z5490 u56 56),Z933,Z933⟩,⟨Z1848,(R (R Z6763 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2762,Z7525,Z2762,Z2762⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4922,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5819 u56 56),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2217 u108 108),(R Z6970 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2999,Z7774,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z5099,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1467,(R Z6118 u85 85),Z1467,Z1467⟩,⟨(R u16 Z2439 16),Z7129,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3259⟩,⟨⟨Z765,(R Z5375 u36 36),Z765,Z765⟩,⟨(R u91 Z1584 91),Z6586,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2618,(R (R Z7256 u10 10) u74 74),Z2618,Z2618⟩,Z3473⟩,⟨⟨(R u24 Z1006 24),Z5536,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6848,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2827 u56 56),(R Z7584 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3743⟩⟩,⟨⟨⟨Z141,Z5003,Z141,Z141⟩,⟨Z1344,Z5878,Z1344,Z1344⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7003,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3100,Z7807,Z3100,Z3100⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z5136,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1508,(R (R Z6203 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u16 Z2455 16),Z7149,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3293⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5417,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6665,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2651,(R (R Z7281 u10 10) u74 74),Z2651,Z2651⟩,Z3546⟩,⟨⟨Z1057,(R Z5615 u36 36),Z1057,Z1057⟩,⟨(R u37 Z1969 37),Z6892,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2890,(R Z7607 u85 85),Z2890,Z2890⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1115,(R Z5749 u56 56),Z1115,Z1115⟩,⟨Z2064,(R (R Z6916 u10 10) u74 74),Z2064,Z2064⟩,⟨(R u121 Z2937 121),Z7702,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z247,(R Z5052 u56 56),Z247,Z247⟩,⟨(R u91 Z1390 91),(R Z6052 u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),Z7030,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3178⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5177,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1532,Z6386,Z1532,Z1532⟩,⟨Z2548,(R (R (R Z7202 u10 10) u74 74) u85 85),Z2548,Z2548⟩,Z3319⟩,⟨⟨Z918,(R (R Z5469 u36 36) u56 56),Z918,Z918⟩,⟨Z1765,Z6742,Z1765,Z1765⟩,⟨Z2697,Z7376,Z2697,Z2697⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4355 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1164,(R (R Z5779 u36 36) u56 56),Z1164,Z1164⟩,⟨(R (R Z2165 u74 74) u108 108),Z6955,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2956 57),Z7756,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z383 72),Z5082,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1423 91),Z6085,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2415,Z7087,Z2415,Z2415⟩,Z3210⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5223,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1548,Z6546,Z1548,Z1548⟩,⟨Z2585,(R (R Z7239 u10 10) u74 74),Z2585,Z2585⟩,Z3382⟩,⟨⟨(R u27 Z945 27),Z5494,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1856,(R Z6810 u85 85),Z1856,Z1856⟩,⟨(R (R Z2777 u38 38) u56 56),Z7531,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4957,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5847 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6989,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7784,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z5111 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1483,Z6134,Z1483,Z1483⟩,⟨Z2443,Z7134,Z2443,Z2443⟩,Z3265⟩,⟨⟨(R Z773 u80 80),(R Z5379 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1591 91),Z6606,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,(R (R Z7261 u10 10) u74 74),Z2623,Z2623⟩,Z3495⟩,⟨⟨Z1018,(R Z5548 u36 36),Z1018,Z1018⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6860,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2837,(R Z7591 u85 85),Z2837,Z2837⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5014 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1355,(R (R Z5961 u10 10) u74 74),Z1355,Z1355⟩,⟨(R u37 Z2284 37),Z7007,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),Z7812,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z5144 u56 56),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1512,(R (R Z6224 u10 10) u74 74),Z1512,Z1512⟩,⟨(R Z2482 u108 108),Z7159,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3298⟩,⟨⟨(R u1 Z842 1),(R Z5427 u56 56),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6670,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7285 u10 10) u74 74),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3563⟩,⟨⟨Z1067,(R Z5670 u36 36),Z1067,Z1067⟩,⟨(R u37 Z1973 37),Z6897,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2897,(R Z7611 u85 85),Z2897,Z2897⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1141,(R Z5754 u36 36),Z1141,Z1141⟩,⟨Z2086,Z6922,Z2086,Z2086⟩,⟨(R u121 Z2942 121),Z7735,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z272 u38 38),Z5059,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1395 27),Z6065,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R (R Z7039 u10 10) u74 74),Z2382,Z2382⟩,Z3184⟩,⟨⟨(R u16 Z674 16),(R Z5183 u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1536,(R Z6414 u85 85),Z1536,Z1536⟩,⟨Z2555,(R (R Z7211 u10 10) u74 74),Z2555,Z2555⟩,Z3341⟩,⟨⟨Z924,Z5474,Z924,Z924⟩,⟨(R Z1789 u36 36),(R (R Z6754 u10 10) u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2706 37),Z7394,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4679 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z5784 u36 36) u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2170,(R Z6961 u85 85),Z2170,Z2170⟩,⟨(R u121 Z2976 121),Z7760,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5089,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1427 91),Z6093,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7097 u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3233⟩,⟨⟨Z724,(R Z5309 u56 56),Z724,Z724⟩,⟨Z1552,Z6558,Z1552,Z1552⟩,⟨Z2589,(R (R Z7247 u10 10) u74 74),Z2589,Z2589⟩,Z3390⟩,⟨⟨(R u91 Z977 91),(R Z5505 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1867,Z6833,Z1867,Z1867⟩,⟨Z2794,Z7541,Z2794,Z2794⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4962 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5851,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),Z6993,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7788,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z5120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z6177 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u44 Z2447 44),Z7139,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3271⟩,⟨⟨(R u16 Z783 16),(R Z5399 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1598 91),Z6615,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,(R (R Z7267 u10 10) u74 74),Z2632,Z2632⟩,Z3515⟩,⟨⟨Z1030,(R Z5568 u56 56),Z1030,Z1030⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6873,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7595 u85 85),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5022,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1377 27),Z6005,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z7012,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),Z7833,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z5153 u36 36) u56 56),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1516,Z6238,Z1516,Z1516⟩,⟨(R (R Z2486 u80 80) u108 108),Z7163,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3305⟩,⟨⟨Z883,(R Z5439 u56 56),Z883,Z883⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6701,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2681,(R Z7326 u85 85),Z2681,Z2681⟩,Z3570⟩,⟨⟨(R u24 Z1097 24),(R Z5714 u36 36),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6901 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2909 u88 88),(R Z7621 u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R Z5770 u36 36) u56 56),Z1148,Z1148⟩,⟨(R (R Z2112 u97 97) u109 109),Z6928,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2947 57),Z7740,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z322 u8 8),Z5066,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1400 27),Z6071,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2394,(R (R Z7044 u10 10) u74 74),Z2394,Z2394⟩,Z3198⟩,⟨⟨(R u16 Z685 16),(R Z5189 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1540,(R Z6434 u85 85),Z1540,Z1540⟩,⟨Z2560,(R (R (R Z7218 u10 10) u74 74) u85 85),Z2560,Z2560⟩,Z3357⟩,⟨⟨Z929,Z5480,Z929,Z929⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6759 u10 10) u74 74),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u37 Z2719 37),(R Z7495 u85 85),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4911 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1202 24),Z5789,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2207,(R Z6966 u85 85),Z2207,Z2207⟩,⟨(R u121 Z2980 121),Z7770,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,Z5093,Z406,Z406⟩,⟨Z1446,Z6100,Z1446,Z1446⟩,⟨Z2435,(R Z7104 u85 85),Z2435,Z2435⟩,Z3246⟩,⟨⟨(R u16 Z732 16),Z5366,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1564 27),Z6572,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R (R Z7252 u10 10) u74 74),Z2594,Z2594⟩,Z3443⟩,⟨⟨(R u24 Z995 24),Z5510,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1879 37),Z6840,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u102 Z2798 102),Z7555,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4972,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z5863 u56 56),Z1307,Z1307⟩,⟨(R u44 Z2236 44),Z6998,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3091,Z7803,Z3091,Z3091⟩⟩,⟨⟨(R u91 Z558 91),Z5127,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,(R (R Z6194 u10 10) u74 74),Z1504,Z1504⟩,⟨(R u16 Z2451 16),Z7144,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3280⟩,⟨⟨(R u16 Z793 16),(R Z5412 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u24 Z1621 24),Z6625,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2645,(R (R Z7271 u10 10) u74 74),Z2645,Z2645⟩,Z3525⟩,⟨⟨(R Z1037 u88 88),(R Z5588 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1959 37),(R (R Z6884 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7601 u85 85),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5028,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1381 91),(R (R Z6035 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2332,Z7022,Z2332,Z2332⟩,⟨(R (R Z3155 u109 109) u117 117),Z7840,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z639,Z5158,Z639,Z639⟩,⟨Z1520,Z6258,Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z7171,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3310⟩,⟨⟨Z898,(R Z5454 u36 36),Z898,Z898⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6718 u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2685,Z7362,Z2685,Z2685⟩,Z3577⟩,⟨⟨Z1104,Z5725,Z1104,Z1104⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6907 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),(R Z7629 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1110 24),(R Z5739 u56 56),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u72 Z2055 72),(R (R Z6913 u10 10) u74 74),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2933 121),Z7699,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5040,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1387 91),Z6048,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z7027,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3173⟩,⟨⟨(R Z665 u69 69),(R Z5174 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,Z6371,Z1529,Z1529⟩,⟨Z2542,(R (R Z7180 u10 10) u74 74),Z2542,Z2542⟩,Z3315⟩,⟨⟨Z913,Z5463,Z913,Z913⟩,⟨(R u102 Z1755 102),Z6728,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2694,Z7373,Z2694,Z2694⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3883,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u24 Z1154 24),(R (R Z5775 u36 36) u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2129 44),Z6951,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2953 57),Z7746,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z334 72),Z5077,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1420,Z6081,Z1420,Z1420⟩,⟨Z2406,(R (R Z7051 u10 10) u74 74),Z2406,Z2406⟩,Z3207⟩,⟨⟨Z706,Z5214,Z706,Z706⟩,⟨Z1545,Z6536,Z1545,Z1545⟩,⟨Z2580,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2580,Z2580⟩,Z3376⟩,⟨⟨Z934,Z5491,Z934,Z934⟩,⟨Z1850,Z6770,Z1850,Z1850⟩,⟨Z2771,Z7526,Z2771,Z2771⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4937,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5820,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2219 u108 108),Z6982,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7775,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z5100,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,Z6126,Z1469,Z1469⟩,⟨(R u44 Z2440 44),Z7131,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3260⟩,⟨⟨Z768,(R Z5376 u36 36),Z768,Z768⟩,⟨(R u91 Z1585 91),Z6590,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2619,(R (R Z7257 u10 10) u74 74),Z2619,Z2619⟩,Z3475⟩,⟨⟨(R u24 Z1007 24),(R Z5538 u56 56),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6853,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨(R Z2829 u56 56),(R Z7585 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5005,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1348,Z5922,Z1348,Z1348⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7004,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3101 u108 108),Z7808,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z582 16),(R Z5138 u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1509,(R (R Z6204 u10 10) u74 74),Z1509,Z1509⟩,⟨Z2463,Z7150,Z2463,Z2463⟩,Z3294⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5420,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1654 u88 88),Z6666,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2656,(R (R Z7282 u10 10) u74 74),Z2656,Z2656⟩,Z3547⟩,⟨⟨Z1063,(R Z5616 u36 36),Z1063,Z1063⟩,⟨(R u37 Z1970 37),Z6893,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2891,(R Z7608 u85 85),Z2891,Z2891⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1138,Z5750,Z1138,Z1138⟩,⟨(R u57 Z2067 57),Z6918,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),Z7721,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5054,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),Z6061,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u102 Z2370 102),Z7031,(R u102 Z2370 102),(R u102 Z2370 102)⟩,Z3180⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5178,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1533,Z6390,Z1533,Z1533⟩,⟨Z2552,(R (R Z7205 u10 10) u74 74),Z2552,Z2552⟩,Z3322⟩,⟨⟨Z920,(R Z5470 u36 36),Z920,Z920⟩,⟨(R Z1786 u36 36),(R (R Z6748 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2698,Z7384,Z2698,Z2698⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4563 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1174,(R Z5780 u36 36),Z1174,Z1174⟩,⟨(R (R Z2166 u74 74) u108 108),Z6956,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2973 121),Z7757,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z386 72),Z5083,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1424 91),Z6087,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z7090,Z2418,Z2418⟩,Z3211⟩,⟨⟨(R Z721 u80 80),(R Z5264 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1549,Z6547,Z1549,Z1549⟩,⟨Z2586,(R (R Z7240 u10 10) u74 74),Z2586,Z2586⟩,Z3384⟩,⟨⟨(R u27 Z954 27),Z5496,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1860,(R Z6812 u85 85),Z1860,Z1860⟩,⟨(R u102 Z2791 102),Z7533,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4958,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5848 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z6990,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7785,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z534,Z5115,Z534,Z534⟩,⟨(R Z1494 u85 85),Z6145,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u16 Z2444 16),Z7135,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3267⟩,⟨⟨(R u16 Z778 16),(R Z5380 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1592 91),Z6607,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2626,(R (R Z7262 u10 10) u74 74),Z2626,Z2626⟩,Z3496⟩,⟨⟨Z1019,(R Z5550 u36 36),Z1019,Z1019⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6870,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨Z2839,(R Z7592 u85 85),Z2839,Z2839⟩,Z3754⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5017 u36 36) u56 56),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1356 u74 74),(R (R Z5963 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2285 37),Z7008,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3111 57),Z7815,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5146,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1513,(R (R Z6225 u10 10) u74 74),Z1513,Z1513⟩,⟨(R (R Z2483 u80 80) u108 108),Z7160,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3299⟩,⟨⟨(R u65 Z859 65),Z5431,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6671,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2674,(R (R Z7288 u10 10) u74 74),Z2674,Z2674⟩,Z3564⟩,⟨⟨Z1068,(R Z5671 u36 36),Z1068,Z1068⟩,⟨(R u37 Z1974 37),Z6898,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2902,(R Z7618 u85 85),Z2902,Z2902⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z5757 u36 36) u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z6923,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),Z7736,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z287 72),Z5062,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1396 27),Z6067,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R (R (R Z7040 u10 10) u74 74) u85 85),Z2388,Z2388⟩,Z3186⟩,⟨⟨(R u16 Z675 16),Z5184,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1537,(R Z6420 u85 85),Z1537,Z1537⟩,⟨Z2557,(R (R Z7212 u10 10) u74 74),Z2557,Z2557⟩,Z3351⟩,⟨⟨Z925,(R Z5477 u56 56),Z925,Z925⟩,⟨Z1799,(R (R Z6755 u10 10) u74 74),Z1799,Z1799⟩,⟨(R u37 Z2708 37),Z7395,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4904,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5785 u36 36) u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2172 44),(R Z6962 u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2977 121),Z7761,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5090,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1428 91),Z6095,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7099 u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3234⟩,⟨⟨(R u16 Z726 16),Z5316,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1554 27),Z6562,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2590,(R (R Z7248 u10 10) u74 74),Z2590,Z2590⟩,Z3403⟩,⟨⟨(R u91 Z980 91),Z5506,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1869 u108 108),Z6836,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2795 102),Z7543,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4963,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5852,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),Z6995,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3052,Z7790,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z548 91),(R Z5123 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,(R (R Z6178 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u44 (R u16 Z2448 16) 44),Z7140,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3274⟩,⟨⟨(R u16 Z784 16),Z5401,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,Z6617,Z1606,Z1606⟩,⟨Z2639,(R (R Z7268 u10 10) u74 74),Z2639,Z2639⟩,Z3517⟩,⟨⟨Z1031,(R Z5581 u56 56),Z1031,Z1031⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6875,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7597 u85 85),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5025 u56 56),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u91 Z1378 91),Z6007,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2294 37),Z7013,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),Z7835,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z618,(R Z5154 u36 36),Z618,Z618⟩,⟨Z1517,(R Z6242 u85 85),Z1517,Z1517⟩,⟨(R (R Z2487 u80 80) u108 108),Z7164,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3307⟩,⟨⟨Z887,Z5441,Z887,Z887⟩,⟨Z1712,Z6703,Z1712,Z1712⟩,⟨Z2682,(R Z7328 u85 85),Z2682,Z2682⟩,Z3572⟩,⟨⟨(R u24 Z1098 24),(R Z5715 u36 36),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6903 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2910 u88 88),(R Z7622 u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1149 24),(R Z5771 u36 36),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2117,Z6929,Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z7742,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z323 u8 8),Z5070,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1401 27),Z6072,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,(R (R Z7045 u10 10) u74 74),Z2398,Z2398⟩,Z3199⟩,⟨⟨(R u16 Z686 16),Z5190,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1541,(R Z6446 u85 85),Z1541,Z1541⟩,⟨Z2563,(R (R (R Z7219 u10 10) u74 74) u85 85),Z2563,Z2563⟩,Z3359⟩,⟨⟨Z930,Z5481,Z930,Z930⟩,⟨(R Z1815 u97 97),(R (R Z6760 u10 10) u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2720 37),(R Z7496 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4913,Z88,Z88⟩,⟨(R u24 Z1203 24),Z5793,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,(R Z6967 u85 85),Z2209,Z2209⟩,⟨(R u121 Z2981 121),Z7771,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z417 1),Z5094,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1447,(R (R Z6102 u10 10) u74 74),Z1447,Z1447⟩,⟨(R u44 Z2436 44),Z7118,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3251⟩,⟨⟨(R u16 Z733 16),(R Z5369 u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1566 27),Z6577,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,(R (R Z7253 u10 10) u74 74),Z2600,Z2600⟩,Z3469⟩,⟨⟨(R u24 Z1001 24),(R Z5517 u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1880 37),Z6842,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u102 Z2799 102),Z7564,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4975 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,(R Z5869 u56 56),Z1329,Z1329⟩,⟨(R u44 Z2239 44),Z6999,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3093,Z7804,Z3093,Z3093⟩⟩,⟨⟨Z560,(R Z5128 u36 36),Z560,Z560⟩,⟨Z1505,(R (R Z6197 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u44 Z2452 44),Z7146,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3283⟩,⟨⟨(R u16 Z796 16),(R Z5413 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z6627,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2646,(R (R Z7278 u10 10) u74 74),Z2646,Z2646⟩,Z3539⟩,⟨⟨(R Z1038 u88 88),Z5596,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1960 37),Z6887,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2886,(R Z7602 u85 85),Z2886,Z2886⟩,Z3789⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5029,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1382 91),(R (R Z6036 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2335,Z7023,Z2335,Z2335⟩,⟨Z3158,Z7842,Z3158,Z3158⟩⟩,⟨⟨Z640,Z5164,Z640,Z640⟩,⟨Z1524,Z6263,Z1524,Z1524⟩,⟨(R u121 Z2523 121),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3311⟩,⟨⟨Z905,Z5457,Z905,Z905⟩,⟨(R Z1737 u38 38),Z6721,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2686,Z7364,Z2686,Z2686⟩,Z3579⟩,⟨⟨Z1105,(R Z5734 u56 56),Z1105,Z1105⟩,⟨(R u102 Z2049 102),(R (R Z6908 u10 10) u74 74),(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨(R u57 Z2929 57),Z7688,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24382 ok24382)
