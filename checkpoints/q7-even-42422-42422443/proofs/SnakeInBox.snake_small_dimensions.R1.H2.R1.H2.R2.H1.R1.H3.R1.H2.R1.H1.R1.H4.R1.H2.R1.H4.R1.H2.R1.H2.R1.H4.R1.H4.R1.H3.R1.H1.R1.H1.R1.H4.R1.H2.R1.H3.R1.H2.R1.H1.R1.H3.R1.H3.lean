import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 57349) (lf 57349)) (node (lf 128654538801314) (lf 9297870667660967264284) (lf 128654538801314) (lf 128654538801314)) (node (lf 16711868629) (lf 1112510065246175268) (lf 16711868629) (lf 16711868629)) (node (lf 2040055) (lf 9445471640749164757018) (lf 2040055) (lf 2040055))) (node (node (lf 96217938927759) (lf 1080971124227833896) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859460773) (lf 6641602578033813061672) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862815) (lf 999877188910170120) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 130849266253892) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120409073901723) (lf 1035951072684589152) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221912093) (lf 9298185928430976794668) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121016361) (lf 1071934784021839884) (lf 8121016361) (lf 8121016361)) (lf 3326217)) (node (node (lf 1297089471254331416) (lf 1080959577745129518) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 581699) (lf 129754385448968) (lf 581699) (lf 581699)) (node (lf 140203773485231) (lf 8707556835206096961550) (lf 140203773485231) (lf 140203773485231)) (lf 3162439))) (node (node (node (lf 1597573) (lf 125357412974692) (lf 1597573) (lf 1597573)) (node (lf 15906349229) (lf 8264916049926136627228) (lf 15906349229) (lf 15906349229)) (node (lf 6376104027) (lf 135804450734148) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 1071941381092065306) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 9298023796645367906344) (lf 1564839) (lf 1564839)) (node (lf 141302345490653) (lf 84667093172232) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 1062971565098647622) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51131384569883) (lf 1144046255204073483) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 9371900858127027437632) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846282987) (lf 999883785980035084) (lf 16846282987) (lf 16846282987)) (lf 3375385)) (node (node (lf 88253503491431971867082756) (lf 1117018061578109028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876611) (lf 12013043724) (lf 876611) (lf 876611)) (node (lf 8657969261) (lf 999877188910628878) (lf 8657969261) (lf 8657969261)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 1135014318682636312) (lf 2483200005) (lf 2483200005)) (node (lf 3154485289) (lf 9298023790048298139676) (lf 3154485289) (lf 3154485289)) (node (lf 1810525) (lf 140746079264838) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 990882084149575716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 117110136316053) (lf 878307492936286266) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 9150620980841263448104) (lf 12953526453) (lf 12953526453)) (node (lf 6778806341) (lf 999902477677985800) (lf 6778806341) (lf 6778806341)) (lf 141304359002361)) (node (node (lf 120956816408724) (lf 1080949682140479516) (lf 120956816408724) (lf 120956816408724)) (node (lf 4228341807) (lf 9150666047623862812768) (lf 4228341807) (lf 4228341807)) (node (lf 139104127639781) (lf 1062952873400696844) (lf 139104127639781) (lf 139104127639781)) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 9150287705672744402968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16175079569) (lf 738668407637180430) (lf 16175079569) (lf 16175079569)) (node (lf 2023603) (lf 738671707447132180) (lf 2023603) (lf 2023603)) (lf 3195245))) (node (node (node (lf 1188972292462395396) (lf 954870333990141982) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 483379) (lf 6420223629252828135454) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 90162369495048) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527037) (lf 1071960072789721148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1677910025) (lf 963886881576763476) (lf 1677910025) (lf 1677910025)) (node (lf 12685107355) (lf 8412553061706957799468) (lf 12685107355) (lf 12685107355)) (node (lf 7449927779) (lf 1062970465587003400) (lf 7449927779) (lf 7449927779)) (lf 141303956119745)) (node (node (lf 855771350710796430) (lf 1116985076229275688) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 98415820259336) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 1071977664975962124) (lf 69826572574767) (lf 69826572574767)) (lf 3522871)) (node (node (lf 8486285992611741450374) (lf 9371729699350954491928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916693) (lf 1112492471986126868) (lf 14295916693) (lf 14295916693)) (node (lf 7852564533) (lf 999880487445512212) (lf 7852564533) (lf 7852564533)) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 107212988088350) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 7822176177757792567324) (lf 1417261) (lf 1417261)) (node (lf 1843413) (lf 135802303053884) (lf 1843413) (lf 1843413)) (node (lf 2039929) (lf 8707709964190497603610) (lf 2039929) (lf 2039929))) (node (node (lf 95668115996815) (lf 878300894926897196) (lf 95668115996815) (lf 95668115996815)) (node (lf 9002857885867424759956) (lf 8855211866882985787432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008928926708973726) (lf 693635708220506120) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106334) (lf 1071977664975962180) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 981886983818403986) (lf 1144037463741677664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899516968988) (lf 8855247898978539700270) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121098281) (lf 846758097832804364) (lf 8121098281) (lf 8121098281)) (lf 3260685)) (node (node (lf 1335331) (lf 1080969473349779520) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 135805658841096) (lf 1859779) (lf 1859779)) (node (lf 1144046262788374702) (lf 8781388847497343172622) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3293511))) (node (node (node (lf 1335443) (lf 138551552508028) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 7084333436405832597532) (lf 7449468967) (lf 7449468967)) (node (lf 8255168603) (lf 130849266237491) (lf 8255168603) (lf 8255168603)) (node (lf 17114816731) (lf 8781650062872800903194) (lf 17114816731) (lf 17114816731))) (node (node (lf 46732801187861) (lf 1135014320159031342) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023591) (lf 9298113868637915480104) (lf 2023591) (lf 2023591)) (node (lf 1843421) (lf 1071941381091704840) (lf 1843421) (lf 1843421)) (node (lf 70926889590897) (lf 1153051255569743942) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 4093878285) (lf 1144052856904466556) (lf 4093878285) (lf 4093878285)) (node (lf 103915996946589) (lf 9298167925027583557696) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941613) (lf 846766893925957644) (lf 1941613) (lf 1941613)) (lf 3195163)) (node (node (lf 88255274414894044227608580) (lf 1117024658647875696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925315) (lf 7986528268) (lf 1925315) (lf 1925315)) (node (lf 17248952559) (lf 8707854072781503954958) (lf 17248952559) (lf 17248952559)) (lf 3277149))) (node (node (node (lf 1105927) (lf 878300893853155356) (lf 1105927) (lf 1105927)) (node (lf 7583686697) (lf 8855446047466539712540) (lf 7583686697) (lf 7583686697)) (node (lf 53332555767837) (lf 1071977669606621276) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 1153011673150832676) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7822230218758660702340) (lf 1080971125435793466) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 9298275998224501112872) (lf 12953526441) (lf 12953526441)) (node (lf 7852564549) (lf 4698177544) (lf 7852564549) (lf 7852564549)) (lf 141304358969585)) (node (node (lf 2080595983) (lf 756691608480841758) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 9372063005305799114848) (lf 8523341871) (lf 8523341871)) (node (lf 132507057823917) (lf 120952453627916) (lf 132507057823917) (lf 132507057823917)) (lf 3244337)) (node (node (lf 3154452519) (lf 8264852997332330070040) (lf 3154452519) (lf 3154452519)) (node (lf 14698602707) (lf 1112492471583473678) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 846758098504220692) (lf 1859795) (lf 1859795)) (lf 3342701))) (node (node (node (lf 122891) (lf 1116999920575774750) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 9371702681051725103134) (lf 1532083) (lf 1532083)) (node (lf 1008927827197329564) (lf 120952453169160) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345131196) (lf 1062952873400778812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 1080980471888609364) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 1071978764487606280) (lf 6912794663) (lf 6912794663)) (lf 9482770506746634698944)) (node (node (lf 999903581552427150) (lf 864785696119324716) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575997) (lf 98416625664008) (lf 8657575997) (lf 8657575997)) (node (lf 69826438291503) (lf 1153043558988234764) (lf 69826438291503) (lf 69826438291503)) (lf 3195197)) (node (node (lf 2751766537) (lf 7822284261949826400280) (lf 2751766537) (lf 2751766537)) (node (lf 16443416725) (lf 135799618715668) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 8191345242015231868948) (lf 16712114389) (lf 16712114389)) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 107214061830190) (lf 548871) (lf 548871)) (node (lf 4094009357) (lf 8855193845887406506012) (lf 4094009357) (lf 4094009357)) (node (lf 1745049) (lf 1153024870713393212) (lf 1745049) (lf 1745049)) (node (lf 17249018041) (lf 990876586591420442) (lf 17249018041) (lf 17249018041))) (node (node (lf 1543675923) (lf 1026927928967725100) (lf 1543675923) (lf 1543675923)) (node (lf 1515699) (lf 8855220874082240544808) (lf 1515699) (lf 1515699)) (node (lf 1843297) (lf 990873288056143880) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1153043558988234820) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1946378253) (lf 1135032463510175844) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472891) (lf 9150593962542034059310) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449976939) (lf 999880487445102604) (lf 7449976939) (lf 7449976939)) (lf 3211535)) (node (node (lf 1368227) (lf 1008922874427998292) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 140754065293320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211053) (lf 8781496933888400261134) (lf 7584211053) (lf 7584211053)) (lf 3244363))) (node (node (node (lf 1089541) (lf 878300893584719896) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 6862999529118679597084) (lf 11745419407) (lf 11745419407)) (node (lf 16846135515) (lf 140754065293380) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 846766894597242916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 83418980840616371656237060) (lf 954870335466537012) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 8855446054063609479208) (lf 3825639465) (lf 3825639465)) (node (lf 6913040483) (lf 90164651393032) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525313) (lf 9445732885811436437596) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 51129237020685) (lf 1080947483117223960) (lf 51129237020685) (lf 51129237020685)) (node (lf 7084401006900703232156) (lf 9150666030031676768320) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68727060930605) (lf 999889283538255884) (lf 68727060930605) (lf 68727060930605)) (lf 3326235)) (node (node (lf 125905692598437) (lf 1144050654458658936) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449731143) (lf 129754385448972) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 6936669407425293664276) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3211615))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 7583834157) (lf 8855464061865049227292) (lf 7583834157) (lf 7583834157)) (node (lf 12839366271999406669852) (lf 1153043562411065438) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 9445723847825856102436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 7084333445201925619756) (lf 16711622825) (lf 16711622825)) (node (lf 134706081079461) (lf 130849266237448) (lf 134706081079461) (lf 134706081079461)) (lf 141304358772929)) (node (node (lf 6375596047) (lf 774711504548495400) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 9150666049822886068324) (lf 17114341567) (lf 17114341567)) (node (lf 1080994218402152620) (lf 140746078846988) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391797)) (node (node (lf 11745435815) (lf 8264898033328603856920) (lf 11745435815) (lf 11745435815)) (node (lf 1744981) (lf 990890333842407438) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8781496937186935144468) (lf 2007157) (lf 2007157)) (lf 3285391))) (node (node (node (lf 1206988891270258698) (lf 878296496611885096) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538661720085) (lf 7084333437505344225310) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 140746078388232) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 8707854098070271393852) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 32437673631771) (lf 1008923977362178134) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 8265105209906579554348) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255434215590) (lf 1153052355081388040) (lf 135255434215590) (lf 135255434215590)) (lf 3318163)) (node (node (lf 4362330137) (lf 1026915282704957484) (lf 4362330137) (lf 4362330137)) (node (lf 106115624304824) (lf 12013043720) (lf 106115624304824) (lf 106115624304824)) (node (lf 110621361578709332567834670) (lf 666610814739972110) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3350935)) (node (node (lf 335881) (lf 9150666008041444212760) (lf 335881) (lf 335881)) (node (lf 52232641470535) (lf 1112519959777230868) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549813) (lf 8707863083279293595668) (lf 16980549813) (lf 16980549813)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 116561319952468) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 6641602571436743295004) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950489) (lf 7986528324) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 1153006175592677402) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 2023609) (lf 7896071247040891846696) (lf 2023609) (lf 2023609)) (node (lf 8657838173) (lf 1153002877057400840) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841377) (lf 999920069864292422) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 33537051025429) (lf 1135033563021803622) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 7084387492795500675124) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906726115) (lf 846761396367736844) (lf 15906726115) (lf 15906726115)) (lf 3326223)) (node (node (lf 29140078370853) (lf 1117015862554853472) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 135800021008396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 925807) (lf 1062927584633323534) (lf 925807) (lf 925807)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 1026927927625547800) (lf 4630585349) (lf 4630585349)) (node (lf 16040452239) (lf 7822284264148849655836) (lf 16040452239) (lf 16040452239)) (node (lf 14967070875) (lf 129754385449030) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 999889283538518052) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86321931657349) (lf 1080971125033140276) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 8486529186987256873000) (lf 4362543129) (lf 4362543129)) (node (lf 15504007331) (lf 1071946878649925640) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 8781713150650979549278) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 121506572230805) (lf 864776900026302492) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808193998979228) (lf 9372062987713613070400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788193594314407980) (lf 103358656905228) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178789)) (node (node (lf 125906229502117) (lf 7084252369413516525592) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731087) (lf 140749501890572) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 8707556838504631844884) (lf 2007251) (lf 2007251)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667130412) (lf 9150666010240467468316) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 123709890978005) (lf 1153057310265835630) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224653533) (lf 103358791188540) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429708439) (lf 1080971125838446656) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 6862999537914772619308) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134155788370084) (lf 129749620408328) (lf 134155788370084) (lf 134155788370084)) (lf 141304224686305)) (node (node (lf 105014032031887) (lf 1008898685172187176) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 9372081028500401651824) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 130849266253836) (lf 1957999) (lf 1957999)) (lf 3522869)) (node (node (lf 15503515811) (lf 8855211858086892765208) (lf 15503515811) (lf 15503515811)) (node (lf 12544308438262509879364) (lf 1062927585371848718) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566565) (lf 1062930883168206868) (lf 8389566565) (lf 8389566565)) (lf 3391859))) (node (node (node (lf 9961593105863866925062) (lf 963877533915988008) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568007182266614972436) (lf 8855301933377975222302) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825364418591) (lf 846754799297871880) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 9445804925813288452156) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85232590957989897410068490) (lf 1117010368419266646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064438813) (lf 8855446056262632734764) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121016421) (lf 78069889089548) (lf 8121016421) (lf 8121016421)) (lf 3211529)) (node (node (lf 6509797401) (lf 1135001673762045996) (lf 6509797401) (lf 6509797401)) (node (lf 140750441922744) (lf 135804450734088) (lf 140750441922744) (lf 140750441922744)) (node (lf 132507192090799) (lf 8707529813608332689422) (lf 132507192090799) (lf 132507192090799)) (lf 3227973)) (node (node (lf 12349415590) (lf 7822131141761518780444) (lf 12349415590) (lf 12349415590)) (node (lf 14430134423) (lf 1071955127940530202) (lf 14430134423) (lf 14430134423)) (node (lf 991351) (lf 9445795896623801139220) (lf 991351) (lf 991351)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 116561319460875) (lf 90117) (lf 90117)) (node (lf 128655344124076) (lf 9371657643955939688476) (lf 128655344124076) (lf 128655344124076)) (node (lf 14430150809) (lf 1062947929356861476) (lf 14430150809) (lf 14430150809)) (node (lf 2089207) (lf 846761396904886298) (lf 2089207) (lf 2089207))) (node (node (lf 96217938911367) (lf 1116999921246863400) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 7084324435803647606824) (lf 134702859460757) (lf 134702859460757)) (node (lf 140202699612319) (lf 1062927584632881160) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 140746078863428) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 837756402579759250) (lf 1080987068958376032) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661785629) (lf 9150666019036560490540) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098341) (lf 1152999578522468364) (lf 8121098341) (lf 8121098341)) (lf 3178765)) (node (node (lf 10625756967207314882584) (lf 1008905282241953844) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 680003) (lf 129750358917128) (lf 680003) (lf 680003)) (node (lf 140203773452463) (lf 6936714440123032567822) (lf 140203773452463) (lf 140203773452463)) (lf 3211591))) (node (node (node (lf 1204359) (lf 126456924602470) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 8855211860285916020764) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241869907) (lf 122052099473459) (lf 6241869907) (lf 6241869907)) (node (lf 16980599003) (lf 1153006175592693786) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 1035935128356700206) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564823) (lf 9371810772940340330536) (lf 1564823) (lf 1564823)) (node (lf 1843423) (lf 990876586591076360) (lf 1843423) (lf 1843423)) (node (lf 70927023743073) (lf 1071978764487606342) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1946329101) (lf 1144046259834699888) (lf 1946329101) (lf 1946329101)) (node (lf 106115557073053) (lf 8412724209487914467392) (lf 106115557073053) (lf 106115557073053)) (node (lf 1958123) (lf 1062934181702746124) (lf 1958123) (lf 1958123)) (lf 3408153)) (node (node (lf 88255274414894044227608610) (lf 1080990364070707302) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 876635) (lf 7986511884) (lf 876635) (lf 876635)) (node (lf 1056881) (lf 1062927584633339918) (lf 1056881) (lf 1056881)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 1144021517937393688) (lf 4630683653) (lf 4630683653)) (node (lf 4362461229) (lf 9371810766343270563868) (lf 4362461229) (lf 4362461229)) (node (lf 68725987057755) (lf 140754065293382) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 999889283538534436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6641530511650192507012) (lf 954870335869190202) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 9150666016837537234984) (lf 12416622761) (lf 12416622761)) (node (lf 7852630117) (lf 1062952873400696840) (lf 7852630117) (lf 7852630117)) (lf 141304359002353)) (node (node (lf 120958896808090) (lf 1116978479159509020) (lf 120958896808090) (lf 120958896808090)) (node (lf 4228341791) (lf 9298240000213807661152) (lf 4228341791) (lf 4228341791)) (node (lf 130307900350637) (lf 1071960072789655564) (lf 130307900350637) (lf 130307900350637)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 6198817661073102192664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16107962512) (lf 738668412200583182) (lf 16107962512) (lf 16107962512)) (node (lf 2056419) (lf 8707601874500905631764) (lf 2056419) (lf 2056419)) (lf 3244397))) (node (node (node (lf 1188972293469052934) (lf 963877533244899358) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 417827) (lf 7084306415907579953182) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 103358119641096) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 1153024867290349628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677893641) (lf 1008922877850550356) (lf 1677893641) (lf 1677893641)) (node (lf 16845873339) (lf 8265006130714777223212) (lf 16845873339) (lf 16845873339)) (node (lf 6913024071) (lf 1071977664975962120) (lf 6913024071) (lf 6913024071)) (lf 141303419248833)) (node (node (lf 999886538786652302) (lf 1134999474738790440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 135799215603720) (lf 532543) (lf 532543)) (node (lf 69826438324327) (lf 1153042459476590604) (lf 69826438324327) (lf 69826438324327)) (lf 3359035)) (node (node (lf 1384489) (lf 7084360455804573614104) (lf 1384489) (lf 1384489)) (node (lf 121510330785941) (lf 98416223354900) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 1062930883168223252) (lf 7852433461) (lf 7852433461)) (lf 3375481)))) (node (node (node (node (lf 90119) (lf 107213659177000) (lf 90119) (lf 90119)) (node (lf 4094009381) (lf 8264898035527627112476) (lf 4094009381) (lf 4094009381)) (node (lf 16711950549) (lf 990895284127760444) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515448) (lf 8781496940485470027802) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 95668115988614) (lf 878304193461829676) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 9150359772062875484200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1144037465621479582) (lf 738671705165299720) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099734106302) (lf 1153042459476590660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983952621714) (lf 1035953271707844708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557187765) (lf 8265006131814288850990) (lf 106115557187765) (lf 106115557187765)) (node (lf 1621357445350457384) (lf 81368424022028) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3293453)) (node (node (lf 11208532131) (lf 1116998270368809024) (lf 11208532131) (lf 11208532131)) (node (lf 1459221260487139394) (lf 140746078707720) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1144046262788341934) (lf 9445471634152094990350) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342663))) (node (node (node (lf 1597587) (lf 139651064135806) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 8855220867485170778140) (lf 7449600047) (lf 7449600047)) (node (lf 6376087579) (lf 130853897093188) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 8781713113267584204826) (lf 17114816699) (lf 17114816699))) (node (node (lf 83417800140907063963435012) (lf 1144021519413788718) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361316282518) (lf 8855401018067335692328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821469) (lf 1153006175592333320) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 1153052355081388102) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6241361933) (lf 756688309945958424) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971885) (lf 9371954901322555981888) (lf 139100905971885) (lf 139100905971885)) (node (lf 68726792478821) (lf 90164517175308) (lf 68726792478821) (lf 68726792478821)) (lf 3244315)) (node (node (lf 99517413499043) (lf 1135039057157390448) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925339) (lf 16576462860) (lf 1925339) (lf 1925339)) (node (lf 17248952557) (lf 8707863079980758712334) (lf 17248952557) (lf 17248952557)) (lf 3293533))) (node (node (node (lf 1006706695) (lf 878304192388087836) (lf 1006706695) (lf 1006706695)) (node (lf 7583834159) (lf 9150593952646429409308) (lf 7583834159) (lf 7583834159)) (node (lf 68725987057693) (lf 1112519964609069148) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 8191345250811324891172) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 7822230220957683957892) (lf 1116999922454822970) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 9372062974519473537064) (lf 12953526425) (lf 12953526425)) (node (lf 6778560549) (lf 120952453627912) (lf 6778560549) (lf 6778560549)) (lf 141304358969569)) (node (node (lf 4228112411) (lf 864777999537930270) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 9372081019704308629600) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091565) (lf 122052099473420) (lf 139104396091565) (lf 139104396091565)) (lf 3260721)) (node (node (lf 6912548903) (lf 8855148807692109463576) (lf 6912548903) (lf 6912548903)) (node (lf 14430134419) (lf 78069889392654) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8117414150532183326740) (lf 1859763) (lf 1859763)) (lf 3162479))) (node (node (node (lf 221195) (lf 1135014319085289502) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 7895981169550786134046) (lf 1466531) (lf 1466531)) (node (lf 1135030266232520860) (lf 122052099014664) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345000124) (lf 1071960072789737532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416393365) (lf 1117009268907638868) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 8265096202707324796972) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407143526567) (lf 1153043558988234760) (lf 131407143526567) (lf 131407143526567)) (lf 9482770504547611443392)) (node (node (lf 2080612377) (lf 954857688666898476) (lf 2080612377) (lf 2080612377)) (node (lf 532537) (lf 135800021008392) (lf 532537) (lf 532537)) (node (lf 61029808201775) (lf 1071986461069115404) (lf 61029808201775) (lf 61029808201775)) (lf 3277117)) (node (node (lf 335909) (lf 8265006119719660945432) (lf 335909) (lf 335909)) (node (lf 134705007206549) (lf 990890334245060628) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114357) (lf 8707854076080038838292) (lf 16712114357) (lf 16712114357)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 107214464483380) (lf 286731) (lf 286731)) (node (lf 7315365933) (lf 9150341751067296202780) (lf 7315365933) (lf 7315365933)) (node (lf 16711852185) (lf 1153057306910392380) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 999883785980379162) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812111379) (lf 1035935128222482476) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 8855247895680004816936) (lf 1564857) (lf 1564857)) (node (lf 70925010329693) (lf 999880487445102600) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 1071986461069115460) (lf 2105473) (lf 2105473))) (node (node (lf 4093878299) (lf 1144039662764933220) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 9371954891426951331886) (lf 103916399665325) (lf 103916399665325)) (node (lf 7449960547) (lf 1062930883167813644) (lf 7449960547) (lf 7449960547)) (lf 3244303)) (node (node (lf 15235080355) (lf 1135023663994601556) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 98415820259340) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084202605) (lf 78070023749646) (lf 70926084202605) (lf 70926084202605)) (lf 3260747))) (node (node (node (lf 872488965) (lf 878307490654584856) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 7084360458003596869660) (lf 16040452263) (lf 16040452263)) (node (lf 14832853147) (lf 120958292295750) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 8707709969688055742500) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 9150593959243499175976) (lf 3825639449) (lf 3825639449)) (node (lf 15504023779) (lf 990882084149297160) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 8781713149551467921500) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 51131384569877) (lf 1116976280136253464) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697964) (lf 9298239982621621616704) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68726792429613) (lf 1062939679260966924) (lf 68726792429613) (lf 68726792429613)) (lf 3178785)) (node (node (lf 125906229469349) (lf 1144052853481914492) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302181903) (lf 135805524606988) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 693635711039127572) (lf 2023669) (lf 2023669)) (lf 3277151))) (node (node (node (lf 4764852231) (lf 1080971123422527516) (lf 4764852231) (lf 4764852231)) (node (lf 7583834153) (lf 9150611967044938924060) (lf 7583834153) (lf 7583834153)) (node (lf 12839492374438441861148) (lf 1071986465699643500) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 8707863092075386617892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838725143) (lf 1008913531800387648) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 8264925065921484406828) (lf 16711622809) (lf 16711622809)) (node (lf 134156258156770) (lf 140746078846984) (lf 134156258156770) (lf 134156258156770)) (lf 141304224751857)) (node (node (lf 6375858207) (lf 783718703803252776) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 9150666050922397696102) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399415980) (lf 120952453644300) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3424565)) (node (node (lf 11342766215) (lf 8855193843688383250456) (lf 11342766215) (lf 11342766215)) (node (lf 51132995625029) (lf 999897533097164814) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 81368558632980) (lf 8389599349) (lf 8389599349)) (lf 3309935))) (node (node (node (lf 9887652997285959254020) (lf 878300894658461736) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93089501971846011145191444) (lf 8855220868584682405918) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 69825498701911) (lf 666610811518697480) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 8781641074365243818044) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 1026938375871692886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 8412679162496524402732) (lf 33539064504365) (lf 33539064504365)) (node (lf 135255904018598) (lf 666610811518697484) (lf 135255904018598) (lf 135255904018598)) (lf 3547567)) (node (node (lf 6509813785) (lf 1035922481959714860) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 16576446472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110620845065368920025317422) (lf 666610814874189838) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3547567)) (node (node (lf 101166412513444) (lf 6198817663272125448220) (lf 101166412513444) (lf 101166412513444)) (node (lf 52232641372183) (lf 846775146571595802) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 8781650059574266019860) (lf 16443547861) (lf 16443547861)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 117660831580246) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 6862963500321660567580) (lf 59927477723149) (lf 59927477723149)) (node (lf 2039961) (lf 16576462916) (lf 2039961) (lf 2039961)) (node (lf 8523833403) (lf 990876586591436826) (lf 8523833403) (lf 8523833403))) (node (node (lf 14161207443) (lf 1144021519279570988) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 1585337444088922204) (lf 738675003700232200) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023841345) (lf 1062970465587003462) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 51129237069845) (lf 1144040762276560998) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021021) (lf 7822284277342989189172) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 84666958954508) (lf 16846266603) (lf 16846266603)) (lf 3178773)) (node (node (lf 55528357437477) (lf 1135030261064368224) (lf 55528357437477) (lf 55528357437477)) (node (lf 745551) (lf 98417296834572) (lf 745551) (lf 745551)) (node (lf 8657969263) (lf 1071934784022282254) (lf 8657969263) (lf 8657969263)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 1035935126880305176) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 8265006121918684200988) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569883) (lf 135805524607046) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 1062939679261229092) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99516339658901) (lf 1116999922052169780) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 8855464068462118993960) (lf 8120705081) (lf 8120705081)) (node (lf 8634112179769926238370) (lf 1153011673150554120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926084087873) (lf 9445795937305731367006) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 121508719730843) (lf 954848892573876252) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592315) (lf 9372081002112122585152) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314358828) (lf 103358791122956) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195173)) (node (node (lf 125906229436549) (lf 8264843990133075312664) (lf 125906229436549) (lf 125906229436549)) (node (lf 1974497) (lf 140754065293324) (lf 1974497) (lf 1974497)) (node (lf 2007219) (lf 8781343814799604269076) (lf 2007219) (lf 2007219)) (lf 3514795))) (node (node (node (lf 91269532598407) (lf 878294296917508126) (lf 91269532598407) (lf 91269532598407)) (node (lf 1369155863667130408) (lf 9298239962830412316700) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 123709890977949) (lf 78066265194504) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653501) (lf 990895278289092668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429642887) (lf 1116999922857476160) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 7084360466799689891884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 130849266253832) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224686273)) (node (node (lf 122606218076303) (lf 1026913083681701928) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 62129856929839) (lf 140746078863372) (lf 62129856929839) (lf 62129856929839)) (lf 3359031)) (node (node (lf 11745419399) (lf 6641611576436974796824) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262509879316) (lf 1112518859862933518) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 1071938082557165588) (lf 8389566549) (lf 8389566549)) (lf 3424627))) (node (node (node (lf 9961593105864873598986) (lf 1008913530189774888) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103916265447573) (lf 8855446048566051340318) (lf 103916265447573) (lf 103916265447573)) (node (lf 105785658228184424664121374) (lf 78069889089544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711701987074490430) (lf 120952453644356) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 102815008792731) (lf 1135024766928781398) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 9298167914032467279916) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040425) (lf 78070023307276) (lf 6913040425) (lf 6913040425)) (lf 3227913)) (node (node (lf 6510092317) (lf 1144008873016803372) (lf 6510092317) (lf 6510092317)) (node (lf 140750441906360) (lf 122057803939848) (lf 140750441906360) (lf 140750441906360)) (node (lf 140203907735783) (lf 9445399576558056931342) (lf 140203907735783) (lf 140203907735783)) (lf 3260741)) (node (node (lf 12349415588) (lf 7895918118056491204636) (lf 12349415588) (lf 12349415588)) (node (lf 14967038103) (lf 1112519960179884058) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 738675005847797786) (lf 1040503) (lf 1040503)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 107212585435160) (lf 155653) (lf 155653)) (node (lf 128655344107682) (lf 6420223628153316507676) (lf 128655344107682) (lf 128655344107682)) (node (lf 2040023) (lf 1153019921904435236) (lf 2040023) (lf 2040023)) (node (lf 2023655) (lf 8117414153830718210074) (lf 2023655) (lf 2023655))) (node (node (lf 86871083442310) (lf 1135014319756378152) (lf 86871083442310) (lf 86871083442310)) (node (lf 6936804533563976614036) (lf 8264916056523206393896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202699579551) (lf 1071934784021839880) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 999920069864292420) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 981871590655615122) (lf 1117015865977405536) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 95507501207548606221221916) (lf 9372062976718496792620) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7584129065) (lf 693635708220506124) (lf 7584129065) (lf 7584129065)) (lf 3195149)) (node (node (lf 1297089473536049180) (lf 1008911879311720512) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 811075) (lf 135805524606984) (lf 811075) (lf 811075)) (node (lf 1144046262788374758) (lf 738668408912248846) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3227975))) (node (node (node (lf 1335431) (lf 131954482741360) (lf 1335431) (lf 1335431)) (node (lf 129754989961380) (lf 9297933718055750565916) (lf 129754989961380) (lf 129754989961380)) (node (lf 8255152219) (lf 122053777408068) (lf 8255152219) (lf 8255152219)) (node (lf 16980598971) (lf 8707854079378573721626) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190542357) (lf 1080971124630487086) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023615) (lf 8265096200508301541416) (lf 2023615) (lf 2023615)) (node (lf 17248821471) (lf 999883785980035080) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743041) (lf 1153043558988234822) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 4093878293) (lf 1135043458626453624) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472877) (lf 8855446067257749012544) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925347) (lf 1071941381091704844) (lf 1925347) (lf 1925347)) (lf 3522841)) (node (node (lf 88255274378863047984037892) (lf 1117019161089736806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063621130) (lf 16576446476) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363565) (lf 1071934784022298638) (lf 141303419363565) (lf 141303419363565)) (lf 3178845))) (node (node (node (lf 4630814725) (lf 878288799225069596) (lf 4630814725) (lf 4630814725)) (node (lf 7583686701) (lf 8265105201110486532124) (lf 7583686701) (lf 7583686701)) (node (lf 68725718605909) (lf 1112511168515915868) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 1062939679261245476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822122132367603810436) (lf 1008913531397734458) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 7315693637) (lf 1071960072789655560) (lf 7315693637) (lf 7315693637)) (lf 141304359002337)) (node (node (lf 120958896808084) (lf 1134992877669023772) (lf 120958896808084) (lf 120958896808084)) (node (lf 8523341883) (lf 9372026976508780085344) (lf 8523341883) (lf 8523341883)) (node (lf 139104127639725) (lf 1153024867290284044) (lf 139104127639725) (lf 139104127639725)) (lf 3178801)) (node (node (lf 8412526040113556504708) (lf 6641539518842936737816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839167571) (lf 846754799298174990) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8781388850795878055956) (lf 2056403) (lf 2056403)) (lf 3260781))) (node (node (node (lf 1188972293469052932) (lf 1008913529518686238) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 417811) (lf 8264898036627138740254) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 4563501064) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 990895278289109052) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410057) (lf 1026937276360065108) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393243) (lf 8486367059599694495788) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449927751) (lf 1153042459476590600) (lf 7449927751) (lf 7449927751)) (lf 9482770506747171700960)) (node (node (lf 999903581552459926) (lf 1144006673993547816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532541) (lf 98416222961672) (lf 532541) (lf 532541)) (node (lf 61030076833839) (lf 1062971565098647564) (lf 61030076833839) (lf 61030076833839)) (lf 3440955)) (node (node (lf 2751782921) (lf 8264952076524132401176) (lf 2751782921) (lf 2751782921)) (node (lf 16443482325) (lf 135799618699284) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 1071938082557181972) (lf 16980582645) (lf 16980582645)) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 94567664214060) (lf 155655) (lf 155655)) (node (lf 3020201997) (lf 8412471988117571960860) (lf 3020201997) (lf 3020201997)) (node (lf 15101239449) (lf 1112510066856788028) (lf 15101239449) (lf 15101239449)) (node (lf 17249018101) (lf 9445579727140221845530) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187982) (lf 878307491996762156) (lf 1187982) (lf 1187982)) (node (lf 516119) (lf 9371720700947792756776) (lf 516119) (lf 516119)) (node (lf 1144037465621446814) (lf 81368424022024) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099733975230) (lf 1062971565098647620) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286173) (lf 1080989267981631588) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 8486511175887282241582) (lf 106115557187757) (lf 106115557187757)) (node (lf 1621361844068073512) (lf 81368558239756) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3326221)) (node (node (lf 1351843) (lf 1135012668878323776) (lf 1351843) (lf 1351843)) (node (lf 1459212463387459588) (lf 140749501890568) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1144045712696983726) (lf 846754799835119630) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3162443))) (node (node (node (lf 1597603) (lf 878287699444989976) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 9150368772665060474908) (lf 7449468943) (lf 7449468943)) (node (lf 14967087323) (lf 135805658841156) (lf 14967087323) (lf 14967087323)) (node (lf 16846250171) (lf 9445795899922336022554) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 878304193998700596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 8412724196293774934056) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 846766893925957640) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 8707863122861712195676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6241624093) (lf 810731505474502680) (lf 6241624093) (lf 6241624093)) (node (lf 139100905971869) (lf 8855464081656258527296) (lf 139100905971869) (lf 139100905971869)) (node (lf 68727060930661) (lf 90164651393036) (lf 68727060930661) (lf 68727060930661)) (lf 3277083)) (node (node (lf 125906229436579) (lf 1144046256412147824) (lf 125906229436579) (lf 125906229436579)) (node (lf 15705260226) (lf 135804450734092) (lf 15705260226) (lf 15705260226)) (node (lf 140753663541484) (lf 8781713106670514438158) (lf 140753663541484) (lf 140753663541484)) (lf 3342685))) (node (node (node (lf 1543577607) (lf 878307490923020316) (lf 1543577607) (lf 1543577607)) (node (lf 4362444841) (lf 9298167905236374257692) (lf 4362444841) (lf 4362444841)) (node (lf 68725718556701) (lf 1153042462899437660) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 8707854084876131860516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7822230220957885309060) (lf 1144021520219095098) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 9372080988917983051816) (lf 16711688377) (lf 16711688377)) (node (lf 59930162274341) (lf 122052099473416) (lf 59930162274341) (lf 59930162274341)) (lf 141304358969537)) (node (node (lf 6375596059) (lf 1008893187614048286) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 8855473108646722584676) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 129749620391948) (lf 139104127590573) (lf 139104127590573)) (lf 3309873)) (node (node (lf 6912598055) (lf 9150296712871999160344) (lf 6912598055) (lf 6912598055)) (node (lf 14698569875) (lf 98415820701710) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8191201126827155750932) (lf 1728691) (lf 1728691)) (lf 3211631))) (node (node (node (lf 1206980094170578948) (lf 1144021518340046878) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466515) (lf 8264916051025648255006) (lf 1466515) (lf 1466515)) (node (lf 1135028616763703452) (lf 129749619933192) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513899808129212) (lf 1153024867290366012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338640532) (lf 1135023667417153620) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738222026797) (lf 8412670155297269645356) (lf 35738222026797) (lf 35738222026797)) (node (lf 135255904018658) (lf 1071986461069115400) (lf 135255904018658) (lf 135255904018658)) (lf 9482761497348356702400)) (node (node (lf 4362330141) (lf 963864887921655852) (lf 4362330141) (lf 4362330141)) (node (lf 1056833) (lf 98417296834568) (lf 1056833) (lf 1056833)) (node (lf 69826438094895) (lf 1153051255569743884) (lf 69826438094895) (lf 69826438094895)) (lf 3309885)) (node (node (lf 2751766537) (lf 8855446045267516456984) (lf 2751766537) (lf 2751766537)) (node (lf 1098999269653364884) (lf 1112510064172433428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 8781641052375011262484) (lf 16980549861) (lf 16980549861)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 107214867136570) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 9297915703657241051164) (lf 7315234829) (lf 7315234829)) (node (lf 2040033) (lf 4698177587) (lf 2040033) (lf 2040033)) (node (lf 2056315) (lf 1062934181703090202) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 8855274917277769089064) (lf 1515687) (lf 1515687)) (node (lf 6510338141) (lf 1062930883167813640) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841401) (lf 1153051255569743940) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6241361947) (lf 1080990367493259366) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021045) (lf 9150666020136072118318) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255299691) (lf 1071938082556772364) (lf 8255299691) (lf 8255299691)) (lf 3260687)) (node (node (lf 1859747) (lf 1035951069262037088) (lf 1859747) (lf 1859747)) (node (lf 12027664488512300269574) (lf 135799215603724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211053) (lf 990869989521653774) (lf 7584211053) (lf 7584211053)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 1409359877) (lf 1409359877)) (node (lf 12819226767) (lf 8855247889082935050268) (lf 12819226767) (lf 12819226767)) (node (lf 14967070931) (lf 135804450734150) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019293) (lf 90164651655204) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99516071190675) (lf 1026927929504596020) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 9298167911833444024360) (lf 8120639541) (lf 8120639541)) (node (lf 15772459235) (lf 999889283538255880) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089889) (lf 9445795936206219739228) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 51131384569869) (lf 756690508969213980) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 9372026958916594040896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 1071946878649925644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211553)) (node (node (lf 125905424130181) (lf 5829873772398985314328) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449862223) (lf 130853897093132) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 693635711173345300) (lf 2056437) (lf 2056437)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 1116999920441557020) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474180087848) (lf 8855473069064303984668) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12839492372788973043740) (lf 1153051258992459884) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 8781650068370359042084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10671562903) (lf 1026927930309902400) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 8855220876281263800364) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1099008066820260004) (lf 120952453644296) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751841)) (node (node (lf 52228882915343) (lf 810740301567524904) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9298276037806919712880) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930598572) (lf 122052099489804) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473717)) (node (node (lf 15503532199) (lf 6420241640352802766872) (lf 15503532199) (lf 15503532199)) (node (lf 64327672045637) (lf 1062927584633184270) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 990873288056537108) (lf 8121131093) (lf 8121131093)) (lf 3482023))) (node (node (node (lf 1171471) (lf 878307491728326696) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 8264952079822667284510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001951) (lf 693632409685573640) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 9445723861019995635772) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 85232590957989897477251082) (lf 1035945575126450262) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064504349) (lf 9371909854331165917228) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720846502) (lf 693632409685573644) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 6510092319) (lf 1080958478233501740) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231151800) (lf 16576462856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332567638062) (lf 8117234003248553295886) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3178821)) (node (node (lf 101166412513444) (lf 6641539521041959993372) (lf 101166412513444) (lf 101166412513444)) (node (lf 12618104422856248672278) (lf 98416626008090) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 9445732846229017837588) (lf 16443547829) (lf 16443547829)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 123154966773827) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 7084324429206577840156) (lf 12684992677) (lf 12684992677)) (node (lf 1117015867253227672) (lf 120952453627955) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8255266875) (lf 999883785980395546) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161240211) (lf 878307492130979886) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 8855301938875533361192) (lf 1466535) (lf 1466535)) (node (lf 15101321437) (lf 846761396367736840) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808625) (lf 1071977664975962182) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 33537051025421) (lf 1117024662070427760) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138605) (lf 8855446060660679245876) (lf 106115557138605) (lf 106115557138605)) (node (lf 1941739) (lf 84667093172236) (lf 1941739) (lf 1941739)) (lf 3227925)) (node (node (lf 55528894308389) (lf 1144037460319125600) (lf 55528894308389) (lf 55528894308389)) (node (lf 876623) (lf 135802302988300) (lf 876623) (lf 876623)) (node (lf 8657969261) (lf 1152999578522910734) (lf 8657969261) (lf 8657969261)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1080971123154092056) (lf 2483134469) (lf 2483134469)) (node (lf 131404458745999) (lf 8855301932278463594524) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846119067) (lf 130853897093190) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366109) (lf 1071946878650187812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525703317) (lf 1135014320561684532) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825541145) (lf 9150611973642008690728) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 103358656905224) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148122693696) (lf 9445804944504986124382) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 121508719730837) (lf 1008892088102420508) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592303) (lf 8855464099248444571744) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091627) (lf 990895278289027084) (lf 139104396091627) (lf 139104396091627)) (lf 3227941)) (node (node (lf 6641602578041397330052) (lf 8412417942723020161048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1843345) (lf 693632411363393550) (lf 1843345) (lf 1843345)) (node (lf 2056439) (lf 9445426601454356086804) (lf 2056439) (lf 2056439)) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 878300893987373086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155863667114024) (lf 9298275991627431346204) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 139103053766813) (lf 81365202731016) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 999902477678051388) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7895918115861830975622) (lf 1135014321366990912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909018) (lf 8855247897879028072492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134156258156708) (lf 140746078863368) (lf 134156258156708) (lf 134156258156708)) (lf 141304224555201)) (node (node (lf 122606218043535) (lf 1035920282936459304) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 12012584968) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574823) (lf 999920069864292364) (lf 69826572574823) (lf 69826572574823)) (lf 3408183)) (node (node (lf 15503581351) (lf 8855220865286147522584) (lf 15503581351) (lf 15503581351)) (node (lf 12544308434414017740820) (lf 1071955127135223822) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 1153002877057794068) (lf 8389566517) (lf 8389566517)) (lf 3506547))) (node (node (node (lf 87420906365063) (lf 1026927928699289640) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 9150593953745941037086) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862875) (lf 78070023307272) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985967) (lf 122052099489860) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 120407194837147) (lf 1144031966183538774) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 9371954890327439704108) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121098343) (lf 990869989521211404) (lf 8121098343) (lf 8121098343)) (lf 3260681)) (node (node (lf 6510092313) (lf 864786795630952494) (lf 6510092313) (lf 6510092313)) (node (lf 1597507) (lf 135804584968200) (lf 1597507) (lf 1597507)) (node (lf 132507192058031) (lf 6936669404126758780942) (lf 132507192058031) (lf 132507192058031)) (lf 3293509)) (node (node (lf 12550791341) (lf 8264852999531353325596) (lf 12550791341) (lf 12550791341)) (node (lf 1108007568553951382) (lf 135800692441124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 738675005982015514) (lf 974951) (lf 974951)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 107212853870620) (lf 286725) (lf 286725)) (node (lf 128655344124066) (lf 7084306414808068325404) (lf 128655344124066) (lf 128655344124066)) (node (lf 1761433) (lf 103366106054716) (lf 1761433) (lf 1761433)) (node (lf 2023639) (lf 8191201130125690634266) (lf 2023639) (lf 2023639))) (node (node (lf 95667176464518) (lf 1144021519011135528) (lf 95667176464518) (lf 95667176464518)) (node (lf 9002857885867424759972) (lf 8412490009113151242280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144037465621479638) (lf 1152999578522468360) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140203773386943) (lf 1062970465587003460) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981886983952629915) (lf 1135030264486920288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899919622172) (lf 8264952088618760306734) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8120999977) (lf 738671705165299724) (lf 8120999977) (lf 8120999977)) (lf 3244301)) (node (node (lf 1297089473536032792) (lf 1026926277821235264) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1728707) (lf 130853897093128) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796782) (lf 8707601871202370748430) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3260743))) (node (node (node (lf 1597575) (lf 136352529252472) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 6641611578635998052380) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 129754385449028) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 8781641055673546145818) (lf 17114816747) (lf 17114816747))) (node (node (lf 46732801155093) (lf 1116999921649516590) (lf 46732801155093) (lf 46732801155093)) (node (lf 1368215) (lf 8855392010868080934952) (lf 1368215) (lf 1368215)) (node (lf 17248821471) (lf 1062934181702746120) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 1071986461069115462) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6241361941) (lf 1144050657881211000) (lf 6241361941) (lf 6241361941)) (node (lf 139101174472861) (lf 9150593972437638709312) (lf 139101174472861) (lf 139101174472861)) (node (lf 2056427) (lf 1153006175592333324) (lf 2056427) (lf 2056427)) (lf 3162395)) (node (node (lf 88255274414891845003001860) (lf 1144040758854008934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794243) (lf 12013060108) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 1152999578522927118) (lf 16175194349) (lf 16175194349)) (lf 3195229))) (node (node (node (lf 11074183301) (lf 878294296783290396) (lf 11074183301) (lf 11074183301)) (node (lf 4362461225) (lf 9371909845535072895004) (lf 4362461225) (lf 4362461225)) (node (lf 68725987057749) (lf 1112518865097424988) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 1071946878650204196) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7822230220957885309074) (lf 1035935129162006586) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 7315693605) (lf 1153024867290284040) (lf 7315693605) (lf 7315693605)) (lf 141304359002305)) (node (node (lf 1302559) (lf 1144000076923781148) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9298276029010826690656) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091621) (lf 4698177548) (lf 139104396091621) (lf 139104396091621)) (lf 3211569)) (node (node (lf 8412526040113757855876) (lf 7084261376612771282968) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698586323) (lf 846754803257671694) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 846758098370002964) (lf 2056371) (lf 2056371)) (lf 3309933))) (node (node (node (lf 106507) (lf 1080971123556745246) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 8855193846986918133790) (lf 1482931) (lf 1482931)) (node (lf 1135030266232520916) (lf 4697718792) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131228) (lf 999902477678067772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428896601853558792) (lf 1035944475614822484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 8855301941074556616748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927719) (lf 1062971565098647560) (lf 7449927719) (lf 7449927719)) (lf 9482770506747171700928)) (node (node (lf 999903581552459918) (lf 837764098355052588) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 135799618306056) (lf 8657575997) (lf 8657575997)) (node (lf 69826438324271) (lf 1071978764487606284) (lf 69826438324271) (lf 69826438324271)) (lf 3522875)) (node (node (lf 335911) (lf 8855247886883911794712) (lf 335911) (lf 335911)) (node (lf 14832803989) (lf 98416223371284) (lf 14832803989) (lf 14832803989)) (node (lf 16712114405) (lf 1153002877057810452) (lf 16712114405) (lf 16712114405)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 107213927612460) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 8486258964412544385052) (lf 7315234853) (lf 7315234853)) (node (lf 2040021) (lf 1071960077420576828) (lf 2040021) (lf 2040021)) (node (lf 16712114361) (lf 84667093516314) (lf 16712114361) (lf 16712114361))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 8264925063722461151272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144036915530088606) (lf 81368558239752) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881518900173848766) (lf 1071978764487606340) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1946378261) (lf 1117018065000661092) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187741) (lf 8855446057362144362542) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925227) (lf 990873288056143884) (lf 1925227) (lf 1925227)) (lf 3162383)) (node (node (lf 15235063971) (lf 1144019868133081152) (lf 15235063971) (lf 15235063971)) (node (lf 1459221259480481796) (lf 140746079264776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 846754799969337358) (lf 1974385) (lf 1974385)) (lf 3195211))) (node (node (node (lf 873787397950718084) (lf 878294296514854936) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11142328850567594819598) (lf 9371729701549977747484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853203) (lf 140749501890628) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 846766894463025188) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371454885892) (lf 878307492533633076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 8486511172588747358248) (lf 4362543157) (lf 4362543157)) (node (lf 2105569) (lf 90164517175304) (lf 2105569) (lf 2105569)) (node (lf 70926889525345) (lf 8781650099156684619868) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 33537050976269) (lf 864774701003046936) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 8855473088855513284672) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129722662957) (lf 990882084149297164) (lf 62129722662957) (lf 62129722662957)) (lf 3293467)) (node (node (lf 99517413531813) (lf 1135043455203901560) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 122057803939852) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 9445795893325266255886) (lf 1007699) (lf 1007699)) (lf 3162463))) (node (node (node (lf 2617319431) (lf 954870333855924252) (lf 2617319431) (lf 2617319431)) (node (lf 7583670313) (lf 9371954881531346681884) (lf 7583670313) (lf 7583670313)) (node (lf 12839492374438441861204) (lf 1071978769118249054) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 8781641061171104284708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 6641611587432091074604) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 129749620391944) (lf 130307497681061) (lf 130307497681061)) (lf 141304358904001)) (node (node (lf 6375596055) (lf 1080950781652107294) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399416036) (lf 130849266237452) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375413)) (node (node (lf 11342766243) (lf 6346436649659320827928) (lf 11342766243) (lf 11342766243)) (node (lf 8043744303020015894674) (lf 98415820718094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 8707709960891962720276) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3244399))) (node (node (node (lf 1206988890263601156) (lf 774711499381112872) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 1135030266232471708) (lf 130849265778696) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9335178535360133824700) (lf 8191345264005464424508) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269787) (lf 1144030866671910996) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 9298113870836938735660) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720846502) (lf 1153051255569743880) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3252619)) (node (node (lf 6509813789) (lf 1008900884195442732) (lf 6509813789) (lf 6509813789)) (node (lf 141300197744829) (lf 103366105989128) (lf 141300197744829) (lf 141300197744829)) (node (lf 110621361578709332567834702) (lf 1153052355081388044) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3326269)) (node (node (lf 466985) (lf 9150593950447406153752) (lf 466985) (lf 466985)) (node (lf 1761367) (lf 1071955127537877012) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 9445723839029763080212) (lf 16980549845) (lf 16980549845)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 107215269789760) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 6420241642551826022428) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843353) (lf 12013060164) (lf 1843353) (lf 1843353)) (node (lf 8523849851) (lf 1071941381092048922) (lf 8523849851) (lf 8523849851))) (node (node (lf 10403094675) (lf 1116999921515298860) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 7822284270745919422504) (lf 1515671) (lf 1515671)) (node (lf 8657838175) (lf 1071938082556772360) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 1153052355081388100) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15944730714125) (lf 1117019164512288870) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399599773) (lf 9298239972726016966702) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040960235) (lf 1153002877057400844) (lf 16040960235) (lf 16040960235)) (lf 3293455)) (node (node (lf 1351717) (lf 1080987065535823968) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 135799618306060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8657969263) (lf 999877188910612494) (lf 8657969263) (lf 8657969263)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 7084387479601361141788) (lf 16040583343) (lf 16040583343)) (node (lf 16846151899) (lf 122057803939910) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 990882084149559332) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99516339626131) (lf 1035935128759353396) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 9371954888128416448552) (lf 4362543145) (lf 4362543145)) (node (lf 15772475619) (lf 1062939679260966920) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089857) (lf 9445804943405474496604) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 103914386186389) (lf 774704907478728732) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298010295745849426076) (lf 9298276011418640646208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429734148749317144620) (lf 1153011673150554124) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277089)) (node (node (lf 99517413499013) (lf 6198808653873847435288) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989263) (lf 135805658841100) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 8117261028144852451348) (lf 2007267) (lf 2007267)) (lf 3342687))) (node (node (node (lf 10134610055) (lf 1135014318951071772) (lf 10134610055) (lf 10134610055)) (node (lf 1369155862459154472) (lf 9150620974244193681436) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12839492374438441811996) (lf 1153052358504087662) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719037) (lf 9445795905419894161444) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642899) (lf 1035935129564659776) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9150368781461153497132) (lf 1531963) (lf 1531963)) (node (lf 129757741858980) (lf 122052099489800) (lf 129757741858980) (lf 129757741858980)) (lf 141304224751809)) (node (node (lf 87421577519247) (lf 864783497096069160) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399366828) (lf 129749620408332) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506485)) (node (node (lf 11745419427) (lf 7084324427007554584600) (lf 11745419427) (lf 11745419427)) (node (lf 51132995510293) (lf 1062947927880466446) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 999880487445495828) (lf 8121131061) (lf 8121131061)) (lf 3359091))) (node (node (node (lf 9961593097067773902854) (lf 954870334661230632) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93091568025198314593337364) (lf 8265006123018195828766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701855) (lf 738668406630367240) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 9445795918614033694780) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85232590957988797898440714) (lf 1080981571400237142) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 8412724198492798189612) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584145509) (lf 738668406630367244) (lf 7584145509) (lf 7584145509)) (lf 3178761)) (node (node (lf 4362313753) (lf 1116987275252531244) (lf 4362313753) (lf 4362313753)) (node (lf 140750441922748) (lf 120958292295688) (lf 140750441922748) (lf 140750441922748)) (node (lf 140203907735787) (lf 8191020979543525720078) (lf 140203907735787) (lf 140203907735787)) (lf 3195205)) (node (node (lf 11342758052) (lf 7084261378811794538524) (lf 11342758052) (lf 11342758052)) (node (lf 14967038163) (lf 990890334647713818) (lf 14967038163) (lf 14967038163)) (node (lf 16443416757) (lf 8781713109969049321492) (lf 16443416757) (lf 16443416757)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 123158389719136) (lf 1335429) (lf 1335429)) (node (lf 15906218149) (lf 7822194192156302082076) (lf 15906218149) (lf 15906218149)) (node (lf 1794139) (lf 120958292295748) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 1062934181703106586) (lf 17114833147) (lf 17114833147))) (node (node (lf 7748434236364146507923) (lf 954870335063883822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466519) (lf 9150449844055423057960) (lf 1466519) (lf 1466519)) (node (lf 15101321437) (lf 84666958954504) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 1153042459476590662) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51129237069837) (lf 1135039060579942512) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138589) (lf 8855392024062220468288) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040943843) (lf 990876586591076364) (lf 16040943843) (lf 16040943843)) (lf 3277077)) (node (node (lf 55528894341157) (lf 1080989264559079524) (lf 55528894341157) (lf 55528894341157)) (node (lf 647179) (lf 4563820556) (lf 647179) (lf 647179)) (node (lf 925805) (lf 990869989521670158) (lf 925805) (lf 925805)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 1116999920173121560) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 9150449837458353291292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 140749501890630) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 1153011673150816292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516071190661) (lf 1144021519816441908) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 8855473075661373751336) (lf 8120639513) (lf 8120639513)) (node (lf 7315693667) (lf 990895278289027080) (lf 7315693667) (lf 7315693667)) (node (lf 116061638510494949099438144) (lf 9445804952201567518828) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 103364630364308) (lf 1026906486611935260) (lf 103364630364308) (lf 103364630364308)) (node (lf 8523358271) (lf 8855473106447699329120) (lf 8523358271) (lf 8523358271)) (node (lf 132507057873069) (lf 999902477677985804) (lf 132507057873069) (lf 132507057873069)) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 8855139800492854706200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1974417) (lf 806229005224329230) (lf 1974417) (lf 1974417)) (node (lf 2023635) (lf 738671707312914452) (lf 2023635) (lf 2023635)) (lf 3178861))) (node (node (node (lf 1188963496369373188) (lf 878307491057238046) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 434227) (lf 9372062967922403770396) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 84664140267528) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 1062952873400762428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 12819341499) (lf 7084387488397454164012) (lf 12819341499) (lf 12819341499)) (node (lf 1892455) (lf 999920069864292360) (lf 1892455) (lf 1892455)) (lf 141303956250817)) (node (node (lf 122608365592719) (lf 1080956279210246184) (lf 122608365592719) (lf 122608365592719)) (node (lf 9371810785588751483038) (lf 16575987720) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856897071) (lf 1062970465587003404) (lf 62129856897071) (lf 62129856897071)) (lf 3424567)) (node (node (lf 15503515783) (lf 9150368770466037219352) (lf 15503515783) (lf 15503515783)) (node (lf 14832804051) (lf 846775146168942612) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 990873288056553492) (lf 7852564565) (lf 7852564565)) (lf 3539315))) (node (node (node (lf 96216999387271) (lf 1035935127954047016) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915996881045) (lf 6420241649148895789096) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025162911) (lf 990869989521211400) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 129749620408388) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 120409073885339) (lf 1026943873429831776) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311925) (lf 9150611975841031946284) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584145449) (lf 1062927584632881164) (lf 7584145449) (lf 7584145449)) (lf 3293449)) (node (node (lf 1297071879068287000) (lf 1008901983707070510) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 565315) (lf 129749620252680) (lf 565315) (lf 565315)) (node (lf 140203907735727) (lf 693632412504244238) (lf 140203907735727) (lf 140203907735727)) (lf 3342661)) (node (node (lf 102266259734690) (lf 8855148809891132719132) (lf 102266259734690) (lf 102266259734690)) (node (lf 1761493) (lf 98417297113124) (lf 1761493) (lf 1761493)) (node (lf 974935) (lf 8707601877799440515098) (lf 974935) (lf 974935)) (lf 3277185))))))
set_option maxRecDepth 524288 in
private def p29339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412e088812b1c0941260f88062a08f1be4382c7ed0e09411638287ed0df240f2821c1b103ed41061b68637131940fe72d86371cc540f6019900896a709a45a9503b91a6237c34f88da8f531ea43e8877aa073041481bc023010940d6314868ca06718fc29c5031806607c40378f0304b93ece0198fb2a05f2b2455a869f159940b67818258a05708d415546838d0608f42c4502983e2255a813c37712710b9e134835505cd40960948113025a347a811c2390115408631f898ca03f129c7c4501d931e261434f898aa0371264229501984d20b9a80bc2390a460802393c49916511c6e39380ad0fd61c6a80ac0391a9d404e1b28258a023149c2e7500f86ce0c1a806c18d0409402e29182028e9b1d34385500983e23b727f8c5231f4d1f663ec85b09f9f00940e04fc18472148c7f841838e4e3f040c147c18f821fb47e750079ff6173a802c03f098a1bba7dec3bb077a2622032c15b1f79018e032800100c5400e15183708df7097437d87e10e9140063848737030d1c763f0871c9fff1c9c3f587749ffb06340e14ffb871214941d64ff98a4e14942e74ff782fe1c9c7e0c7eb0e651d363da874d1f813f2611c8fc89feb148428f85ce9fe70d940c24ff1840e00940454fef85ae081a7f6c2c106e13fae01282069fd3070c13e82aa8f3709640c28227028e022a391c7230f353f9e0718035012602aa7f2c02b07593f8e0ca82069fc316a47efc6810b1119be2f2866e9fbb0e242e74fdb831a07fa7ecc18d03791da63f687689faf0b2c1b84fd58926114a7bbc2c906e50e7e13e80c887370e7c1cd8f769fa70eac103476b8fa21daa7e8c2130422355a386c7710e191cde3e887369f9f1d1c12c4fcd8a463ea61038fa904053f2e3f687a69f93148c2c44fc78a460eb27e2c2390a463c627e1c12d08a53f060f8825c9f7f148c1034fbd812e10e40824fbb806601ba247c6070c06123a7dcc6070c06121a7dbc15f06b6022a7dac29d0b9613ba3dec7bd071d3ece03687030e0a1fac3f687270df203cc00680609f6300cc0304faf85c2041a7d6c0c5063e03227d5c1111f22024c7b8472d8fa21cb27d4c18d04493e9e0c682068c97192c32b85ce9f4b07ac7844fa39f3201ba7d0c63f043604d429c8ec900e13e7e29c8f9d8f8e1eaa7cdc26d04d600ba7cccec90a713e5e10a8f07806607c47834f958472021a7c9c7b50e993db601f8f6c9f23019c01d812300d91f1e3da87c69f1f0eac24445778aee0eb2796c60306ae3cb2346c6030d193e3616881f89f17099c05d82c505113e262d483c28f2f1e5c1d24f878e0e3e160308f458fc21bea3fccf450ff13e0e3f687c09f030d44367837885b7098407882da9eff098416d4f7d852e0a4c0b047fb8ff61fe2309c60105a2184a7bdc42b02aa03ca7bcc2a306f13dde04980f29eeb3dac03747778fda1dda7b9c7810f7d3dc60798f6f9d9a1c0a7b6c06d071a3dae38687710efd3da63c287e10e251d4e3f387529ecf029c13b47638ff61d8a7b2c11f1b653d8e0ea84f09ec3342c0888db29ebf34540888dba9ebb0cbc0a14f5b8c02184a794c6011e513d661ef85ce9eaf17b42a386669eab0d3c1bc4f538c020b447944f5186b6161a7a7c2c91e9b0d441b94f4b818211a23d0cf450f411d660998d1e8de71bcc3ac427784be09da7a4c6030c3e1a227a3c7f10f353cbe3028f2e9e8b1fec3f14f438a9613727a0c5ed0cd5059e3a887e482c7058c15181669e7f060479ec7051e771fb439a4f398b86199a6d8cdb1023e372a79bc5f10cd53cd625484689e6712a42334f318c02179c79782950c251f5e30085eb058e184a391c7f10e451bd637a87d70b613cbe25984f08ea31fc43a84f2d8c561a323adc6f50eb60a3a3d1c3c50f463b12795c1dd0afa13ca794c5e50c253c9e30f85ce9e4b17d41454f23822204546874f2184d2180c31585ce850f099c143428b84ce0a2a16cc26105b13c7e3fd87a09e3b187c3454f1b8a3a3c660c682008e3f02b4338c77b0cdb1f4438f428584ce0a1226ec6710b6a19b226bc60503b212e4277437b89ae16dc26e437786f60a4c1bb4f1795462a6c34f8a9e9e2b2cac5a286b716913c4e5988b550d362d5a788c5f309a53c3e16781f88f7b1df428586f18de21ef2786c7c30ef31f843bc4f0b859207e43eac2a106e51d0e3ea874283f71a0425385890756121a0fbc1f7052a07ea784c03d041a3c1e0378f0584ae3c0e38287ed0e8d11fe23f81649e03167c77e4eff86fe131401c838e8ddf01bc38386ef0ef20e3a77ec4c50a6d3bee16083749df31c2477bc7d10f513bd61bf84cd008a0e3a779c5ed0b9d3bc601b81ed00c13bbe28e83ac9ddb145c1d64eeb8efa1cfe3da873e9dd310d42e74ee78b4e145c2a84ee5845a01e2771c43907593b1e01e8ec700df019c0374ee1808a3b7e0f48edd80a2018203cc06900f13b6e165837887eb0fd43d1c5b10f463b663f887d88f031fac3c04ed78b2a14da76ac28f0e9e1fec3ad4ed380a601e205cc35d0c3e02e2768c7030e1f1fac3874ecf8dee3b363f587269d971ca43f687109d931f1c3da870a9d8f0694383873d8fc21cf2762c3c507e902e630184810d8a1a32059c0b3017200ba761c60503aa0aaa5a9c3570c560b9a27ac1dd09e92b067618b530a0a2b02761c4f709f62b0a760c1d509dd2c5612882431629) (ReplayFast.packedGroup 6 0x45f606f80c8a2f73bac0d244d789ae08128bcc70100c145de006805ca2a710dc8a9478d8f8e1e328bac045099a0e428b9c053076601da3c8c7850f2144de37a9136a2e30a9c0b4516f83720a1a8b6c22d00f545a68b4838c9dcb0ee4772516b87ae42d48b4c7a92139459e1168ed322cb1c4c3c28ec4a2c31dec3bf866d0e024584056516388d611a42f786210b9d4586006805ea2bf024c89843578c560d5c345515d8096010c8859069216b010c85a512382a21254891515980a200d48ac515b9dee0e928acd10b22af1bdc8aac7811d89454e29383aca2a315cc8a7c7d30e2d0e6e01a804b22161be437b87290e1e0e6a3f6c3b302921fb28a6c49d08cd3b5e2888ed68f4b109c89884951d9a1e928a5c42d1ddd45261da875ea28f0b1414446718ce20e328a2d0f300e5450e1f190f0a1b7063486d5141885a1274234502b846240aa89fc15d02be0aaa84ec495213944f61238a84a27704e404b8108a2731be438287fea26f1fbc32041ad835a00ba89ac74f04e91d9e3b385b0a2670a4c0b25131829a10ac079512f8956119a896c123218e442a1cfc0eb073d44ae02b80590555415e0ac90568f2b1e7c3ca5129884e052483f80f2a24f00940e1512581d603a41555123a23a0604890c7370e2944761db911c873705241cd8076a23f024c056511d82a201da88dc3f7079d446602983b30292044488bc0771da201b288ac65f07d611b2889c5171dc54446025805ea21f00fc262910da1e601b2885c0e300bd44262918ee2a20f080410281d106a608fa882c493089d440e7b58faaa20319b438450ff841a01ba87ec195097543ee1db815500f543e61d884e5072543de01f820d099643d603790f39ed60e3a878c51b21df14642e750ed8aa60eb4319841f08a943ae04981170ee543a60ca84d8a1cf06f40e084d1051143961cb90e3844e438626f8586a1bf41542e7851b0759437611c8206a1230ec484850bd876e42f2832c099079d3da68328288819b0e5c7b48ed2818f033400e80c6a1b7087c0e050d9886210cc80c50d7841a43560f48fbb208e3ec2869c03303da424c8348fb0a193134426790c8a1a315041d650cf8876173a866c2391e35432e26f8396a193415423584690c9a3d62861d0c32079431e823806ca18b083477090c3a08e3eea860c13107ae1f7285fc7071e8a017a85ec15500ed42ee7688ed2a173194c2e750b78cb2153a85ac3d7071942ce388870500e142c63148690a15f1c0c03950ad9da201ca855c3570c561a42762c3b11d8942a62cc8f0689df12cc27750a7844e095a852c195040941ce1dc9072a1471cb41d250a183e20184834838ca08b4114036509f884e03da84ec42108a1426e3bf90998e1a01b284bc70300d942462659090a12b1e043ba509389960e3a848c38f09ca1dd43c08396a11f3d1476e508d844e3c6a845c353203142263c1870500d9421e2f7866aa0f341e484150858d02121a841c093023603ca173c62f05cd42063878076a0ff1cb438a8076a0fb17cc1f6507b8c6e168429d50799ffe3eaa83bc4270ebd41d631b85a10a711e963d28450a0e7012c772507189ca15ca837c4210f2d401621380f49f6b04c401d80729f570f5c1c84f7b8fa615ca7b8c4271edb024c07b4ec589ca0e5a400c5730fa61e223ffc03300d91fc621587ba8fdb012c03b47eb842a3eea3f3c22d1da51f860aa87730fbf003403b47bd86fe1ef23eec0671ed91f6e0358faa8ddf00fc37747bb80763dc23cec37f20091dce0358f7a871b0dfc1c6439186fe0e421c5c37f07150e3e1bf838e85bb098416e460b8bfe3b122fcc5f90c1519e62fd86788cf717ec33d46778bf619da07cc06b01f103de03580f681eb01ac07a439387020e4a1ccc38107310e5e1c0839681e701ac079407b80d201ea139c25f04e509d612f827484f3097c13c407780d201da1cac381072901b6033806c80e3019c038407380ce01ca3b3c7730ecd1c963b987248f271f9c3c9428f8fce0a3a3b8c7e70f391dbe3b8876e8e831dc43a047318ee21cc238cc7710e311e3e3f6878e8e771fb439d479f8f761e7a3ecc7f10fb11ed63da88008edb1ed43b647d18fa21ffa3c2c7e10f091d7e3f5875e8f971fac3e547af8fd61eba2d8c7df0b611e563ee85b08f271f6c2d843a58f260e923c8c79107491e3e3c783a48f1b1e541d2475f8f1a0e92147c75f051d1d763ae828e9da70ecc0348ed29ec718147b14f1d8c063c72795c6051e553d3e3678f4e8d13180c34446918c061a42345c6030d150f3e1c383ce8d1f180c347409f84da027a144c267051113c630284f089eb181427a44ed8c0a13b2760c6051d8113be30284ee89e7181427944bb871212ea1fec60707f917062e08fb4a0db1b4c7a94f1b843e3c6a835c3d108d11ece3e887b29ee3019c08b80931ee201ca834c7770df1415621890548fa71ed43e950678cea15d2832c0470381418e3128204a0c33c3429b47018ee21c0282fc4ad0785417631f84529db301447d841c7851e16c476c875c837f071c00f81bea0b7016411d8086a0b30b0416580c2a0af055c1555055885e173a829c22704a91d8614787730ec119be374866f0dd51ca63f68728a0a30b241b84fe38a4a3f8a827c2ab00b208c40454f3b88a6061c3d3cf3b0f4d41362f28668a07310e40ad9038a097412c68c81151a79)) (q (ReplayFast.packedGroup 6 0x177422a51df826e477a026c04d24b54ae60b8805ca56f013402e520f9a9a1d247a2920ea56b41cc11692b3a322095a958c5cf1fea0e248e2458d87521632957c365030d3c2671d83bf1a9a00dc0f4858f21fe3c2438382271e8a0184024804b010e3662142c2c505094ab61dd8958a557148c2c652a7a54e01e2954c3a9005d469e8d3805e9f9f006c7e752a78e2e1f4c2ba4edf806e3b7a952c3b124f520061d8880124f54a8e27684f30b863f8c7fd82a108724062950c4b309d94a7e0148108a2af01448ab8edca53b04b47f9529b84fe06f294cc11f01e54a5e22992959df201c2949c2230a3a49fa948c4d1099e173a947c63f0a223e62946c32509b94a2e0a88adea5130b841014fe5887a0b947f251f5876647d2943c21f20194396029870f0f02439403c5285884e04540795283825a1254210905ca50304a40395207807e0e328fac7810e1e014c8fa807707de481a93fc18d05c2081293ec3ab0a7a11b293dc051072d428610a806ea0d7043483550459bca49ec2548ddb192e00e40288d15208a0f448505045a4f60ebc6f9842d08d204348225279806649e2227c38d0f52113a93dcc971bb6345401c8de51bda49e60959044a4ef3b548e852758256426622990990f5949ce04e83cea4e33dbc036526f8cb6155a936d20300e149ae21691be8c17034c3055269856a17e2933c2a703f149960ad810aa4c7014402f525b809e1d6a92cc36d0b46097292bc029003e032258dc18d038928e61b6818693d30f141ed49e39472278c05280a31635278e4dc89e3015227a2893c11123c124fe4a1893f0a0e24d27f2cfe5021126f600d9126842f198c32a85ed0cbe17c492b89bd01be33bc6b680331cee085c09480730e0e3d1492c805e9383059c13c49bd8cc6197c32a8e770bde17c492d80c71bf2049492b85ed0bca33bc07189b7137a141c4e0525b8cbe195492b86631cee17c42f6810d24b6395c74a8d6d008a085c03992618e0e1de4849c0452125496e22e865f0caa495c33185f10bde17b43198e9524be496c6fc525f808e032401481c2a4b704340df8d6d041200fc03987090e6e1c2c3b68e77014204fc1b2830705ae3ff400e810b19de051c071817e842f082410b81bf1cad495e33186550bde197c2f892571ada33bc0198e7724b6078c03687071e8a49647d8525d87de0ecc8fa525b821a04bc0638df8947326e451980a7147149660288ea8a4af198c32f86551d2a39dc92b81291ad9495e06f8cef24b21be4382803924ad49660f18062a4af01b46b65239842e01ca58cc13d018d286e2ea85f88607117c2f78666860312041ae868e85f30c0418182f91631286650d8adb14320bac50e4adb94360bbc17a8ada95bf012c8d3806095b3024c01d923901ed286e50d8ad905fa2b7a92acb530b1148de0609236a4a72d4c2c652518072017a927c03f00dd49360258051179d08ce11982370555492e32e846ea49307ac55d524789a6087c26c4e33842a38ca3f0cecd0e1e0edc3f052458b4a4722921c27103d606a2920c6070c02107291fc04b00a6319a91ed0691db9443601f910c81af035c017523b84d6065482a52398e5a1c2403952378bee0a2a719c211041a38ca91ac20b1a6548ce20786eca463415432a83e508dd48be1ac83551f7d48b61f29054a4571bcc2d8522988e6182a694c215041e084c6945227875616942a752258a022952911c7630fdd488601f8f750719487e1d5921d8c0a180c2c2521b8096018290cc01f0409485e02380c2a42b1ddc3a3521380724282377c37f0ddd484612c91911da543ee87d8ecb9d961dca8c3c047018e03141339186a41f39fc81e8ccea41b1c0c037520b809642068408702a41308542ca8538a40f051c24447df8fbe03ca902c13123ce480e77c8450a4031ddc85a51ff80a60e5a1cdc10f073547f6088821500e147ee1d58101040d47e601f91a8a3ef3bdc22b4f999f3201ca8fac0530729420e2139082a3e7147410251f18f5211523b7c76f0f5947be39887aca3db0e343d48450a3d719d452751e984f6030a8f3c03b026201b28f2c0510729478e08f91e1807e01b28efc09723bb0b8408451db8fae06f27cdc1d103e919de0178f9b03ae0aaa310c6210c460eb21a4c3490ced476600d80250389466601e84c72331475e30f86c50ccd475630d8f7ea3a70d2c80c51d18bb60ae417f8f66a39f1b0c1ad857f1e3947362f8862520320a4c1a98f1b050d472e2bb868a9f170cb47c551c98a2e154a8e3c61f0d193f562108fd4a38b10b41d64ec7898e3b1a3c8c3810f21470e27291c28a1712f428551c38a161bc43c451c186ba1a428dfc4ab233946f628786330aa546ee234846f083e18cc8dcc75f0f7e14e28dbcf8f090e0d7434551b58a2e153a8d9c3ab0aa146c632c86eca35f0eac234510b806a442a8d6c3df07ca43c28d5c033235304ac03651a7a1021bda8d2cef7089d43be2ab85510c4243ba8d1c14900ed1d063a087c88f233b142888790a34301448cfc0332259467632c8466a3373e0c29b51998a6e465e764806ea32b109c3c75193807601ba8c8c70f0e89463e1db815100f53bae775838ea31b1c3c8b9518b887205a28c4c5170b1145be2fa916ea1bb148c86e5187812a0aaa39ec73d0349461607580c4a3070e3c3be877f0e7e1c040d29181801e01828bfc6252031) (ReplayFast.packedGroup 6 0xec43af4ef580723bd4266820f03d21dfc8bd870123010fd61ea83d307e9458601c80e3216a0f5c0939160a7330d4434743e187c24e62929c21d24a63efa3b7c76f06114ac63248655256147de85a83d7024e47dc3bd539d829a10ac23d440188ce1004372539b812e05929ccc09922354e169c286f8834346040d053978656031a9cac18f09754e4e1fb9084a723195423340f5828e03d29c6d38d194d1e561e2879513d114e62888538a71f070c01480caa71b457c673538b819600a40e25389878a071a92fc27d24bd4e1e070875ca70b1ddc849517d8302023c8be52ab8c06181411c92aa9ef70ec42728f7aa7070ca40e14f7b898a1654288838f20c21ef43be82411ef54e06133826b03854dfe0029284a6f71a049bd537d8a0e26a24d1c9a90a02268a9bdc4a50dd54de6133826b0b76172c26981c2a6ef0a840b25375826e04229b9c24d04862a3a809c21320254dbe0c6936ea6e300bc04a902aa6df087494d536d829a4d9a9b5c13d08d14da610e8fc49637087458d536782263fca9b2c6811f9109c61388304a067084c819503782b640dc0855363884e4d8a8dcc5110b2a46e2397c0e322be1cbc39592ff8e7e3d1497f5359a6b214ea9b1c11508a14d8611e815f01154d7e1b6849703094d6e0c6935aa6bb04940c3535b85c208740ff471b81c6457c08780930e35428e035842b2146457a9acd35904b93e7e941863f1f3d4d667c18746a6af19d459a5355812e04dc90b5353895648b299ec06b26794bae21c92eaa6a313341078536a69f0d3c1b8534d825a125494187a71fe54d2e91684690cc64152916c46b245a11ba89dc43322754d260918111025636da0d6c1bb03594d1e77c8072a68b0eac2a9527d8aae49f42aa534380e63dac1c64e77a16a3ffc84143fb9cee42d20aec05702ba0fec04a80e901b94d06095909ca67f153c1d58466a67b10ac3af53078e0e3d143818781075e4c1c76c533b8856053407a53398a3a153a99bc43323bd1dae039876b06094cd60c6908aa667199409d9331895211aa997c097026e011c13f80caa65b10f4867508b840a422c100532b8a3a1552994c3ab0aa92c6e023827f16354c9e2728800a64b008401681bca5d7025c08542878bea0a1a94cc5b50b861362775c55109b217b42a9426384c6097c77550e98a3a081494390e89dd73bac0d35067876a419a8bdc04522f54a3e10d928ea48701049215129822a44a283cc04320f14a2e08f929895b70edc94542f985f22b6a56cc11715b1466610c9198a123011484847a5822a1e927d0c0671f4102ae01a80aaa50300cc94050c186fe43027d5c0431f5507ee2d481fa998f088466352e3856a4baa19fc33f25c547fe1d991fea5bf0d1496f527f843a49fa8e6c315239947561a291d4a23710d488d4f7182363dc2830d061071d4a1e28e9286a1fb149487e5237858a48da7c5c5f11f154c8e4d8898f0d5a26ca7b4cf69037d1cb6396870923c14c861b68258a63f0d3411f531d8cca155298dc5950ae54c6628e8552a62f169c8e4531580f6159c23d4265823e09928f4c0eb23d14c4e2fa84d284cb0994130909e9ea33d442c2529b808e4a6a881c03f2206479a835d20720d647823eec37f0fb94c462d585528157099412f80e301554536216914ca61b10cc09d846ca2d7049c8b54cc78a3a0b7c1014217842e331a902c49508424812985c49f078539e602991669cef3dac7da4e7589ca1ef2736d04700c5398e05a802e9c1b14742a84d4580964472609c42108a5085e10b8e63007207c48ab8e6c98231bd43f78642842f35147318e79042e169c9848e76842f39e47318d450072304c608930b1cee145c986877f0e1a01b403791ab0222082473a8e0d2392193410b8433261f0eb47eec3871fb94c369858e770a2e398c6a28039071e12f42a8820900de1c1c7a28d45207a39b2985ce631a8a4c2610a879ca60f13ec93d530583e245e477f515f821e457a981c0e3223f043c88f5301a1ca1bda97fc05d001e069297ec06f25f71c0c387911ca5f300cc81e904721414bde1c08421075e1d7a173c51d0401040608082e6a2f745ec1c752f5876e01da8bcd1790efd45262109148a5e7083403952f1812e040a2c0c5810759412e30c8642a04b4094825514788ea182a2fbc5f70182451a977c3e705114bb62ee8276a5d7175c13a52e98be20a1a973c0bb027d49a62eb9268a5cb0d6c34752e38d3619e630b8678a4170cac26e47ffa4161ffa953c3b9254d4b861ad91c6a533109c94c8f6f00e14b7e30d8678a27300cc025913900c14b7625e910ca5b7141488652d9858e0a2296bc2c70bd60a1a872c3b321c91dae3b58708a5ab196c2a952d38cca154a968c81f005d3d3616686cd1e993c267848cce9e0709747818070a59f077411f52cd8bce184a965c7190f6d4b261918376a58f01ec8c88258a58b04ac03852c39cbe08446a652bf8416404a87fc03d21fd483e1048fc49e13483c6a6858f03e23c2472f821106ca0972784cf09257e089c0f88d4d0066063410e82010a464b0a95fc1f1241e3534019858f04ae08241068e3b257e36647e292c39d26455c73f52bfa41e07c42c7825b257e3a4c2d4836d1d294b0633185cea57f012c6a681f100663e168398f850e253ebe219813b1f5d4af6155902b05be07fa95dc21106ca40c292dc2770bc6))) (q (q (ReplayFast.packedGroup 6 0x3c4ca3e947ea9031a743528697166d2d6e3588b5aa8fb1adc350947ca8ff1a7434a8b32a8fb1ab45ac475585921d52a3dcd4700a633e2a17c03f285e01ca84dc03f21360e42a3ccf09041e34aaa3bd2b31e12131c69552b3898a132c6994079a56601e2891c127224551d61f384a9027310cc09c8468a8e71c348d442e5887a0b92852c52521494dae82a91bea563127c9b544d58a3a149426a50858a2216548194401894210b4842868107ee4ac420053dd8cb6491283ac215258a1c2c38487c71dee41d41d193dca8e3169c1e1546f89460f0aa36c37712d151ae01980728973076425c84f0a6e305248b94a37831a4dc2519c6df1eb509e615980a704f128c6108820d1c5d28661df855285f3286417c8a3714620bb45194a3785f60bcc51b4b49a8d651b459386a5169151b635186bb167151ae35b86b50d3a2caa68ccd3d1a12046c68c54698d2a2632a33d3fd133912ee28c84baa8cb021c1ac808485b3186c16c54638cb24912a30c11f00d928e624c8a38a5eb012c97a495392be255c1258952a8bf1ca4079545d84d6099c02381c2a8b7145c8e24c0b844e08b460553b3844e4eca89dc26b04d24372605c26b04d23efc6294bf38ea61ff25efc2690256048c0888c0b17be44ec5f9545981fa050aa2bc20923e5515611091f384d609a48f9545386ca22324dcc29d053609ac13481ff040a148c11f416f82de05cc0b58a3a82df27ac0b789b8a323464480953bb84d209b49dd518da31a1c0aa28c2271f7d513e3198452a06f10e481b544d812644a2a25c4c7098a34aa00bc111002d512609481111c05511e38191f8a88b00fc03993758e161f1c78040179d9a4ec400b913085cb025c1729374a8874524381544187a24cba29cc21b0a71507e0938d4882ff051c175817ea2ab04f42364f6b9ed63c0400091550f7d495e0ca92568fa30274a0f46bd8c7214e435e87d10f894e8616293a0a87f12741fb91b6a85f50bc383543d8872056c244511b813a446aa1dd1591a1546b62558659267e46b42a7543980a23b123d8c14d22be10ac3d85425a84a11baa1bc14d0fe14bae0ad92eaa86b025c9ba501b884e045480d479180a20ec43c841ed806e07b48ab500f8c72403aa19c0511d8a425684a8efea12301448485239a1e24c723a0c7410a6d1ede01e92388e631cc43db47cf9112067444844458b8a19a21c5c44507151f363e687cf0eee1e141c780011d893bae1c483a91dd51ec639487b108f5428e1da90a29ceb132c73a5431874611eaa17c7790721381608b8e049c4b04ac712542d8222389a6d8cdb1023a04d46db542b8cea2672792c111024636e249bc141126d0cce7928332a85303540b2525789b217d42f99256a58319749ec46518ca24b02a13c123022236d2a12c433027d4e2e13f938aa84704ac0888ca2a717011c9c54e09822204a4704510b8096442a8c5d18b0211508619480c89b9f048c0948dcea0d74f9c24f87030eea41aaa0fc3df079d39c6094812b1ce14e2e1c7838d097a0f449c5541d87ce492aa0dc3e71e69427e16b909e8cef19dc0ed82aaa82b155c9a2941508d50fe61fc83cea0c7418c84553e7893e4f9a9a3c03f026a4d1c31d8fd4a8330eac23654178322081a28ac5150ebd469e1db91a6a82b043496e4e2582223892a09c43923bd503e28e80c7239a0814014940ea8232ac455b86a51535503e00f80c4a4fb199493e540d86a216229dfc26d277d502e095940982463242a03c129025632fa94fc2e1251207fc1d5929ea80b12a41e15403871212dc1d64fe9808e4e0401280571fd14ed613393b4a803197409f53ff81aa03b29fec673203a1a843538998a7f700fc7b5506184d209ac1034f6b8a2213142c890608a7318e429c4bfb9f6a3dac7d54bf997f22fec15553f9876e1d7a9fbc7d70385465e8cb853a874b0e949facef708a94fce2e28666a7e317b433353ef862a081290bc093242d4fb628885910a69469e02591a6a7d709fc8c053e98052007c065529b825e04d46f75181a3024a6a9f3c42d23e9164e31c812f1f3114e62c98538a1eb12f487a53e58c02180c37553e3a65a042a947c135251d4f86382877720d54f7e2338f5987ca3d629eec12b20354f6e088814d26bd406e31b901aa2fb4ee40a6917ca68700fc233846b07a204349a1456f8bf617f42b753d9886604ec235535584fe4d52808c2071fc640429ebcb531f8142be08b93b1215d43fe0f48e6d21fd0cfe27d833f0ae14f560958c13892a304a9e9c4bd16354f460e88f8ca79f04f423753cd84de06fa925c13d24954f2e01f93c9898a0e3a0e3c33b038d3c062888f00a73702549cd53c78626030a9e2c01b01910e7e023839ea67b0ebc99e53c383e2455a938c11124e24ee29e0c70d21fd063e1c4818f005d4efe13380c8a643168499044298a2a10a43af4a518a0e29429dec1dd09e54eee219810aa77304448984f059e0a42829dbc20d1c894ed616082aaa76709a41358fbea0f3109c83c53b1876a4cf28dcc3b5237148f601c8eff03e248f29d7cf9d0a754eb621383d7023611429d5c27d018d4ea6303860309194e9e109863f0a75494e11c818d24a63f129d2cb531f994e8e3638f1ca74317dc14485f108dd1d561a683728e871d0c3aa539f8a22452289ac04d22693fde0a68ff722bd485e16b80f6a30300a490b517b8a22) (ReplayFast.packedGroup 6 0x25e44b3896f148a17dc4bd87ef08e628323b8c05b06420c7c20b8287080e0d0c16d831d06160ba416282a106f21a4c50a8a1312e225b44bc896712d617dc2ff83c50bb2098430c87f318221dc426083d8942b016c1628a0984fe03b23facb0115da2b8457f8af715e618642ea89e90d56190c3cf87f4927f0b1405f80ec83ff24fc0c881db03fd1b8e50f8a090dc62bea504c44d08962baa49dca151276112c2238a08942b2aa455a84491429291635586991609284ea428d5f041e34ba4c8d43505ca433a49fc1912552081249dcaa514151b8e2248aee8bef25e44b389770ba6412a1a1c4a900b60c7c190846f246e0c7c190830b08d60eac80642db80b60c8418e932a850f264449d4117822e047c08d8d16822f358c08b8dee835b1aac4a1410787521552058c13123ce4404058405b858a016c1508370813f0d0c16d405b88363c3c08392e70dc6294c02d83bf127d016e0838a1314a6027c9be834f054a38145a78a45035a0efc044805a835b0b142fa8287037617dc13381ad031e0e9c1d484072315294e5098b4f082e1b941bb4a139e1e3814371810725ce284c5228a0f1fc613c2509c6db06ed28363fd92de93272834509850314210a1652c850514a5041e9be834f148a17dc14283ab020e3e2c1bb912f15810a167028a45132602ec14249939c0a29149be834f25e20a167d382848dc74df41a78e05148a043437192f1020e0a141d58fa68dc7264c1bb86dd0dc6381452285f7058a043481294191f5242dc68cd16f0aa5264e086937d069e381452285f7058a264c978902508de46bc70447598eb2330a4c9d37d069e3814522810d1a32040c08380291fa52646086899113252a96552844d156938267d392e89c0b0b141a683709b630d3c0b2409f858a02d404f4a5b8d56296a526c6a91499346608693a102411d6670487588243048468c8db10262381268cc1211a31489672d8d390262371a305c4790c1540fe30086030dc9295e52b903f1985295e31d86391d0d293652e86b51499283e52b9225141e13f450852258a12489252bca1314b213fc52b49fb891a27ec660518b879e18c42e74b4f8c060d449da49a589fe26920b0cb4f02c12b0605d8144957b12f45608abc8eb3044c6914121a3161d6468281211a1d1d6608c8758a31704bc6d84b518d2a2ada04fc2890b72027a5a7d18b02052b06283850311012af6441891d0a0a243a55ccab915822d4455e8b4ea6fb0b141b84c0d889a112c4714a4780b2021a4c8c44d08962642522c2c506960dc2501ca03175a04b45ce4a03825604a460649fb93f6280c5228479149d280e23b8475148d27ee4fe89fb08e6280a49dc993127a111c49d4993928a264c224899a933f4df44cf52c3a60a31ba512d2c30426085469c4a1f944228942238a1e835b06b41434e63817e398a0e9c1d329491eb6a3987aca95f18dc7ea51a782a2469a97ec03f25f952b68f094aba60e4432835c42d20d552a628e821f250e06342a8855309a2133c83186251fba173c21d83aca1e700e48798fba819b014c1d980cca00346ac0959000a94f05447034afd835e2bf2a52c1cf005d528e3138688a4fb04f493e526b885a1964935846b07a204343ee473b83a208fa0d4c65908dd068601b87470e921cec7a281a08347147410140078352001c0d154a183d607c465953f58b92170c21f4b4da7ea1f1255fc48102c92af627f8abc95732ae45a68abb09f22afa5a6c5070a022d3255cc50909fa140c55c544f8922513aa4fc04b260b00e4982530f8c9a14f432f930ea11300cc84491fea8fb16242c281dd09e11f8608887e10e06449a79fc14d02223cfc89342d98ec60b623dbd2610f6d47be7b691ef275948161eb9204a66b0f948a652ef8a3a4cd2911c02902153dfe11e808a9697186432092231efd2bf616192e895eb0b1c9774af184ce0b0c1554a6f8d4a2d2a536c6a10d4a2b0a535ca6b15e229b423c8afc94d72bd4535847314dd2bd623a847715e93c4e8b18f1328fa2cd2a3fcd2919854cf60f881eb1959372e09581231b95458e339947e9f670e0499e471b806a1c6a519c2cd14652f7e0948bde84f3178c13c42d9868a0b623e8c42f0fa139c60358fb29cd30eac8b14e5f80724f0a6a0c6270759330e6618e5f1a8239a272fc0391cbd35060f88edd0df21c146a08e7123c2397aa4ec70323c139c66e78e7128ea3822a4dc1f115b5526633e8584a2f7014c34080cd8b12161411384df0199431e1db80690e1e1d7c008911c9cdf0e048bd4d3f871e1ea4229478d8a221e3476b4cc1998234fa733c20f034937362c28f51206933066608dcd1cde07c47338cc100663b7409590c6a4130db410b516d8a2248227dfc599045a3e9272ecf950a4608e40128027075a02240808fbe9c0f0ee48b64dcd9a7e39746608dcd1c0e04448f087071e8a40f4733549781c641229f6c36d0b4626226e6ce5d0952399c9f681391a7e37348d08cc0a7db0f9c6e6804307a20e343bf870d1f2234fa1c5c4c50a220dfc7c187770f1e0e2c9f653b7842a4eda806c21d20193ed61eb813124063ed2a4ac59f0b463a52a49c1350f6d52468fa8702a91f16442728511076215caa46c323061e08129c1d3830381522e2bf948986b61a2aa43c5ed1e72136aa42c20d042a3932a41c2151e115206a3e8f1316b751f45ad547fa902)) (q (ReplayFast.packedGroup 6 0x2b821aac2cd06f103ee07d83550c852bf61958afca75f0b0418e83709467179c51953a1885a11aa9c7c5e915c1472e6a091ca9b6f124c6de81231a4d347e6db81231a3d44ae895808a814b02a405288309ec33d84091810f1a354df61668f80a6f3065c0fb534b85820c741b94f7d9efa4d3a0eec58503ba1622995c127025a3422803d153200d4ba625c84f1071200ba965d2cb08f54b9e75287e11c454b7e06a8db0a5b316ac2a85151a0e608b41dc9150a56b06c478c4f0386ca04a478152a98a2e48747ee90551dd92c165828f1aa4d707ac54451818446155a4b5c03f21410ce65b58b6902463224086942302523274935827f2552329c332822306720cdc1a5896b0b560de416482cb230125ae332896aa5534f4c64f86ef842a1bba91cc223247149ae64f8c9b0996327c01f838f27821dfa5b7c4310c4211b24b5d2d316de25aa932cc03252149165a08b430d5a2c9291bc22105cd39d60f58e749e5713cc79581df010d48b6916934b07be1942906c5230442169c96951d38a3a088496951bd9ff619428d2c6650cba16b28cdd0692091462e14b829302d1460e0548276a2ff03541ae8ec2a22b19944b55105a8420312880c65b0442491287ac43b2521433e29a8223020d412e32386531fb914d632786611fb90e8e3bd8ef70efa1f1c099863f08aa0e8c29a4fff884218dc8824fd38072460a7d3c19104620b9a144c5f105113e16150829303f13dd601f866525a63c5e2a7820921e9114e7e5878f237a114a575c42115d53ac631b93af295d392e28890a295e7144457947c9842a3b5c3df87c90e1e1c3477280012141382623d82270ce61622702c08101192c160e88b0503f13046a2f871098173dc47ff8faa9807149c171900c98030264023813d04fe0f8c0654b9b886a0eb252fc2c9127d292e1e4929093230b841028195132128fe5258a3f14861a7c51d4a4b9736297c3538a4a97371a8435c8a4e96df0eac88a9142894312849354aff807e2bfa5a7c59903e24ad258bd46502c92c16149823e9603169c2c44affa1ca483257dc04b1f092bde210907b0c6e124c8d287c495e716448cc4aef80a24c040304aed8b4a3f7a575c06927f128de49a894104a624e23d0c047146d182e2ea860b0f4217e2570c2cd1eb52b0631780ff23a52aa61a89034954b09fc023938e8f3f177417f8274851717ac96c40db8bd60b1c14540d781b6035a3abc0d101cd190e18d917e87b7176c13b87570de61e7c3fb83db0b5e190a545c0c5019209fc0a147978a220ee43cb4a6b84d209b421c926494bb3b4497a466f8d0219ba52dc40f08121bb2529c6750f61293627e882493730a7414881f926f125768b1948116750306060820923e625740608209053a0a4410a820d149a300a4aec0c104120a74148895d13722e6c526c1f90f8126e6a2b80c092bb030410491f31762083c06047c18b9616ec13384d3037d164e11382068343110c73740c1877e0a442c985ab0b763d6c06085c1053a09a494391f303ea15240d045f786da3c5a2c9c593176203046298c39170217d601993c28b2703042c98bb5174e3dac5d04593a612305c98492f916e1135601982c500dd12367dd84859d923b5a1a1c29d03f101e611683b900f10b168238ed8834307fc1a340c18b52169c89d858f01822ec41628bd718163c1a060c291053a07e40d0848516ba2e349d98fa501822db45b7821d068512161358269091a12145c9448d809609ac13481f128a201e412b839d23361d1a0d0c4d5034213145b841a1809609ac13481f1091a0e740d044d5898a2f32246c4bd04ce131c262848d037e4e04a2e803117c62e846178593043a301a246c26b04d22e6c242d4511e0d0d1e4b0895d09f2256a1a1d13b13710b162d38b8083ff07c40f58b6c8343514403c40c18c720d9c3e0853a817f12141ae80d90d1a17141fe40b5868e033c3ad405b858a016c19081a10836105c06080ed017e02d413f81ff054a180c246431f8b0e1a2a143c99913361a544ce40c180b60c7418f82c501da02fc13f80b501820d0c20b841b03420c2c19082e9050e17dc0ffc5f5063a0c2c0ff93b5069a13522fbc6070c062eb4600820d0bed29166ec81231a99287e01f8f75072128561c3846b07d928365068a4b149a2922506ca0d14ba1abc52c4a0d8d6a296a26ac4d5040528263188fdc92f30a841bc49718d2a25924b6c55309b525aea0c92d2927f0d341bc493b86a21b341bc47f580a63b121b7c36f283e342a225d3490896347c0878d0e8fe718a477447719a36352408d8d0a8343068406082c501d91b8e08a81271b65112e09381151a090dbe09581231ba90b6e0918dea816300ec05841a18836105c02d831d063e0c2c19082c50ee224fc076827f03421b8c16d81f312760904127836f06f20d341df8b0f1456112c58b436f969e016c190836e85b702d40ff41a180b61dc416280ed04fe0284203841706860b6c18e830b06420ba40d082a106f21fcc3678a130fea07dca508a890a062a2a3f9c2c5054212361bc836f877e1b920d0c31d06420d841378b4f0fe60d3c1b78a13091a29ac7568eb119be392c2d081e903411fce5a7836104de4ed41bc8b79188e3004372820f03d2163c0d0c1a104b91dc602d82e906420c2c18e8417080e0c7c1438771169e17dc1a182db058a282450945f792da) (ReplayFast.packedGroup 6 0x2fa46e58cd30066014485f92809b974b6c43a4bad975a0ddc10b83651b79347e10b8d1f06ee0d945d68dbd877e205a68fc2091ab63a0c01f8217025201cc381870f074e00ac1bb83651a3e369c6de8eab045a381c44e8147029207f40858e229b7b08246ad8e83007e085c094807306ee0d942c7870b1f260ea41c48dbd10ea09541138f630b0d36f674192db1ab5347e10b83771a3e08e41b2858f07520e242c3889d049236de7b188749a3f16647554c358a0e236a610c2d726752fb618d820495f700e475483a915de2bec75f4beb895248b25ccc37b03ee2fac5cc887c97d707c40f58cba973313145cc4889921a21f4284890e85e7222444682f3115d222617682eb11112fa60b9817111a50cc61d4833097c320bc0be887a975b085c1bb836511b12e7689c908909f644325ccc4cb1cad2e5ea1c8d6e96034c247544aa783e22bea54ac209097a3b9a549c3bf104d2a061c48387185e30c43284a6da18a3942525cb9119de433c65d49fb8bda134a0dbc03f0422420403741ab835606dc01746dd852e3de2222c5b908890cc6016820485f300ac0828317021509b628b8b0080ef0ebc029815100ee44847f941bb899e13449239318826709b404e9290822f011c55381170cb6051408b82f90dae06ec32d8aa7008e06d42a383310c0a2eb45cb8b9d0266283a198c11705f21b5c2a3854d0a822a9c8f98021075a196c5368047036a133c6e5812115010be62a3854d23e60be41de81170cb64f94a5442f98a8e2a9c08b865b008e06d417c8125028a28da17cc1170dba151c1e141bb822e196c5538047036a151c0dd8125028a28dc36e83c28377045c32d8aa714da011c0da84cf0a82151c0928145152a3c6c2a383bd022e4f9455380470cb60514092854100420cc41d68a9314da06ec2a6808117320be46038a4b13f52e6613494a8952b1b5c540cc35141d0cc61988a93152a045c32d8aa70376011c0da8021006215042a68547173204d403687070e123d1477b90ed03e2084489c80631502029c6b84b99a44a36345bcc1f122710cc65498b7316e20cc2549ca95218212f4886854d0a822a9c8f98a95022e196c0238021026a04845f08a92952b045c32d8aa7008e151c54a8bed17d652a254acaa7152a307c6108330952b12f4091910c9527372c1d64331822e196c2a394a8822f12f42a68541022e47cc5498047004244341d68b79066204c408f8b671b963222198caa7008e502208bc117154e011c01085ed0c422a54335833116e52a5601085410a9a0eb454a91f31b952a562a08021075a107c08b8a93152a2a9c02380310c6631145bc8ccb25a633325bcc047154e17b401086210cd60cc408b4a95954e011c0da80210a8215342a383ad08722a546228b7923e643a25bcc6050c0205045074a95808e00c42a684bd23e60e3c88691d521d21dd4091878116ce2fa4a1c8bf095272de45538047004215042a684bd23e62a4c87483ad27522eb45cb8ba50872051c83c8b9895272a4c2f68aa70042188454a866a952717b45538db70c4619ac5498117008e008401885410a9a151c31984bd071e1dd43bd87811dee347c7ea90ed07ae34426dbc02121a1347e53680470a82151c68f8c5d27f250446864d1f822e011c018863307ae04cc68f8c6b0662330268fc4210926113a08bcaa7008e00c42a08633097a347c5dc8d511776345c6b183d721d235a421091f1089e045c0998db724fe085a68fcaa714da011c01885410a8e12f47b2910d022e4a6c10b8dbd24fe347a6ded10324fe36f27b2cddd1d16334c098806d0e061e049fc8e8328723a5a6e5c62321e931160918c4496f3151c2a6854123e62de453684cf186931167b28dd4986b4fe42764b79894612445538047036a0084018801d099e15042f685470c660eb4310841f0cd610548fb8a0f028203f418d93e316f2372c5d24b79a13231145bc8c21295a30d28fbc36f089610ec9488dcb0256048c5f64dcb975a47dc5cb41259b9604a409681251a1d5046a1c8d14a7f307747978584a3ab29b42a0854723aa16128f8d1f11f552aae563847315554b4e2499098a3ab1814874c0210a820eb431084352521418e21b92909e47084410b4aa78a9a15040108665003e0eb4219906294db15348f9861f0c0600842a0854d0bda151c9488b9b14da3cb48744a95808e35441988c649527011c6b18c690663168c1984a6d8c06196ca5449d3854213c47a843318c9e15042a6854725a606d40f88a890376133c0cb85ed23e6274c1988327153a090c5368a9106b62a9a198c2e9152600845088331153a0c445708a9515864b8c3a787631e462b1c1a88aa7954e471a791cf2323a92a9e01086030fe60eb2198ca8906c2090c1988a9106a629b43458581238e10d47904a6d86c22b1c53686a7082a50424e9c54703e206d42a681bb152617b44e98aa70152284418d90e893a7103c20884091586274c55880a30d7228441938a9c9497181c3118a4aa783358c08a8d26896f13c427984b70b131a1c2c44f058192441496b40798b2a085403c822d00023c1211bc2370a46081c10082df04494bee97d8f90a4534ce411246798c3e17943608668851b11cc3fd8f1f0cf20a3491453b586c2163c1298952a657179c2694dcb9b964cac69e53b38eda0c1a3abc34f069a0222391c3c50eae1c8c1ee46438dae)))) (q (q (q (ReplayFast.packedGroup 6 0x28c469c820b1a550b8e96685470a92030407783a9005a0e1c4478c3116962e64106820505c6306c9488e3509ca38f260dcc1b09ca30b2681cb0503ed30c61088b98911f226444b86ab0776223a5f5cd1f10152e666a38b9789ca353a5a5ce5909ca3982580c389005a00848ed8afb8bce1362552c38909da306c61684e50b2e2452540c91d122a292e2808880913b0e241c3932509b243ba401c3a91e523d6c2f3854e8f1f0a442dd8f5a8d0b246448b86ad11ad0df61be891f123a1ab446c46718ce2241448386a9120519c6338891f0d6a2492338c6af0d562472336c8b30d4e22fa221c4430d4a1adc493448f891e1a943588928891f248c34d891e8887237c34e88da86fb0df446e86a911b50df635b86b11249091635b890481df09146a88cd3091e3a546188c2f088603bc1d4837d0a6a154c2d385f51d2d09161228c710072123c6b68bbb1772110c07783a9070e4f0c6b785a71dce4fe42a98eeb0c3e4a42122c48f08860e9c33686850ce233bc81e82450df24f8438291f91d691a160778f23077e203a338d0f70182123c22180ef070e19c40838a4b0a6a17d42d38c588ce343dc01f84bd071e1dfc38090091722499465d466d807e110c07783a90cda15442a984bd071e1dfc3868701249e40247918b91171a14d2336c48f088603bc6778b9903e217d457d8ebf1f8a36ba295c151222d123e22184891aa248f46384489a612334c22acdcb0fd5110e6ad8e8316023a0c6ad8c43187e03bc1d4838706fa43dc29a8e4924ca15521fdc4a927bd0df679180ef042e0ddca29424581de0ef440783bb104a0944122824f102e204452f880a85f336f446c418191c60ef440c40ef88aa2274010802b030203bc88280df07f503be17c848f1ac612546b48a811ab62274174837d1a2e0f5c0938803109e0cbc1948323062e050447688b1119e230c0778e51088617740ba833b1a0645cc5a583b30e221e3c3bb852b1f550fee17c848f1ac6060424a8d69092211545408d5b113a0e9c0108027005644140758c710072498c37c86f70eee1e048fa838d071e340c223840707f6121c04383c3239e20a21fdcd5b17720ea41d383bf080e106c243848928722af48bf80810b0e35ba0c0ca8105f2356c0168021004e00ac33681811ad2128c41b92d118e200e493186f9077e106c3bb8903120a140c1c741818cda115417c848f1ac6356c540889d18e200e4931916b0dfa345c39b83fb1a4e4f040a681808cdb115417c889d004200ac06f91051a2e038c638445585f231c41e88a8105f200e41c6877f0e021154693867105f222741d380210056037c0718d17286a04dc9e3445585f2356c2478d63150200e41e8838d0efe1c043bd8ef70cda1dd43c08ecd17762ee41d483a7022a109c7b2909d08a2115468b8d690c660fa47ee867102e6401416b86310d0a2e5a338c2f91ab601449288a80891f0e9c44e8389070e0be45dd8bb90ca2123c254846707a22a0409e8d170276349c638804301c619c488f448f913a0e241c382f917762ee432883a726610fee1d38021005650d409b831301950be6552889d07f6123c72882091502493c3848ef707122e445c68ceb05f24d04672813b17d50be644e83fb091e39445528ceb171a2e4417c814704122a0492787090e6e008401583d11bea339409583d7092a326479a81809beb0e241c3865126192a9644e83fb091e394455282091502493c38387791e8a00fc010802b2342498c910838f01be0f4488293071be9123e2478a81113a4c2487b8e2d0446380279ac0df2209123e1048a81249e1c1c3bc848f07a2481a247c111154a0824540924f0e0e3d142478f3f1ef20e9c79a889d074e0cbc7994f79954a37bc8d08ce49e7f11040a0884f07ae40f464c448f950200fc104924f0e0e3d1455280210056227488280df24c60e9c1c48387091e2e446728b8d0ca24552247ca810412493c384873707f62a9401f87071e8a037c931848f09220e9c088849519d63ee43818ecd075200b401380e901d63cfc04581471fde401279fcb8d2055123e08880df074e009c0c08f3f028e022c675848f171a03a4075902a9ecb4eb488f8173210539460ad82f8954b310c61f82091502493c3818ecd113a0e9c1c4838724420f445528e9f0ca24c34236914d1c4604f4752915f1bcd2a96540803f0412493c3838779071e12f491083d11e8a22740168021005642d46f3910501be337403190ff03c639249c18aa487f739446d382091502493c3838f45007e2274010802b24420f447b28e9f07f6379c88280df222233727b2c209150248841e88e511b4e310c61f889d07120e1c328930d229a4b9a728ce5104122a0492787070ef2227411093cb1b5d39461048a81249e1c1c3bc87030e1e00fc44e911922e6051c17c8221279638b217cc3a705f12a0644e8a811aa208240388dcb9d0635443838f45207a334a68fc501104d2a066a88c31185e04ac08881231a3e3a2c70c8ddd1fba2a041f5930c9a3f35441d4810d02223f9470c4bad89fa13fc441489d975a163c68f821704120ea41c48377113a35441b28c71007216640f890091ade21d437f8f631f26414c2c3489d975a347c1048377042e0d9440b808d06ca04a41c4889d03c60b14669910d1ec62fa627b88d6858b0b14940489d86ca205c1de812910ea092444e808110be) (ReplayFast.packedGroup 6 0x292e46a8389005a00840e18f631ecd11867bc8bed175a0e9c016802108c2119c2f48af50c26070a230c0ef066e3de446e81071f363c2431c8bad01b600840158461119e1f5c20c88af106603245254f9b866e23745d680ef11b21abc25488d29ef32fb45d680db066e041c077846311a63de446c86a30d6a237c33c88da9ef30cdc46a802d00423de446d8f5327ed3de619b80ef0d3e237c3078f6789f2235a5f6cbad020e0e244fd8107074e0e247888f32975b036c1a183a9066e2fb45d688dc9ecb14cc0ce888d065222ba79ac6ab0776234a5f6c0ef020e3cd4784863717da35247a7d2f919953cd619b88d9020e52525f6ce7f0c6e39ea0fac3a905a207d47cd9416975b041c26e832f005a2fb2180c027010a021c2bf830090b303bc5d68907066e0df4428c3c11051136e1c485e709b5212e1978204908b0e2426940db866e041c077884d1e6a211442a80db0d661a9c42b885905b3179430f866681b70b64424884510aa214420c802b0042102c062828b0c02099c2f58fdd1806036a16cc851108a215479a8337109a041c0108387005609bc1578f4f105a030c7b2885709ba179417483ed0cce475c427862510b2178c7b3884b05b21d3a7b2c26f108a215479a8337109a041c0778389070e18cc358869b14ae214c42c83351e123c8431b85e91baa029c4274f4f908a106442a4845866e213407786ad0d721a8442b885110b202e44228171082e20b279ac337109a03bc1d38389070e009c0158f351e9e215435c86a10d6e214442c88530c06473c05c861f0182022c08288450ca23f745a985f1109621241758e03029236327a7c337109a3cd408380ef07120e1c30084a910a21aec353885310b23cfe06086510cf13cd607783a708d6215c23686ad08162152785c91d12461a5448f4efb8d3e24725f1cbe30ca139461908efa9c6f0ea41a6940c988b14b44484ae190ae21543558850866f0ddc1d4802d291a041c6228ae1066e0ddc07783a91e16203c71b900d24fe0c2c1888e509e170e9c015831d061a0c940848e51804200ac4138829100e1a547b0882b01860b2c7c04e0189023cb26fac0210056030c20680ca95c30b3479483771bea0c8c57085e9074e11b419b802b061a042401087d701961dc44034df595c2179c3eb8337020e00b401081c51c0237d471bd48328f1380619b880e9beb10541e1460f8712183a6e5cbeb1045311619b8107292a209219bc377075200b4a468336957b2434299891e91132af44444281871200b4010837b09a60a040de4337988a041c1d4802d292a0cdc6e58a81127e0802540c389052a0b242788a809b97311408385ad078236f219bc7d7059a3ca419b834b06f136f607783a9005a0804102893f0afe0c4416688b4988b041ca4a8c45020e525401583a7061a0424192831d004236f41e0891f1b96030c7b04dcb81de106476d891d06a21a544914dbd80560e9c1868109064a0c7407780211ec2030c06584131db60d4445a4c45877e214a3b8cc450ee136de1d4802d2919347e1d4802d0442081245ac8b51a3e242434a89069a3f1a7c3558928916b24944938699120915f62f783ec89eb0e242be84f48f9f03c4701419b8f9e06640cd88b4986330c449486a7120d30c6359869b12112eb635986b912491e7e3cf89250d72241a5a5c3a90712154c2a7822315f52c0619593ee954b1aec3538881239e221a525c0a71b8d28c6493869b1249274e1b9889d86220c941024803a59a2c023eac6ab11a51e7e35686b31209183e2bd84ec8a070a543ea41c1871236dc46b410783820e2408385a709d9041e08381c1077e208a1a1c36d01dd070607785a303810c7e48b850312150b8e1d4838913a507060838389122a3d8c27882950542200c55e81c106f22362083c1070c1e1e7c17180ef0b4603bc0838a310c1e1e7c43884df121a247446c82c9063e0d0c44e431f81de0ea42a9891f03621a5494c81f512460a840e8831e94630ea490e8aa4913b15347758535295121c65d68a4b12391e7e401879f059a236427f88748c1f041c07788710c021f5c3c788030f3e183c44e8877146213fc358887d0a9a2212518c877121a153448f86b3082a240a43bc4f709f62202438c10703820b8e27c84f71239070607781c105c51e7e168880285c7168c48e41c186c203bc1c386090d6e1ae4350837d121a240c491854d0c06187c77592910536128c346410781de00b401080c105c607044388877020e07147a985f10f3e21cc51884f90d42244c549c6030c3e3f72518c2e3038221dc0838f53152521ce46d84f911a91e7e17188770382041c7a9887310e200b401081c509be0c842c68c3116951d56157879e8b1b1d547a7858c90ef21c411181c101de169c5a583671e1636f2439c89709f22242438c1f703811c8e45a88e5107223cc159872283830b8c01680210382152c43884fb0a02243c3eb840f038613ec4728911074e0eec47f846703d6111c71b4871805a008443e84f91106103c3eb81c310e621dc44283a7004200ac20a841b08ce21ec782882f088e029c6ea41c185c603040168021020e07044388a3110fa13e444186010fae3ca429a8873059a067c43a82fb1c5d28c627d8501121e3ca4166824d11a921c644884fb10e10b8e2a482e316020efc5f54723814e1c8a447c44710a10b8e2d382e28a8f)) (q (ReplayFast.packedGroup 6 0x29445880a3106902a60778107066e036c08680f106060bbc1a1819b05ea0674054848f1e120ca449486371baa102c5f2432981e203bc0cd80a901b604341a182f505de0cdc34d88bd05fa0ca442080a31b8e0cd41708770865303c4077830303360cdc20c819c8153036c08680f103360d0c17a82ef06060cdc08380ef11be2374457869711b23c2431b8dd5014602a44198413119d067661888df11ba1a64469419b85de0c0c078860101b6043419b810701de0ea41d3802d00421794221832908d2113420983691fba189422f906d0b26070c103846303360674552446382f220ca22fc32d11be1a8c46c436981820cb41b44329888603c43008389070e0ca4221845f01e210642f2834305de036c0868337020e03bc1d3802b0cd21894084846306da278a231cdc7022636ca226c44306860bbc18180f10c02036c086833701de0e9c1c4838708d2234c4598413065a0bf441b80c101462fb2221c0f10bca0d0c06d810d020e0ea426e86671fca1dc21a1c2ef01e2036c086802100560d0a181c0f10fae03c406d810d004200ac18183438196104c0614303866e0c0c1a188af11ba03c406d810d020e03bc1c4838705ea295c19a8f210bd2233c2268858860703c42f283018f1e2a4a17ac3a708d6102c23642ef8fae03c20e0c1c1123e1aec48341c18d621acc48140f197fa03c417a81c106020bbc13385f115250706078846301dd03c617a802b01b604341d3830302120cdc08380ef0712236c0e0837d11ba3c2430786370d561a1446980f110be0d74240868d0b6a134c43941c1866e236c17a810701de0da454985ed11aa141c27c81c08603036c08680210056218442e42f58056036c08683a70606042419b80ef0686236c46f869511ba110c17a83010ee10bd619b8343088622bc46d80ef11be1a5446e846101b60434010802b08be032c17a444381de0cdc1a188db11be1a5443088dc8607036c0868337020e03bc010802b0c56110c23087d510ce18945d6830301960bbc47588bb123a02a417e86e317c6371a3eac0ef066e18ac230844301b6043408380210056236c46c88df0d2a23743128bad060622bc06588cf05ea02a426e8f570632292c46a891311191186230903a8c570cdc0778389070e3c843158a310f3e236c3ea88dc9463036c0868107074e00840158bad0bde032c234836e8c570e1c1c48f210c56036c0868107004200ac4618b5314620c54181866301961dc2518c33701de10361dd837c81e3230408683a701e23844236816b081a20ca461c3a700560424700810490cf28c435686a1125121860838bad01b600ac08683a702120ea40168af510c204a40898d1a90c3380c0888d3890bb032c1f383008f9f180c30f80c11fb90c0606d810d004200ac06585ef066e041c07786671bea187c230830111a50bd60778107066e036c1b482f511be1a7c469845f119e02a45f18dc70252342a1b4c0c1184e168446c42f58c3e180c08683a707120e1c01586511fba17bc4678469015202e46e3810505ea2d4c46042ef81de0e241c386b90d421adc17785ef07da117c23089030c06187c0608f5885df0bbc06d8771020e137406d810d074e00ac8ee42ef81b6043407783a708d2219c17783691b8d0bbe08683a700562f9405c810516a6217417788ad0152230a177c2ef0f9d217642e80a910c1219e1d3810d08d20e241c3802b0cc62f8c5f2860301723c84328810501822fd443380f111912f9647780a9117d2f8e1c4838717ca2f8a5fec0ef066e0db446d4bed8ca2371a5d6c5f10c4a0c543344af586560812371c8eb020e137406d810d005a008401586671eae17c448788bb019602a43718319038a225c489c19f1b7d1b8e6ea810d074e00ac08486e290b302a46ea466d87124c4a2c9c38926550cb619686bb0d4a242226dc3c1104d118e3568858848b118c122890288c71aec35c891c81b703bc1b680da88c3118448486a11209118635c86a7124d0cb649186a712050ca63c78650833b17943008389070e19447ee86790c4a19b40ce8e2f05d6231435388cc83eb103c233419b87120e1c30084db11fe1aec353890d1e7e244a06dc107065a0dec19b838911aa11840fa88dd01b621d47b1906d10e6235a06dc33711aa07d446e810708c23c24060832d175a036c1c4838708c60cbc194865103362ff2231c337186a0cb419b81f511ba036c5d6846311a6164c457819d1c5e041c2f286690c4a230411282f28b270cdc08380ef0be24b5c33488db0c3e0c0634f88de83eb041c2308f09066e03bc299888d03ea236c34a86ab11be234c57a80db075200b42c983170782081c180835b0afe1cea2c9c32d020e08920fac337020e11847848533111a03bc31c832d175a036c2c9887503ea0c5c11245938b2638bc96b819d115d164e7848533111a163c1d4802d027a0c5c7b28dbf1a56464c3858f930b260962230cbad01b60cdc08380ef11b2118446e837d066e03bc46c86af082a234a230c3a9071200b41c3846311a61a8c35a88df11b6179433c8f2110950cb606d802d00422fb42308f331f360cb419781c49e67036c0168bed004211849c1833711aa2eb408383a71e120ca40e2832f1496236c30985e91e650ca6196832911ba14cc4464461866e2fb446a81071ef223747cd8f090a66223423088db149606bc57ac50710e9) (ReplayFast.packedGroup 6 0x17b42f28888849f0d24148824f06e60c9440745698ac203bc1a4882b0ad2209434e858c8ad315842b480ef06921a7c2c6c2f9104d158624783490db61b5c4128509104d136e37185dc891f0d24405856105ea123c41588230b1a209439786d709b51cbe1a480ef0d3a3d4c413458d86920bd441586db20da03bc413869f0ad30eec40f456190160d241d48389005a15847b186db113a16322b0c80b03ba38dc1648349075200b436389d28887158422189228ac315842b4891481b3036423b885a8dcf0aa414e904a81b311c423980d910f1174e238847301b223d21a4c5d3071220a406985ab0b5213b44118349101613ec5f5859310411b8e238847301b2206a342c8ed0a5a23a2334c3a91a32153a322c03f2289190e2eb84f48c57032c22546178646185a1b4c369108d185e1d48553050117a6438887f122a142448b4107820e21c443f45dd88ee20220eec3a90042009c01581dd25d216122e9c829081a034a2a4c4fd112d059e45c891d11d20ad49718167143514be6618e332469141e30086030dcd0c7e18f891d063e245427c890c863f0c7c27b84fd121d136e27e8826891f0e2476043499052034c206882901a612bc1a44407852e499a1a4c48f080e034c2d580d30d260e247b18823102e201416486df0d9e07e426d88271056074415f85f90c2e0d24408448f880e034c1d3802d0042009c0158f85091e1b242028f8d090e0a9c0e8808702d2201496881731011123e06985ab09b60e247b181f7032e123c4118813104e06cc27c8820891f034c34982af0eaa1d443f2848e880f034c2d582cf0836136c0fb8f0f032e0a9c07680a10a0e10440698693005a0084013802b25a2206420388270576286a203c7e30fca3c7c7a384068a0f034c349882709ea204c02d881689eb0ad44e0926881b30e1c06c83fc86931fe41a444db871217442e985d909a6243a247c5f9104d11fe0e8808688eb0d4c94343498ad20d22236c02d0042009c015881725a205f440240bf817e034c46e409f81a6027c494446b89ee1314265883b11ce22dc0538dc288c70ea41c483750bce06c42a984d288bf117c44c8c451129117e55e85310a5e2442203c411080e206440d8447228e27a440480a127fd113623a88fc8887157c48d44298aba228a206c4af0785100e69c863f1a910df648684ff12150dd61c48afa820f041c438850912290da642a850910a5097e217825e869b0eac8db419b86a2066a1a5c49108bd0d1601c9262851b1a641464343870e2e6a19ec6030fe5072e35281ca866f10b49584329807e0e3a181c2cd12750be62f2864285ef0c3c56042f586a24e8a069c63301a50bbe088917c856300d4397428f876645ea131c03b215d097e2e2943e839b01647f441cb8b1e2d6a0e4c3b5085107060878ff6833b011413140f18416490a06dc3891ec5034e0ce80ef01a603c433888b501b60ea401683771b7a0d5c102419d81b603bc06980f1116a0d4433883a7004200ac964934b1f020ddc570846b05960c3406181998212112a078c3bb033203bc35480db013e034c078835115020de20ccc0db01de027c06980f106a20de414a82c9020f0e2443884f1122d03c649386a91245034e20a80db059a03bc04f80f11276034a078c0db013e03bc1d38021005603c4137937d1212106c2078843080a119c47780c9014e121c22384971bd103c606d82cd01e2027c3eb88be81e33e0406dc0bf01de036c46986af05f1036e20a80bf11b603bc79a837c81a7248c3578908814706c41bd409f817e03bc33980db116a03c478581070d2a236c0ce80ef0d2a185c04f834b11761774016802100560ddc1bc82e9061a0c3c16482cb112e215444181bd107e030c0e0819901461bcc68387f702560854322409f81de1a5445d86170bf60ea41d3802d0056232c1a2837706620c8c42a8109013e220c164893f040d027e36e82f70bba097c15881cb114e07240e68379069e21a404f87650ea60a3c0b5918301a620fc475840311f1073612f8293059620fc05192ed0e9e02d40e6875a83970ac417b825f069a13d449f89170596072c41f80a325da1d3c3b1875b013e0736068886908fe23e20e0c2ad059209d40cc8882833b036c05f80ef020e1a5446d83a9005a0b0449f820705820d2c185837483370ea41d382a506962822083c0db01de19cc0788f0b10a222d2078c69d0d2e249206dc0ef01b6105407886970d32240a078c91f0d46241a06dc67301de0e9c010802b01b6106c20a840f1082101448387d711da119c47d8487117a032423980a7093237a206dc0f101de1a6406d841511fd036e30b80ef0d3217ec05485d9083610542078837080a1f5c47188f111660f1412f84cb098248ac13c40bf817e03bc3cf8361081902fe05f80db082a241a06dc0bf083605f442040bf81de1acc06d80bf020e30c40e0948b0b6a184c0ce40bf81b6066c20a80ef0d660e2461888a1017e0cf447885ff05de1f5c3098f63116617a4480825f055e238c0e6841b106e034493b42ef81de07040ce8c308337036c07786b3020e30c40e088a110ca066c0cec19d11fe03c60788802833b21ec30784fb1201066e19e80ef0d660e243eb86131ec622cc2f4890104be0abc47185fd039a106c41b91d1019e3b52083c41501b503c62a4859281b703bc35680ef0f3e0d8426d837c814b))) (q (q (ReplayFast.packedGroup 6 0x3d341b88295059211e2077c3a9005a008401580ef060203a402d948d019503be077816b877a02e20b3c509110903be6db80d901de04161b988ed10ae112448340ef813e05ac07786cd0d9e03641d38467020a214c17584bd221a167c6af410582ce027c0b580ef0d9e03641d3846701720ea4015834b08960424082830d0502036c70285868697027c07786cd0d9e0baa0b3c09f02d603bc36686cf0d2603641d3846705d20d2c1b9836902ce0baa1b9cc0d111e213a0b3c66d06f6065c0b343698b3e1664759434b871213b448f8925061713f448c40ef81b203bc12783030ce105ae04f835101b205ac05c83a9059207dc50c822306e105ae04f830301b205ac367860f01a622144928501123105ae04f830306a203641d483a70a9e154c0b5846705db4ebc1d38389004200ac2f484f1052a0dc430b830d019606641b4409f81720ef404f428b804200ac06483011fd9066e14b9002817b18041d483a704ce17ac7ee86310616066c145409f81b20e9c04f80b907520efc372860105da106c30680bd169621141a58267061628221a5c0d9169618041d483a7005a00841a58f8d03ee0a740e28fdd061a18c21a5c301005a00840e1832d08d621dc48a432d86fa21f2180c02100563eb2176c0b9077e0bb20cdc2cd004200ac9df80c90bd6066c1b842ed81b2027c37282cd013e0dc414d860d0335036606c819f81720efc0cf82b505d70e2418f8f6311110ad61c489fa81b30be418080b901b203bc12783bd0569093e1df80b881b3093c300819f07120e1c36a86d30c960a7414883a70042101420d848f03ba07e424389b9083207fc440888701b2136a127c4f50bca067c33c83730daa1b4c422840f080a106c196824f11be248c46682eb05da22fc57e8253110d093e0ee848f09a6093c47f84f71201093e1d3848709b60d2c239824f09ee23ca26dc4db0aba235c0be883a89b7167c75c44d38bf6240c464890d11d220f447b891504c2186c2ef84b101a211cc3d1432d874e121c6618cc10b3e0cb220cc90311a6094c43d432d92060cb44914373833e19e407784dd095214ba127c5d31201067e05c83bd08320c0426980ef0832180c05c83bf033e0d441b9824f0a6a3ddc444437384d20a4468f837289a7106430186c30d821b9c82580210056009c97485608833008420c86470dce15ec36b84db0522103c20d8f8d277e134c9c081ff17c221d22bdc4190b561b9c247857b2096158614885608af7123c14c856183f217a220cc0b901de15841df84188ac303bc297c0b9077e0be415a44f584d2189426d44d38bda0e24016802109a6136432d854d21cd136e30085e51fb90bee192837685e70bcc46082fb115911e6974810686031794360830088db0e9c33f848688cb211c426825310a50d26336802d00420d22230c0811ef91136148829b06f110662bd89270ac2248a1a5c34b12121134436434b869621942398862869711dc23c88f085770e241c382ba869306f41bd416b8da2034c1a892c91db61b7442b88c3108205ac55f886a85fb0e9c2f98a14851345d47869350849f17b454940bd8dbe123a05cc0bd07760a2407780bd049e0d2440b882505fa1adc05c8827101210640b8880485fb0a24077824f102e2094352882a85130bf414480bd06921b6452642fd817a0d2436a88268577099c2f885ce851302f41a486c50db2123c41140bd849e205c0168021004e00ac96880bd06921d5435c85dc817b02f41a482bb08ca20641c4838701de1954324828910260abc17e82eb102a09a407d8f210b9e202441586070c02206c305882685fb0d2405e86490caa19741a542bb817a0d241d3880708d217bc15d80ef0cba1924144881305fa0d2e3b184da85f70bec4454289869202f432486550cba0e241c382670b9e0a64144834b07ce49021a5c3a71f163d2a196c47311ed0bb646682ed11350916297821328fd067e12288d311b61ad446c40bd833e02f415dc755103d0ad61a5832d11a502f607780bd06920f0c3698826817b067c15a80bd01dd0ad6304824f069211843b88a930d6a1ae43b240bd86921d4c127846d017a3e2c40f88170d260d241d4802d057605d440c8813143620242ea87e501f61d4440a82eb04ee02844258144833f0d242f2819f104e207c077824f0d72205a0cfc753033e0d242f88812833f0d2432b81450bca209c05083490ca6195c34985ed0ba2093c93484f5056a1f940cb8751044a09dc0cf889105f623520cfc19f101d1dc612788d3069211844828a930d6e03044814765818223623b1c0c107851d56127881706921aec35388250f9e20aa3a9c24f005a0084013802b102e201c0bd92d089b700b40158021004e4b441a483a707120e1c54985cf10563ee426d8cc08e5f234423988de81b3036444346e3804200ac82c458d85320a941b8457b8af61a8c34e89048af73bec48143ed864e0dda05ec0bd0bde0e1c23283ec8ad30e241c385e91112181424785ed1e4d158634e86b51211123e1c481dd09d9093e2478349071200b40108387004e00ac2b080ef0ad2180c30f835105ea1634968857b104a093c35a85cf0bbb1794413457b8692187c30181e307120e1c060857b0b9e208c2f28bea8b1b0d242b482f5091e078c2c68825082a15ec6e5458d869215a41a885610c3e180c24781e307120e1c2c7824f0b9e) (ReplayFast.packedGroup 6 0x17444228b4b01b6027c054840f0c2219a407640278146027c05486d701a10086051809f0152009c01086c10dae1b4c06888d911aa123c5f44021804e028c04f80a907520e9c01680210056036c08281070dc21b340ee840f080a119c05e80c9017e0a042a98593014a117c0e28e7f1d2607b471d4107804e237408280a30c02027c05483a707120e1c20784150c1a101423388cf11a61ba446883c5088e3c842ff83d91cf6307c60e88c10f323f7430c86f501a6138c27688d6820b028c04f80a9074e105436f86c911a62374207840508ce233c3978487088e3a1206dc41b0145009e0518027056e0ae41578105020e093c06d841b08c620f441c84f71075041e051841b105d04160518107083620bc57e8830804f009c05184f5075200b408280a3013e02a436086d3091e0d840688108820f028c27a833081a3028c2f284f50c02027c05488450c8e06042a682bb05e5009e05c83bf004e099c05186010bd63f7430a8361013e02a41c48387082a1014374846d01a63c84051840f082a101408385ff071213b41d38467013e03447448e8118523a3c1f883f3092a240446284e909c6071a068c0a3081e105420281070bfe0e2427683a708ce106c04f812109ca13842738c151cfa39ec24a88c5106e238c19d80d1271104861d384670146027c48c89151202239c4638591088e0bc47438b4b1cb5041e1c484ed074e119c04f88fb11c223c447a84471cf61394744402786c2028c04f80a901720e241c383bf077a103c20d860d0dd23c8407680a3013e02a430680b9077e2d2c42280270212028c1d4802d020b4f4410340ed817e00ac01080c9074e119c0a240bf8056008406483a708ce027c15a40a5804e029407680a30b6a211404f80210056103c20d80c90e46333c6688cc9191a02fc34284e5014e22da076c09f01520ea4a4c40a58146180404f80a90c1a2dc47ee40278146180404f80a907120084013802b091e4ba4276829d0cfa0482051c19f0146027c05481070171028e051809f0152029436d86e701da036c797888881db027c05480a50db60ea4363858502ce2454051865b0b1a412c2cc8c2a814b028c04f80a907520b8c36785530a9e029482185e8814b0b8c1d480a3013e02a4367854f05d6154c1a886d10c060e9c1c48021004e00ac06d84ed25d219f4153829d052a3f741808467051604141968dd501da0292145c6171fae0a2a175c2c10752154c18e866885c7027c05480b9077e0ef437240a381720efc05142b5814a04146ea40a381460ad41a48888856b028c0b3809f015202e41d383891ec6245444983bd12020bac15a8f11123244bc4738531088e3a1a051c0a3013e02a41c484ed004200ac01392e9053a0b8c06d80b9077a0e9c17585691e221bb489782ec81470c7c05185e88367167c818416b80663e1ca35416782d6027c17e8f0902ce06cc438837b0362152444a416b849e06cc0b5904310e10cb6010802b0617032c20880c286030ea42f785f30a9d0296052830085fb02e41df852903660bf40b38895014621c217ec1b30a52059c438837b03621522145c3a708ce0a2c14041b980662bba0b3c1670367137c127831e8303027c054865b180e30248254167841202e40b383bf02d7027c05483a907120e1c43885531dd617b432d81b302d648740ee904b0d8e3c841798c0682d7027c05486e71836412c14881f882cf082404f80a907520ad41bd8349049e12bc37682c903f2074495a41218c1a3f72077c12b0a55036622188a5088610a445540d3813e02a433e81dc817f03bc420409f8242093c06c809f017e0ea406d816b0dda103c202818127a206e40698587088e059a069c24f01a6036448f891109ee24620dcc24f01a6239447484f711cd059e0b380d9013e02fc127816b0dda103c1d3912f0752034c2a78eb31d3a48f467141678242093c06c809f017e05ac37693d101b6103c20281810836034c0dc830b088e0bf4077817d02cd0c2e47488e70abe227a0dcc24f01b206e448f42fd81b2027c05f8121049e05ac376840f074e44bc0f183a901a6153c74d8ce10072455a0dcc9190abe22a20c0c389013e036412780bf0dd20e1c376860d1e42034c34988ff1206234c4838901030223c446285d90a5a17f425883c504c21864178913682cf093c069809f11b214b446a412181a6093c09084151111048606c809f017e093c28380d307121bb4374860d021213c4276829d0cfa3f72084c32d10ee2454282887e81a7036404f80bf0172034c1ba8107849e0ef437640d381720efc06980d9013e02fc25786ec81a7105420d80d9013e02fc306884501a60e9c89780b907520e24010838700560efc50c86e908c62d2c0dc8f210192051401580210192027c1d3810902421192069c3891e22036404f80bf095e16ac919409f81720efc18582eb013e0d2c17e80d902ce034c18586e506a20da4191905106e20a54797810686d30ea41c485531e210bf604f834b082203640b380d306161b941d48389005a00841c3802b06d217cc17e8f2101861b8c1b9916f04090dce1d48389063a09fc4b6436985d60c2e207809e82cf027c06c8167081e24920b3c0b9077e036448f816701b2247c06d830a8697102404f4301909e029441680a710910a06191814481df20f42968838813f02e41df80ef013e0d4401080270056)) (q (ReplayFast.packedGroup 6 0x1a3c34482930b6a3d6a1e6c4a5272508f611e858887970f343ea81231bbd06ee08a81ba878b12ac1e2409f885a027a06bc2690795007600e80d68d471abc35146df8d621b7a369c6030da51fe616481f88a5f133c297479587ce4f3a2ffc5ff0f291fde0238a8a8fe7030498743f58bfe0fd23f1d3bd25451f7e1088f02896f0a8425b479780d21e5a124c24912f91f561e6811f024636d23e7c13521311ea62db85c30cd51e8e14c82a903f109069b9824115351e8657284fb15051e7e69d8e651cb243046e4411d823a04bc6da43cd9aa6343408d8d1c879718bc1e685ce81af0f2c06b479b858206fa06bc0d707f91dc63b88d970292384a3b8c151029a35fa3b7cb2515f2093455846bb8d761dbc35886b7135d1dbe4c586a9131910d621a90628d6b1abc35a476586224a1a3b1c039008600fc62e4755a05e1a643558aca8ea740749fe94670d7226c23a0c7d7259a3f62397c945127a1acc49c41ad835a2512391cb4516861a6c59243c987920f1c20e43ad93120eb44d546d58daa1c8c35b86a513611c8e4d486a113591aee4d589a90d5a262235ac6b50d762cda373c6e7147a28441238a2a8dcf1b9c1258249140d1b9e502825314511b8e92286e3168e1adc59446e38d621abc3548b268d471aec3518b3a8dbf1a5c3578b2a81a34c8c068946913151b6e4b1897112c11b668178b5115651b5e1ae80a88dab26244c5869d131d14264cf85090a0a268227ccb3109f22cba0e2c18d043e0712369c5ef1e4d1b465a48f1516821a84592428593260a142848a508397458c4ae8f1303961aa459c46cf85ae302a366c1270c951b2e0718dd28d93038c02591228d8b1b1454d46c786ba471a362cab50d362ada361c4cb1fa51a16106867d83d608844a84679823e19de2138e708ce3012c077466f83d64962336cb17010919a639a87330e521c3c3ef465782521eda329c2bd01cd192e7d587a9038d192610893468c6308341088d828c4304d408f8d7c8c374a642e9868d27f1186621982fe83770ecc02981ba8b4b0bfc21883f30b4a133c26892a88c2f0db424c81848c2b00ec09190ad22390b960959138837705240dd4283a3be2644172843907d20a0a307c36d09322c92305c36d0f35177e2ef870a887f4a649fa843f0b721362304c1f103d63182303c099012e10fa141c5b9050610fc2f9c097026e032a2f5d3f5049d17a604b802e8bbf3e4c92c41fb875e0fbc0fd8d648bbb12bc7c445d9934614244d245d5807245e41c745d385423cbc7a84313862644aa2e8d0bb1f210b6e09582da8b2704ac0948e728b1b04348f043eb87d6450a2c0c42f252115ee948857784464c720f7c1ef06d609721f9c5a507e515a68fa85618dee40222afc52324a5152610f8e0c8a6b10642aa83530cbe08fc39d82951ed114c6900878288c7146c231452f8a324e5205cc0b925d114b628e8221251114ae10484528a0f12ac9184501897a0ca20d4c4ab035113f61ae8f7e89eb30448b944ed8862093a274c09303b9139e9eb8fc889c7025c06444e1885e119a26dc7052351134e28b8aec8987148c7ef40a383e2028a258c6f70689123e28f922c88f30abc337446d995e131c66741dd80a60772235c41f049d11969d5918688c710dc127424184822c2a22fc52324fd11261709036888710cc999442988660a2a20cc51d04424c72208c43305c50fce28b90b687e3148c15a43d987be0f947fc43c58cb240fc8d643ad8d3626b21d4c65f26690e9e0a38fc0874318fc7e1438981c6469a1c3c7e7045a46421bec36d16490dd61b2920886e7092456843699dd2093a1a5c12d0ede304a138c2d704e102d605a80cf0e42039a1a4c06b232906ae766800d01ed008601081aa86770084868433180422dba196c021200d0c7e01091ca8627008433b40d78042035a0e9c02103a50c060108e6285ff008477642fd8042444a179c0210f410bc601090de85db00842c042eb8042452a171c0211f8d0aee0109108856f008431042b580424712157c02122a50a3e0108ee2851700847774281804215da127c021075902ce01080b2805f008401741ed85be08d410141df8042516a0eececb217906969a992310c923d64234401980320e843a081a483b3148c14741c787ae11420ddd07f2009041e26381eb020d067e0228e7483030d4436391c682df1a049fc4167a27e44aa090d09320d23b7a084c13520b9041e29d800705fe0972082c647217103b628e820681b7036c5318a71049229e206dc0db14c2092c53340db848e094c53940d982de05d40b8816d1375034e21387da81a31a6c35089ae817f14442ca9150817b014c1d99129000a446205cc02103b2077c01740a9804240d46a0868c814b059489540a383d632e2016c1110059027e010849f075a3fec7dc8e68805b42cc9b8402b890640d2013c20706260802010c0b9077e00842e880270a522114015859f121900ae01384c30041009e051809f0152009c01586c103b900ae01380210ba2028c300809f075200ac2a78c2701a63f72015c0a3013e02a41d493f90d9600aa013c0a30c02027c05483a9005a3a4c615904b004e153a016c02d0146027c05486c1071213b406c802727a20422016c0270042028c04f83a90712153c73f840f09da139448c85db11cd009e01085d101460dd44228027037500ae05180270042) (ReplayFast.packedGroup 6 0x4d7a494d07519a5217e42f8ca6924f1314881492585d6359a491cff91211247e2e1861f28f9247655483250f5251f247dc4cb1a5d186e2d385170c3623ec35745d3a7f2174c05445b98b724fca48dce45276e435248cc3c1156521861078860922f1674758491587e2332a2c6c58d0efe00e4025806122721be4086870512263eea43dcea1218a394a2c6c70d0b1a21ea489c209271621d243dc0390e1a1c047dd921b2222082443d8874922347d4487c3ab21c91b3e41685a918e10e8e29184c50b3e0e8c631845f201a1b3c62f40f98a46104417182b518be107c635809302aa1dcc07c811905ae4034631490d80661fac0f8904724350cee466833a92172a5419449098866093a483c47b0e05241671391191d39240e0a189018b4e145c773832f0a9d23fe2d3851711f6186c11191c891d723ac7af48fd8bda12cc26c48ed81b226d447689f691f74fe42e991c691f34fe434688bf05423cba0b4c29f053605a49dd447b876e169c38787af00f611ec1138673231123de0f881b891eb168431c48f3848e2562478c8f1022a04ac69248f1a85a35820b0c35902c20a9c11f48ef9d6608546b048ed81be05f446c48eb8246043c69244798b52129c23c48e98286409449c482b98d620ac63148e7842a084c63148e598be31c4471c1490f4d238649e83bb12811e9e08a901b0f4e185a46fc8e111be2532470c3bd077e29ea46fc3bb129d23761398bf30cf5236e4a7894904a6252a46cc9c914ee05dc4fe41d98b52076246bc837191523567148ea319d200cc88c48d3a08e449a0bfc17f0215027e09e809e91a350e474d48cf890a01c231cc129043618e47cc43eba63a0fac93e48cd887610f494891b291970d2438891a29193084c5a748c7a10a18fc5a648c58a3a0abc14788c09187144498d487b81be21ea439c60110e5226621391ee895712ac44c48c1843e4bba45fc3ab1b99221e01c8886917b10ec93948bb897a2ae2141d3370505067e2cc819e917321646e948b7856e199a314cf490d1218a42334767963621d200cc20f15ed0026004801885bb1d9c16e486d90da336245ac039154d22ce21c828a916316ac82f48af895a4b02456c7e7229e523a455c15102923482454c59118d9229e24f93a08513165414448a58b2a144411680530fce4a9c38986730f0a497424348098cb24c421f1c6751011027e8a083e3013d1f3626287cc912f2c149b742418482225a451c4bd27990c8e32d832287ef0f841fb87d1027d228672c84431c1d227e9aa8e1e8c970f5c325489d884e346a44dce8100a6366a44cc3e52721225e44b8ad28cbf063410f851d0832155432f8f68912f44f45714895a652119a41ac1f11069224e69e820b1a5d224638287ea900f0d94403486ba24e0524435488f82220ce2102c51d04424a4c1418204911b4a1c78d828b06a643620e2c21f250e3c6c86d81c51f4e0d4c578488b88320a2c601858085070a0c170921885e7011c78d81c504fa0bca444c10d022a019468e45e9808e17a2443c037006a36fa442cdd90f923a52441c2a726ed22062db8f3890ff1c14394937f235118b6220940a81a7052406943338c5a0cca43ec1950401042610d810890f7078c9f548798842431a38fd27f0c5f0eac8ef43338c5e093a102d4550442147429682e1040a00a40c88195047e4c7c152829306b24f8c33083330aa9192e0498043084e04543258fab20f205cc38f43878b2a0e1a03cc0791b3d216642c884890ef109c08f920323c521d61088215198521ce207860d26d521c610a8a1e80f33a6c850870b0fa601e474d486d842a2164037486b9da2381a434cfd11986085469d4867897a426a432c4350675218e108902d00e114ae295871090c3131c83d485f82461cb4875485d9e3611d4967485b8126420c0b980ac80f301e474e4645898a191242cc84d0e1514ee2cf853a879b0eac1e68ff490af148c92a8fcc90ab00f49794853960a436a428c4e514a9213e8c68070834b12ac0d2480f86ca203a426c7d300f1212e11c93a51f91212610a9192908f083c10a8d2a908b167c12e4843876e10ac089866926cd0a262888288820f167c0834841898a287a398c115273a1cc499d483f821e43ea38cc37f0e32529a41ec6ed06a21b9241dc3a11f3a4e9a416c59f105920e61db8671806619c2083c213020d20de0f584c71ccd20d60fb895e9067038c0e048319ee64212084c135252a0422417cad5048e2b9a416c4c7249120ae0a8934c9053207c00a9270904f1444a2141c38972070a412c189103d208e210812b092a49b2410c03324e9207e10a81eb1d8d1f26255941c86470c8c37640798b2a144411683b90f9201e427d8572903714442cf8fa08f2f381c38cc7190f2d206601f8215232d205e34f8a9d05f22b0a404c69310110c562f883148dbf1b7c5378b288fab205c3ea8d14902f048c6b0811b1a4920569ed8f3d224d204e01f92749023528c3448629049d203e071935c90170ddc1ba8b2490132d149cc8f49094a1b8a403c211100b40b4927480394ba3eea3e7c63b0f9d068e85592e503451aee35d8f490da91b465a486d110061ae43538b5690071b445a48b350d3e2cc218ac625062a19aa3eacded023e36ea124c9530faa4ed412447d59312091c4c0473b875610c421792910a9d1abe28e821f0aa5162623a873a894b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c0a189530b523f844a089ff08c228f219bc077037634e41b28a251a9a047425184391a8e31940f8859f04ba47d43a241bb80ee353408e80cd00ea07646a483371a36052421381150f4e35442d4947b1a8e0e041d981bb09ea243c46582d7002a001439c850f201a20dc6954337a826033208ec07700ea35346a58151023a34e49a68d49082225b468d85a91086125c6a8411d80ee352c0a88d4d019a01d419b81631a3604746a484950f4e35442d484af0b3e29ea08ec96d0f92163c08e8d50866f01dc6a5845f1a5631940f4803715b507661f3833680ef01d403b81d9068b169c25180f883b301dc0668075068a02341cd838900ea02340dc81d907e20e8c1e5c143204a25721d1c04b16364dbc25e81e30ba90e6e959837b03ee07c44ad438980ee128c21c8345007215a40dc434598da01dc1a283f100ea31a4046901f11c90d16636807700ea03342089413068a16a426e837718d202348208c70868b319c03b80cd0822504c634890f0f7e318c262859f274d01de1a285a700ee01d4046896d28e2177420a85a70a2e093c2e98ee70a9e24741c493ed1ad10e2601c850915b50d1603b8345293e35921a2c85f00ed071e1bf906e8373527c6ab40778372033463581c718c6262c6348495025a01dc63341c798d605441db85a700ea071c62f842b12da31a408a808d0bba19a449d8c70838f31ac0a8851700ea10a41278c69083e1254046947108f610243ba932f212631820dcc1b9019a01d4636808d18d631a40a8882b092a071c0b188e5095e25320e3c52318d20234636813724fe0b8463092f1099a17748c58f5518e20db48209487130d06e603a841102c625b42c785a918d631c40a8811d892e237a07cc08d0785033607c81b90b4e0bf408e8517019a0ad46e98db31baa07644878115029237743998616819b264407c81b905fa033408e839b10c2383a0dcc0cd023a03e42d3851700ea06e401981c71bae0edc6a281510ce21c4c6ea8f450f0a242490681631ec2374c09f8edd24f613fc4ff41c783720e8c06641b9823a342c066811d0d92033401a88e2819b03e408e80cd1992145c02983b305fa327c646944d056a332a066c11d191a033408e80f90a2e06e46668ccb02a2108448391e68373242464f8123199213a466640cd823a33240dc811d01f2169c28b83b300a603346668ccb0ce644740a88421092a4b2a0dcc11d01f2145c4848c67193e253c666411d81f2071c1c481b905fa169c28b8345023a12c487283cb16f112c6381877512163eea1a2c3451a1906e607c8389038e128c2d382fd0a2e0ad40dc43458b4e128c01c89110ac106e6071839b22c20d1470d411d8b4e145c4848f7503e244e40dc811d1b910e260e384b1071203e42d3851700ea264404685dd0c363b9c1048fbb0e0643944c98de0933f08249ee4993876e19c46ef499181f2262e2d3897180ea25b6046940489630e24688885f038d0e2607c81c712da038c258803922c20e2474c44b18b4e145c258496d838e00e4471c0f90a2e24242d385170712442c1cd93011c39071e0e388e301f20bf42d38517191e322487281d9056a05243998c991922045430b48fd95fe439410487750a023b9a471c1c701f2238c47e896c920f1254483496d9922324c24a81510842241c8fc48fd91c6071c07c85171212324c3f08c8891c7071c62e47ed9dce23f48e44773a3a6318a0e3c0f90a2e071c17e87731942052473b82b519a91dce2d382fd0a2e243c3ba90b503be328c2358118838f03e428b81c70fda1dcc4848ca10fc2335a3f6c1c701f2145c2d38f9121ca1c0a0e3c1c718cd1dce66b916b19a90aee0469470838f03e40e385a70a2e43943ba90b518d1071e28b890918d6253c62f40f9838e0aec6ec8f0901f21dcc7468e7f2216243c37b42bb92e2071c3f68dd303b2377429182bb056a36cc4718dd4921f243c4b6497d862e28424b8c0f90fda071c1f880350096038c15d88611c1e39ec0f8814921063b3c02e486181c6442c1cd81d90dfa384470c8737024e28e23f6c1c701f2012c3f68dd71a1600cc3f5821503e2167c81887030e0e1c3c7a292b925e91fb607c8035009644b40e38d4b01f21dce01a83888d93352c3648d48838f03e40e3877310c207c401c804b00c21bdc38784a31bc61fb48fa84391b71218607c83a30ee6071c07c910b22ba1bdc6af93e71aad1dce0e380f90ee637c442fc03929351dce0e380f90096467c01c83891ac90d161a289110ded12c687284b08747012c8cf41c7a93e03e607c8c8d1992071c66683f11996014c1d9944d0576327a0e3c0f91992014c64692fb18c903e607c8cd90746128c64a81d919de0fc467090b50ef63bdc3ba8127093247d420f81c6874703e464a8ce718da217c20890c119c103e698480f88233024c087814909e903e63b18c6718ba03e41f88c6907ae0e8a07ccc6b01f2046463443a3a16a1df41d187c718c20dec0fb88610d9d04661eb8c6b0a4642d43ba877b21ca3bdc2d48fff18e103e65ae8b5f095213141c784110eea317c7668781012603e48ff877306f6137c086811921fa48b4631496d894647d24aec375204d254e1bb84dd148125461db8151092a1084704918e891f242409d848e8d9b125426286cc929f024c08781dc92931c2c3e38caf199e0dec0fb8861105a16a4669493b82a2) (ReplayFast.packedGroup 6 0xfc7728ccf109a1c5a05ec0af1cf221b2057c02d015e142402580ef00f201d47408de521ae391ca4f82831d4d02be28492f90a1201e407783f1015e46ac38180bd094613fc70b40af9bb60f846168c2b1d263a2421680af049d0fc6077807920d614ac1f88dec8a571424019911901de41ac02583e107e2312c7598c491c4e0a3c87890d3173a0fa4727932f0b250fc61f8850981de128c668803f19b644648358ca919c610e4a4891f8823b030c08e80c88507225c46242718b324b1a0edc4a90a5906de6e0927f1b690586317828282ab3c6c0c68475005e076c11f40ef81de05540198aa682ab055466b850902c200fc0aa80ef04e206dc66a450982aa01e464741b78fc251d465041619992055602980ef22ca1f9c077c0ef005a142429581551d123abc1db804b00ea05443f092fd0ffe389c104810d0b26025c94f82e102c24bc20aac0ef005a1424295815528ea23542549475036e1e5433287e102a238ac10a8802836f0edca3a87e11c16054402581b682ab51d47478e17076e0554a3a8e1702221ffa296c6650f2914ae03c8df31bda376c03c84a917e22fbc822852b042a08341088df71b8a3744221851d0aee36ec8648155021a1ffa295c04b25f914260958b7901df00b403c8c9719a233a43f080ef195251d467140ef99a200fc1db80ef00a6336a138d1a904e21c0a245c2152889121624b8a52875312ac7fc42718f5e1c3c1dc852a81a70f7c88d407980f200ec050827101a60ea42428e7b091646a4381851d0e1e0a3ca538e7c890b12141d4c02d00f23a0401d83a923521c0c1d9805301de00b406980791d1e128c27fc43923e90ea6016827100f23a22069c02d04e200ec1d48905075200b403c80d31c2d0ea601d83a92352034c381870f20e61f9c65043a984e201e4708827100f200ec88c8e7a84e300b403c80a104e212141d4848b917239fa1d4c07904e20ea42428123007639f4a5387110e0a1ca4039915f04222282242c22d0ba10ea6138822d00ea25b42e88079014222e41758f0884e301e41388e8108e24f9c38183a884e309c403c803b00ea3a0444d8e8f1d2e446430a8e17042222bc730427180f23a04091805304e20ea438193e71d1d0ea64248e8f05d63a4a138c93b22424472057c3a921e101e67c887090e6e1c0c387802d024600ec057848b0a620f441eb855b00f23acc74e8eaf223214741478e2680f3048c0168f910e061c3c3848737015e122c29883d107ae156c03c82270e161db401d84ff234244648b98147090a048c17582711c520d9429642719e360bac72a8e29041a10cc29682710a1115862d5896c8ab705443f0935f22e638847558ea71d3a10cc8df43c58b560f1227fc4ff1d4d14c67c887070ef200ec1c6452d9d7214b4660448b8246443a03cc0af1f221c0c387870b0f8e00b401d80751da6463c751848b1d4e0854493807912da10b42c7824f0a1e3bf2245cf910e061c3c769802d015e463c751851d05d60a3c71080d31d3902be7c887030e1e381c0a38ee5001a21aca5387e720e61c2c3e98fbf015e21647228e1f1d42128c21c848b0ce6166411683b9100e15d4661850f24fd02be016812300ea14740578e43051e37f2057cf1b043e162405785311c3a0bac70d45318a3a0a3c66b452b892a10840a8931510f1142691180ec89ff0bac75144e98a124a842ec4485805a33b223dc5311d8902be8f087070e3a00ec1eb9103114602ba230cfbf1961086601e8219098e121403943a1a10a3e741d0445f84224a02201c317206e05021fac4bd05e50e4e2cc903080ab0e5c1c9805507e90e8e12a855b04b90e6e1b683650c810bce02382f300ae07121c4c21310890b9616b8388819b3d5c4ad40778b4e3c22016c2e50b52169c0668f0900ee00b41cd8f4f25f224a2016c2e500ee03342d38f0909d201dc17285a7019a3c242088215005a4be464f4337a042085a066c2e500ee033419b85a7261211ea1c4c129201d0cde1728077007e169c0668389094641ac98483a308720cda1d1c03f0ad247d4a238ce0871301dc2d380cd07124c242014389807e169c2089309066f446487b8ca708c237fa172c2e5066e117c1d1807700ea25b41c444b1886a3b9a22fc2e500ea0d1403b83a305ca145c4b888f71996333424a84b087470b9403a834508be0b9403b80cd00ea25c404694710bba105c20484f506ee0dd41d189890b463a9227ac51711fe3b9c2a78901272d0e8e1bf83a302a20edc66a8e6502521ffa22fc2e508be01da258c12b00a60ecc1c0806902a2108488e852b109d117e28b88fc87470e8ca2342e580ee117c03a808d280a12c46678e8703e20b92258c07500ee0234a0284b109d3243466444b180ee08541c092f919964b14381890f0746333222fc077019a01d404694052612117c23dccd90096246c230c1f10b19117e03b8075011a51bc201c053076600fc201812b01de2e7467344039d5a526c67043f182562e721d1c7af0e1e2bac2878950873739ec83a8e82871339f473d88391991047608683d1213501de08e8077066f128ca388075011901de08e85a700ee01d46a5896d02a23524210849508f61bdc399929d1a720cdc68d81151276354404685dc866f01dc066871f18ca34ac0258ef083770ecc56f411d823a01dc6a681bb1a720d9419b8d1b0292044c2cf8523056a)) (q (ReplayFast.packedGroup 6 0xb46cc47cb805a33f23dfc02d17991ece0168d7a8f6300b46bc47af805a35d23d3c02d1aed1e5e0168da48e9700b46c84739805a35f2399c02d19e91cb60168c748e3300b45df4717805a33ea38ac02d1ae51c4e0168bce8e2300b463e470f805a367a364c02d18fd19ce0168c788ce300b45b14669805a360a32fc02d18ed191e0168bc28c5f00b4680461b805a316a30ac02d172917760168d808bb300b467c45d1805a35c22e1c02d19fd16de0168d8e8b2700b46c6458d805a36722c4c02d1b3515d60168c7a8ae700b46d0455b805a320229ec02d1b2d14d60168daa8a6300b46c94519805a369a27fc02d1b5913860168c7288c300b467b4453805a3622221c02d1b0d0f8e0168d8a877300b46c243b7805a36ba1c5c02d190d0e1e0168d9486b300b45b0434d805a2f12138c02d17a108b60168bca83bb00b45e04169805a2e4a0a8c02d17b9046e1bc86d080f3166403c41198cea0ed424b87b08087046c02183d723ce21dc38187071d9a1c7442d40c38046006c06140f787a60f5437a40af804a4372056c0350159024e10a84fe80f71564238849707c501e60f587de809716640254075842206ec65f404b98d2332c0348ce100964dd44b58cca80d3012c034807518d201e43858f932942097203cd24f199501d678d8c69044e2014665406986ca01d2025c04b00d23384634821100eb32fc0dd836d19c9012e03a804b04b6078c634806919c208441068cbf19664a4c9b7851d250e328c648824f19960b5c0498123083e1cb407b404b8096337c634874b0e6e01a46708211041a32fc65992930376328c9ed8ce480eb01a403a8ce0809701a4670804b00eb089c78d8cb3041a31a2025ccd509ca0ec43a287cb0e8e1c14025857280d30854634404b8a1e0a3c6518c69224e332a016c06900f600b403c804b247e0e2c961404b80f2012c6a5842d093a01ec0168d4f114a351a029c34d049d012e03a807b00964c14029807b0232165403480af0f92077208cc02d00f2353a03ac05300f600b403c806928ea3194637827118bd014e0a880690952014c08c822d00ea11c40b4807b005a01e42218bbb1ab60e1c10b813b06b108b611683b900f2110c693411980f605440298079076e08b408c88ad1a39046603c842b08a604646a3445388561c6403d43b780d222bc0a8805300f6165411683b700f2529c38b8f930fa6404c46184e51a75014e03d802d00f23564029911d0e221ddc6a7804327910d667d782e1245a0d647f143b9812620fa057c07b005a01e46a78511015d077603d807918ca232469c406980d201e4298415180f2342c03c807b005a34541dc815106ca0db438c81dd1a110ee603480791a1d054603c815084e310ac38c41519a160dfc0a8807900f600b468a80691a1e1e5c13884430856084c68b8d05115e34220eecd17085622bc68240bf8756146428d853d27bd01ee03c80bf03ba01ec229819700d201e41dc8893169e31a21dcc2eb03ba01ec03c83b91cf234ea221d4a7045a156a1dcc1dd045a114c03c820b06ca0ee42218d690b3648446aa444380f20ee40348d5d00ea15821dcc36508a6082c0ee8271845a0ee40a8827083bb01e40168d4f08a6356402981dd1ace44743898f451dc231ba0eec02d00d201e41758d6080f700b4034807900f635840ed84431a2a349447580931ab20774492407b845a114c034807900f6354c3f387171f2606ec6b1836d0b3607ac12d407b845a0ee403c81db08860bac455807b0e221c4c39487850376474c2c784610a6a349c8af8d1688c301e43fa8d5488a7114c230434384be0d0a1fccf5909c23d6494888948137026c1fc45698b861494845455b8b3614d2243c7c90eb1114e24384528a6b1c543d987170fa60ee433a849702a250c4833448780d201e424385319a9200b403480791ac222d4634452b8b9216dc26792388a13147410f8f19250e063429a4487805a01d428e821f1e324a1c8f9835310ba162411f852f05520a5432f84d120aa0a2a230c06900f2118469982eb1a5d118603c8d3100f200b469a94a70e261e143fa8d2c886f19d424b8b2a815b038c056435986b245c411f434d869a0ecc24343378a52110426e837706ea410419b43b3886e189c12740bd817a3b120dcc67509262b1c4b283c1156d02fe6ab802d1cf235aa034c46100d201e428480bf0372351a05fc06908c2142403c802d017e527c5cb40bf80f20ecc05f8d4e87670ecc84a927a8a1300b403c8c6f18ce319445483b90a221f34116907088c301a4229c02d00f235ac63688b51a990fc69e18d5680d300b4034838b80f239e463388b51a8d02be03c8d5118ca19d4057420583ee182455b84a51e924e645598ab50d5a2a6a0cfc19f18cd06ee2d5814882ab166c9ab41498a3a088496a41338b56147478d9287043e1abc23a92d90cb6191c80c811702660552034c07918de01e40a480691acd052603c8d4f094631bc0f880391ab206ec2b4814908723492034c0791a8a353c1bf807902a2125421083b7176e2ed4220806900ea1c4438a8737253a350c110820511e2114c49d85ab1add03be7fc887d0b9d02f61c58782815f012c11692a680f30fc40578079017a39e464740bd817a03bc057855900ea0a0c057846100a6459c05744ff80e23b248b640bd817a0fc60198aa7015d02f605780bd0002) (ReplayFast.packedGroup 6 0x450467383af1f6649c499d800d0c3a17fc1ca40b7a1823e440918ce10e061f7476683d1235e4504484938c803b01a40ff930921ee32dc08d810d221a1f741e88291003a0514208813e803b330c1b28875021a47843858f93097a00fc023801d03163ff4137876b05ae02bc05b8371269e3dfa05bc047016e02e401087a0831703ac92f401d808e330c1b28b8503c61bec2038f8524b2097412a818b19de163c11381d30c2203ac1cf841d26f600720e9c2ab22563b0c0e9858b0d024e6a148c06903fe4c24138d0f726d232da0c5c02903160e7c15541ff83fe40f437c870523c20434028921307a2430c10490f7261247e48938271235e24247e28dfe84e33f1472641ffa07a1be438291e1218621d41049309023612a48fc8e2505b6311c0b04069a612046c03484a3095e12a401687ff0fce40f40a8d04723f100b604680f921ee04dc32f808d01f20544248838b0d9204ac1b685a3005a23849648fbc81f343dc984803f03fe13949e187ff0cbe156c1c5867510ba087c0d189a680d343dc984803f023603e40a881ff09ca4f0c3ff865f0b563c6c42e821f071611d411f80690ce6140c108836715c901a687b803f02a207fc9e1865f26121ffc2c7885d0a5e087c3388c03112e13848608069234a0fe20ffd0f726121fd427f845303e240f486184610df2084425e87050e9647849498419112e1f520a8d0f72612169c3ff844303e240f486184610df221d425e870523c22c6c0a8413783e2430c54a8460805b145c90e91c91dce04dc25e833b005a44320a8c1230f6104de9ee88ff1dcd046e09b84a302360d643df871303e200e491e91571dba20dc0a886f905fa1c140b4871928c20bac138411b853a0a4406081f90b9613c4535811b17422e9c5ae8039247a07c402893c317622ed428b947d0baa1a043c788ba82370a7414881f903fe046c5b88c1f182e17d497c8c2b03be309a08dc03f2612046c14f8b7717ee234c804429fa61203042e3829b052210b49f086f9207a2e040ef84a10d161e3c1bc86d11719046e06085c705360a4461c8c3303be1284345878f023630fa0ffc12b03fe00fc8f090c1221a43dc38384bd1e8a0a7c8048bff28ba2f9a14fcb6528ba2db20ffcb7124f2305a09bc137018207fc401896d06b21efc1388713249a00cc0f891a9260e1752135d22705fd04de09b826b04d243740b441ffa27604de0608137187a2e1c5da903d25f207c437c8c530e0a1ddc61591e1240e47e426a810d07a231245ef8209222904de14e8291018207e42e6829f07fa0a6c2e3869104d20e8409b8599155607fc94387c1041207c45ae8b7127f62e0209bc29d052207e42cc80c10b8204dc59f82690536171c348840b0b9616ec0ff92870f82491c27d8b3c88172ac4557855d156d0e865d78b7b0bea30da133c36d06f2055209bc4a9095e124414d85c70d22212409b8c2f189a108413388131771099e257829b0b8e1a444248137185e315c1da84a9189a1084226849104d2099c319840b10c231541d08511042e0cd40868bb900ce214a430c633095e30bc2548c4d0b322ee41bf80c100ce04ac8f0870b0e063e4c8a485670d5e515460292bf042d214e8f0870d038d102e31984af089a12a462684910816166462a80c1166a51541ba440b884211341bf80c104d2099c1d08595042e248419a939f021a1c0c8f08bb8826f12a4257849101820a7414d8291053e099c1b6837902aa30ac62484210816214c1eb8bef170e00e45da881520021f3c5fc80df026e303a42fc4150da9214e6248c2b06da03045908b1f0d2e214a205cc4918561244060840b039618cc429c81317692126257844d18a2313c2cd836d1f79201607190008f9721242ba41a18342024a3c4c35b01511cce1ad80888d2b2b1c561869515891c5e0258ce28df73e14828462f95461a64550461586da12640f88a9a8357109c1c785d503561dd2020c04103d2038c8bb80ac8bdf12544e845d989320db479d45c381c615f68cd8efe8a1316547cf447b80a200e41b286fb00c1118602885d482d3176430d871702d248f42e141bd8bde22da0d8c5ed116d05a623d862f08c205a430a81b10b4e063410f928705c61abc77388cd239a045c0de41b18bb211ec31785a70a121f2c23081690c2a06c410f928705c652a415b8ee7119a0b5c8e6831b0cc212f40da84cf25221ccc06b83c71816032c40241b18a2e169c8e481b10a9d142e83e857d0a9d11ee38b84610bb2186c01c85090f960144a1c847b0f0620143bb8047071e12f42ac885308c11426284885f0c5e17642e187172866186a284c61b0e2e217c317859903e21184a1c84e50f121bc4285850890bf25b430d85a70b861c5c02893050bb1216e2d391b488c311842ec48598b4e25b2230c4610e2e0114849877f0e02402430d4137826e031a3d2c1150f4a00148f6484f8c6e12642d0860f14920c9c5a1484da87214c2424c215218614c23d6c7ad26810fae10a943685e314ac1f58c0109a20bc222dc9f308b62992310d26123c1060e8af814d092e060a0bfc2d702fd11968928464805b00b43104631805a18c2422c02d1779210e0168bc6907f00b45ec4839805a2f5241bc02d17ad20ae0168bda900f00b45e44805805a33ca401c02d17a51ffe0168c828feb00b464247e7805a36a2117c02d045d1f860168da28f9b))) (q (q (ReplayFast.packedGroup 6 0x1fd2146c44708e60a343dc849a857b131c2658e94850f47848239048843316042bb418b99d635a40c58ebb25f23a920c5ce9119d635a475281370315074e31988128317062c75e40cf825610841eb83d507a60dfc033881323c21c2c38187091f261db497b81c90e6e144c2d886f50de61c943f7839b0c82061c0c2936d0422033c0a982dd07460c1415e827903d2039a0c5cea50bea35a2084c62f0d661a9c5664107a6d23182076c18b01da329c0838c5e81db317c19c80070fba0f4488684bd16d6074c10c810909520824108940501da3274332932884330ce400391e10e0e1de48498c9b221a12f41df85488317328c0c58c5e83a7041c653818b194606262d584ad0cb203140034107850e0ce410a80710e161cfc7c987c70b3e1cb40e98c9b03ee08640f5881f020e32a40c48c9d0b52405c4be90dc83a70a1c19c821500e21c2c3e385290e5a0b940e98ca885cb16a411c936910ad0a1e19c821500e21c2c3b68f930e5a32ac9909259044e07ac64d828719524da47f882e519390a1e19c821500e21c2c3e381d39e02001a0c5c007067247843838779007e1cb45b58b692612329c1c79093216a12f464d82f319110426655836d067247843858f930b4649640f58259211a326a078c88f18be043c62e40ed8fe6119a003c00703a601de6678c65042a0cec6668077193e001c0a687f101da32348fe87090e6e4f6c3e48cd281db332c6328077193e0444003818b19a215d49b48caf007a25240394077999e001c0c58cd10aea148c11c936905c231946578825040d001e0c58cd1000e332c208857501da01dc0c5884b19a103b60038ccb0aea319465e821100ee0cec666818b19a2186417f8c9f083e05343dd8c8d01ab186411c90cd1f92139c36b8b5306ba05941f980ed01aa495a003c575197a3194094836504220cec666818b19a22dcc5b88421092a008496281090c6618ec3858709199e334c39f873705fe489c7f9818726da12f40a380df193e10ec21e9291195e07ac07880071f82408c646826f01fe030a03bc18b19a215d41df905b077616a46698077067633345b98b71092e31941b68215130a25bc1bb86dd0eae0c9415580a9059a0a1a19dc18b19a20cec48a43598b52100219dc57503fe333c632818b19a241d4669829d8b524d9211dcfc90872120c27341ff831633442ba85a705fa0bfc0e984e709063f220e9c575031633440d0c5170b4e08e486682210fda161a0c5cc650b320684667818b03fe012c09a836510c6089c78d8079195d06860ff804b1036062e0ff804b197a319414e81a103a6333c2ca8215258a1c2c3e38ed703162be410e846c831731940ff804b03a6062c66741d3997a074c0dd8cd283a715d411d8c6503fe012c0e992c50e121cdc3858f93034204ac65e859b0c16009403f923683a70a746328cbd03fe012c1068caf0a3a06ec949900d0d5e334c0e983110b36183a0d0cc65197a07fc025849919a6068410a833a834307fc0258cc90932334c632812b197a4b1438181a1067706ec66741a180ce068214ec3bf047732f40ff804b0ab208ec14e8ccd06760eec2d58cd31022124ca15433b853a0f0c25783c3092233342ac8cd31022166c14fc67500b50a762ba829d078611240e9429d8b56334c2ba8559077607fc0258cc91e56139424c8994852308540338495053908ee667823b18ca07fc025818ba0ea062a11dc1ff0096333c65e823b199a12541488c65042a0a76962881d104d0a460338c648477333c2ba8449193e31940ff804b084e019c8fe87031cde33220ffcc650476333c28881ff193e47f43818291002e3332148c29119a608ec66781ff193e0444049863316e62dc415a842d229a12ac1ef8ff8852308ec66781ff193e47f438487370222024c3198b7316e24f6c66682b507b2453211dc23b05160bac2198c9f053a223414f84ad05210a7e666855919a6204433a8cbd19a60d9c65781f703d60ddc551429d85d63334145842f086215645b98b71044206ec20c81a319a64a4433a8caf03ee07ac5464291847604441758ccd029a1fc4646852d111a32bc42a87031d9a1e04898800d1d8a332211dcb7316e208541068211199e32bc4458cbc83ff10cc0ff82150516333a0ffc1ff0e16464ca3a8c8c83ff10a4667890908661f1c8b686331ff6149c0ff8cd30a7232f425493d883ff10cc5b98b711eb244ba0e9c1d30952012a0e9c4a3193e31946668111029a21fc39a8617031712bc66940c5a82a082492793430e0e0eac3bc85010a9d02de11c8f950112009402b922f23f60592047c68b02be1cca02dc99d077626b2010d2c51df2304a00ec06921ee4c2401f81ff196e007424884a3095e12a46738cef19c210848b588150f9e04ac8f68c95194e5104661401d80d207fc984811b00421f741e8801c80432e1409481110256330c653848f19c1007687b930900d207fc65b801d016e325402391e1221a1c2426484c10e6e008465380970272019499780c519c2339c66180df092a4aba010c03f192a4784383877912261c2439b8b850236062c670802119ce057402d8023011e4d849458147011608ec232405b99c2011c06280cb01be016c13f8a3908f233ba010d1e10e121cdc3818ecd008e00fc9388495029a023c49e89fd14420bbc03e80208317478438187811d9a1f745bf803f0882) (ReplayFast.packedGroup 6 0x7dc28e824f083e067c05180450786513c2a9419f841a020433e8cc08147033c01e804b02562154381820d0ab220440338f2b014606260a58070814725cc4bd880d0ac6452201ec03d019e065c10680310e2e33c4051812b0bbe01ca067c081032e00c40678c6f198a028c10681bb19e249643a38705249e001a067c081019e16ac3b98189019f0314018819b019e067c0d3851d041a00f4484824f111e03b4039870b0e063e4c76681eb214e03d20d3c53f029601c4484888e833f020463182210102318c06280310a3a31c41b681970c1207dc15a8909049e204463580ed076a19d424b8485029a08145518c5d14d207b422c837925be0b0458c40cf8062066c022808123a6065c0fb8c63041a4cf454440c5810219cc30d819703ee02343424081800e195c018819f18dd01c60188045018a02040388ce9092e0eec1df80ce80e3011401880c5010201c46358675092e20440c792c9128e0f04527418f96560f044c74071808a031401880810412066c038871709324b143858f9324b207ac0c7867510220efc02d4071808a0314018853f01020824038870b0e123e4c39b925903d6242407693db031f087c65a408199e231c4110821700f20202062c0450a7e031414782b5031e088447440cf930a4b2449e40c5877e0116018819b008a052c06780c48337168c2cc8cf0829708841ba40cf821a033c38b812b00c9033e15a8545114d031602280c50062033c21682b500a6150c2a283ff267d033e022818f044228f44598142818b128c022406582d2049c0328c5c808b00c4022818f018a0db40678ce9092e168c0a540cf86da166c5998811166a1a640a540c5808a08240188c710316031425487171046001c6788c71171e2e2c29480cf19b90316638803119e22e3c5c5852919ba001c06292210e2e033e24a80ce831f08841bb40fd82561c5a03ac0310fea0b740468599135901162a282090062093c20f807505f6001c0228c7121ee020610f8cba808b107c7a4863306da1b44022841b1e520a5c149806f0e2e242422e888f02ca23b2037c49900dd01d67a4863304121244254871700de31bc6388c6b06da0bec0aa406f82564a5a022cc6f02aa31aa018c5a7036e01bc03a8c69006231c41b684990b46011404080fd05f6052e7de8b2481fb145c2d380c98ba6153a040c1b700de01d4018804518e2168c63485170b4e128c17e823d0c1e03b41bc82fb259204541668a0c808b0bfc2d391b3268a0adc2f6814b0cd500c60378075036e001c0dd84af05fe046c2d3823b18c60d94634812d0a2e169c34182ff243a31ac24a80311476050c07f80fc806331ac8b58c5d092a318c096841f20a23f5c0cd83710c220f241fe841d07a20fa43d2916918be00c4022843d012e4cb4630818f2522073203ac06f036e071417f811b0b4e145c90e81df0952186463580ed029a01d41e2865928c616949fc90430c12020418180c908de141c1f384b301e2283a064d4630c32077c2d3832301aa04fa040c65905fe145c2d386ed14b6106c43981a9096604342c3808108b6298c0be89c280eb31ac28b85a70ba631c4773854f06da168c24b82fb164901be0db82ff0a2e169c003806f1dce153c03a86590c323dd422e82fb111e0dd419d80c880eb06dc159800705fe169c0378ee70412493c3848ef70a2e153c319807505f60e54147837d0256069c609849903150df666f8ce5092e168c1be43958b4e223c48180c906da0cee2d18a3c819343dc8668cba80eb001c0db82ff0b4e01bc77382090a2e153c48f863302361a0c32d823b280e493c3848ef70e161db491083d105fe169c28b921d00ea43046098c93198243dc3038365196a0c241cf804704de032c064945901d20c4a03ad0f7219a32ca037c03f0a2e169c25e910d065204ac447877f051e10cc38685d300ea01ba159c3bd038907fe15b8ef2838b06dc17f9471094602da0dbc61b0e2201a400340fd81fa3f020d3c46b10250196086811500ca317a0cec4c5000d03d620f83ab0402080c01282d701ea022a0a5c5a71f9208e48808221198e00ac80b8025204503ce095812711123432007c1ff001e03cc0f1814b1d02351c2cc91ab0fbe1c2c72c8f1b1f2606ec113825b06da3a0a0a5c00f067603cc3d1840703fe118c08d814b22c234341f081a6829700e43d181e3032e0cec09591ab22c244343818707097a3b347a28061001a1474462928705e6052a079c1ff0676003c0798463023645840ce8bab1a1a0f840ae81a7808e4a440e2419d83fe003c079916103e200e409591ab0e061c1c7668f4500c200340cb851d118a4a1c9b7814ba13e06da079ce811a8e07c42cc91ab0fbe1c0c72c8ecd25264a1c9b78e0f05ae3dc46e9400f83fe128c0fb800f1c8e34b471a81f10b321f7c718812b22c20a1c88687dd1b82037c25e83d11166147411081bb0aaa3924a0783270c29003e0ff81f1006e0cec28e828f049e107c1ca91612126132c2ea90f70efa1dd43bd877f033a3f4c007800d1a3a2ea468688890e7e3b3477b87010416069c07990490566496c0a5804d0e9d0e567408d471c1e1664106903121fe05c433c41ff98ce0cec5ba811b025607fc87b90c1221a32c41fa8c8e86771c44141c53102d204ac8b086210e2a0a0c1dc4339842242a203bc03f006601da182c5e50ccd0b761c5855b0cea)) (q (ReplayFast.packedGroup 6 0x31b41e8805510ea083465b88671635015600c8717003a00840328ce718da0f4441140438042019463683d100aa008403280190e2e3254038850f18da21d41068cb724fe010c6534071804231b4098801d19ce019c1bf914929390196040848b00ca006438b801d18d6317421086cc80cb020428883d10512006438b801d00ca31ac6308421118e318c00e8c6b076a0dfc24a807101450196040859507a20a2400c8717003a00fc10a8065251e50bc65a93d31981020604080190e2e02f40938c5c817b18b438b408180321c5c1e8828901023184096811518c6028e38f8c5e8103006407e406588420ed4288806706fe00fc0e3939f074a1c343ba80730a660e4200ad3b922be005400288d680330f4400c8065000e01d44204065800e019402a80758042082410a87ff1f8a083465b40658fba10444474055803a0084673882319c100c6887801d0042339c40a8cee8033001c0108c6d0b3e0074635803118d20084636816907a2131402a801918e216a40328c63092a2cf49b4837a80cb0084636801d18d64e9c3e28ef72505006600e8c6b004231b457b801911cd015600e8c6b084200846368491095e31c441d8c6300330074635802118da05a400c810680630084636801d18d62d745af83d107ce0f941ef8c5d0ec63fd426289090722317c3ba8ecd22bd0076018805518d210b4171803100aa31a42168b5d16be0abc7fd8f5900620154634914d085a3fec00e8c6f0b2a2d745af802100ca31c42d6836d00ea19440ff8377033a2cb203ac03100aa0d0c634406580620154634914d22820ad45ae8b5f0cba19541fb8ff880ab00c4633805518de0074003800187623dec000800301790156018801d00ca128c0408c7106da18dc24c80a300ea0efc24c80548147016c19b408180620a740b440758b3e0072038c06b084e456c9b1405b927a2614193899a80ab213c40540458216008c7db4031803a4c24003401d800e00840188ce1085a127c63693e10f0600840188ce1085a007424f804500a60fbc67690f919b100c6010801d19da001c0188cd8808b008400e8ced170a2e040038cd90062338421684ab055e3fec19681a507f6034c1f09400806313941d8802118da0dfc0338b7f08e204ac8fc87dd221a1c0c260878100aa109428a401d804231b4003801d19b1008602d80310042147410f9287049e3e9c8f9833300ea46cc27780450376202446094a901fe18043d18a03141d011603a805b00423c6c11a8031008a0204038829917222e241338b7c80eb008478d8031008a02042d5807105322e445c48b7d127e0db424b8675031d01c601092870666087c8f9851d049e00c403880750e2e08644464075810231ac638849706da00c46378675076a008494382d70a3a093c022873118be4a4c07f8c6306ee04b452140718042087c8f9805b000e4a1c1998f1b046a3e9c28e824f0062020403a818b014601c425e84cf09a2035c996905501da230438b864b1926011c13f91250239028e01092870666087c8f980310922126438b888d0a5619941fc40758042087c003851d0062028c2aa8071092a01d2051c021043e47cc003928705ae14741278031099e134482a932d0e2e03b4a1191f91ede4cea038c021043e1474018855500e201d638b86651119016e018804500420204338855b1e364a1c1a98133047e0e2c16e8075052a0db424b893f031d0116010808121564a1a01ec51b049d008602d803d014632ec2d58021267212f46308cad02520112010c03d014632ec630805b195a08440948031010232d4319865900421c5a051c03d18c2016c656821106ca04a40188cb9010232d43498675102206241bb8ae880b7016c01e8031197216640408cb5037632ec03dc3bf077a01ea02dc03d006232e42cc8081196a028c0dd8811197619d424b805a814700f40188cb90b3231840fb8cad02520d9410880a3031251b2051c5ab078626244af86e109d10206062803d014600c417587170376020424c8cba818b028c01e80311972166463082eb0e2e14741479423049e107c656814300de32ec2d58cb10fc62142037c63b042201ba040c007007a028c28e822118c20bac14794230062020438b40a38062028c5af8b5d0a3a231480682eb03764a4c127800705ae1c5c63880ed086a019424c8b1b11323172051c8c50062088c05185ab0cb6155c25e8007094203f488640a380620bac38b812b000e088c8f087031d9a028c5c68b910a3a4034949824f05ae03b420f84351eda2c6c64c40a380621c5c24c851d01034b74038c24f0aaa107c0e94045a21a001a01ec03d21ee001a01ec03d0b5602040a48c62807b033c0408197007a318c6388c69008a118c032849903ee18241b680710146128c5058a9b061e0c9c28e82030aaa522c51986d8814731c40188c6f0b2e128c5584045807a31c40678c6918d6124c0188c6f0cea20442cb819703ee182410283bb158d00f60628045019e00f4025812b08c6156442a81890e063b3428e824f051e03b4051948901e9028e067803d009604ac42a87030ab206240cb81f70336109c106806703d63e944378a8d0ace15b43af4045819e00f4025819703ee04ac10688550e163e4c0518045078206240cf866f19d5067e24a81eb150901162ac819b032e07dc022926a8147033c01e804b025621543848ef7032e) (ReplayFast.packedGroup 6 0x16547d1870b0e061c1c386863d0c6a1f4c8a48f45038e15bc1c28011070608b401987d903e242a4818805d045608a415c93868033006401881bb0002004c0b48019004200c468184710442068c01385f50a3100c60008013006201ac3348593212216da035c001002605a40188033026a18c403987030f0250e429887b7077100c60188019000205a4009806b100e04ca035c21f0a3a01c2018c01902d2004c0008031042e147403583e3043e01c678c8227067101aea4987030f0250e428c4031806200840098471000220440fb80268063008400c8013000211c428e821f031a068c88380278b2e07c40dc402180320004010800102d217d40094021850615ca003c201040e009c16f8317000d00762fa87e0803305a4000803300264f0c3f04013802605a200ac033235204aca5540138b1201a43cb4001800206da004c097010a0224978801b00ae09a41a991850625001e89280c6800300c40108c6d000e13140098c5d00020054634801d18d6006424a811518be1c7c630800903ee18241bd8c6f105a2ab41e080648027000400a8031024e31a2004c02118da3184107801d18d60ed42ca84210c12131c0048ed70f1a1f0c00980030e790006003806b006231bc00a8c69004231b40008c6680d700540188c6900324da40108c6d18c2001c266820f003a31ac0fb837b122e1b3a018c007261200c40034065a6d208e47ca8089004a015c86e823705c20592018c021003200c41388cec80ab49848fc40318042005467080190062001c050801d0042339c2108b8316fe019c174837f0256125440991e10e161c0c38487b52292072439b8ef70a264d0407b83d50e421fbc320839b0c2e19d42cd8a39029e1afc15f80e6806300740108ce7002a338464a9205000d006600380150032012c00e8021006231b46358c630a22239c2844031802a0064025855900ce00c401f805500ca03f4039406586fe007438587030f8e4e7c8428cc080ab00c400a8019009600740108ce719861254010801d19ce04d401f80730e123bdc033837f0e064524289873703921c2c7c9842117062dfc7da845101ee1c841b28ff30746061c0a786528033005400c801d004201546368ce719c233b46618075084208e409a8fcd000e01dc8f082d7092a0d9403787091f6a1dac6778737192a09bc2d4929d030e215c0a380df012e4f148114055800e005402a806504123f146944065804208e47e682d7002a00740328c6b18d2318c31f928306ca04b49d987aa80cb0054a03864480ab008438b8cc518de084c31f813500ee01cc38587c7098a14ea018c02110e900560188015003a008402a8491095a20441ba837700ca01ac6368c6f18e2318c47385950cea1af2035c4ad00ca001c010807700d633146768cf1102a168431c80ed0a1e2422035c375092200840358cef0cea063c0aa406b8b2a3ef2032c01d004231ac6738cc119d2062c03b85110b2a18e202ac031002a006400e802100aa093c2348467021a18cc0328c6b19ce024c67440658032119c3198469021a149c287801d004201941ba83770d1201ac03b8071198a33b447a8cf080e310dc010809319dd01ae637843718e1019600c84670c6611a408680070042195403280ed02721d8c0358c6d18de3dec633406b8ec6143c0358763004221d403980930e161c245c08b85192a330c3b687371ff20d941848307013a05fc05387dc80d700846628ced0426167c7cc4065821a143c003837f004201ac215806500ee21d4039870327623ecc66d406586fe00846368c6f11ce46e202ac031002a001c010843301da01540328c6d18de319c4738f6a80cb00c400a8007004201dc088887500e61c0c938800d00ca4c2467640658f020dfc01093b10a223b1466c4055800e00740108c6b19ce33a4088848a806300540108239082239741df8856802b12a401880070032015400a846f235e11a4319865d0cc6242420f923b00e2020405180ed01e20192051c019235e24240108ced192e32a41f58c6e8103405c18c90dc80e31d8c00e802118d6339c6498ca519d6048c10a85a115b23e6416b851121ba33a200ac031000e0074010810d027603b400a8c6b19ce324c10a91e10e063b34038944519d101c6086823905c603d420f8317074e1eea00ac13b01da043400380310ec60084032807126d200546368c5d18c2457c266872b0ef20e3a00ac42b029a00848f087db0e161c0c64a873f1d9a0052038c02119da31bc1f58c9680cb0dfc010806518da392c62e40658856053401080650a221f6c64a406586fe4ec4a4e40558062001c1bf8019003a00845af8b8525562e245be8b6700ce14442ca83b5042a46ec131813b16d500c600c803116be2d7409e83310952506c3ca922d235e10bc331819516022c6407580e92056010c18c80ee8063001c00c8055266e03b4088803080ab12b49254043885e48ec8159010803300641e8800700aa0064003802100ee0f441c6802100860f9c64a83df07ca2e145c080190eea1dfc766870d00ca21d41068ff9196e093c484900d083e329c091921680cb464c00c4055898a21c200cc043003200740108c6d16be2d746358c6f0a220f9c1f283df000e31741bf90a31246317a021c00700321c5c1e8801d0042010c6768ce918de0854411404380321c5c010806518da04ac021802100ca)))) (q (q (q (ReplayFast.packedGroup 6 0x23a0d8c47d09020bb404441ab8756419487841a79ab643dc74140ed800203b46a381a3a70a4122076d0ff000103a62cc80ec81cf03ac07480e6834305140a1804709c5042608486c4833f12d44fd419d86ea0ddc4ab419b895a467432c942480231d0c117400980120042079c0f3002102de05b8010811f023c008406580ca00420c7c449002106260d080108087010c00840af815e0042040c081002105fe172801081ab0354008417985e600420b9c403002105a686e801082cf08f4008416389fa00420afc66d00210576273801082b7157c0084159a6d200420abc167002105568278010829f408c0084149a256004209ec757002104e672e8010826b50f40084133a5d60042098cf95002104a60ae8010824f3edc008411fa57a004208ecfc90021045681c801082173f04008410782b20042045c08b002101fe03f801080b30164008405780ae004207ec2310021020e041801081f308e400840f7846a0042044c089002102160428010810f021c00840f582be0042078c157002101f603e801081df1c2c97f870681db07c48e1943881cf40ac00840e180224ef452384f281af131c1078a8681a72a6454b828d1545033e008805908fd03169078010817b125469e40b5852a25e2053c1d50ff1029600886d70f120222051c51f0bd5027e0088209041a08547e28e56813b405c0084093941626dc0b989f2811b00448fd808a80f3500c2e74077843e0bc44464053893e10b4029407591a23aca039c5110b224c9a038c0a5002101be14b913280db1a4431384ec808b004421c815b06ae011478e406b8dc61ad403586b30d562cc2035c6b516661ae45aa406980661eb2033c6df0e45017e0089057225500f616782d1083900ee008805702ae0212016c43d007900868668010803b007415e8e56803b13142638e3e803324c449782531255005e216849f1f72046c15a85270a4a0fec328865d04bd005642580108027085424640118026004400b80130236005400c801d02d200fc010802d105600ec02f8209041a110c58d852302c240349b784bd0bba000416b81e3023e06aa02fc021003200b42d1883f107200740b4803f00260054050812b09320db403990310e161c247c9873724b207bc12c8617030e079c05a403b8026110426e887519864d1c31d83670a6a128c1bb8726805b008400e81690b3a131400986371031008600e81690032005c1db806b0ddd007600c81690026005c00e4019868a00640b485a7002e004c220801502360234a388409082e13d401685190ae619242db4019868a005400b858d02d2169c009853d08420234a388409082e13d40378592802f12bc01d80170f9a0aec0088012802f004c00880190076008400b8168804316a428b921d02d2046c03490f729520ee200cc00102d200ec00980110072005c2d485170cb63c5c988401780d21f82009c0670076017c00c801302d20054a3a806d0f92158401087cd0bba330c29a803f23c216641b28863002e01e438182270a1e110c766818d1842081a036c16900be0064046806d0f9a03e43f0406d82d20064046801507ce12a4314947502c614b41bb8375130a263c4a584770ee203e42b9405f82d20054a3a88590f9a17744b6858f0b520edc40a853503b2330c3ef81f1000100ee01d81690f3a1f2a01dc21502d1009e47680d911b205e40bd89c6802b009c00a87af000205a48d0870e802b000400a80190076017c3d984a700da0aec3d8406d80be01c42e8405f806a038c8b0853100a2017c37c8705235605a201dc03b006a038c09391610a62014402f86fd0e6e28e201dc4990d2600ec00a80270946174403687b1098a167431b8b3d03622d0a036c0150076174401c84a30032009c17e816902824d248d5910d0e2a29243838505211d00ee03680150032169c2d4803a80db000409380e3002a00642d385a905c6107c8b0858d0bb201d43e6406b876e13142c6403b8f621ecc83a8168802b01ac00a85d10a62049c0b4803b00da1c1c7a28169207a000200ac00100d601dc0b49205002a1c5203bc16900d643043d340758c6e1632035c02700cf0e1c387806902d1009e0138067000200e403587b110b2004c9e1871480e348f438a406ba61205a2033c02702d2048c000803181c60a1a013c1690ba200048d08530802f005c84b4021822204a439c401d8b1a41d43e6401982d2004400c8013000217d438740198026000400c82eb003900660098001261200643818781109900663df8fbb1f22086c2e8809f0b250046009801902d22bcc00c80130b2a05a410a851100021fac38587c70a6e12f43e98fa1004212fc008402182d211042fd85fd1086191c2b88227011a04ac9ad821d163624da008c01302d2000400c82150b2a40c40b4801900021fac38180130a2200441c1806708461d7c10a85951f421c2c76680211f26009c3838f450de200cc7d186370c7a0d8c1b5806b0ad6091c01887610fd217e4286406b842a42a2013c22903ca095a008c013002205a40008019042a14442ca8fa10fd61c2c3818ecd00421f1c29b87071e8a1f4c7c980331f4618d431e87930fb21ff4013822b045200cc818824706d61d74018c0e1256d009e2ca851104b20cfc12b402182d2098413281dd069a211410e82e1011a259a008c013003214440b480010066019c1da87eb042a) (ReplayFast.packedGroup 6 0x3bc00e810f0002038c0f88e6d0fd5043e00a80431a9a3a5474688af286e3852077c8471a9a083471d40d786f6089466180d71c5d007600a8043110a00040fb804306f600540f884a9021e00746a88e3f155a00cc3f5812f02fa03ba087c001115e1f244438d0b1b6636fc4148dd681bb010ca4a80dd0f92167c6ec40dd8b3e330a060c001008607c41748365144a0894060859f1a9a0b1473f40c1800207c40fb804306f62a1c12e8a890e8e3c244489476813f018403180510d95005606e80c1008600540ae809f021e22bc6e7415d818200042be923d2612038c68640dd81ba0052060c015018203760c180dc8183010c254810d07ce11bc31994750002048c3e480c103e248f4262859f02ee21a49ac410f9e4a344c0878d228247010ca3a848681bb010c6b68123022237e4a3a8e2c802b0574021801501ba027c6b640dd800200e48f087071e8a402400080430062378a04fc043013e355c021800100724f0c6b5409f8086000408d80390b52344c5d98d5701c6100480480dd0df21bdc1d787290f0247948af83ef1a461f44219890909563fd200ac00102ba010c01c9475013e1f240cd8d57278600546b5419b8002010c3e48cc306ca21d40cd90c30002010c1c98ea68337010c3e494750029027e00080431ada3aa42fa90c3013e3afa0aec15d0307000491e93091ab50576000815d0f9248f49848d3b06ca080200ac5a900290576000910f0297170c000813fa47a3432097c215036501ee07c852302b201ec0454119817e047207ec2a705520a5415080fd00e1037600080430afa3592060c001008615f43ac40bf8dae3cb4085407b849e04047d44077834a1aea021c4a9008600042d5807b0c061804152829900ee010c2d38379077e1d4c62185f518b101ee06e80430b5602fc2c7807700f6000422e810d23c21c2c7c987070ef2030408c81f10296097208cd329097a43ca060c2090a024ca205fc07b01ba11740868001008616ac219842f0862030405f80770b1e04640ed8375025e1d34a35411980ee043417580430b4e03042c7813f0af607c408c820d10aa1c2c3818f931d9a09741b6818b1bba457c70c41199b7e37ec71e8e39023238fa097c2090a8e07841fc40dd81ba01ec2198077025e51242968f60825f04bc06e80430b5601dc0ae8ddd03b60f9c1bb83751e4611bc2a58a1c82bb04bc00080dd0086169c17585ab10220db40ae8dd703b60f9c0f8837708de24e41038f53140d057606e836d025e010c2d382eb0b56204424b8a3b149e0ddc33a86650f2a376a097c0010086169c03b82eb00f610cc2d5881101ba048c0ae812f1d2e17d4741415d8086169c03b82eb0002037474785f51cf904be1b68833092e47ac70b40dd81ba010c2d382eb00f616ac408843300ee05746608377025d0576000807700f610cc3328795083211bc0f884bd07a2426c2309426825f085c1ba8815086e382a06ec043000201dc2c792ba80f7010c06080bf049d01de000807b0086030401b8039006a2e9469580771a1501ee02185a70b1e16ac06e82eb1ab2356c4088d55092e01ec14f40dd808616ac2d393c3201235bc37e836d0e6e037468a84291a4a0bac0ed8d671a86125c9b640dd81c6010c2d38bb70b5635bc06084a905d602fc6b389090306349206acd472786353a069cd472876353a064c9eb13da094c4e8409583e20422036c1f10db5010e8e982eb034e010c03684a9012a103c7ad85e7267d0256254800100860ddc08d81a700d604bc6a88d5b00724f0c6b78517019101b6254800100860a4c054829706ea0ddc0d3851d0d5e24240fb816500da103c20281f102122a6c0698aa080db07dc0e5818b03e22a6c551847714c5010e0d384ad00861b9441e91b100da0dc430c806f02b9010e25688b1034e40fc08d81f52672179c14584d90c22103c202841b0352066c06a823700863f8c04a8e0501b908de85582f70dd107d6256811b207e1cec0fa41a78cb20dd411c81a7095200041bb82eb046e330410885a3206108de24b82368473069c175865906ea08ec11c84971aa908ee0d3800105d6196432683750472125c6608d4b0072168c0f893c308f6359c104851705c623e47734239834e12a432c8377046f168c59241a785d6000408d8659031604bc6a88d5b007240241d7805127861bdc6b7878105c6432c45f412f842e3c8c09781f1058a069c6218de700ee3922097c12f28d61c1c7a2949683a307440fc4235827a0de20d2c13d034908c628b85a7014651f2117c049260908b612b8fb1044e0124043422b8b4e0472114c4b105c5087e81e800e8437016407e808684332eac7bd8bb6832306440ee40cf819e07e20d7c2c3035e07ca0eac1d51f19084e127828b0af216b2103c3bf077a1b42046c587096612e427880590119081698482da840727644eb8253139d08060f88eff242a0e22003d061000d07fe08d83fa82e705cc0a240d783d6035a0c1c10f030507be010817e83db148448f415f812e057a0dbc1b71021079e0878fe6833f15040cf41e38d820b62022c0451e9107860ca856883bf03e426141dd80b2078206ec05701b9074e07c900a839b02d436e811e82d302741868168834b0b241bc4017885a12ac08d80171ff60cb41fb81a483933a6c72f8e86838f007c8f441c5881e106c782415f804602540af41b78766)) (q (ReplayFast.packedGroup 6 0xdc34992931806063c18286670bda17c40df85ad00ed00f6002801d041200d43498f1d06da00dc1e58c03009605042258939007a0694728928727e206fa025c005006e300c349936f163606947ab92cd0da90026002810d250e0a2c01692930202421c0928a03001100f618d8311127100de0028633003a00dc000821506da00f412280ef142604ac24c882100b61084251887a807b0014000801d06da082401a86930a3a0adc0fb81f10b46257c0ce89571eae045418884d7068d00de00e8209006a1a4c01e80ef008600040028d2b03d6353c2cd8d4903ee00dc9e181b9001e352a01ec005003a082401a8693007a34bc6b0859b009607a441a81f7056e23ec066403d800a007410480350d2600f469a820f041635ac6a1864f03d6168c2658001106a07dc066403d8b36000424c883503ee07c4956403b83e2009e3aa86d8803b02bc349801d0086009c01d854b027500ee01e80278d26010c00080af034a045417d806c803b001400080af0d2600740d2928d022a1a4c021806c803b001401d801d015e1a4c01e802709ba0cbc08780650616057c2518753081e106c06340658002046c00d8047010e07dc0f880e71256255c0bb8934807b1a4c0448415008603f201dc0af0d261f5c01e806500760226349804301a1019634980af007a1f5c0008221043604e40d781f1036e255c4b286a112c100f618e83768077001490540278112128c0138110803b007434980a5000200f401d869301a20694036403b800a00f405781230d26180408a8065023204c40478317028200ec08380f706bd00ee00281410076046c10d82aa823300143498115007a048c225810d05c21f5c19a406585a21a4c08a801d007a02bc09181310226088434980650b59044e089811882631a4c00e80a4822b0b3411a401d800a00f405786930946007408a844b026224f411a82cd035900f600280af02461a4c192832f029a128c08a844b127224f435386b9128e250c01e81e2829b001415b8693015e048c19280890276152c18283bb0ea504ee42f83c282470014057869306ee048c0888f430946022442f4123800a048c3498377024a0514052813189461cba091c0050d260ddc0928145011d04661d6896304a62632089c3ad0d621a5c4c74111800a3d0c1e140278632187c013410f800a16cc2de866681134b84363808881fb03f44c7898d0d32261207ec0fd13661acc4ce40fd8d361a9c4cd408f928e24e434d8944804f009c04740dd800a04340cc40d785a2033a057c0af12f603744b486a50d4e035a06ec0af12f61a4c11a82cd12ee1a7434f80d792ea0eec4b740af8d26010e05281b703621a1c1e1831f0afe120c044403d836e06c4a384035813a00940984027815e04c200ec00502e500560ea8f3113790016254801d002a00143498811002a001434980430b5a00f408d80050d26009c1bb803505f60c4405b90a5245902de14c82a506f100d601e8027016e001434980b50ff200d406e8000816f001434982f9271e11ba013c03d006a007400286930da2014c207841b1e5211a414b829308660594013403d806a00143498043007a0ddc05b86d100a60adc826403d8236007400a80050d26010c09d80fd007a1b7419392c91b6216b401a811b000a00043fc80d701bb07c434a40d7800a1a4c30082cd039a24fc012808a807b00f401a8005016e1b4430080d700a7014c03386b30d4e2d6206bc11b08ba46f201ec11b003a00540028693008616fc2e285c9085e0f7c04d81ff088a0c9c09d832f01fa035c1e78029023e00f42d68035000a00043b781f1158e1a9c54e40d7800a02dc20286d081832b1c55886a7102d02de00a80050d26010c2d6405380ce2cd434c8b32806b168c002401d8086005400286930b5a127421680532616093c1ff8405235e453415b819f07da081ca44868b05420a4c25b801783f22ae200ac0050d26148c15a811905c60efc05b4005802a00740cb80170182001406b800103e203745cf8ba31a16352c01a810f1a3622bc69c836507121d247a290091a8d043e07180350382457c38d836306d60d943958f450e3a017408881e681bb167c00081f100661fac09792f90fbe1c1c1b1836b1e8a1c7406e810f1bae384c6118c2501c6079c981805d0223178c89a410f842a383ca1b8dd281bb22bc72c40d78182000400a80d6800b030400b801d00020054a3a80051aa2062c70c81f1022210ac0a68e70800b1f24a3a800103e2037469c8d4b1a360d941c481130e8e1ca489881ef000a035206ec59f000207c497c87df1cb1030600e8001002a010c6a68e95006607c473f8ed927861be47498705018a51ac0918a44802f005402180c101ba005c74a40dd856a10b41f084a91f72046c1d440c18182005e0008015002e035e22a8d50802f10b42548fb9056a046c25583cd002d030621684a91f72046c00080150086043a00ec4a90236000400a804303ee030406b801d085a07647dc80dd021f3c2474a8dd91cfe10048ac8e9281bb043c0008043002a07dc06080d7003a076415a850f03e21fac3838f4502ba03748cc8dbe82bb00040718062821f007421684a91f72010c000801503ee030406b81d9023635441ac80d2803b010c000801501de07dc06080d703e20074087815d1aa234aca258d4b115e0ac468d415d808600540fb80c101ae) (ReplayFast.packedGroup 6 0x400e8365006200a401b80e30376342201bc0290b5600e482486f90eee00ec8b081a3071e342468384bd006d00ee00281bb1a7900a600280290afa357c8b08d128053038c0144031800207c4984803b006245840138de2807700140008365003a00ec0dd8124807700142d590f700720a1c8f0910d01c61c1c25e8f4520121e7c6e080378cb64602018c005261208140188dea805304fc6894025800a352474392f91cf500760008009003a345c012801d000a00248b08d62803b00941b1836506d600fc00e812b23f21c1c7a2871d000200a400490091bcd00a61eb80e3005202b41269176805300248fc87070e3a3d14095803f01560f5c5fd80e32342010405680b1001a02442f0805d04ea07943a78c410eb5007600280091bde007474f4025801235440048ddd1d0600768d080008037493c3838f450e163e4c0f88599045900562d5840c8013001400a869300361ea4004800103e20ddc15b85a31e8219ac2f2836d077e2cb454e8f6309f1006e00d821d000a007400d80150d2600942f88028804b00140128009002a1a4c00e801b18060c1401b91d902b2081c00a86931e92049c78e4037800a007400d80150d2617b4014cc030ccd009600e803d0d26005400d8321064a00944fd91d9037e297c0454025801200541888325003638147ed401d803600543b280250036088c00a86930052045c3a0801d040e0022014c28b0756006c1118009077e154200ec11b002a1a4c3018f491e3a00747c288651f9d009600d82230d26169c17185171dce046c90f84350ba5006e01280370456005401b801b000207dc0f8803b00520cbc1b68a068053005401b803b000a009400d8037002a002434981d3023a189418d83c1060a28fa012c03701f2006c01b801503ee0094014803b864a0c440e94025806e1a4c00a82810096009404040298dce0cbc18d81d280470194033882e803700140048037002a1a4c086805705f60c6402d806b05c6145c02983c70a160114014804b0046006c03e81f7020600ea014c005006e005402b831900b601ac1718053078e145c2858661243e046c32785cf008a1534086869325c2160c09484bb046600a40e34045800a0434004800104da381497881f703e208c42d184a30089014e02d803700d6015c00a854d0cc20c64195800902360004036806f03ee014a037c00505c6043400a869300964b842c182fd067a112c9f484ba80db00140868023003601f4081862a80d7001402d801500ae0c64195810d023600dc34985b9007a020407c811d0052009400f86d30096032c06e405b802a015c349800905f600dc00083c100d607dc2f2808101f20b8c012804b03e217da02bc005006e005434980570b4e01ac0de85f100b6074a02bc005023600dc00a869300da16e401e81d305c2047418a86d300ad01b60c4803680d7001400a86930b4e22da033c25306e501965448a7f04962a0a02dc2e100af0014086844b27d2020201bc00103ee00dc00483bf00a70ef40f885a3008b030400a403d800a00543498880806f0054349861f06ae52247f1803680770014195832f0a961b9c185844a806f00140048603002a1a4c7a48f1d0536049c00d80230c3e522417a804503ee00dc195832f007616e436980cb08960efc373403b8cc215141b440378d26005478e82a11e92049c30182a305360a4c012811e804f054476c40158d26009c05b80b506ee005416486dd089a019c0f9401d9022049c00e4027801200543498065007607541de8405006e07dc7c28027026a056c00e403b80120ef4035402b83f20a840a4402785a2184c0fc85b505421a3200ac001004e005400481f1005600ec56486b90d6e2ad41e08ac48077002435686b10d662464561402b802a002454f8aa10d521aac54e83c11535009e00a80090002009c1de803a804f1a4c1a8802706ee00740a7802502d1009e000805b03e21a4c1a78015004e00ac12785230039005602d8015060600f200ac009077e0014037806d029e009404e8057021603e4291805302361804349858702ce3cc40aa82d3058e005491482e1062e1b9c061844a80df01b4029805b0d26019401b8357080a0abc00e8f8f29123fac093406d80a6016c000869301ea01b400e809480db014c02d85230002093c0f884830211014e3498053017e00241df811c80a71a4c029835500b60004347809480cf063410e811e80cb0efc00440538d260194796835d0216129201bc03700a5019601e805b877a0022025c1630056022a01ec009000207c42d183bf158e2b1434c8ab0806f163c3518066803b02a41d9868a8013002400e8693008600040fb81f10db61a4c0218009022a105407e401d806e007410480090d2600f402180d1046a06943cd403d806e0074104869301ae1f5c0df4037803a0824004811b0d2600d4021804b006e006c0da8087010a044c06880fd0c02179c25185ad007a084c267932d00dd00de00e820900b6012c349818d0086476c01b405b80961a4c0218009259a0342025c69300960694349801d04123f64160823480971a4c0218001036a012c166800900d9012e3498234807b1a4c7ad803781a20026349811b003a082410d8037031a002400282a3054a0a4c07b811f05ce1372004c00506da00dc349803d00960ddc26e92870516002407f89388097001400e8209006a))) (q (q (ReplayFast.packedGroup 6 0x1dd47668d53250a3472011c0011a9e01cc6a34019803e1d22009c0050006089c00080070b5216ac2c78f0900263c1c00c81c911dd006600385ab003a163c2d480031e1200041b28cc30026089c783820921ee07c408d812b004e0a1c8868c3b02e212f40b08679163637fa009c001007200aa001c01d0002001c2d485ab06ca12bc00c802901c200b42be8003004a004c0188291004500c62be80031732004c24a8994805b0014784803920921be437b87050f0201d48d4802b87e235aa001c0050afa00ac6a78d491a7203546a39413000622743c8402b800a15f410a92f901da39ec0798e811cb238d49e988ce80273304015802d1d1a3a3c6a58af300264f4c71c402d807241242be86f909b63592015c0051d0a15f47564029877e001a011c023006600a48d4812b0e0e0a1c7a2903d1d0100a60028e890afa3aca011cd4f0afa35aa00cc01902fa001c25783bf12fe033c479401982fa037c00385ab095e00741b0861100320b5413d827d044a090200cc6110586001c00e817d095e02841df8028800f12bc00e80a106c2001c07586110dda0064125802b00460b0c016817d16220104583402d93be01044ed402b803a00641298251095e0d8400386110dda03ac1b293e5014200ac016817b02ea00dc01889b7007e080a018c2c3008200c201bc9cd1c0a24ca018c9c51c0a24b2016c02b003a03ac14980a1006227bc161804113c900ae149801d014205f40b88031058600a47028a7d008229d2014c9990082260a00cc01d000e03ac2578019005205f40b8803c805327b449881751c0a272a00cc4af06c2001c30886ed003a03ac050802300960b0c0be89e7008227c2003c005003a0d8425793e50236001c00c81d100561bac0ea8f8503f207dc02c82a7039e17a40388471005a00a4121841b006e05f40bb8af91eba292201bc03713da05ec4df4037800a02cc0a1832f13b100a6587817b02fa00a2016c19706c60d941b580a104a2092c01b817b02fa00ec016804501662752016c24b032e0d8c1b2836b01422bf40298273005a02cc4ed405380121d3c3fd85990cf500ee51780b313c100de0048b1315a62c3457e855d11ba2c1a015c01d003207440038365095e0284360802b0076014c128824b006e2c44569804115fa2c1a01bc01d014205f401b8ad713aa010405d8ace80a70074050803b06ca012c0be803700a6090c58a89dd008202ec584405381422c0c4ec804101762b7201bc0fb021a00da025cb41161e01041218b1d15fa2be201dc03b15fa0114025817b161e090c57c404b9456090c511404584a2092c50b817b15a500ee01d824b005a0104588817b145900ee01d8041163a05ec51a404180124de4321402b86c200640e884af27ca046c015403b94b205ec5a0402d960e05ec5134019800e00741b084af27ca046c01686eb00460d6c018817b02ea05f401d80411c0a020c0228018808305ec0ba803b003a046c1b088db008201fc022c0b303ae449201fc1fd006d00ee1b08a371c0a27fc12989f2806f00dc0004023803a00041b284af06c2008a01bc32f007d00b6003801d00020d9425783610076008e016817b02ea05f437380db01f600fc1978023049a00da01fc005028604cc6608495017a0a1c72d403b895e0d84022803f02fa05c401d4045895e0d849f2804501ee00c2022ce05003a0d8425793e50236039c020c17d02ea0112003c00703a20d8425786e906b61bb49f2801d02360dac1b2803102f605d40be803f00fe381402080459396094c4e1404180120284892841303ae0c0405989f913ea280422383da807f106c00c4031806200ee01d8253007b265c7028a7a8077299470289588063007408d836102e205b4064912500b2075c0598a0b04a62922003c4af06c21ba4003835d1f0a036c0ba802d805a094c1258a8e805b2c3c1238ab0800f12bc1b093e5003a046c0a48007048609341288981006e2c3c03e81f902f605f40e78029945602cc4ee400782360d8425793e502921bb430686e9003a001c0fc81f700b2073c2f48883090600740fb8047005e026408d832c803f1de400f8d571dfe351a00fc7851e8a4024a1c9014800f00a425783610dda183437493e5003a046c00383e10cfe055c2e7819303b9001e01484af06c21bb430686e927ca007408d800714b610140d5824f0b0e42c2003c3610052046c25793e5000e064402f400782360d8425793e5029200749cd824900fa008c376888302ca50a4003801f000a0d8452d87f70389001e25783610dda18349f2801d023600bc023822514b6001c1d5809b1ff100a6002811b06c212bc9f28149005a00a415380f109e6028c278402d86c212bc376860d0dd24f9400e811b07c219fc2418078805300c41b084af27ca046c155814900021bb40ea824900fa12e430686e9003a01c42f481f1006e008c014802d14b6470445e84eb0b9d00a68fd8028806f090c1288a9080630d8425784050dd900a68ef8224803b0014000801d06c200a41b281f1006235246858d3901c612bc01b8d4d0b56196c069826b262e1bb428b816f0446106c6a581f70bdd00de2cf852903e2034c2d48037032e131c0fb837b157500de69c81591a5500c6002800103e200a41b2836f003a00cc01891a90e0e3d1404f4031800a00cc0f88e5b1cf6014497c93c31d0e05ac4cf8e888053) (ReplayFast.packedGroup 6 0x14424a800703e200e42ea80172011005600781f10022005424a80070b32353c6ac8039075e402423080178dee13dc3c0927a800f004c0f88023001212bc2d5807115620b240fb8f8506e2088c0034013801e07c400884bd002e0dfc01c8013002a1754230838f001635643be87750b3245247c987bd0aca014a009c00f08e2008c00485ab0025005e25e800f08e2004401180090b56351c0748d4f0027145c171802101f2023404e400f8022008c0048013097a003c6a38d4b01d2005c6a7400f802612f40f88011001e11846aa400f897a07c40118009002e0054230800e802f16ac28b816e8027004c00b81f1004600242d581bb2672024403d809903ee0a1417c807e8027005c01180090b560a2c05291b3041200641f08012803307c40088d4b0d8634c200bc023001216ac30282990552180400b4015802201dc01d8e5f00f1004e2d581bb2672077c05687e3032a12ea008c0130046002400a91f90e0e1de419484bd0b5600441048e0c8023004c00a91f90e0e3d140f88fb1009e012482490f70ef2481c38487370e161db47c9801900aa1664113812b0116051c04284470036020c04382790682004200dc0150026008c0048019025647e438487370e0e3d140f88fb100921c2c7c98055044e022c0a38085092a166481e81bb1cd6134c6604015802600cc01180090b5607c487b8015005a006c92790f300321c2c38384bd0b323e4c7a2805f00aa412403082e30a2e09ac11380e3009207b4269858700ce027c02380b8803708440dd8030802b07c40098033004600249e18137218611841048211097a001c02c40138066008c0048013007a402437c870508be06ec02b4013806646ac3838f45002a006c0958023001212bc2d5801303e240f410f80630a2e0a3c0b7868109a6037c70780a30b0a381433c80d9014e024a00dd0091cf900568d587091dee1cdc3838f450e163e4c0958033092a01a49ea808f015602142ed80e5028e054c0f8903d00c2305460c8049009a022c3cc87ef044e0f7402a85af042201f2004c009004a01b401991ab0e0e3d14804806e801300240118015004e43dc020802100b900260118015004e43dc2cc8019001200dc02d8040802b00e400a80292786011200ac01500ea458403581f10072008c2d382e30a2e3b9c42d86230412011480484610dfe132c7c9802b00aa011c58d8227014202542c38f63038500560f884bd08c20112009c035007200740118015008607c4009804500ea01449e191610baa00a403584bd0b4e145ca3e8b1b0142216a009c023002a00d400e8043004e00dc044916121e6006400d803f097a163c02e801310b6145c050947c804f07c42fa8137004e01ca044c03500460054004801d006e016e0099161007d00d60118015004a0224104803500b617d403740898046005401290c300dd007601181f703e2005400e8377027a0d541bc82cb05820ba44b082ad1256255404485d70fca1d4407182768007000c0974005800a0682056c11b020902ae00188048153000c79d40a5823605e2051c0051205028600287a8813f0014303409d800a10fa04dc003069500260048f22813300140924095800a3cda048c11b2951023e001900081130024934408780060c1a042c0030309020e00183088103000c591407f8006281a03ec0090c8101ee002814480f300146b04077800a352203ac0050012358a039c009000a3ada038c003164901be0048e8280db00140048e8a80d7002468b4067800a377a032c003030d017e0028e9c80bb0024755405b80123a5a02cc0051ce5015e0028e5a80ab000c12a40538006096a025c00304b901160048d5a80830024724403f8012379a01ec0051cf500ee0028d52806f00240028e9e80630014732402d800a3902015c0091a6d00a60048d6e804b00246a840238046353401c8d5703e24f0c2308d6b2566031400480031a9a00e46b6805103e240249e186ff0dee35ac7c9878104ba095427b80248047001400181f1006600a473f8e9b23f243dc8b0812b0e161c1c7228de3050e44347c98f4501be12f403080490ece097412a8599044e3a9c0458147004619dc44f8cc28053001401990090df21bdc38287812352117c03a90c31986056450940238012000c0f880231a9a35b46ab803908c20144804847b09ee1bfc37b8f930f020954012d27b0732089c0fd402383e205ac024807a803b000c0fb90288033000c81840078b5649ba001c009003a000c1ba80190002001c6a88d5b0072402437c877727a60e3a003c01d00060dd400c8007000200cc01191a90e0e3d1480480138012000401991a90e121cdc3838f450e063b3413f80470236310c75480130446062c114821e8047001400480010066001c0018e8b1d6a3a7c09b93c31d6d006600480050006000400c80231d1629b474f40238012000400c8033000646a43838f4500464024741402380120064000803323521c1c7a2800300464024724402380aa006600480010006354469b81211ab5004e00280091d3e12543d683d10be60bbc711400d8a222002003c009000600040038d51247a356a003c0090912000e00080070b1e0d940018227002600347cb8d39247a34ea006c0050026007400081f10006089c00385a90b56163c08d8f970032095c1048023007215f4982923d04323bfc0b8800d02c2)) (q (ReplayFast.packedGroup 4 0x4e0088159001d0046004800b000a14a4009400f8012002c69c80110b52003a009cd2b06f607dc41640118012002c6a38007000a2e646a788312549003e0028529001628940048d39001e00240058d47000a167c02880070e8e1d147c1878120660e74287839701f24382005c0050006001477a80110026002c0238097031a08bc0174013800a07c426284611a5900460a5800480170014008800b0a2248f46ac400b80720dfc00280070a5207c42cf93051dfe131400f923d0f7a002c3ba87491ab23474029856b20ed0046002852902fd003e00281f10b3e012a004c0030009001e002800300760014001807700a24c14002c023001216ac00881f1001e004c00a85171dce08240028077007600e41d790090dfe1bdc7c9878100aa438c93d400580460024009801504d6196c3198ee704120b8c20f800f002212540038d471a7600e48b0812d089e026c0548d0d1a7e0f4413780df0996031c0028d2c800f008c00485ab095e003c2388013002a145c1358495000e006402883af002e0e5a00cc4df09ee16140c08080802f0044011800900260054135865b002e34e40968051001e12543198ee704121e0c3c3878b1f961da439b870108ae020c043880f26da4a740328ef107a209bc16b8d0b1a36051c06f8d2b000a4bc200bc00f075e) (ReplayFast.packedGroup 2 0x2001c0028003004a48f402240078012002c00280071a8e0e042cf800f002216a45cc8d4f254a003428883b101d21e0c1138349002a512a008c00f0012002c6a380050b3e0e04003801100262e646a792a5001a14441d88783044e0d2400ad35b1a35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29339 : (runProg 6 (evenMask 217) (s29339,get4 s29339 0) p29339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  intro h8 h16 h24 h38 h52 h70 h80 h85 h88 h100 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5071,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2252 108),Z6380,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7319,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z334,Z4300,Z334,Z334⟩,⟨Z1351,Z5314,Z1351,Z1351⟩,⟨Z2418,(R Z6743 u68 68),Z2418,Z2418⟩,⟨Z3245,(R (R Z7739 u98 98) u99 99),Z3245,Z3245⟩⟩,⟨⟨Z660,Z4656,Z660,Z660⟩,⟨Z1514,Z5497,Z1514,Z1514⟩,⟨(R u52 Z2656 52),(R Z6899 u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3359⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4822 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6018 u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2847,Z7065,Z2847,Z2847⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4028 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1130 85),Z5095,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z2278 37),(R Z6548 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),(R Z7368 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z459,Z4396,Z459,Z459⟩,⟨(R u91 Z1387 91),Z5371,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2464,(R (R Z6770 u68 68) u99 99),Z2464,Z2464⟩,⟨Z3271,(R Z7788 u99 99),Z3271,Z3271⟩⟩,⟨⟨Z681,Z4717,Z681,Z681⟩,⟨Z1539,Z5724,Z1539,Z1539⟩,⟨(R u101 Z2740 101),(R Z6927 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3432⟩,⟨⟨Z904,(R Z4891 u8 8),Z904,Z904⟩,⟨(R u37 Z1883 37),(R (R Z6062 u70 70) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u24 Z2874 24),(R Z7140 u99 99),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1202 24),Z5146,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2329,(R Z6599 u99 99),Z2329,Z2329⟩,⟨Z3180,(R Z7533 u99 99),Z3180,Z3180⟩⟩,⟨⟨Z501,Z4472,Z501,Z501⟩,⟨(R u91 Z1421 91),Z5409,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2544 52),(R Z6834 u68 68),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3291⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z4764 u8 8),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u27 Z1564 27),Z5847,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2784,(R Z6989 u70 70),Z2784,Z2784⟩,Z3496⟩,⟨⟨Z932,Z4918,Z932,Z932⟩,⟨(R u104 Z2057 104),Z6113,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2938 121),(R Z7206 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4220,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5194,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,(R (R Z6717 u68 68) u70 70),Z2368,Z2368⟩,⟨Z3202,(R Z7695 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z570 16),Z4592,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u85 Z1481 85),Z5448,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u52 Z2595 52),(R Z6871 u68 68),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3309⟩,⟨⟨(R Z771 u80 80),(R Z4796 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R Z5958 u68 68),Z1606,Z1606⟩,⟨Z2815,(R Z7025 u70 70),Z2815,Z2815⟩,Z3579⟩,⟨⟨Z985,Z4978,Z985,Z985⟩,⟨(R u108 Z2147 108),Z6192,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2955 57),(R Z7260 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3984 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z5079,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2260 100) 108),(R Z6496 u98 98),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,⟨Z3052,Z7350,Z3052,Z3052⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z4320,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1356,Z5323,Z1356,Z1356⟩,⟨(R Z2430 u103 103),(R Z6748 u68 68),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3258,(R Z7757 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z669 u69 69),Z4672,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1526,Z5517,Z1526,Z1526⟩,⟨(R u52 Z2665 52),(R Z6906 u70 70),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3376⟩,⟨⟨Z830,(R Z4855 u8 8),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6024 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2856 u103 103),Z7093,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),Z5104,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z2290 37),(R Z6561 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3143 121),Z7390,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z478,Z4416,Z478,Z478⟩,⟨(R u91 Z1391 91),Z5388,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z6777 u68 68),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3275,(R Z7795 u99 99),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z685 16),Z4732,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1543,Z5736,Z1543,Z1543⟩,⟨Z2753,(R Z6948 u70 70),Z2753,Z2753⟩,Z3443⟩,⟨⟨Z909,(R Z4898 u8 8),Z909,Z909⟩,⟨(R u101 Z1899 101),(R (R Z6067 u70 70) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u104 Z2893 104),Z7160,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3746⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,⟨(R u24 Z1208 24),Z5174,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2342,Z6666,Z2342,Z2342⟩,⟨Z3187,(R Z7538 u99 99),Z3187,Z3187⟩⟩,⟨⟨Z509,Z4500,Z509,Z509⟩,⟨(R u91 Z1425 91),Z5415,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2555 52),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3295⟩,⟨⟨(R u16 Z726 16),(R Z4768 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1571 27),Z5851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2792,(R (R Z6995 u70 70) u98 98),Z2792,Z2792⟩,Z3547⟩,⟨⟨(R u27 Z941 27),Z4930,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2102 121),Z6128,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R Z7239 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3817⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4244,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5207,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2377 u102 102),(R (R Z6725 u68 68) u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3206,(R Z7702 u99 99),Z3206,Z3206⟩⟩,⟨⟨(R u108 Z595 108),Z4608,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u52 Z2604 52),(R Z6876 u68 68),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3314⟩,⟨⟨(R Z775 u80 80),(R Z4802 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1622 16),(R Z5966 u68 68),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2824,(R Z7030 u70 70),Z2824,Z2824⟩,Z3599⟩,⟨⟨(R u24 Z1001 24),Z5003,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u108 Z2159 108),(R Z6200 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z7278,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3996 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1109 24),Z5084,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 (R u100 Z2264 100) 108),Z6530,(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,⟨(R u108 Z3097 108),(R Z7356 u98 98),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4348,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),Z5336,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2435,(R Z6758 u68 68),Z2435,Z2435⟩,⟨Z3263,(R Z7762 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z673 16),Z4688,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1530,Z5569,Z1530,Z1530⟩,⟨(R u37 Z2703 37),(R Z6912 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3384⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4869 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1737 u38 38),(R Z6028 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2860 52),Z7126,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4072,Z35,Z35⟩,⟨(R u85 Z1186 85),Z5115,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2310 101),(R Z6568 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,(R Z7513 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z485,Z4436,Z485,Z485⟩,⟨(R u27 Z1396 27),Z5399,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2490 57),(R (R Z6797 u68 68) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3279,Z7836,Z3279,Z3279⟩⟩,⟨⟨Z689,(R Z4747 u8 8),Z689,Z689⟩,⟨Z1547,Z5747,Z1547,Z1547⟩,⟨Z2768,(R Z6954 u70 70),Z2768,Z2768⟩,Z3449⟩,⟨⟨Z922,(R Z4902 u8 8),Z922,Z922⟩,⟨(R u37 Z1970 37),(R Z6090 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),Z7177,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1216 24),Z5179,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2351 u38 38),Z6686,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z7556,Z3194,Z3194⟩⟩,⟨⟨(R u27 Z522 27),Z4524,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5420,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2585,(R (R Z6846 u68 68) u98 98),Z2585,Z2585⟩,Z3300⟩,⟨⟨(R u16 Z733 16),(R Z4784 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1586 91),Z5857,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2802 u102 102),(R (R Z7000 u70 70) u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3564⟩,⟨⟨(R u91 Z967 91),Z4945,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2117,Z6146,Z2117,Z2117⟩,⟨Z2946,Z7246,Z2946,Z2946⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4256,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1324,Z5224,Z1324,Z1324⟩,⟨Z2382,(R (R Z6730 u68 68) u70 70),Z2382,Z2382⟩,⟨Z3210,Z7720,Z3210,Z3210⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨Z1504,Z5481,Z1504,Z1504⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6883 u68 68),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3326⟩,⟨⟨(R u16 Z783 16),(R Z4807 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5990 u68 68) u98 98),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2828,(R Z7043 u98 98),Z2828,Z2828⟩,Z3613⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),Z5051,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨Z2181,Z6228,Z2181,Z2181⟩,⟨(R u121 Z2979 121),Z7284,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4016 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z5089,Z1114,Z1114⟩,⟨(R u108 Z2268 108),(R (R Z6535 u98 98) u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),(R Z7361 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),Z5365,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u16 Z2451 16),(R Z6763 u68 68),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3267,(R Z7782 u99 99),Z3267,Z3267⟩⟩,⟨⟨Z677,Z4704,Z677,Z677⟩,⟨Z1535,Z5587,Z1535,Z1535⟩,⟨(R u101 Z2732 101),(R Z6921 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3390⟩,⟨⟨Z894,(R Z4886 u8 8),Z894,Z894⟩,⟨(R Z1789 u36 36),(R Z6040 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u52 (R u24 Z2866 24) 52),(R Z7134 u98 98),(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1190 85),Z5139,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2317 101),(R Z6590 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,(R Z7526 u98 98),Z3173,Z3173⟩⟩,⟨⟨Z496,Z4456,Z496,Z496⟩,⟨(R u27 Z1400 27),Z5403,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2529 121),(R Z6804 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,Z7846,Z3283,Z3283⟩⟩,⟨⟨Z704,(R Z4757 u8 8),Z704,Z704⟩,⟨Z1552,Z5751,Z1552,Z1552⟩,⟨(R Z2777 u38 38),(R (R Z6982 u70 70) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3488⟩,⟨⟨Z927,Z4910,Z927,Z927⟩,⟨(R u37 Z1974 37),(R Z6098 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),Z7185,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5187,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2356,Z6712,Z2356,Z2356⟩,⟨Z3198,(R (R Z7688 u98 98) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z557 91),Z4540,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),Z5431,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6853 u68 68) u99 99),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3304⟩,⟨⟨Z764,(R Z4792 u8 8),Z764,Z764⟩,⟨(R u91 Z1596 91),Z5871,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,(R (R Z7007 u70 70) u99 99),Z2806,Z2806⟩,Z3570⟩,⟨⟨(R u91 Z977 91),Z4962,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2138 u44 44),Z6159,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2951 57),(R Z7254 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3835⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4284,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1331,Z5264,Z1331,Z1331⟩,⟨Z2401,(R Z6737 u68 68),Z2401,Z2401⟩,⟨Z3234,Z7732,Z3234,Z3234⟩⟩,⟨⟨Z644,Z4640,Z644,Z644⟩,⟨Z1508,Z5490,Z1508,Z1508⟩,⟨(R u52 Z2649 52),(R (R Z6891 u70 70) u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3352⟩,⟨⟨(R u16 Z790 16),(R Z4811 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6008 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2836,Z7050,Z2836,Z2836⟩,Z3635⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z5064,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2200 108),Z6286,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7291,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3938,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5072,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2253 108),Z6390,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7343 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z343,Z4304,Z343,Z343⟩,⟨Z1352,Z5316,Z1352,Z1352⟩,⟨Z2424,(R Z6745 u68 68),Z2424,Z2424⟩,⟨Z3246,(R (R Z7740 u98 98) u99 99),Z3246,Z3246⟩⟩,⟨⟨(R Z665 u69 69),Z4660,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1517,Z5503,Z1517,Z1517⟩,⟨(R u52 Z2658 52),(R Z6900 u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3372⟩,⟨⟨(R u16 Z800 16),(R Z4831 u8 8),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6019 u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2850,Z7084,Z2850,Z2850⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4032 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z5098,Z1139,Z1139⟩,⟨(R u37 Z2281 37),(R Z6549 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3137 121),(R Z7369 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z471,Z4404,Z471,Z471⟩,⟨(R u91 Z1388 91),Z5372,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z6773 u68 68),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3272,(R Z7789 u99 99),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z682 16),Z4720,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1540,Z5732,Z1540,Z1540⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6929 u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3433⟩,⟨⟨Z905,(R Z4894 u8 8),Z905,Z905⟩,⟨(R u37 Z1885 37),(R (R Z6063 u70 70) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 (R u24 Z2877 24) 52),(R Z7142 u99 99),(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1203 24),Z5147,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2332,(R Z6600 u99 99),Z2332,Z2332⟩,⟨Z3181,(R Z7534 u99 99),Z3181,Z3181⟩⟩,⟨⟨Z506,Z4480,Z506,Z506⟩,⟨(R u91 Z1422 91),Z5412,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2552 52),(R Z6836 u68 68),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3292⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4765 u8 8),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u27 Z1565 27),Z5848,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2786,(R Z6990 u70 70),Z2786,Z2786⟩,Z3540⟩,⟨⟨Z933,Z4921,Z933,Z933⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),Z6115,(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨(R u121 Z2939 121),Z7212,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4224,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5197,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,(R (R Z6720 u68 68) u70 70),Z2371,Z2371⟩,⟨Z3203,(R Z7696 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z576 16),Z4596,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u85 Z1482 85),Z5457,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u52 Z2597 52),(R Z6872 u68 68),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3310⟩,⟨⟨(R Z772 u80 80),(R Z4797 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5960 u68 68),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2817,(R Z7026 u70 70),Z2817,Z2817⟩,Z3589⟩,⟨⟨Z989,Z4980,Z989,Z989⟩,⟨Z2150,(R Z6194 u98 98),Z2150,Z2150⟩,⟨(R u57 Z2956 57),(R Z7262 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3988 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1106 24),Z5081,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u108 Z2261 108),Z6510,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3075 u44 44),Z7351,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4324,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1357,Z5324,Z1357,Z1357⟩,⟨(R Z2432 u103 103),(R Z6750 u68 68),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3259,(R Z7758 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R Z670 u69 69),Z4676,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1527,Z5535,Z1527,Z1527⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z6907 u70 70) u98 98),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3378⟩,⟨⟨(R u65 Z859 65),(R Z4856 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6025 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2857 u103 103),Z7094,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4048 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1157 24),Z5111,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z2291 37),(R Z6562 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7395,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z480,Z4420,Z480,Z480⟩,⟨(R u91 Z1393 91),Z5393,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2473 108),(R Z6778 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3276,(R Z7796 u99 99),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z686 16),(R Z4735 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1544,Z5737,Z1544,Z1544⟩,⟨Z2758,(R (R Z6949 u70 70) u98 98),Z2758,Z2758⟩,Z3445⟩,⟨⟨Z914,(R Z4899 u8 8),Z914,Z914⟩,⟨(R u101 Z1901 101),(R (R Z6068 u70 70) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2899 104),Z7164,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4144,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1210 24),Z5175,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2345,Z6668,Z2345,Z2345⟩,⟨Z3188,Z7552,Z3188,Z3188⟩⟩,⟨⟨Z510,Z4504,Z510,Z510⟩,⟨(R u91 Z1426 91),Z5416,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2557 52),(R (R Z6842 u68 68) u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3296⟩,⟨⟨(R u16 Z727 16),(R Z4773 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1580 91),Z5852,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2794,(R (R Z6996 u70 70) u98 98),Z2794,Z2794⟩,Z3548⟩,⟨⟨(R u27 Z945 27),Z4933,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2106 121),(R Z6129 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7242,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4248,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5214,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2379 u102 102),(R (R Z6726 u68 68) u70 70),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3207,(R Z7703 u99 99),Z3207,Z3207⟩⟩,⟨⟨(R u108 Z607 108),Z4612,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1501,Z5474,Z1501,Z1501⟩,⟨Z2633,(R Z6877 u68 68),Z2633,Z2633⟩,Z3315⟩,⟨⟨(R u16 Z778 16),(R Z4804 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5968 u68 68),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2825,(R Z7034 u70 70),Z2825,Z2825⟩,Z3602⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z5005,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z2162,Z6210,Z2162,Z2162⟩,⟨(R u121 Z2976 121),Z7280,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4000 u8 8),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u24 Z1110 24),Z5085,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u108 Z2265 108),Z6532,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),(R Z7357 u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z4352,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z5348,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2438,(R Z6759 u68 68),Z2438,Z2438⟩,⟨Z3264,(R Z7766 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z674 16),Z4692,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1531,Z5571,Z1531,Z1531⟩,⟨(R u37 Z2712 37),(R Z6914 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3385⟩,⟨⟨(R u65 Z872 65),(R Z4874 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1786 u36 36),(R Z6030 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2861,(R (R Z7128 u98 98) u99 99),Z2861,Z2861⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1187 85),Z5116,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2311 101),(R Z6578 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,Z7519,Z3158,Z3158⟩⟩,⟨⟨Z486,Z4444,Z486,Z486⟩,⟨(R u27 Z1397 27),Z5400,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2516 121),(R Z6800 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,Z7840,Z3280,Z3280⟩⟩,⟨⟨Z690,(R Z4748 u8 8),Z690,Z690⟩,⟨Z1548,Z5748,Z1548,Z1548⟩,⟨Z2771,(R Z6956 u70 70),Z2771,Z2771⟩,Z3469⟩,⟨⟨Z924,(R Z4903 u8 8),Z924,Z924⟩,⟨(R u37 Z1971 37),(R Z6092 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),(R Z7178 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4176,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1219 24),Z5180,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2353 u38 38),Z6702,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z7558,Z3195,Z3195⟩⟩,⟨⟨(R u27 Z531 27),Z4528,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z5424,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6847 u68 68) u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3301⟩,⟨⟨(R u16 Z734 16),(R Z4785 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1590 91),Z5863,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2803 u102 102),(R (R Z7003 u70 70) u99 99),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3566⟩,⟨⟨(R u91 Z970 91),Z4948,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2122,Z6150,Z2122,Z2122⟩,⟨(R u57 Z2947 57),(R (R Z7248 u98 98) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3824⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4264,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1328,Z5231,Z1328,Z1328⟩,⟨Z2388,(R Z6731 u68 68),Z2388,Z2388⟩,⟨Z3211,Z7721,Z3211,Z3211⟩⟩,⟨⟨Z640,Z4628,Z640,Z640⟩,⟨Z1505,Z5482,Z1505,Z1505⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6884 u70 70),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3339⟩,⟨⟨(R u16 Z784 16),(R Z4808 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1654 u88 88),(R (R Z5992 u68 68) u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2829,(R Z7044 u99 99),Z2829,Z2829⟩,Z3620⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5057,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2188,Z6250,Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z7285,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,Z5090,Z1115,Z1115⟩,⟨(R u108 (R u100 Z2269 100) 108),(R (R Z6536 u98 98) u99 99),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,⟨(R u57 Z3118 57),(R Z7364 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1383 91),Z5366,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6765 u68 68),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3268,(R Z7784 u99 99),Z3268,Z3268⟩⟩,⟨⟨Z678,Z4708,Z678,Z678⟩,⟨Z1536,Z5599,Z1536,Z1536⟩,⟨(R u101 Z2734 101),(R (R Z6922 u70 70) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3412⟩,⟨⟨Z896,(R Z4887 u8 8),Z896,Z896⟩,⟨(R u37 Z1879 37),(R Z6046 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u24 Z2868 24),(R Z7135 u98 98),(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,Z5141,Z1193,Z1193⟩,⟨(R u101 Z2320 101),(R Z6592 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R Z7528 u98 98),Z3174,Z3174⟩⟩,⟨⟨Z497,Z4460,Z497,Z497⟩,⟨(R u27 Z1401 27),Z5404,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2537,(R Z6805 u68 68),Z2537,Z2537⟩,⟨Z3284,Z7847,Z3284,Z3284⟩⟩,⟨⟨Z707,(R Z4759 u8 8),Z707,Z707⟩,⟨(R u27 Z1554 27),Z5752,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2779 u38 38),(R (R Z6983 u70 70) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3489⟩,⟨⟨Z929,Z4914,Z929,Z929⟩,⟨(R u104 (R u100 Z2054 100) 104),(R Z6100 u70 70),(R u104 (R u100 Z2054 100) 104),(R u104 (R u100 Z2054 100) 104)⟩,⟨(R u121 Z2934 121),Z7186,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4192,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5188,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2359,(R (R Z6713 u68 68) u70 70),Z2359,Z2359⟩,⟨Z3199,(R Z7691 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z558 91),Z4544,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z5432,Z1470,Z1470⟩,⟨(R Z2592 u98 98),(R (R Z6854 u68 68) u99 99),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3305⟩,⟨⟨Z765,(R Z4793 u8 8),Z765,Z765⟩,⟨(R u91 Z1597 91),Z5872,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2810,(R (R Z7008 u70 70) u99 99),Z2810,Z2810⟩,Z3572⟩,⟨⟨(R u91 Z979 91),Z4966,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2140 u44 44),Z6160,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),(R Z7255 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3837⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4288,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1345,Z5294,Z1345,Z1345⟩,⟨Z2406,(R (R Z6738 u68 68) u98 98),Z2406,Z2406⟩,⟨Z3236,(R (R Z7735 u98 98) u99 99),Z3236,Z3236⟩⟩,⟨⟨Z647,Z4644,Z647,Z647⟩,⟨Z1511,Z5492,Z1511,Z1511⟩,⟨(R u52 Z2651 52),(R (R Z6892 u70 70) u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3353⟩,⟨⟨(R u16 Z793 16),(R Z4812 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6010 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2837,Z7052,Z2837,Z2837⟩,Z3637⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z5065,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2203 108),Z6288,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7310 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5074,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 (R u100 Z2257 100) 108),Z6398,(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7347,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4308,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1354,Z5320,Z1354,Z1354⟩,⟨Z2427,(R Z6746 u68 68),Z2427,Z2427⟩,⟨Z3251,(R Z7754 u98 98),Z3251,Z3251⟩⟩,⟨⟨(R Z666 u69 69),Z4664,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1521,Z5507,Z1521,Z1521⟩,⟨(R u52 Z2660 52),(R Z6901 u70 70),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3373⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4852 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6020 u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2853 u103 103),(R Z7086 u99 99),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4036 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5100,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u37 Z2284 37),(R Z6551 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3138 121),Z7385,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z472,Z4408,Z472,Z472⟩,⟨(R u91 Z1389 91),Z5383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2467 108),(R Z6774 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3273,(R Z7790 u99 99),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z683 16),Z4724,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1541,Z5734,Z1541,Z1541⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6930 u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3439⟩,⟨⟨Z906,(R Z4895 u8 8),Z906,Z906⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6064 u70 70) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2887,(R Z7143 u99 99),Z2887,Z2887⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1205 24),Z5165,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2335,Z6656,Z2335,Z2335⟩,⟨Z3183,(R Z7536 u99 99),Z3183,Z3183⟩⟩,⟨⟨Z507,Z4488,Z507,Z507⟩,⟨(R u91 Z1423 91),Z5413,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2553 52),(R Z6837 u68 68),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3293⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4766 u8 8),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u27 Z1566 27),Z5849,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2788,(R Z6991 u70 70),Z2788,Z2788⟩,Z3545⟩,⟨⟨Z934,Z4924,Z934,Z934⟩,⟨(R u57 Z2067 57),Z6125,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z7213,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4228,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5201,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2374,Z2374⟩,⟨Z3204,(R Z7699 u99 99),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z582 16),Z4600,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1483,Z5459,Z1483,Z1483⟩,⟨(R u52 Z2600 52),(R Z6873 u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3311⟩,⟨⟨(R Z773 u80 80),(R Z4798 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5962 u68 68),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2819,(R Z7028 u70 70),Z2819,Z2819⟩,Z3593⟩,⟨⟨(R u24 Z995 24),Z4984,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z2155 108),(R Z6196 u98 98),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2973 121),(R Z7263 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3991 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1107 24),Z5082,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z2262 108),Z6512,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3090 108),Z7352,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88),Z4328,(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88),(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88)⟩,⟨(R u27 Z1372 27),Z5326,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2433 u103 103),(R (R Z6754 u68 68) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3260,(R Z7760 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z671,Z4680,Z671,Z671⟩,⟨Z1528,Z5567,Z1528,Z1528⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R Z6908 u70 70) u99 99),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3380⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4857 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6026 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2858 u103 103),(R Z7118 u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1158 24),Z5112,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2304 101),(R Z6564 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3149 121),Z7396,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z481,Z4424,Z481,Z481⟩,⟨Z1394,Z5397,Z1394,Z1394⟩,⟨(R u104 Z2475 104),(R Z6795 u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3277,Z7834,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z687 16),(R Z4738 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1545,Z5739,Z1545,Z1545⟩,⟨Z2764,(R (R Z6950 u70 70) u99 99),Z2764,Z2764⟩,Z3446⟩,⟨⟨Z918,(R Z4900 u8 8),Z918,Z918⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6080 u70 70),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7170,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1212 24),Z5176,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,⟨Z3192,Z7554,Z3192,Z3192⟩⟩,⟨⟨Z511,Z4512,Z511,Z511⟩,⟨(R u91 Z1427 91),Z5417,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2560,(R (R Z6843 u68 68) u98 98),Z2560,Z2560⟩,Z3297⟩,⟨⟨(R u16 Z728 16),(R Z4777 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1584 91),Z5853,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,(R (R Z6998 u70 70) u98 98),Z2797,Z2797⟩,Z3550⟩,⟨⟨(R u27 Z954 27),Z4934,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2109 121),(R Z6130 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),Z7243,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4252,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5215,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2380 u102 102),(R (R Z6728 u68 68) u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3208,(R Z7704 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4616,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1502,Z5475,Z1502,Z1502⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6881 u68 68),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3316⟩,⟨⟨(R u16 Z780 16),(R Z4805 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5974 u68 68),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2826,(R Z7035 u70 70),Z2826,Z2826⟩,Z3603⟩,⟨⟨(R u52 Z1005 52),Z5038,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z2168 u98 98),Z6212,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2977 121),Z7281,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4004 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1111 24),Z5086,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 (R u100 Z2266 100) 108),(R (R Z6533 u98 98) u99 99),(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩,⟨Z3105,(R Z7359 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z5359,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u16 Z2439 16),(R Z6761 u68 68),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3265,(R Z7767 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z675 16),Z4696,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1533,Z5581,Z1533,Z1533⟩,⟨(R u37 Z2714 37),(R Z6915 u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3386⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4884 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1787 u36 36),(R Z6032 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u24 Z2863 24),(R Z7131 u98 98),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1188 85),Z5123,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2313 101),(R Z6580 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3166,(R (R Z7522 u98 98) u99 99),Z3166,Z3166⟩⟩,⟨⟨Z488,Z4448,Z488,Z488⟩,⟨(R u27 Z1398 27),Z5401,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2519 121),(R Z6801 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3281,Z7841,Z3281,Z3281⟩⟩,⟨⟨Z691,(R Z4752 u8 8),Z691,Z691⟩,⟨Z1549,Z5749,Z1549,Z1549⟩,⟨(R Z2774 u38 38),(R Z6957 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3470⟩,⟨⟨Z925,Z4904,Z925,Z925⟩,⟨(R u37 Z1972 37),(R Z6094 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R Z7179 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4180,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5183,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2354 u38 38),Z6706,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,Z7559,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z544 91),Z4532,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,Z5427,Z1446,Z1446⟩,⟨(R Z2589 u116 116),(R (R Z6850 u68 68) u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3302⟩,⟨⟨Z739,(R Z4786 u8 8),Z739,Z739⟩,⟨(R u91 Z1591 91),Z5869,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2804 u102 102),(R (R Z7004 u70 70) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3568⟩,⟨⟨(R u91 Z971 91),Z4952,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2134,Z6157,Z2134,Z2134⟩,⟨(R u57 Z2949 57),(R Z7251 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3830⟩⟩,⟨⟨⟨Z300,Z4272,Z300,Z300⟩,⟨Z1329,Z5240,Z1329,Z1329⟩,⟨Z2389,(R Z6732 u68 68),Z2389,Z2389⟩,⟨Z3219,Z7722,Z3219,Z3219⟩⟩,⟨⟨Z642,Z4632,Z642,Z642⟩,⟨Z1506,Z5487,Z1506,Z1506⟩,⟨(R Z2646 u99 99),(R Z6885 u70 70),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3341⟩,⟨⟨(R u16 Z787 16),(R Z4809 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1655 u80 80),(R (R Z5996 u68 68) u99 99),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2830,Z7047,Z2830,Z2830⟩,Z3632⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5060,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z2193 u44 44),(R Z6254 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7286,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4023 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1126 85),Z5091,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2272 108),(R Z6545 u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3123 57),(R Z7365 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4380,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),Z5369,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2462 108),(R Z6768 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3269,(R Z7785 u99 99),Z3269,Z3269⟩⟩,⟨⟨Z679,Z4712,Z679,Z679⟩,⟨Z1537,Z5634,Z1537,Z1537⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6923 u70 70) u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3415⟩,⟨⟨Z898,(R Z4888 u8 8),Z898,Z898⟩,⟨(R u37 Z1880 37),(R Z6060 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2870 52),(R Z7136 u98 98),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,Z5144,Z1194,Z1194⟩,⟨(R u101 Z2322 101),(R Z6594 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3175,(R Z7529 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z498,Z4464,Z498,Z498⟩,⟨(R u27 Z1402 27),Z5405,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2541,(R (R Z6829 u68 68) u98 98),Z2541,Z2541⟩,⟨Z3288,Z7848,Z3288,Z3288⟩⟩,⟨⟨Z716,(R Z4761 u8 8),Z716,Z716⟩,⟨(R u27 Z1558 27),Z5839,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2781,(R Z6986 u70 70),Z2781,Z2781⟩,Z3491⟩,⟨⟨Z930,Z4915,Z930,Z930⟩,⟨(R u104 (R u100 Z2055 100) 104),Z6105,(R u104 (R u100 Z2055 100) 104),(R u104 (R u100 Z2055 100) 104)⟩,⟨(R u121 Z2935 121),Z7187,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4204,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5190,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2365,(R (R Z6714 u68 68) u70 70),Z2365,Z2365⟩,⟨Z3200,(R Z7692 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z560,Z4548,Z560,Z560⟩,⟨(R Z1473 u21 21),Z5439,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6855 u68 68) u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3306⟩,⟨⟨Z768,(R Z4794 u8 8),Z768,Z768⟩,⟨(R u91 Z1598 91),(R (R Z5954 u68 68) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2811,(R Z7022 u70 70),Z2811,Z2811⟩,Z3574⟩,⟨⟨(R u91 Z980 91),Z4975,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2141 u44 44),Z6162,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2953 57),(R Z7256 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3840⟩⟩,⟨⟨⟨Z331,Z4292,Z331,Z331⟩,⟨Z1347,Z5295,Z1347,Z1347⟩,⟨Z2411,(R (R Z6739 u68 68) u99 99),Z2411,Z2411⟩,⟨Z3239,(R (R Z7736 u98 98) u99 99),Z3239,Z3239⟩⟩,⟨⟨Z648,Z4648,Z648,Z648⟩,⟨Z1512,Z5493,Z1512,Z1512⟩,⟨(R u52 Z2652 52),(R Z6895 u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3355⟩,⟨⟨(R u16 Z796 16),(R Z4815 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1659,(R Z6012 u68 68),Z1659,Z1659⟩,⟨Z2839,Z7057,Z2839,Z2839⟩,Z3639⟩,⟨⟨(R u85 Z1070 85),Z5066,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2222 u99 99),(R Z6364 u98 98),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7311 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3980 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5077,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R Z6494 u98 98),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7348,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4312,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1355,Z5321,Z1355,Z1355⟩,⟨(R Z2429 u103 103),(R Z6747 u68 68),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3257,(R Z7756 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R Z668 u69 69),Z4668,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1524,Z5514,Z1524,Z1524⟩,⟨(R u52 Z2662 52),(R Z6903 u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3375⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4853 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6022 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2855 u103 103),Z7092,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4040 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z5102,Z1148,Z1148⟩,⟨(R u37 Z2285 37),(R Z6558 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),Z7386,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z475,Z4412,Z475,Z475⟩,⟨(R u91 Z1390 91),Z5386,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2469 104),(R Z6776 u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3274,(R Z7794 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z684 16),Z4728,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1542,Z5735,Z1542,Z1542⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6931 u70 70),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3441⟩,⟨⟨Z907,(R Z4897 u8 8),Z907,Z907⟩,⟨(R u101 Z1898 101),(R (R Z6066 u70 70) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u104 Z2888 104),(R Z7144 u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1206 24),Z5171,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2341,Z6664,Z2341,Z2341⟩,⟨Z3186,(R Z7537 u99 99),Z3186,Z3186⟩⟩,⟨⟨Z508,Z4496,Z508,Z508⟩,⟨(R u91 Z1424 91),Z5414,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2554 52),(R Z6838 u68 68),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3294⟩,⟨⟨Z724,(R Z4767 u8 8),Z724,Z724⟩,⟨(R u27 Z1570 27),Z5850,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2790,(R (R (R Z6992 u70 70) u98 98) u99 99),Z2790,Z2790⟩,Z3546⟩,⟨⟨Z935,Z4926,Z935,Z935⟩,⟨(R u121 Z2096 121),Z6127,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),(R Z7238 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3816⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4240,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5204,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2376 u102 102),(R (R (R Z6722 u68 68) u70 70) u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3205,(R Z7700 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R Z589 u44 44),Z4604,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z5460,Z1496,Z1496⟩,⟨(R u52 Z2601 52),(R Z6875 u68 68),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3312⟩,⟨⟨(R Z774 u80 80),(R Z4801 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 Z1621 24),(R Z5964 u68 68),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2821,(R Z7029 u70 70),Z2821,Z2821⟩,Z3596⟩,⟨⟨(R u52 (R u24 Z996 24) 52),Z4987,(R u52 (R u24 Z996 24) 52),(R u52 (R u24 Z996 24) 52)⟩,⟨(R u108 Z2156 108),(R Z6198 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2974 121),(R Z7264 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3992 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1108 24),Z5083,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 (R u100 Z2263 100) 108),Z6526,(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,⟨(R u108 Z3094 108),(R (R Z7353 u98 98) u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z406,Z4344,Z406,Z406⟩,⟨(R u27 Z1377 27),Z5333,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2434 u103 103),(R (R Z6755 u68 68) u99 99),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3262,(R Z7761 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z672 16),Z4684,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1529,Z5568,Z1529,Z1529⟩,⟨Z2700,(R Z6911 u70 70),Z2700,Z2700⟩,Z3382⟩,⟨⟨(R u65 Z866 65),(R Z4858 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6027 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2859,(R Z7119 u99 99),Z2859,Z2859⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1174 u21 21),Z5114,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2307 101),(R Z6566 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),(R Z7512 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z484,Z4428,Z484,Z484⟩,⟨(R u27 Z1395 27),Z5398,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z6796 u68 68) u98 98),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3278,Z7835,Z3278,Z3278⟩⟩,⟨⟨Z688,(R Z4740 u8 8),Z688,Z688⟩,⟨Z1546,Z5743,Z1546,Z1546⟩,⟨Z2766,(R Z6953 u70 70),Z2766,Z2766⟩,Z3447⟩,⟨⟨Z920,(R Z4901 u8 8),Z920,Z920⟩,⟨(R u37 Z1969 37),(R Z6082 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2924 57),Z7171,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1214 24),Z5177,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2350 u38 38),Z6682,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z7555,Z3193,Z3193⟩⟩,⟨⟨(R u27 Z518 27),Z4520,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z5418,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,(R (R Z6845 u68 68) u98 98),Z2574,Z2574⟩,Z3299⟩,⟨⟨(R u16 Z731 16),(R Z4780 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1585 91),Z5854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2800 u102 102),(R (R Z6999 u70 70) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3563⟩,⟨⟨(R u91 Z964 91),Z4937,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2112,(R Z6134 u99 99),Z2112,Z2112⟩,⟨(R u121 Z2945 121),Z7245,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4255,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R Z2381 u102 102),(R (R Z6729 u68 68) u70 70),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3209,Z7718,Z3209,Z3209⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨Z1503,Z5479,Z1503,Z1503⟩,⟨(R Z2642 u116 116),(R Z6882 u68 68),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3322⟩,⟨⟨(R u16 Z781 16),(R Z4806 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1636,(R Z5986 u68 68),Z1636,Z1636⟩,⟨Z2827,(R Z7036 u70 70),Z2827,Z2827⟩,Z3604⟩,⟨⟨(R u52 (R u24 Z1007 24) 52),Z5039,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨Z2170,Z6226,Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z7282,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4008 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,Z5088,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2267 100) 108),(R (R Z6534 u98 98) u99 99),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,⟨(R u57 Z3106 57),(R Z7360 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),Z5364,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u16 Z2445 16),(R Z6762 u68 68),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3266,(R Z7768 u98 98),Z3266,Z3266⟩⟩,⟨⟨Z676,Z4700,Z676,Z676⟩,⟨Z1534,Z5582,Z1534,Z1534⟩,⟨(R u101 Z2729 101),(R Z6916 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3388⟩,⟨⟨Z883,(R Z4885 u8 8),Z883,Z883⟩,⟨(R Z1788 u36 36),(R Z6036 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2864 52),(R Z7132 u98 98),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4096,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1189 85),Z5127,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2316 101),(R Z6582 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,(R Z7525 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z491,Z4452,Z491,Z491⟩,⟨(R u27 Z1399 27),Z5402,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2525 121),(R Z6803 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3282,Z7842,Z3282,Z3282⟩⟩,⟨⟨Z703,(R Z4753 u8 8),Z703,Z703⟩,⟨Z1551,Z5750,Z1551,Z1551⟩,⟨(R Z2776 u38 38),(R Z6958 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3472⟩,⟨⟨Z926,Z4905,Z926,Z926⟩,⟨(R u37 Z1973 37),(R Z6096 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),Z7182,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5184,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2355 u38 38),Z6710,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3197,Z7565,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z554 91),Z4536,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z5428,Z1447,Z1447⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6851 u68 68) u99 99),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3303⟩,⟨⟨Z761,(R Z4788 u8 8),Z761,Z761⟩,⟨(R u91 Z1592 91),Z5870,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2805 u102 102),(R (R Z7006 u70 70) u99 99),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3569⟩,⟨⟨(R u91 Z973 91),Z4955,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2135,Z6158,Z2135,Z2135⟩,⟨(R u57 Z2950 57),(R Z7252 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3833⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4280,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1330,Z5261,Z1330,Z1330⟩,⟨Z2392,(R Z6734 u68 68),Z2392,Z2392⟩,⟨Z3233,Z7731,Z3233,Z3233⟩⟩,⟨⟨Z643,Z4636,Z643,Z643⟩,⟨Z1507,Z5488,Z1507,Z1507⟩,⟨(R u52 Z2648 52),(R Z6887 u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3351⟩,⟨⟨(R u16 Z789 16),(R Z4810 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6006 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2834,Z7048,Z2834,Z2834⟩,Z3633⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z5062,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2197 108),Z6270,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2982 121),Z7290,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1128 85),Z5093,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2276,(R Z6546 u98 98),Z2276,Z2276⟩,⟨(R u121 Z3132 121),(R Z7367 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z455,Z4388,Z455,Z455⟩,⟨(R u91 Z1385 91),Z5370,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u104 Z2463 104),(R (R Z6769 u68 68) u98 98),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3270,(R Z7786 u99 99),Z3270,Z3270⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨Z1538,Z5721,Z1538,Z1538⟩,⟨(R u101 Z2738 101),(R Z6926 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3417⟩,⟨⟨Z901,(R Z4890 u8 8),Z901,Z901⟩,⟨(R u37 Z1881 37),(R (R Z6061 u70 70) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u52 (R u24 Z2872 24) 52),(R Z7139 u99 99),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4112,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),Z5145,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2325,(R Z6598 u99 99),Z2325,Z2325⟩,⟨Z3178,(R Z7530 u98 98),Z3178,Z3178⟩⟩,⟨⟨Z499,Z4468,Z499,Z499⟩,⟨(R u27 Z1404 27),Z5408,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 Z2542 52),(R Z6833 u68 68),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3289,Z7852,Z3289,Z3289⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4762 u8 8),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u27 Z1560 27),Z5843,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2783,(R Z6987 u70 70),Z2783,Z2783⟩,Z3495⟩,⟨⟨Z931,Z4917,Z931,Z931⟩,⟨(R u104 (R u100 Z2056 100) 104),Z6106,(R u104 (R u100 Z2056 100) 104),(R u104 (R u100 Z2056 100) 104)⟩,⟨(R u121 Z2937 121),(R Z7205 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4212,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5191,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,(R (R Z6715 u68 68) u70 70),Z2367,Z2367⟩,⟨Z3201,(R Z7694 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z565,Z4552,Z565,Z565⟩,⟨(R u85 Z1475 85),Z5443,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2594,(R Z6869 u68 68),Z2594,Z2594⟩,Z3308⟩,⟨⟨Z770,(R Z4795 u8 8),Z770,Z770⟩,⟨Z1603,(R (R Z5956 u68 68) u70 70),Z1603,Z1603⟩,⟨Z2813,(R Z7024 u70 70),Z2813,Z2813⟩,Z3575⟩,⟨⟨(R u91 Z982 91),Z4976,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2144 108),Z6190,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2954 57),(R Z7259 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3841⟩⟩,⟨⟨⟨Z332,Z4296,Z332,Z332⟩,⟨Z1350,Z5313,Z1350,Z1350⟩,⟨Z2415,(R Z6742 u68 68),Z2415,Z2415⟩,⟨Z3240,(R (R Z7738 u98 98) u99 99),Z3240,Z3240⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨Z1513,Z5496,Z1513,Z1513⟩,⟨(R u52 Z2654 52),(R Z6898 u70 70),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3357⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4819 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6017 u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2841,(R Z7058 u98 98),Z2841,Z2841⟩,Z3641⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5069,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R Z6366 u99 99),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7317,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3890⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29339 ok29339)
