import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s17816 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1112497969007476748) (lf 155655) (lf 155655)) (node (lf 62125695672361) (lf 14898937888) (lf 62125695672361) (lf 62125695672361)) (lf 140752589652176) (lf 105563317338136)) (node (node (lf 10403111059) (lf 792708304429383688) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504365) (lf 129755660517446) (lf 33539064504365) (lf 33539064504365)) (lf 16980484325) (lf 15034122336)) (node (node (lf 18144022454287) (lf 7674584201973245181964) (lf 18144022454287) (lf 18144022454287)) (node (lf 47284235067398) (lf 9445732885811436437596) (lf 47284235067398) (lf 47284235067398)) (lf 8121131113) (lf 1135017067730141212)) (node (node (lf 92919941079177) (lf 8560027918612425900046) (lf 92919941079177) (lf 92919941079177)) (lf 1108007568553951382) (lf 70927023611969) (lf 9298167925027583557696))) (node (node (node (lf 2617319431) (lf 891811142845382682) (lf 2617319431) (lf 2617319431)) (node (lf 3825639461) (lf 1062952873400696864) (lf 3825639461) (lf 3825639461)) (lf 1099005867797004452) (lf 10469900316)) (node (node (lf 14429642887) (lf 8781496930589865377800) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 140752387571806) (lf 139100906021045) (lf 139100906021045)) (lf 62129856946225) (lf 138555109113976)) (node (node (lf 53328528777241) (lf 7674638245168773726220) (lf 53328528777241) (lf 53328528777241)) (lf 745551) (lf 2072701) (lf 1026930677478359080)) (node (node (lf 8560118009301034123428) (lf 8707754993589701623822) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1810525) (lf 141304224751841) (lf 1135030264822464608))) (node (node (node (lf 2684551177) (lf 936857586157355078) (lf 2684551177) (lf 2684551177)) (node (lf 1466519) (lf 1062977062656868384) (lf 1466519) (lf 1466519)) (lf 9076870067985174806694) (lf 14228488236)) (node (node (lf 102265185861787) (lf 6493893502061884063756) (lf 102265185861787) (lf 102265185861787)) (node (lf 4362592303) (lf 8781641067768174051376) (lf 4362592303) (lf 4362592303)) (lf 111830139851395718072385586) (lf 1117002668952191000)) (node (node (lf 125905692598437) (lf 9445624755439914237964) (lf 125905692598437) (lf 125905692598437)) (lf 6375989319) (lf 141304224522429) (lf 7084387488397454164012)) (node (node (lf 97318390243469) (lf 8707601877799440515098) (lf 97318390243469) (lf 97318390243469)) (lf 140202833862815) (lf 3522869) (lf 1135030265627770976))) (node (node (node (lf 2952896522) (lf 7674476113383164837896) (lf 2952896522) (lf 2952896522)) (node (lf 12953526425) (lf 108863462883376) (lf 12953526425) (lf 12953526425)) (lf 128108608430249) (lf 12483166266)) (node (node (lf 33537319477261) (lf 8707556834106585333772) (lf 33537319477261) (lf 33537319477261)) (node (lf 70922862567473) (lf 9445777909713082318918) (lf 70922862567473) (lf 70922862567473)) (lf 8121131061) (lf 6862999529118679597084)) (node (node (lf 11745435815) (lf 8707908114877520871436) (lf 11745435815) (lf 11745435815)) (lf 14430150867) (lf 140203773386943) (lf 9298023803242437673012)) (node (node (lf 131404458762415) (lf 8781587012478017601562) (lf 131404458762415) (lf 131404458762415)) (lf 8657838173) (lf 3408249) (lf 1135043453861691504)))) (node (node (node (node (lf 1204357) (lf 990890333708189708) (lf 1204357) (lf 1204357)) (node (lf 106114751766697) (lf 17180917792) (lf 106114751766697) (lf 106114751766697)) (lf 15504007331) (lf 125354526933016)) (node (node (lf 28589181566994) (lf 1062924286098145288) (lf 28589181566994) (lf 28589181566994)) (node (lf 68723570860077) (lf 122059750096976) (lf 68723570860077) (lf 68723570860077)) (lf 1957999) (lf 123159664394326)) (node (node (lf 87421577519247) (lf 8707601870102859120652) (lf 87421577519247) (lf 87421577519247)) (node (lf 126457260597382) (lf 8707908159957497610334) (lf 126457260597382) (lf 126457260597382)) (lf 141303956185273) (lf 9150593952646429409308)) (node (node (lf 128104447402121) (lf 122055320911886) (lf 128104447402121) (lf 128104447402121)) (lf 8120967255) (lf 70926889525345) (lf 9298276011418640646208))) (node (node (node (lf 10134560903) (lf 2023456) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 990906273405468704) (lf 103916265447589) (lf 103916265447589)) (lf 61029942616135) (lf 117658348077086)) (node (node (lf 204809) (lf 8117504215927661133832) (lf 204809) (lf 204809)) (node (lf 139101174472885) (lf 7674737344151785357360) (lf 139101174472885) (lf 139101174472885)) (lf 70926084202577) (lf 8264843990133075312664)) (node (node (lf 432380750814478360) (lf 8707655913298387664908) (lf 432380750814478360) (lf 432380750814478360)) (lf 58280156708874) (lf 70926889361469) (lf 1008922876038610984)) (node (node (lf 8560118009301034107016) (lf 8781641049076476379150) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 68175962783772) (lf 1157564759124410592) (lf 1117018065336205412))) (node (node (node (lf 110512261243017) (lf 990906279244038224) (lf 110512261243017) (lf 110512261243017)) (node (lf 2023591) (lf 103365099356196) (lf 2023591) (lf 2023591)) (lf 57731273498665) (lf 136350985551916)) (node (node (lf 2214830107) (lf 8117206980551277395980) (lf 2214830107) (lf 2214830107)) (node (lf 12953575611) (lf 8117459208518689669180) (lf 12953575611) (lf 12953575611)) (lf 2007219) (lf 1117009266021957656)) (node (node (lf 99517413499013) (lf 8707800028486463782924) (lf 99517413499013) (lf 99517413499013)) (lf 6375989263) (lf 9445872513899808129212) (lf 9298023798844391161900)) (node (node (lf 130304007577741) (lf 130852219371546) (lf 130304007577741) (lf 130304007577741)) (lf 139653010940062) (lf 3547567) (lf 139652204839024))) (node (node (node (lf 1171471) (lf 8707493781512778776584) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 127555160834096) (lf 16711622809) (lf 16711622809)) (lf 136904835670185) (lf 123158187999296)) (node (node (lf 6241361933) (lf 792710503452639244) (lf 6241361933) (lf 6241361933)) (node (lf 141300197744817) (lf 8781641085360360095824) (lf 141300197744817) (lf 141300197744817)) (lf 16712114357) (lf 9297969746852769595420)) (node (node (lf 15503515811) (lf 9445795892225754628108) (lf 15503515811) (lf 15503515811)) (lf 14765695186) (lf 9445881518900173848766) (lf 1035937877941076026)) (node (node (lf 855780697969049742) (lf 792723697592205344) (lf 855780697969049742) (lf 855780697969049742)) (lf 70925010313249) (lf 3391869) (lf 806229004821676040)))) (node (node (node (node (lf 1335443) (lf 1044912086343639052) (lf 1335443) (lf 1335443)) (node (lf 105564995961000) (lf 999895880608120864) (lf 105564995961000) (lf 105564995961000)) (lf 7047258149) (lf 92369446043676)) (node (node (lf 10268893331) (lf 96766150443016) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311925) (lf 140751448047696) (lf 68723839311925) (lf 68723839311925)) (lf 140203773452463) (lf 136354475212896)) (node (node (lf 122608365592719) (lf 114358605185036) (lf 122608365592719) (lf 122608365592719)) (lf 128106595147913) (lf 1121531563521933496) (lf 9150620974244193681436)) (node (node (lf 101716168319113) (lf 8117360104038119899150) (lf 101716168319113) (lf 101716168319113)) (lf 6443155480) (lf 70926621089857) (lf 125358554284132))) (node (node (node (lf 11208351879) (lf 16577331248) (lf 11208351879) (lf 11208351879)) (node (lf 466983) (lf 1153035862406725664) (lf 466983) (lf 466983)) (lf 131407277777095) (lf 14228455464)) (node (node (lf 12349284502) (lf 8707854069482969071624) (lf 12349284502) (lf 12349284502)) (node (lf 139100905971869) (lf 8707755012281399296048) (lf 139100905971869) (lf 139100905971869)) (lf 62129722695729) (lf 8264952076524132401176)) (node (node (lf 29140078370853) (lf 8117414146134136815628) (lf 29140078370853) (lf 29140078370853)) (lf 1941725) (lf 114852675792889672658419772) (lf 9150611973642008690728)) (node (node (lf 33538393350157) (lf 9445795893325266255886) (lf 33538393350157) (lf 33538393350157)) (lf 1135030266232471708) (lf 1157563659344150720) (lf 138551887888496))) (node (node (node (lf 7379454317793297612932) (lf 999920075568562268) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543157) (lf 129753378816036) (lf 4362543157) (lf 4362543157)) (lf 66528037642341) (lf 102266661453876)) (node (node (lf 1946378253) (lf 693631310576697356) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 8191291226307494019142) (lf 12819325103) (lf 12819325103)) (lf 2056403) (lf 8486258964412544385052)) (node (node (lf 8412526040113757855906) (lf 8560280119092047478796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 61579094270030) (lf 115457138711704186634747966) (lf 1144024268058640428)) (node (node (lf 1062946280693858444) (lf 8117360110635189665818) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332690051153) (lf 3514795) (lf 1135030259722092640))) (node (node (node (lf 2877899257575230226438) (lf 78074452492296) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 855787295844221082) (lf 114361826410556) (lf 855787295844221082) (lf 855787295844221082)) (lf 7449976939) (lf 139650862661696)) (node (node (lf 121506572230797) (lf 990868890009731084) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 8781650092559614853200) (lf 141300197695665) (lf 141300197695665)) (lf 991351) (lf 9297996768450533867548)) (node (node (lf 8486285992611741450374) (lf 7305604285601620901902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1761367) (lf 70927023841393) (lf 109964048597056)) (node (node (lf 8781505959783715618958) (lf 1044925280483049504) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 70925010214945) (lf 3383707) (lf 999897532694511624)))) (node (node (node (node (lf 11074117765) (lf 1071955127001006092) (lf 11074117765) (lf 11074117765)) (node (lf 1482931) (lf 1153018270220419104) (lf 1482931) (lf 1482931)) (lf 130307766132901) (lf 105563585773596)) (node (node (lf 10671546515) (lf 129751499767816) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 140752253354076) (lf 68723570810925) (lf 68723570810925)) (lf 139654017630382) (lf 136354743648356)) (node (node (lf 999903581552459918) (lf 129751768203276) (lf 999903581552459918) (lf 999903581552459918)) (lf 1044949476249747592) (lf 17114833147) (lf 900814494748737576)) (node (node (lf 128105521225897) (lf 7305757407988951777294) (lf 128105521225897) (lf 128105521225897)) (lf 8255152219) (lf 141304359002337) (lf 1117010368754810966))) (node (node (node (lf 1122313) (lf 13960110160) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 1071977664975962144) (lf 1515687) (lf 1515687)) (lf 131407143297191) (lf 136350717116456)) (node (node (lf 87421711769747) (lf 8781713103371979554824) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298023808194401697948) (lf 8781587024572645507120) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70926084153393) (lf 963880281621315608)) (node (node (lf 99517413499043) (lf 8191246158425383026700) (lf 99517413499043) (lf 99517413499043)) (lf 5436465223) (lf 141304224719085) (lf 6862999537914772619308)) (node (node (lf 59926403915789) (lf 1062934181702795290) (lf 59926403915789) (lf 59926403915789)) (lf 69825498701855) (lf 3359023) (lf 1026943874570682464))) (node (node (node (lf 122891) (lf 6051162634893771505672) (lf 122891) (lf 122891)) (node (lf 12953526453) (lf 8191291207615796346916) (lf 12953526453) (lf 12953526453)) (lf 504460889471877160) (lf 12080513076)) (node (node (lf 51131384569883) (lf 7305604284502109274124) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 9445723866517553774662) (lf 17114325167) (lf 17114325167)) (lf 1728691) (lf 6862963500321660567580)) (node (node (lf 8412526040113757855876) (lf 8560289126291302236172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 61579094270030) (lf 141304358887615) (lf 7084387492795500675124)) (node (node (lf 91277957943850287122137102) (lf 7674737332057157451802) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8657838175) (lf 3539313) (lf 1035953266137808996))) (node (node (node (lf 95668115988614) (lf 7305604282303086018568) (lf 95668115988614) (lf 95668115988614)) (node (lf 35738222026805) (lf 140750105870396) (lf 35738222026805) (lf 35738222026805)) (lf 68726792429613) (lf 1638512)) (node (node (lf 990895282651873420) (lf 1071933684510359564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151792) (lf 9445777915210640457808) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2089207) (lf 9150449837458353291292)) (node (node (lf 57727112224777) (lf 846754799298019342) (lf 57727112224777) (lf 57727112224777)) (lf 122609976631495) (lf 70927023808609) (lf 1135023667215827008)) (node (node (lf 35737416622121) (lf 12616957984) (lf 35737416622121) (lf 35737416622121)) (lf 123709958095056) (lf 86871619387416) (lf 98415686189068))))) (node (node (node (node (node (lf 286727) (lf 936825693676134412) (lf 286727) (lf 286727)) (node (lf 62126769446957) (lf 15570108448) (lf 62126769446957) (lf 62126769446957)) (lf 477437642305986594) (lf 13423018008)) (node (node (lf 14161207443) (lf 846751500763136008) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 130855172161606) (lf 33539064504349) (lf 33539064504349)) (lf 15906676909) (lf 15302557796)) (node (node (lf 52229017165851) (lf 8117306059743079727116) (lf 52229017165851) (lf 52229017165851)) (node (lf 56080328089606) (lf 8781695135152958406748) (lf 56080328089606) (lf 56080328089606)) (lf 8658034793) (lf 1008922875233304604)) (node (node (lf 128104447402149) (lf 8707601871202370748430) (lf 128104447402149) (lf 128104447402149)) (lf 1108003719927611542) (lf 70926889590897) (lf 9371954901322555981888))) (node (node (node (lf 4764803079) (lf 1071955127940530202) (lf 4764803079) (lf 4764803079)) (node (lf 4094074917) (lf 1071960072789655584) (lf 4094074917) (lf 4094074917)) (lf 1099008066820260004) (lf 138548935098396)) (node (node (lf 1253401) (lf 8117459179931387346952) (lf 1253401) (lf 1253401)) (node (lf 103916399599773) (lf 129757942218856) (lf 103916399599773) (lf 103916399599773)) (lf 70926084202601) (lf 139654620758136)) (node (node (lf 53330676293661) (lf 8117360102938608271372) (lf 53330676293661) (lf 53330676293661)) (lf 876623) (lf 68727732019261) (lf 1035937876733116456)) (node (node (lf 8560081976655523119240) (lf 8781541969884674048014) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 68176164135002) (lf 141304224751809) (lf 1144037464077221984))) (node (node (node (lf 92919001325703) (lf 1112503470458011718) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564839) (lf 1153049056546455584) (lf 1564839) (lf 1564839)) (lf 1908841) (lf 123156845821996)) (node (node (lf 102265051635858) (lf 6936615359831718608908) (lf 102265051635858) (lf 102265051635858)) (node (lf 8523358271) (lf 8560289146082511536176) (lf 8523358271) (lf 8523358271)) (lf 2056437) (lf 963886878691082264)) (node (node (lf 99517145063557) (lf 8117504218126684389388) (lf 99517145063557) (lf 99517145063557)) (lf 7449731143) (lf 139104664527037) (lf 900822191598682156)) (node (node (lf 130304007577765) (lf 96767358402586) (lf 130304007577765) (lf 130304007577765)) (lf 140202699579551) (lf 3424567) (lf 125358553563236))) (node (node (node (lf 24191134965770) (lf 8117197971152999383048) (lf 24191134965770) (lf 24191134965770)) (node (lf 16711688377) (lf 114361021104176) (lf 16711688377) (lf 16711688377)) (lf 136904835899593) (lf 138550948364346)) (node (node (lf 51129505521677) (lf 9445426597056309575692) (lf 51129505521677) (lf 51129505521677)) (node (lf 70922862567457) (lf 8191345275000580702288) (lf 70922862567457) (lf 70922862567457)) (lf 8389566517) (lf 7084360458003596869660)) (node (node (lf 11342766215) (lf 8781695091172493295628) (lf 11342766215) (lf 11342766215)) (lf 14430134419) (lf 9445881521099734106334) (lf 1035937877538422836)) (node (node (lf 131403519221903) (lf 9445669799132769419290) (lf 131403519221903) (lf 131403519221903)) (lf 6510321697) (lf 3424633) (lf 1144050653250650224)))) (node (node (node (node (lf 1335429) (lf 1112510063635562508) (lf 1335429) (lf 1335429)) (node (lf 864788446912544936) (lf 891809487940616224) (lf 864788446912544936) (lf 864788446912544936)) (lf 126459139874978) (lf 10201464856)) (node (node (lf 1879244818) (lf 1071931485487104008) (lf 1879244818) (lf 1879244818)) (node (lf 68723570860061) (lf 127557308317776) (lf 68723570860061) (lf 68723570860061)) (lf 62129856897071) (lf 125358687682646)) (node (node (lf 105014032031887) (lf 9445471633052583362572) (lf 105014032031887) (lf 105014032031887)) (node (lf 126458200121478) (lf 8781713150650979549278) (lf 126458200121478) (lf 126458200121478)) (lf 1153058410315284712) (lf 9298167905236374257692)) (node (node (lf 101716705222821) (lf 129751902421006) (lf 101716705222821) (lf 101716705222821)) (lf 6510272537) (lf 70926889525313) (lf 9372062987713613070400))) (node (node (node (lf 11208302727) (lf 135802974158880) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460773) (lf 999913472794427424) (lf 134702859460773) (lf 134702859460773)) (lf 61029808365639) (lf 123155906297886)) (node (node (lf 2214797321) (lf 8560226073697495678984) (lf 2214797321) (lf 2214797321)) (node (lf 106115557073053) (lf 8117459201921619902512) (lf 106115557073053) (lf 106115557073053)) (lf 62129856716849) (lf 900814493674995736)) (node (node (lf 11208532131) (lf 8781442889593360089100) (lf 11208532131) (lf 11208532131)) (lf 1810641) (lf 68727329366109) (lf 1008898683024703528)) (node (node (lf 1417261) (lf 8707863079980758712334) (lf 1417261) (lf 1417261)) (lf 68176164134940) (lf 1157564759124410560) (lf 126457259884646))) (node (node (node (lf 756688309476966532) (lf 990906275217506384) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023575) (lf 114360215797796) (lf 2023575) (lf 2023575)) (lf 66528037642343) (lf 138550008840236)) (node (node (lf 18143888236557) (lf 8559928838321111941132) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 8560181066288524214332) (lf 12953575599) (lf 12953575599)) (lf 2056439) (lf 1008889886931681304)) (node (node (lf 125906229502117) (lf 8781587004781436207116) (lf 125906229502117) (lf 125906229502117)) (lf 7449731087) (lf 9445872510601273245884) (lf 1026930677746794540)) (node (node (lf 130304812884133) (lf 6936768489915630878746) (lf 130304812884133) (lf 130304812884133)) (lf 139652943757470) (lf 3408215) (lf 1144052858045317244))) (node (node (node (lf 351297264616030214) (lf 8781280757807751200776) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 11585104751533025091634) (lf 130853695766576) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1117020816129425576) (lf 12885819456)) (node (node (lf 6241624093) (lf 846753699786391564) (lf 6241624093) (lf 6241624093)) (node (lf 106115557171377) (lf 9445723872015111913552) (lf 106115557171377) (lf 106115557171377)) (lf 16980549861) (lf 7084387479601361141788)) (node (node (lf 11745419399) (lf 9445804899425009385484) (lf 11745419399) (lf 11745419399)) (lf 16376307922) (lf 9408965512754617893054) (lf 1135017069743407162)) (node (node (lf 1071961176731410598) (lf 936838887815544864) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8657838161) (lf 3416479) (lf 12013600776)))) (node (node (node (node (lf 89070240841860) (lf 1044912087350706188) (lf 89070240841860) (lf 89070240841860)) (node (lf 105564995944616) (lf 1044931877552914464) (lf 105564995944616) (lf 105564995944616)) (lf 7315693605) (lf 94568469331996)) (node (node (lf 10671562903) (lf 108860778528776) (lf 10671562903) (lf 10671562903)) (node (lf 35738221912093) (lf 122060555403356) (lf 35738221912093) (lf 35738221912093)) (lf 17047609574) (lf 138553498501216)) (node (node (lf 855771350710796430) (lf 120955675049996) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107132035209) (lf 1153058410315186360) (lf 1116978477548830748)) (node (node (lf 128105521160357) (lf 8560081961807954444302) (lf 128105521160357) (lf 128105521160357)) (lf 8053850136) (lf 70926620958785) (lf 14228717680))) (node (node (node (lf 13355835527) (lf 12617932860) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123072213014) (lf 999920069864292384) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 131407277777063) (lf 123156577386536)) (node (node (lf 101165338640520) (lf 8781641045777941495816) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100905906333) (lf 9445624775231123537968) (lf 139100905906333) (lf 139100905906333)) (lf 70926084186193) (lf 900825488791437336)) (node (node (lf 450384154677518370) (lf 8781496932788888633356) (lf 450384154677518370) (lf 450384154677518370)) (lf 1810573) (lf 141304224768237) (lf 1035920280788975656)) (node (node (lf 59926672416781) (lf 10335027226) (lf 59926672416781) (lf 59926672416781)) (lf 1826911) (lf 3547567) (lf 139651399532656))) (node (node (node (lf 900812294652502150) (lf 5239505895649074839560) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120639541) (lf 130852890460196) (lf 8120639541) (lf 8120639541)) (lf 62129454227497) (lf 105565196386356)) (node (node (lf 6241361947) (lf 84671790792716) (lf 6241361947) (lf 6241361947)) (node (lf 12819325087) (lf 8560226107782356140102) (lf 12819325087) (lf 12819325087)) (lf 2056371) (lf 756690506821730332)) (node (node (lf 8412490009117514285188) (lf 8707854071681992327180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6443114574) (lf 115457138711701987074490430) (lf 1008900882047959084)) (node (node (lf 1062952877763625100) (lf 8707655920994969059354) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 70925010329693) (lf 3375473) (lf 1144037459111051360))) (node (node (node (lf 10604372102) (lf 7305550239107557474312) (lf 10604372102) (lf 10604372102)) (node (lf 1126004373065261234) (lf 122058407919676) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1941613) (lf 1736904)) (node (node (lf 121508719730843) (lf 999876089398689804) (lf 121508719730843) (lf 121508719730843)) (node (lf 869299194305118384) (lf 9445732879214366670928) (lf 869299194305118384) (lf 869299194305118384)) (lf 1040503) (lf 900825489059872796)) (node (node (lf 1384489) (lf 9445426598155821203470) (lf 1384489) (lf 1384489)) (lf 5839151175) (lf 70927023841377) (lf 1008922877649223744)) (node (node (lf 1071961176664227982) (lf 1062939679260966944) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 141302345490653) (lf 3473791) (lf 1071955126732570632)))) (node (node (node (node (lf 1105927) (lf 12013649934) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 990895278289027104) (lf 1532083) (lf 1532083)) (lf 134706081079461) (lf 13423050780)) (node (node (lf 14429642899) (lf 130851011411976) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 127558247841886) (lf 68723570810909) (lf 68723570810909)) (lf 62129856946281) (lf 16643981424)) (node (node (lf 999903581552427150) (lf 130851279847436) (lf 999903581552427150) (lf 999903581552427150)) (lf 127556839325832) (lf 16980598971) (lf 900818892795314216)) (node (node (lf 128104984289417) (lf 8117414147233648443406) (lf 128104984289417) (lf 128104984289417)) (lf 6241869851) (lf 141304359002305) (lf 1035951073020133472))) (node (node (node (lf 21991843241990) (lf 16577593424) (lf 21991843241990) (lf 21991843241990)) (node (lf 1515671) (lf 1153042459476590624) (lf 1515671) (lf 1515671)) (lf 9076870068535266394278) (lf 102266124582956)) (node (node (lf 102815008792731) (lf 639588115048153100) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401632412) (lf 8191345257408394657840) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 62129454063665) (lf 1008916277895102488)) (node (node (lf 125906229436579) (lf 8560181039900245147660) (lf 125906229436579) (lf 125906229436579)) (lf 6376005711) (lf 141304224719069) (lf 7084360466799689891884)) (node (node (lf 59927477723149) (lf 7305649328194964455450) (lf 59927477723149) (lf 59927477723149)) (lf 69825364418591) (lf 3440943) (lf 1035951073825439840))) (node (node (node (lf 221195) (lf 76974940848136) (lf 221195) (lf 221195)) (node (lf 12416622745) (lf 8707800041680603316260) (lf 12416622745) (lf 12416622745)) (lf 128108608659625) (lf 138550545711156)) (node (node (lf 2214830093) (lf 7674539165976971395084) (lf 2214830093) (lf 2214830093)) (node (lf 17114325151) (lf 8560289158177139441734) (lf 17114325151) (lf 17114325151)) (lf 9224480056518695862450) (lf 7084324429206577840156)) (node (node (lf 3154452519) (lf 8707863078881247084556) (lf 3154452519) (lf 3154452519)) (lf 7516979281) (lf 141304358756543) (lf 900822192135553076)) (node (node (lf 97318524477583) (lf 8117504225823265783834) (lf 97318524477583) (lf 97318524477583)) (lf 6510338081) (lf 3391859) (lf 9150621013826612281444))) (node (node (node (lf 1204243) (lf 7674539163777948139528) (lf 1204243) (lf 1204243)) (node (lf 35738222026797) (lf 114362497499206) (lf 35738222026797) (lf 35738222026797)) (lf 558507933760831588) (lf 16644636792)) (node (node (lf 990895282651873420) (lf 1152998479010988044) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 8781713142954398154832) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2023655) (lf 9298023790048298139676)) (node (node (lf 57727649128457) (lf 990869989521358862) (lf 57727649128457) (lf 57727649128457)) (lf 122609976631447) (lf 70927023808577) (lf 1144030866470584384)) (node (node (lf 62125695688745) (lf 13288128544) (lf 62125695688745) (lf 62125695688745)) (lf 140752589668572) (lf 92369177608216) (lf 135799081533452))))) (node (node (node (node (node (lf 286739) (lf 936847138179645452) (lf 286739) (lf 286739)) (node (lf 62126769446953) (lf 15838576672) (lf 62126769446953) (lf 62126769446953)) (lf 15504023779) (lf 14228324376)) (node (node (lf 14161240211) (lf 936823494652723208) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 140750776959046) (lf 68723570860085) (lf 68723570860085)) (lf 16980484269) (lf 1736816)) (node (node (lf 52229017165839) (lf 8191093036038052151308) (lf 52229017165839) (lf 52229017165839)) (node (lf 127008023060679) (lf 9445777921807710224476) (lf 127008023060679) (lf 127008023060679)) (lf 113643749955258445950943288) (lf 1135023664799907868)) (node (node (lf 97318121824393) (lf 114358739402766) (lf 97318121824393) (lf 97318121824393)) (lf 1108007568553853078) (lf 70926889590881) (lf 1116998268758130752))) (node (node (node (lf 4764852231) (lf 98417296834592) (lf 4764852231) (lf 4764852231)) (node (lf 7852171301) (lf 936857579513495584) (lf 7852171301) (lf 7852171301)) (lf 1099008067021611172) (lf 139648446742556)) (node (node (lf 2214797321) (lf 8707754990291166740488) (lf 2214797321) (lf 2214797321)) (node (lf 139100906021021) (lf 130857453863016) (lf 139100906021021) (lf 139100906021021)) (lf 62129856913489) (lf 139654889193596)) (node (node (lf 432363708182921240) (lf 8191147079233580695564) (lf 432363708182921240) (lf 432363708182921240)) (lf 647179) (lf 70926889492573) (lf 109962437984296)) (node (node (lf 8560118005452542083208) (lf 9445624756539425865742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 52782799994908) (lf 141304224555201) (lf 1035953272043389028))) (node (node (node (lf 92919001325701) (lf 1112510067527876678) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564823) (lf 1153051255569743904) (lf 1564823) (lf 1564823)) (lf 62129454243941) (lf 125355869110316)) (node (node (lf 102265185853586) (lf 7305550241306580729868) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341883) (lf 8707863098672456384560) (lf 8523341883) (lf 8523341883)) (lf 2007267) (lf 1008922874964869144)) (node (node (lf 125906229469349) (lf 8191291194421656813580) (lf 125906229469349) (lf 125906229469349)) (lf 5302181903) (lf 9445872513900345131228) (lf 9297996777246626889772)) (node (node (lf 103915728511117) (lf 114359544709146) (lf 103915728511117) (lf 103915728511117)) (lf 139653010940118) (lf 3522875) (lf 136353669906544))) (node (node (node (lf 11611119757) (lf 8190984947447971807240) (lf 11611119757) (lf 11611119757)) (node (lf 12416524441) (lf 120958090969136) (lf 12416524441) (lf 12416524441)) (lf 136904835899561) (lf 13423345728)) (node (node (lf 51131384602653) (lf 738667307118886924) (lf 51131384602653) (lf 51131384602653)) (node (lf 70922862469153) (lf 8560280156475442823248) (lf 70922862469153) (lf 70922862469153)) (lf 16980582645) (lf 900818891990007836)) (node (node (lf 15503532199) (lf 9445777877827245113356) (lf 15503532199) (lf 15503532199)) (lf 117661972979858) (lf 9445881521099734106302) (lf 1135017069340753972)) (node (node (lf 131403384938639) (lf 8707908122574102265882) (lf 131403384938639) (lf 131403384938639)) (lf 70925010313297) (lf 3449251) (lf 1144052852273938544)))) (node (node (node (node (lf 1204359) (lf 999897532962947084) (lf 1204359) (lf 1204359)) (node (lf 97318457409704) (lf 936845484885409824) (lf 97318457409704) (lf 97318457409704)) (lf 1876069) (lf 138548666662936)) (node (node (lf 3489857554) (lf 90169080578056) (lf 3489857554) (lf 3489857554)) (node (lf 35738221977645) (lf 129756331606096) (lf 35738221977645) (lf 35738221977645)) (lf 4132570630350539702318) (lf 139652339056726)) (node (node (lf 122606218076303) (lf 96766418878476) (lf 122606218076303) (lf 122606218076303)) (node (lf 128107132035271) (lf 9445795942803289505896) (lf 128107132035271) (lf 128107132035271)) (lf 9445854497302812360888) (lf 9371954881531346681884)) (node (node (lf 97318121808009) (lf 130851414065166) (lf 97318121808009) (lf 97318121808009)) (lf 8120885273) (lf 70926889394241) (lf 117661972889686))) (node (node (node (lf 13355786375) (lf 990890335318802468) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675520925874) (lf 1062963868517138464) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 131407277777123) (lf 139648580960286)) (node (node (lf 101165338640520) (lf 8707800026287440527368) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472877) (lf 8191246178216592326704) (lf 139101174472877) (lf 139101174472877)) (lf 70926084186217) (lf 954857689203441688)) (node (node (lf 15235063971) (lf 9445525676248111906828) (lf 15235063971) (lf 15235063971)) (lf 1941713) (lf 68727329366077) (lf 8486529186987256873000)) (node (node (lf 26941055082509) (lf 8707908115977032499214) (lf 26941055082509) (lf 26941055082509)) (lf 15101304989) (lf 1157564759124213952) (lf 1117019164847833190))) (node (node (node (lf 900803497552822404) (lf 1062963873282097232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361316282518) (lf 120957285662756) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 62129454243881) (lf 139649520484396)) (node (node (lf 33537319477275) (lf 8707502790911056789516) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575583) (lf 8781641074365243818044) (lf 12953575583) (lf 12953575583)) (lf 2023603) (lf 9298167903037351002136)) (node (node (lf 125906229436549) (lf 9445669791436188024844) (lf 125906229436549) (lf 125906229436549)) (lf 1712209) (lf 2089087) (lf 109962706419756)) (node (node (lf 130303739076749) (lf 7305703371390492999706) (lf 130303739076749) (lf 130303739076749)) (lf 1843297) (lf 3539287) (lf 9298185957018279116896))) (node (node (node (lf 351306060709052422) (lf 9445363544462503018504) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 138001528627387) (lf 140749300564016) (lf 138001528627387) (lf 138001528627387)) (lf 1117020816129196200) (lf 136352327729216)) (node (node (lf 51131384569869) (lf 891789696731185164) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197728441) (lf 8560289163674697580624) (lf 141300197728441) (lf 141300197728441)) (lf 16980549813) (lf 900822190524940316)) (node (node (lf 15503581351) (lf 6051225688587089690638) (lf 15503581351) (lf 15503581351)) (lf 134155184283858) (lf 2105473) (lf 116561655889984)) (node (node (lf 1071953480082833550) (lf 990882084149297184) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6510223393) (lf 3539325) (lf 891811141637423112)))) (node (node (node (node (lf 9463472261) (lf 1112516660705427468) (lf 9463472261) (lf 9463472261)) (node (lf 434227) (lf 1062946276330831904) (lf 434227) (lf 434227)) (lf 128108474425509) (lf 98966515908636)) (node (node (lf 10268893319) (lf 114358336749576) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311917) (lf 129757136912476) (lf 68723839311917) (lf 68723839311917)) (lf 16040902830) (lf 139653010145376)) (node (node (lf 999886538786652302) (lf 122055186694156) (lf 999886538786652302) (lf 999886538786652302)) (lf 127557309112518) (lf 8523849851) (lf 1144000075715706908)) (node (node (lf 128104447385737) (lf 8707655914397899292686) (lf 128104447385737) (lf 128104447385737)) (lf 6376104027) (lf 70926084087873) (lf 136353670561912))) (node (node (node (lf 13355901063) (lf 13289021510) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 1044956066809085984) (lf 1515699) (lf 1515699)) (lf 128108608413863) (lf 125355600674856)) (node (node (lf 12349284488) (lf 8707863076682223829000) (lf 12349284488) (lf 12349284488)) (node (lf 7084401006900703232156) (lf 8117504237917893689392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 62129722499121) (lf 8265006119719660945432)) (node (node (lf 95119098552483) (lf 7674737324360576057356) (lf 95119098552483) (lf 95119098552483)) (lf 1941645) (lf 141304224768221) (lf 9150620980841263448104)) (node (node (lf 33538124849165) (lf 846761396367786010) (lf 33538124849165) (lf 33538124849165)) (lf 69825498701911) (lf 3522857) (lf 1008923978503028822))) (node (node (node (lf 900812294652502148) (lf 5682227753418909384712) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8120705081) (lf 8191147092427720228900) (lf 8120705081) (lf 8120705081)) (lf 66527500738601) (lf 13423247412)) (node (node (lf 33537051025421) (lf 6493947545257412608012) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 9445669823322025230406) (lf 17114325179) (lf 17114325179)) (lf 1859795) (lf 9150341751067296202780)) (node (node (lf 8412526037914533249156) (lf 8781641047976964751372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7516856398) (lf 141304358985967) (lf 1008916279371497518)) (node (node (lf 1433647) (lf 9445525683944693301274) (lf 1433647) (lf 1433647)) (lf 53332690051105) (lf 3441009) (lf 9298276029010826690656))) (node (node (node (lf 11678113926) (lf 8117206978352254140424) (lf 11678113926) (lf 11678113926)) (node (lf 1126004372998078618) (lf 129754989428796) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68727060930661) (lf 15034024032)) (node (node (lf 120956816408716) (lf 1044912086343483404) (lf 120956816408716) (lf 120956816408716)) (node (lf 9445602264933595545776) (lf 8707908152260916215888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 974935) (lf 8265006121918684200988)) (node (node (lf 26940786647049) (lf 9529720846) (lf 26940786647049) (lf 26940786647049)) (lf 6376054855) (lf 70927023841345) (lf 1026937276158738496)) (node (node (lf 1450033) (lf 1153011673150554144) (lf 1450033) (lf 1450033)) (lf 141302345490641) (lf 3539327) (lf 806229005090111500)))) (node (node (node (node (lf 1006706695) (lf 806234503587856410) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 999902477677985824) (lf 1466531) (lf 1466531)) (lf 1099008067021611234) (lf 14228357148)) (node (node (lf 10671546503) (lf 7305703361494888349704) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 129757271130206) (lf 106115557187765) (lf 106115557187765)) (lf 70926084202605) (lf 16912449648)) (node (node (lf 8191210140077751713934) (lf 140746884644876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1044949476249747592) (lf 17114816699) (lf 900825489865179176)) (node (node (lf 128105521160329) (lf 8191246159524894654478) (lf 128105521160329) (lf 128105521160329)) (lf 6376087579) (lf 141304358969569) (lf 123158725001312))) (node (node (node (lf 1610686470) (lf 15839158380) (lf 1610686470) (lf 1610686470)) (node (lf 1564851) (lf 1062971565098647584) (lf 1564851) (lf 1564851)) (lf 9076843046387410583718) (lf 105564659515436)) (node (node (lf 102814874558611) (lf 6051171644292049518604) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298010295745849426076) (lf 8560280138883256778800) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 70926083956785) (lf 1026930676404617240)) (node (node (lf 99517413531813) (lf 8707754992490189996044) (lf 99517413531813) (lf 99517413531813)) (lf 7449747535) (lf 141304224653533) (lf 900818893063749676)) (node (node (lf 90673421238059478307602444) (lf 7674584209669826576410) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 3542202753600629358622) (lf 3457327) (lf 123159530307680))) (node (node (node (lf 1155085) (lf 6936606350433440595976) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 8781641061171104284708) (lf 16711622837) (lf 16711622837)) (lf 136904835915977) (lf 105565599039546)) (node (node (lf 4093911069) (lf 8117261023746805940236) (lf 4093911069) (lf 4093911069)) (node (lf 1581121) (lf 8707863110767084290118) (lf 1581121) (lf 1581121)) (lf 8389599349) (lf 8264916049926136627228)) (node (node (lf 6912548903) (lf 8781650055176219508748) (lf 6912548903) (lf 6912548903)) (lf 15101206729) (lf 140204578824415) (lf 837768494254080052)) (node (node (lf 131403519221927) (lf 8560226083593100328986) (lf 131403519221927) (lf 131403519221927)) (lf 53332689952801) (lf 3506547) (lf 1117018059967430756))) (node (node (node (lf 188435) (lf 8781343808202534502408) (lf 188435) (lf 188435)) (node (lf 35738222026781) (lf 120959567364166) (lf 35738222026781) (lf 35738222026781)) (lf 504463088763568172) (lf 16913072252)) (node (node (lf 120958896808076) (lf 6493992581253686394892) (lf 120958896808076) (lf 120958896808076)) (node (lf 1153027620096901296) (lf 9445795929609149972560) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 2023639) (lf 1026930676673052700)) (node (node (lf 89464347826477860678582280) (lf 1062927584633028622) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211661586583) (lf 70927023743073) (lf 1008911877164236864)) (node (node (lf 62126769446959) (lf 13959299104) (lf 62126769446959) (lf 62126769446959)) (lf 1153045214564942032) (lf 94568200896536) (lf 12013633548))))) (node (node (node (node (node (lf 1106053) (lf 936825696293617676) (lf 1106053) (lf 1106053)) (node (lf 106114751783081) (lf 15972810784) (lf 106114751783081) (lf 106114751783081)) (lf 15369789603) (lf 123155503644696)) (node (node (lf 3557007385) (lf 990866690986475528) (lf 3557007385) (lf 3557007385)) (node (lf 33539064438813) (lf 120960238452816) (lf 33539064438813) (lf 33539064438813)) (lf 138554371768492) (lf 17047388286)) (node (node (lf 52228882915343) (lf 8560027917512914272268) (lf 52228882915343) (lf 52228882915343)) (node (lf 117661167575174) (lf 9445804943405474496604) (lf 117661167575174) (lf 117661167575174)) (lf 141303956283625) (lf 1008892085954936860)) (node (node (lf 128104984289447) (lf 120955809267726) (lf 128104984289447) (lf 128104984289447)) (lf 9076798001593970114710) (lf 70926889590849) (lf 1135012667536048192))) (node (node (node (lf 9597689991) (lf 1466400) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 1062958370958917664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1892455) (lf 14228373534)) (node (node (lf 270361) (lf 8781541966586139164680) (lf 270361) (lf 270361)) (node (lf 106115557138605) (lf 130857722298476) (lf 106115557138605) (lf 106115557138605)) (lf 62129856913457) (lf 954848893110288408)) (node (node (lf 432380750814494744) (lf 8560081960708442816524) (lf 432380750814494744) (lf 432380750814494744)) (lf 876635) (lf 70926889492541) (lf 1117002670025932840)) (node (node (lf 8560118009301034123400) (lf 8707854072781503954958) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 558499136593936412) (lf 141303956119745) (lf 125357748256868))) (node (node (node (lf 110512261111941) (lf 990906273405468723) (lf 110512261111941) (lf 110512261111941)) (node (lf 1368215) (lf 96768029491236) (lf 1368215) (lf 1368215)) (lf 66527500755045) (lf 11543642156)) (node (node (lf 1286173) (lf 7674485122781442850828) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8781713125362212110384) (lf 8523341871) (lf 8523341871)) (lf 2007251) (lf 116558434009112)) (node (node (lf 125905424130181) (lf 8560226075896518934540) (lf 125905424130181) (lf 125905424130181)) (lf 7449862223) (lf 9445872513900345000124) (lf 900825490133614636)) (node (node (lf 130304812916909) (lf 129752707727386) (lf 130304812916909) (lf 130304812916909)) (lf 123160269340830) (lf 3522881) (lf 138552693194864))) (node (node (node (lf 94568470126724) (lf 8559919828922833928200) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711622825) (lf 122057602613296) (lf 16711622825) (lf 16711622825)) (lf 128108474212521) (lf 14228652096)) (node (node (lf 4093878285) (lf 9395503116) (lf 4093878285) (lf 4093878285)) (node (lf 96718788228421268288241712) (lf 8707854109065387671632) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16712114405) (lf 810733702350274588)) (node (node (lf 11745419427) (lf 8781713105571002810380) (lf 11745419427) (lf 11745419427)) (lf 134155184283858) (lf 9445881521099733975230) (lf 9298023806540972556346)) (node (node (lf 131404458745999) (lf 11006148640) (lf 131404458745999) (lf 131404458745999)) (lf 53332555735073) (lf 3539321) (lf 806221308240166920)))) (node (node (node (node (lf 1335431) (lf 1112511163147206668) (lf 1335431) (lf 1335431)) (node (lf 105564995961004) (lf 990888681219162144) (lf 105564995961004) (lf 105564995961004)) (lf 7315726437) (lf 86871887822876)) (node (node (lf 3489890328) (lf 7674584199774221926408) (lf 3489890328) (lf 3489890328)) (node (lf 35738221977629) (lf 130855843250256) (lf 35738221977629) (lf 35738221977629)) (lf 4649083970763082022958) (lf 15033303136)) (node (node (lf 122606218043535) (lf 108861046964236) (lf 122606218043535) (lf 122606218043535)) (lf 114912455614601) (lf 1153058410315284664) (lf 1035913683719208988)) (node (node (lf 128104984289445) (lf 7305703364793423233038) (lf 128104984289445) (lf 128104984289445)) (lf 8120967193) (lf 70926621089889) (lf 123159531028576))) (node (node (node (lf 10134610055) (lf 12013928496) (lf 10134610055) (lf 10134610055)) (node (lf 1098979476296319140) (lf 1071971067906097184) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 128108608643271) (lf 13423149096)) (node (node (lf 10268885128) (lf 8191345235418162102280) (lf 10268885128) (lf 10268885128)) (node (lf 103915996946589) (lf 8560181059691454447664) (lf 103915996946589) (lf 103915996946589)) (lf 62129722695761) (lf 8264925054926368129048)) (node (node (lf 1351717) (lf 7305757406889440149516) (lf 1351717) (lf 1351717)) (lf 1712269) (lf 68726792364093) (lf 1026913081534218280)) (node (node (lf 59926672416805) (lf 8781713106670514438158) (lf 59926672416805) (lf 59926672416805)) (lf 14832803997) (lf 1157564758855778496) (lf 136352864600176))) (node (node (node (lf 900812293645844612) (lf 1112519963803762768) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515577) (lf 127554355527716) (lf 1515577) (lf 1515577)) (lf 66527500754985) (lf 14228504622)) (node (node (lf 51129505521691) (lf 8781289767206029213708) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114341567) (lf 8117504250012521594950) (lf 17114341567) (lf 17114341567)) (lf 2056419) (lf 8264898035527627112476)) (node (node (lf 6641602578041397330052) (lf 8191345237617185357836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 62128917192783) (lf 70927023726687) (lf 1117002670294368300)) (node (node (lf 130304812884109) (lf 7674638252865355120666) (lf 130304812884109) (lf 130304812884109)) (lf 6510338141) (lf 3490139) (lf 1117015860944175200))) (node (node (node (lf 351306061715726346) (lf 639585916024897544) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 138001528610971) (lf 108864268189756) (lf 138001528610971) (lf 138001528610971)) (lf 1117020815994978472) (lf 138551351017536)) (node (node (lf 103914386186381) (lf 936825693675978764) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197728433) (lf 8707863116264642429008) (lf 141300197728433) (lf 141300197728433)) (lf 16443547861) (lf 837755300114546716)) (node (node (lf 15503515783) (lf 6936669404126758780942) (lf 15503515783) (lf 15503515783)) (lf 16376365269) (lf 70927023841401) (lf 1008916280579457088)) (node (node (lf 1071961176731410574) (lf 999889283538255904) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8657838113) (lf 3359103) (lf 990890333439754248)))) (node (node (node (node (lf 11074084997) (lf 1062947927746248716) (lf 11074084997) (lf 11074084997)) (node (lf 483379) (lf 1071953475719790624) (lf 483379) (lf 483379)) (lf 130307497681061) (lf 102265050841116)) (node (node (lf 14429659287) (lf 120955406614536) (lf 14429659287) (lf 14429659287)) (node (lf 33538661785629) (lf 130856648556636) (lf 33538661785629) (lf 33538661785629)) (lf 17047609518) (lf 15301738596)) (node (node (lf 999903581552459926) (lf 127552744914956) (lf 999903581552459926) (lf 999903581552459926)) (lf 114362699792520) (lf 8523833403) (lf 9298275991627431346204)) (node (node (lf 101716705222793) (lf 8781442890692871716878) (lf 101716705222793) (lf 101716705222793)) (lf 6241869907) (lf 141304359002361) (lf 1008923977697722454))) (node (node (node (lf 13356032135) (lf 16577511494) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 1062970465587003424) (lf 1564857) (lf 1564857)) (lf 131407143526599) (lf 11275206696)) (node (node (lf 3320549056651515281418) (lf 8707908112678497615880) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 9298023808194401697964) (lf 8707800048277673082928) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70926084153425) (lf 116561655562264)) (node (node (lf 125905424130211) (lf 8117459182130410602508) (lf 125905424130211) (lf 125905424130211)) (lf 129757137731724) (lf 139105067180221) (lf 1116985074618597416)) (node (node (lf 59927477723173) (lf 990876586591125530) (lf 59927477723173) (lf 59927477723173)) (lf 53332690001951) (lf 3522861) (lf 1117010369560117334))) (node (node (node (lf 106507) (lf 630578716770140168) (lf 106507) (lf 106507)) (node (lf 8120639529) (lf 8117504231320823922724) (lf 8120639529) (lf 8120639529)) (lf 66528037642281) (lf 14228553780)) (node (node (lf 51129237069837) (lf 6936669403027247153164) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 8560280150977884684358) (lf 12819226783) (lf 12819226783)) (lf 1859763) (lf 6641602571436743295004)) (node (node (lf 8412526040113556504708) (lf 9445723834631716569100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 61579094270030) (lf 141304358887647) (lf 1026930677881012270)) (node (node (lf 61026184060943) (lf 8117414153830718210074) (lf 61026184060943) (lf 61026184060943)) (lf 6510338129) (lf 3482023) (lf 9372063005305799114848))) (node (node (node (lf 11678236815) (lf 8781289765007005958152) (lf 11678236815) (lf 11678236815)) (node (lf 1548349) (lf 130854501072956) (lf 1548349) (lf 1548349)) (lf 68727060930605) (lf 15302459492)) (node (node (lf 120958896808090) (lf 1062926485121400844) (lf 120958896808090) (lf 120958896808090)) (node (lf 1153027620231151800) (lf 8781695128555888640080) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2040055) (lf 864776897878818844)) (node (node (lf 57727649128485) (lf 792711602964267022) (lf 57727649128485) (lf 57727649128485)) (lf 103367511432038389123694614) (lf 70927023808625) (lf 116561118363712)) (node (node (lf 35737416622125) (lf 11811553312) (lf 35737416622125) (lf 35737416622125)) (lf 1153045214564942032) (lf 85772107743256) (lf 1112473779751305228)))) (node (node (node (node (lf 1543577607) (lf 12013748250) (lf 1543577607) (lf 1543577607)) (node (lf 1466515) (lf 1044938474622779424) (lf 1466515) (lf 1466515)) (lf 1062977070778040484) (lf 123155772080156)) (node (node (lf 14429708439) (lf 8707655911099364409352) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187741) (lf 130856782774366) (lf 106115557187741) (lf 106115557187741)) (lf 62129856946257) (lf 17046683760)) (node (node (lf 35736342732825) (lf 7305703363693911605260) (lf 35736342732825) (lf 35736342732825)) (lf 127557309112456) (lf 139654890217658) (lf 1008916278968844328)) (node (node (lf 6789194545579406164104) (lf 8560181040999756775438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 104576584825608357357961242) (lf 141304358969537) (lf 1117015866312949856))) (node (node (node (lf 2684428294) (lf 16577822828) (lf 2684428294) (lf 2684428294)) (node (lf 1466535) (lf 1071978764487606304) (lf 1466535) (lf 1466535)) (lf 9076870068535266164902) (lf 13423181868)) (node (node (lf 86871888846994) (lf 78074720927756) (lf 86871888846994) (lf 86871888846994)) (node (lf 9298023808193998979228) (lf 8707854091473201627184) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 111225898279995991730552880) (lf 109961364242456)) (node (node (lf 95119098552453) (lf 8781541968785162420236) (lf 95119098552453) (lf 95119098552453)) (lf 5436465167) (lf 141304224653501) (lf 9297969755648862617644)) (node (node (lf 103915728511141) (lf 8560027925209495666714) (lf 103915728511141) (lf 103915728511141)) (lf 123710025162911) (lf 3391797) (lf 1117015867118256224))) (node (node (node (lf 1879154698) (lf 7305541231908302716936) (lf 1879154698) (lf 1879154698)) (node (lf 12953526441) (lf 103365904662576) (lf 12953526441) (lf 12953526441)) (lf 136904835915945) (lf 13423296570)) (node (node (lf 6241394717) (lf 8191048000041778364428) (lf 6241394717) (lf 6241394717)) (node (lf 35738221944865) (lf 9445732873716808532038) (lf 35738221944865) (lf 35738221944865)) (lf 8121131109) (lf 954858788983521308)) (node (node (lf 11342766243) (lf 9445732841830971326476) (lf 11342766243) (lf 11342766243)) (lf 15034097864) (lf 140204578824383) (lf 9297996781644673400884)) (node (node (lf 105015240155279) (lf 8707800036183045177370) (lf 105015240155279) (lf 105015240155279)) (lf 6510321745) (lf 3375481) (lf 1117019159479058534))) (node (node (node (lf 221203) (lf 9127067656) (lf 221203) (lf 221203)) (node (lf 68723839311931) (lf 127556637229126) (lf 68723839311931) (lf 68723839311931)) (lf 558506284292014124) (lf 17047289982)) (node (node (lf 1302559) (lf 7305649320498383061004) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9445804936808404729936) (lf 1630279) (lf 1630279)) (lf 2039929) (lf 1117002669220626460)) (node (node (lf 97318121824421) (lf 1071934784021987342) (lf 97318121824421) (lf 97318121824421)) (lf 122609976533143) (lf 70927023743041) (lf 9150593972437638709312)) (node (node (lf 35737416605737) (lf 14764703776) (lf 35737416605737) (lf 35737416605737)) (lf 140752589668560) (lf 102264782405656) (lf 16577036300))))))
set_option maxRecDepth 524288 in
private def p17816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fc1e54bfd8002022a5fdc37b06c92fe61bc836497ef08dc08b4bd182062f425fac02f006209325d6c10b17592fce007815497e30df41b24bef802e01325f6c03704992fae1698272891711c4245847c97d302ac5de4be189d22f825e6c01717992f9e0a78153083608b25f2c30303aa109c24a4be386ea0c02214c34308512f8612e850e97bf00440a94bdd84ba08b25edc2d10a352f66074805e97af14e426d456585aa14742b24bd58b2e151a58dc34b16352f4e0bd803e97a30e7405b4bcf872a0e925e2c39517892d3e5a7804a803300640e08066979b06540254bcb8aae0f125e4c07f01a602da04ec099013a004a5e3c4d508452f161e783a4978700b40094bc19762012a58dc01d1635105609684148beb077c13945c58b8a17d25dfc39b065110a621483029777005c5dd4bbd803a00f25ddc18d00952d460f18074969b0dd42e84b2388621252216c01d00d5105620a842d08152c460f180768d87007403645f1806601e22f5c51d05aa09ca2f4c00100d517762188308830b06140cb824c8ba3009418045c9806601ca2a8c0271645141619c835489eb0e3c361437789ea0dda278c4f10a0913ce2798550844f111c58840b780b602da037c05900dd085610a822680e30164038406b80b201aa031c05700c5146e10d851a8b8b17242e245b78b9216da2dac5c90b690e7e2e8839e8bb717ac2ed45cf8bd617a22dcc5f10b7113062ee84c0873f173c1cf4b13868a01645894b3f89ee2d3259ec4fb167d2cc61b18b50965f099c59e4b2b89f62cc2593c4f9164d2ca627b8b2e8ad713dc594451389ee144a2b4c4f71655158e27c856284eb086c13a456589f215aa288c4f90ac9143627b85108a1713dc28644d789ee142a266c4f90ad108b610c822c887b13ec21e443b89f610ea21fc4fb087d0e1e27e8386870313f41c0438589fa0e12232c4cd09ad109623284249773076c0b84bb783b609325dac1e309292ece0dc8060976300a45d8405f80ae017a5d8c02b0499123e238848e80ab02a401e405380a6001c02a4159832609320a8c159001605425d7c03103ca01d25d6c10904992eae07c8612833b0674126444188de11b42028440974b141c2d849d7802e06540ac48d7821a2e9206bc0d711d6235c067893081af035c06580e313ad035e50d80d713692ea61728a78974f008c4684ba5817e2e8e0068072974306c40304b9f8ab2079c24b48d1815600f206ac0d501c2033407288dc81ab035407680d911a1035647880d5136d0e0e27e84c707052e7633886690af219b25cdc3f50aae0f225ccc0b1047207aa5cbc26100952e5628485aa8bb7176c2604b93801e054a5c8c00f029d2e3e1f183a4971b024c5aa4b8b815601025c4c24505e516ee04985ba970f029c0454b858b5a16a413182f284e7086c1394b8384d209321b0c4fd06c12e0603f808a811301fc0444b7f8ac20f225bec557092d146e28d827296f7098417943d387a60e9a5a1c17b10bd0c96064832506422d0a5bcc02700e92dde27e838296eb01844874b7380c225025b8c3ed06b52dbe2ab83f307912db61f8835a96d70fac1ad4b69804e01ca5b3c4fd09f20f2a5b2c4fd09f20f1226bc23f09ae10ea5b1c43109252d860d9806096bf087c10e801296bb0f7c1f68a3296b7155c2d44b5986a62c0619083a495e72d6457983d707be2c02579cb5915d60f3c5794b5987b20fac1f08ae296af015c06d805e96ab013c026826501612d4e13280b296a3026c1c04b2d89f20b54596456789f2159a5a7c21904b608b22f7c2cf05e9143e27b850e8aa713dc2a945df8bbe17ba58cc4f716312d361348b189697024c0584b498126044c5a3c23701612d1612282fa968701fc05b455388d2154a1b0c36107052d0616b81e8967f059421e47e389ee099c3f14b3d89ee11942864b3b89ee1f8a2e0c2d9092916ce2d985c0967313e428c856289db0864154825909da08b22efc5f10bbd17964738913019e234a2f1c5e50bc516fe10c8259045904662df85e0822b04541228118966f034c4684b3589da151a2e3c5b30b8d2cce27b84e904ba1432598c405087916fe2f585be965b14742b347e389ca1432269c4d3049917ce219824c84d7086c27c851d09b508be10c822e842f06ec52f41ef842e09aa0f6c1ed048607ba0b8c12b02e1152e1b0836a8a93152c2618548884b13dc2738b2a84e3086c138441f89ee2cb217ec4fb02d2102421d40b5883e131421240af816a08ec05742f985fa08dc17c45d78f0a1f842ba87e28b8713bc20e45bb84c202ca174c2f105d20932289c2630a2508ce0ec82330b7617942e145bd89ee154e133851286df103c25687dc86d30da4263836e858f130c2688366835313cc163855303b217cc2eb85bc8347068c11c81a89657099c28846c996561b22597c2690a252cb6134851096571b14361c3890d852ca6273850a964f027c1e182db070213442b34b25835a0182591c07300ea013c026809f05ae099439b4b21881e11f258fc25905ed2c760bc803e9637075c036406180ae018258cc4e50a1d01b602c806c962f066c02744a1894211f258ac18d009d2c4e012806c8fbf0654027473789f605941264735826e051c009444984c202c2222c4450fbe114c39a4445888a112439b4b11888a1eba0c3c199030e0932587c035061504fe09a813f0025) (ReplayFast.packedGroup 6 0xcf463f4cef99d623a44948c43124e33b62578b7099d733ac676879912cd0b4616881ea99db33ac47b83ed188631b44b04ceb896a2dc44734ce98222079c2f84ba3821a2e8c0624ce587363392673c4710651339606783a499c7079c088807882b3060c0ac4ce18102031266fc0dd025105c6219817099bb0bb464f41af882606bc23e4c498b9231246204cdb81e60ec2633c027002a319a66cc02700660c6a66bc1df00ee0b3410749b781a2036c07489b699ab0544276821297bf00245ef4cd393fa2a246538a8699a3086410e8156868f280450383471365308e0178c2294b3295c6538a58999f0434666c079001a03125dbc031176d332e0ef8076999313ec27e80330615119607480e714350d6619e84a906b1065e0748a34830b13ec18540479882077c2e48c81004e066c0cb8185008e0c241838465013e1cda0c2c197033631040ef81db0b9232040138b5f094232dc18584fb05fa0612663c315009d33160c58cb8984b009c6124a9387ce0f745494cc3843e086c0614cc1821a01ca65fc191009531761ee8c5c997b140c1c94cbb863e0c2265cc22902a132de27e809f0499327e15b80bb057d30ce27d8c32977f10c45da4b17867a0d4a1c7c20d041e069612f81a4850f0ba41054185804e0614023838e81c3038402f405b80b62efa083cb39020d09f6143827c84a70c4c58b411984a604625a6c4bb18790d161a28b4c842f06cc10b4c7384a6327a625c01718e52cc61a28c4a965f13f459844e789ce2cba65ac6a30ce2161c352422d845a054258ac02d061e2c52659c09302350fae19f83ea9963065402945c18b82124a64dc017193532be2578354995b00540334cab804600f2654c33d094a0d5a653c0df18012c5600b8b14994b0cfc6224ca387da31b2613c3690c39305619d83d106a51c9e19d8726982702bc30240c98192304a5e8c0c917a13046190835297c7029406f8c10943b0cf44dac49f06a917160ea8c2683f7008c1a0403f80da00fc0fd8354858b0cfc61541ef858a145c0f785c509e5046664f811918290d061a08be2820f133459682cf0575035e4da81071439035606a80d69943095c278411d813e047264fc4e1042932762818960993706340a94c9985a2125a64bc2d91875324e2748c92992b12ec1aa4c9384ba14325f2c34517c917be131859f0bdd32461b48680991f099412642ab85560be2646c017045206440a74c8b87be0d5a644c0330025321e1148193029d14d629a84da990b029c0924c83805a013a640c1e316f131fe1f6835098fb1344261836a98f7078c6204c79800e019a5c9c007172531de012842898eb0c3c016830884670b0411945dd80661772639c1810256053a638c18d042531be20d841709b531b625d835a8ba30d142e84c6b867a0d525f2c02517ca01b2634c15302a204b411584da816f0e6c06780b698cf15445b443eb87d60d4a2e8c0250ba201ac1b88c50963b007458e417982f20102632c0c700bd0db6262836c98c710642434c6186f202141b24c598a7e121a5f6c2eb0316084a01ac03517d92fae08680c4974b024c1e3435987d60d624c1c01d00a910b619f842c930300cc18342f784c20bda483c00717e51e6619e879789560d523a7c33f0e891d2e0618beb017d1d2619c874587da0d4a39dc01102a91c9e1ee83528daf029c3024661868a174232cc0e7036a018a14bc2971302103c4c142978822104c4d64293870213d2147c6590cd609e4330428785260a5c143875885070a3c13e86d704f21b6a13ec28f04fa0a0c39d472398b21c9c22587228e831d343a584510e9d1ce619d8c468db310c424a81e900660e04185428f8db21ce414787408a7714ec5d2473f8f2e1d2439f82790e891e5e3cb8741050a1cea3cbc27f05221ce2361c0950122004a360c33f0d851ae604d8012871f0264009438b920e104c4b04389871e0e2c35d83890d810e2e1c6838b0f3d0e3e3cb86b9071e1e623b5c29b05061daa62fc3d718bb0cec1ac4c1589c230522f1c5b30bd917562f185d498b7138c298470f889e1c3a62cc457089a1eb262bc33f131d1ede27d84f909251ed600e803e8d93039c02f44f58d9213d43db838b0f7d13d627a838d0f6931565d880508e431c8462a87a708aa1eba62ac45308ae1ea2390c7250e4e11443904c53896a0d5a628c0ff078d313e1ca83d1074931361cd80cf171d312e012830298930b5c0f54bc987362f22623c3d706a50c060118300988b0f7c1a94b8181922e02621c311005a1772620c03300e90c8e590832306a930fe25a8504987b0cfc1aa4c3b8a32159a1e9c39507a530e619e84a506a930de1f98bca986b0e6c1d24c3389ee11aa618c18f185f070c1094c2d81a2017a615c3e706a530a612d80b0800704cc001803e984f05cc1064c25976e308e0878072984300941a2806a983f2da416b8b78983b04445b44c1b83ae01ba250c02d094130662928c1787d20eaa60ac25309e1304e03f8b869823022c000803c97a301fc5e842d58a3a0b542884c0f821a2da22e7c5cf0a612e3601184288aa32e3402644a1860e1544184439d813e0e120cec471094106260c4819c868f0e741a38328976f01cc5db8074981b038c02f4c0b83ca079c1264c09804e2eea603c10f022209325dbc2d7176d301600b80271629300e1b18b7698030f545e74bff8aae)) (q (ReplayFast.packedGroup 6 0x6e45ab89e6812306ac44e8cd31a22342c5ab847308862c540c6801713f625d44138829004a10a45038bed041a084c0ee81e105de09345d88bc114120244256850316520dbc3e28b6b0b8534465ab8cd313fa33d44ba4cd3835622746698d1116ae280c0c680170626094c5f68053005202c2688c89d0372334c52781ab08e60c4c0cd821305d60bbc688867908ee19f2688cb190809334e5ab8d0b140622740c681ab12ea27f461e8cd3093e28245038d091886075458989fa9a072f6452b4cfb97b2221a44ecb5711392e361f48a54913b015c43f434781fe22720d2c1870419015e5ab8cfb1a22069403081ab0376015c68a8075006200bc413882913f22fb466b824c80af06ec0d58057171a0d1c62089fa868f11c424481db104e20a44fc89fb0b922fb45d68c07068d069667d8d11081e110c23980b500c206ac34b849b1a0601d4107820d00620692681c1e31a0534465ab8d109a2b078c5034d1385d60842683c2e9042133ee67d80609577086455d4cfb96ae06ec0d58d071a22280c0c78cd7041a084c0f181db1052209c4fc8a0717da0bbc1268a091846127467d8a009a23260c4ba4d0f96ae21fa5dcc03302fe10e45dc4d0d83c630e45034d0b96ae341a0b8c03102e13426177820a9a0f2ecc4f34b9d8a9a2e742bd85810d2134160c68017198d33f60c7821295ef15b467e84ad15ed340e0dc8a529a03104c23f4cff8826103c5274cfd8936127457c4cfb8a9e133434f4cf7806a0dfc1854cf5895e30f223dc471093a11ea073c0e714e133c627c849899bf00b40254cdb8542030a669c4b3187932ae27b84f90b5d320e28d85eb0b59319e1888c82880b1014275846e96db2f64543442383c2156424c440588de11b42028422908b332442240cd819a2db45ab89f69893150466d4b6d819a2d8455980cc964311c424d8b2085cb0b940944b6b825a004a2efc16d087d13ce2ef84f2891b0cf42464abb84b20932559cb5714091f7e00b87de944f00cc1848c4102da312250cc49108d51236238848c93a7127c4e94a11867a31121cdc39b01a60e9244fc4d116ee0f2a44ec3710795220619d84b507ae0d42418c4b316d50c0616582f483131ce44ad40cd83120c044408830811303340528223011122064fe889506662f8c543400382ea000a41dc2df014e337a418c3011221119e16784cc86030624418883b0602119c19e8a6a88cf20ec44f83010e8a26d450b430190760c0423387391421119e41d8301144e27dc55d87448603220444f883b18ce119c505833906020dc419c850506a612cc1e68bcb1431119e5b6889d0e8a0ce45598b6f021a119a5b6c4b316d9319e51389f68047008c02a489d97c602946558aaa864712bc19148819076220444e8a2780660ef4513489d907622744404ac786e211a244ec7491139227e41d8a15113e2b1c60ec33d0e89227e41d889f142a02ac1f68ba715622e660198a2706e20e42513c307061610c418f49e588720c2a41dc9e510760ccc25a835b07be27fa4f2c83b140927460548390907720ec05283ed16e2015448c8c6d097a00040468393008205d408c44598616109c22c491981ba22de02a8001170d20ee41d887e907f0f7c1ad483b99d620ec3cc88b89077328c45b874506722294019843106162dc41b8834f08d120de218830a8a3f157428f4831921a239c6758918877b0dc41f684688313062441d8189106220fc6648abf067220da0c4c189077a27444eac33319a527464fe8c0f019227124e1c94507b60dd61ba8469814e0e421dec9110313270c4f283bd03122da407f8469014633c408689d088d30ccc5b480ff18ce0054013804b009a11a44ea83f906662da407f8cf106d204244f8c38509e927566078cf093a328044fd83d719ed04ce2098132939b104c20789f08c132f244d9418999d606241998a67194e29920c4c9cd096606246758c23181e02c4304826904c227542ab85ab144e14841f680c913a2295606f83aa93ab03244ea4a278aae0fcc2d749cd99d6273455d8333144d273667589cc93a7104c4e949cd981e0fb4233868b86720d42304cb79184630745cc4467819227320c4cceb002a009c025804d062a2f34233846919ea06245b4809f14aa104c34c868b071a182252ac72714a906260138015009a012c18a8015004e307c5af818899eb00540138b5f19e933e6040801299eb3074611818899df086410e815495770ce419d8aac944f0d4462e83e715750ef64f289c319de289c19c8cf5147a0f5c1ba8333146e0e541de80ff16d133de1ba839099eb303c5b489b901fe0ccc5e48a3699df270c3a28339150131fe2528c5c98cf0c546334c3f848e08e405849e593ca23dc4e1874912792c260c88181049927964e189e5158b247c19c874511d12b0e049824c93cb30fc4f24abf896a0d524f2c9c319d623b24e9c47108f905de0bb8458938731fc5b489e51386285406489d3021a2b146538333157d270e4f28c6706222b0c60789f70192270a561cac3142628442578c5e95872c242578ac3194e0ccc55e4b0998be299a4f2cc67062233bc5848c0f140a2dc425d80c913c92c266778c6706222c245208a3d19e712ec62f4b098e4e328c5844cef99de303c5b480ff19d633c64d98bc9066627fa677c4b519d6317c5004ceb896a2dc263fcceb125223a4677892b093e) (ReplayFast.packedGroup 6 0x29430240ad905e0d3411e8241076603c408b8b110b9202b4081882306862082056c5c90f7e011c11a8241015a02942fc47bf808e1fcc1a187ec81e320bc0788c150f7d03c6023821b043e330c06280c701e203fc1ee805f0fce029409247bf905e011c3f783dd07660d3411a8241014a02b43ddc3f90c0d1ca610e821f17851bee0788cc28c071bec14286ea8b5f03cc661455b814a181a2a6c1c7031e106463182b102a105fe0198cc902fe062c603807289d716c42d685090ab60932247c0af063e180a02bca1d008e015c5ab886080af2444023805688f714945c6440789da082a1bac10d00f10d0e1a18047112a2e9c1a189fc86b304341e3434380460d0c3a282fd808e21fa0efc10d017d076e292847a837714bc1d541b58a5e295207bc3690c09011e07b81db008d03de1ba80f71902294a07bc0f7065e13aa07bc375036a03dc0ed89eb037603244de41bb981e0ccc52c40f7836a0dd40dd80f703be076e5b481c103b5077e01381df1982279c4e180c9137d077e24f833d104903de0da81bb002a0dd40ef802719020d6400c8c05181206340e0833316d2307c17e8cc1080e03da17ec093018e20b408b80b900260bf41b48b4b07f22a4c13487bb0f7e1ca42278aa286b3077c52841bb8fee127c0dd819b002a009c025833d06ea20946118b79016207541348261093e0cf41ac848f06a215341e683ed0b5e27d2412c35118be0fb44f741bb8336005401381bb00951fde0cd8015004e012c1ba81df104a308c66080b104c21fdc0e082128fef27cc06489c0837707040dd4375808e0cbc3fb8c81151e0dd441487f7004e32045bc8d15138e330406489c8938f281c5528a9f095e31721bac7f719022a3c023819b002a319c3fb8c8116f2345454183ed01920dd44e48c0f153d20a63fb81df19022a9a3fbc047065e011c00a88290fee28745b480ff15162c840d581b700ce29c419980ef150e2f244e2482d947a313c51b47f79052077c546804703be0cf43fb8c0f06662a8c252835115262812414c047002a009c0cd804b014620a44e389fd105a303c4ea49c7808e066c00a80270096274c0d581bb83762da2414c1df151a009c0ef882919821fda414c047104b00540cd8c6703be0ccc54e8a0515022a4c1ba47f7938e032450240479902011c48d84eb836a011c2758825122913ae19584ea836b011c01387f7198206d23fbc0471052244402387f69053011c50488ef128a20a41ed89169413011c0ef891507ae317c504849f0622260456388f694130f5c62f849f11ee0dd449e491786222b1c4c047f7922a2e0448b47f58fee1fd412647ff8ffe1ff412649c387da32a24dcc3f106a1234e26980fd017d077e19681de904b303c0da44eb91ce329c48941df83be0cd40238027190201cc08684eb122e239c48d891118fe2452275c335008e209418884ea905320a447744eb91ce244448a84eb121d20a64e1893489d70fb41ba41df808e0cd40dac8d30192239a023c047036a02440ef44ad857e327c07a41df96d203fc5028a95194e2f244e38c0f1539011e196804683b730240c681bb8126112410941b58656011e3da8b57008e01840d58b79031a26e400b84ad1812077c0ed8ab3036a0c5466485c901262fb412641b5835606344dc80171812076c41483150b92024c0dd40479566011c03081b50356084c1758a090766209c2754a0980c206d44fe8d1107fe0cc45048c90808f011c6864d11838e09d2686c19b06292ace5ab8ab316f227f46868a0297030f5c6544ab381222acc412c19b004e014c4128072905b2e044e244d3818a02fc14f82a30425132e26584d2904b024c058826104d2084c241846e8f5f024c2244725904a038c41647238e461ebc3d5844f0e49108626a8420997b0f8465e4d0b8a060fbc1c947b580be036c3da4cdb86d21a0a66ac15117be336a2f4c18b02fe093205bc1010bd202da514c29f018927e61f5805f01b6280a44ec02d061e0c1a1f5c3eb065a22744fc8a2899a71efc2c187bc94532f646698b571451334e19f8745198b2f644ff49f986620faa0dac9f9036a279a522cbd912f5288605486b69373063c20c8cd518c5227602f80db12e91b2611c8cc48a9703b402f43eb99a60fac030819b0356084c189805305ba0d7c1e680a301222f642a580db0251152e1958a3687d7018404883eb16ae28b21f5c89d01220cfc5ec854b07d61d1451b454b81222d5c3648a2087d7334c02f819b113a06ac06d809101a226e419f8c4707d60d4c51e8a45079a342462482ef03aa14ec037854b18a1334e0488cd319fb2d5c4444cd393062272662c23703e50f4e076852907a5323618b846e984b1e742c5876e9843024453a4b6b86220c1a504c9ff07ca28223dac091140904860908bbc8b8b00743da833f0b8a01b244ec09113151f160828c2085ef09a405841bb895a083410982cb05d20bda048c09100c206ec5ab89f88b870b3c24b44eb90523094500442987ea0d7a1b7c4fb09ee11b2048c09100c109d617782128123227423981ab01220dbc6028c0908522de45b4831304e910a644e809108e606ac1b78429180a101e18a8c090b92310413ac09303be02c4646822905d63314203841d098613ac64f8275056d12b610c821d029d10a644e81ab01220dbc5ab8429190227f45038359141110a61778cfc86df))) (q (q (ReplayFast.packedGroup 6 0x180c13c82910de1087e1b48364810b1d2c10f808518dd1ff625b8a6c88cb119406e87fc904305b459584928b47168c3d2481f8c5e19e422b867a903b27e44c946118c22297a40dc243087a1702236c19b08d910fe21f88198ac2125a0b7c02d02de10f2232c4650ffa03ac4784817941e0f7c506480d81be248a3ffc191002e014c005825b029d1ff63fe80db01be24c23fec46511d51fde0148cf8812f098416587a1049a025c1e545cd859a0b2c03b45b38b661732104c25f04120bd23fac25f04120bca173c2c105cd0a9e12c82a705e51fce01a830a8fe3034446e407997ea01e23cec259054e0bd20b6c49302da125a3cdc79d0e3e11343cd47d182d2004a3e7c7cf0fa2161c3be47ef8fd201823f6c243046e069a08dc2cd02350e8e60883a2833b06cc0ce403f803a0cfc01f47e983661fa450247eb86f20c2a3f4c33119891f9e1f481168fcb00745e947dd806e10e418447db802e065463346c38d8602c2098c2ef0b5500ee054808f026200ea3ecc3a1136e017a3d6c31f13011eae29b84da8f530fe45be840086af12bc1ab462180ea00bc1068cd70bd118463088621040a18623d3c59718751e96131850a8f430b5c561421589c60a4410a46b985622cd2274c4e917b908be274825d045d028605086b88e5f005438bc19b18cd1c4619f833d119d1c3e228867a8bcf018c41c882f0e1e1c5c38883350bcd1c5e19687b48e230cb440b470f905e11cc38787b50ff91c3e19786628e1b03ac1d2470b81d22f1210dc21b043e2faa1c4c31d07111b560198cba8bcf0cbc3d045b58b6a179c650466380c620e232dc65b04f2198a346c3c305b6027c2b384d1070d034606880db136506b64898a65035a2932316c2cf0acd18ae167859f05f517964db85e48c5306cc5324447925a149449443bb802e0eea1ebc0df166d0eee0c0862a849309245db43b981a603444ab4227844e111a1dbc3d716b90ed61dd83b70c5a0ed431443b7876e0ee4346416b859605ac55d46d3806e2792368c4c911ea251c39389588d13011c26488ca8c5704ac0a943bb8d2a1a241dd862a8ae31064237428385061b442c485710e191b4638b858f0e15112e36a870f0da2112c369470f88ae1c3a36ac6d50e261134388472d859613ec0b68aba844f089c3d684510f55111e3d487a508961e9a222c447088a1f7439687da82c703940db852f0e5d057e0b1815e8faf0f9c0718b588f97314403547778b8230ea399c1050eed01360138baf009a013c1f48095191d057e0af801289bf137c22884f0870b1724039802f070917862e785e08e6327343e58a408e5f340419383a68e5b113439844478e5a1f5c39784470e651f5e22a844f0fb117562ea84f08e5b115c22584510e591f2e207841113e5035e06b8978816f0cfc05b4579820a15e23acc1e700f117562ea84be85130a6414487588ebf09ec14a828d0ebd05c60c181708f9312cc57b44a1837e2fb2081c103094104b620b812c8f67070c631409b8136300a3d0c06310991e466778c688f1730943d0403b97fa00ea3c1c0a707251dee19f8c46886f0fd4539440b9396011c4b7412d825a10dc20541a596a200bc0f18cd703491de62e081e886db13541b647778696306a394c7290eee1dec2c587ca8eef15c42bf87788e531f1c3bb85750f911c961b4867288eb191c32584750c891c565bb84d508791bee1b480b507161e42375c009001a013a005c00f0016013a32ec3e903d5175e2bd85910f6515be65a86eb0bae19742b746eb8aee15fc2b887888cbb16442bd85870fc90c06103825f06010e2e1c5840f082224222bcc3db1909136607e80c0881303bc46b42d1998204345d1803105a201da0b4c169081210f2264c04713f10d9e26c84c906cd0a0e38a87130af21c1a13ec28304fa1974370827b0dc5197614682810dd515f632e857d0efe15fc3eb457d8afa16543c5465d8b22163c2bb8782812b024c04a80728bf32bcc340456f8ade19ba2d7cb9d0d290fa603a82d700e5065e1f4819711e90fa606f80db12a10b9600b8bf300a10ad61f482e4847b070c0c7841902a10876287846a8207087410f8c888197011c06640ad8cbe195413c866480c7040c11f823d046a09043ff80ad00c62d8441e40638bf2197437d8827015a07d40318b250e4a031c06585af056a072c40e47258bf2197437d8725015917e611e82350482040c2fc472583ea018c59280c70e4a072c15a465d815a209c41982df03ea1ca411e823505e6121432e4729815a1bec41381f5047a08d4179883305be18f237dc103015a1ca437d81b110651ca6081823f047a08d412087290ffd1efe1f38b0118551ca605681f50356319415a42bd839610644eb410382061ca400a8827106a0af440d802716bd0af619c80250436087c03587bf0fcd0ad611e82350436086415a82bd0a7e0bea081c3350fd602b40fa834d019a040c413465d84360864329c6530cba0a1433747e780d6040440f47bf81fe0312394c0150e511bee11e8235048217e611f87fe815b02b4413874f1035040e5f4881a815b209c08180ad105e17e40238b5710122f8c3f345f98bf2090411a834d047e08f410d8331107a015c048881903c6333c06487f48bf32d5c4064103905e02b4023821b02062e8c3f88be30df62142081c047046a090405980c9099213641b587e901e3) (ReplayFast.packedGroup 6 0x183c14c80d714e604142df430589260c141e54615802e337a144c6330e7e0a243b082810ecd16fe4cd8bd91185156e0e1841b028a16fc109429982ea070c309855b0c2a0a6414086230a36185a319c2dd0ebe1cfa30dc63f0caa0a64140867d0a36197a2e7c46501fa0c7c30d455b83c2125c167820e8a031c6438e828d0e3505d619a8174896f0c5c056444f8bd6326413943ab973e2e121c0c779048e0e0436941ad8ffa279c55e41a385b630ea0bac175149605d40d18a828037006c18541a382ea24440d181ad02ea22520d1c1a302ea2a8a0d1c17518f60eac58e898482eb0cc40d68175111a05d4526817517b2068c4c188bc834730540ba8bd9084223fc63d88fd120a068c21884930aae20fc25e890a834723f454f8a4e82eb06b40d18175112d0eae63d89f882eb05d40d183ab089e2c74592806913f22af459181d50d81113e1d581750346113c5928a64889f31ec4c341a397b205d20cfc3c3061505d64898c1507be0eac25b8501089e06b43d68033033e05d449288e91982173a0cfc1ad0b922ebc019819f0c5e18cc18f83f908620f04249419f835a068c0cf82650862124c18583c311e60fe42ad47ad83c62efc24b85f112b20f0c3d64501889e05e405588e6896f329445f444f835a216a1d5c3ab084229f21d5cbd9133906b619a8331075612dc0d68b25089d12de0d687e7096d0eae0d684730842140441689011886251c4a180df18020eaa416c1ad13f91f9e0238a628a03108453d81ad866a0cc428084b7008e1f9c4268c0d03591f9e48187bf11c9140619a85008ef71f9c03945cf989a2352280c4b7008e0cc428085cf0fae06b22e7c3310f7e244a280c4b70662011c4168b2511cd12de1988335096e14045b689428a031dec25b8abb1886140460689468a031dec25b80df0a02017c48045018b9e0ecc3bd842108e60eae5c7839707320f8c1d580a712f214022e7c77b01be017c3bd84b713d914061f18b8708d21e0c03e83770a0614042e785ca93db30044a2477b93fa12de19a8331096e1dec4f687d7130d27b63bd84b70f7e23223bdc975096f1d3c25b4659879217ac26c44b7867e2aec621877b0cb2329451a8c95141e0d5425b8a3b06a60bbc29f8557079a16b232ccca513da286c32c88f0955b1c9c5564af780c224ea561c061123d20a617c83ff10512aee2108a7b06620cd421082fd118a2f6453e48c58e9e2312559c061125d2a8e5928a62953f12ec41f4a9d8da609322fcc3f706d217e23fec4bb0ff92a4e4628ca5126d2a0e2108a7a933b1084487433b86760cfc4ce416b831a005c0b58d049503125424b81690ab2027439b4a59813a0932529cc3511bd06865d880830025057e0af81a093eb072c65c4421866a1082463c3f906d21be6579878e88430bfc21088c711de2f9437c48c786620bfc5b646f9918e011c5d3886089df163c37c442194a627d21b5c4ef08420daa529ca5316ae1fba4fac2ff13e9294e17f8a628a97152c53845998b3230ea3bcc7790929294605380df05692916653895a8c730a9c17982630c6f05540b484448c6b18dc31a84510c7128de07e8465184d282619a88be8487090c59585c093eb0cd448849ef8e4e22d24f3c4bd1609197632e807493cb0c7433c49d7839631624eac73910c91cee004873a93a721ac02388ce939b017c06d82fc87e30fc44d4475985b61d620d6c1ad00c126e625989b89397109c24949c78f7e0bf24cac0cd13291d261f382fc85ff0bfc3a449c3819a21c24b6c2f905c61992414c2e30de905ae007802902d6053a1f8c04711650e4e08c839287bb0fc41ee895e901f03244b642e3901e29b41718a5e86df12d441442f785ee0dba4b6c0cb12d927060e280ef195926fe50e8a969327078c27d49798446023a3a4c74905f9203e16f8ba885fb0bf44fd44c98aae0fe217ec4c905fa024426482fd00c21c8e0d989f689930bf440784c90f69141651480be89930cc417e880f0e46011c2648be51489132617e880f0e46132428284a512591c8e391833119f5203e50282fd0662203a4b7c1cb18c5203e5ec880e92631fbc4fb492d97b228e217ec2fd11cd23ae19887b490a303545d5484d97b227b21e3c401078d0bf619982fd194a27fa41ec557068d0bf617e89748ef71dec19f8c1516ba0d4a17ec72305fa0d3419a80cc8333066468947778eee124a3bdc77b146513ee27d8cf0834b1edc0d24839995e23d241ac557104120ce6038078880f3114478418f838608f43d9818f03c6101a417c1c103c61882416c8e917b2283a407c7ef141d1c8e01189fa8d2f0f7c58045e3868627ea22dc16508b62caa2f0cacf079e2b421d8cc7d076116d634b84550d3514c63908b2b0e450856148821489e3329c40744e382c2125226ec23b1711113e6818900842b138c10a85e30a610b9e0fe82e684af137412a85e109e105f628c84e517a9057612b815d089e16d40be4829893e24aa315ca6303ae2612220c23b048e069a08dc09302350a56120844085130a5414441e584c618aa0b8c1e502e1168e27285a289d732ac2754441847633da1b7c36f0881209e06f8b868f7f037c3df4825854617aa2a2c4e50a3215122e1c2a9163d094616585c2842b094410a447d96c229b20a4c47119fe11f209cc1390292004a411c23b16891d2e0168b6a8de3236c06989428c07)) (q (ReplayFast.packedGroup 6 0x23620d8c1b114dd05be0ba8305002e004c0b7838709f20f1618a804c870f004c410416f860a04b40b74381802e091c11c8181189630a45e0416f802605d420b801702de0e040c08cc686c70c541b1438196561de21b1c01718aa014412c8b90836306c4530416f805605bc3bc429980be0a6449c8c4f126d06c60d8890e81430d8c050437d92762f6456b430586620c121b2cad515c22b7c6798a6c860b004c18e88c685db2b4c1f28ad685d72b545708a6d169a269215bc93b15ae2b6c1e98aca853b2b645ec8940852b2b2c5388a7319e6297a149c4e3156509b64cc8a71194a2b2210ac67d0caa19fc33285150aea0852115cad315ae305456d421f8cfa19ec33c858315aa2b8425d8a6c825b004c0ba84210386121c19887b7082e106c4108b2d0456005c0c683fd15e604b410f826b82d612540b4843d02de053c123831518522fba0b5c1750386004c0b5421f8c1e2b5456c8c1515bd04b659987a5025a087a115c1750386004c24388210486159c198831907ee0b1c37c42298c3600da10fc2b7006d02860508386843b27e449d412d96661e94144403794e22b2460a8a72802705d400980370cc610c424985190b821edc20c812d043a0a542ab815908d62f8427289070fd6136a10ec4310b82124c3db8419164604b461d85990f4e166c50c8441032605641be87f2806f004c0ba833512de0cc401b8063100a152c4244037802605d420c83310862124c4b785eb0f6617043db8335006e0a542ab815908d62f842f7873b120e0c2c59380c503ff138c06a80fb0c2100de00981750832318c218849312de17ac3d985c10f6e04b410e8555043e1de40c180370da611ac59785ef0b6a138c0ff421f886200cc0b8830b165e04fc23585090a0e09341be84da843b10c42e0856709a2130c1c084310b8200cc0b8830b0db22cbc11d813f043907fe538873914e506b61ee88f307b223ea009c3310025045612881e8802705d434d8635002e00b40c2801313ae07fc0d68617043e063408a421f839605445ef84ed053a0da428f8bf90f2106b60ba89d70802005c0e58cd1005a061409681ad0ac208a410f84db06f20f1210fc1cb0456150c15b82d3079106b60ba89d7080206b40c88017039633441dd802d030a04b412684870a8614dc10f84da835b05d400b802d13ea06b2114c53704da147a0ffc17500261a6c4eb85f8823b19a434885910d1d046e16b811d06c9045612882fa812f13441638292802705d420d8635005a061400b869b09022d7c00981150f5210042ab816d02361434264825105de025c3358305180e2d0208dc635022a05d434d8481002e100420d82ed084a132208ac635002612040ba841b0d36046c286811504a207fc5ad82fa83ff18d40098175023606340ff421f86fe020c10f411582ea120419a841b039604b40ff8145022907fe0168017035b012c058837f1749046e0ba869b0c6a004c00b802d09020cd420d81cb025a06441148b97022b0afc15b8369095a03d41e48c6104d5004e1fc8175083606b431a850d03fe094400b802d16be12040c2811505f616a400985550ab504560ba869b0c6a06b40ff82ef15e6011c00b833506d2045408d86c300221a7405f85e50e0504560ba81150c6906b60ff869b05d6098c1768af307fa120419a8369094206b43de44a186d2334c3e041ff82ea18d400b802d16be120420d8185094214340ff83f70b56004c2aa85590ab70da4008812b18de2fc412641ff82ea1a6c31a802d09020cd40e581ff028a1cd415b82bf017a03d20ffc1750836128434d850d090216c4579860f066a072c3508a6d03fe06b60d6855a8d4305d434d81cb042512861fc81750c6a120400b841b094210942d841ff8efa1d4c0ff872a894305d4250869b0396120411482b7046e0cd459681e9095a1722250c69b094205d2336c7b7090e150c3d5461f85ae15841e544cb8996187c2c585910d41187e33685830cdd185e12f89f4829b16542c7866c827708a409d814d14b116262c4861689df179430f41ad94da06b425d87bf14850ee61dc84ef0e26164c37b44ef8b2a13ba1dcc7090e0e164437a40358b5e29b41dc86cf0e0e080436e40138aaa156463780350026020c1b18a9c8d47324c2d543b987721fc45ec88e28d3f19a4347857f0d291a7651480f48d370cd451b428d851a1dc213cc7470e7a09e43a14425883e00b4212804a8d330edc538466b805a061400b8051060e04dc0508b088cb7005c1798b7b197d13262d884c90b5516fe2f581e88af71fb412f81a684b7005c0c8825b009514762df851d0b2215fc351451d8d3615ec34f44cb8d3a1a6c2c3866a84df113c28e826f02da132a329c4dd0891194633c870f0ced18d61b4831f0ce518ce2d685b10ab22e0a301c6f70dde09e4373428b8c061dac3ad828b0ec9185e2c785950f1118562f58c9904e1183e3e7860f0faa16443c0460f8b1616242c1877e8c071c0437682850dc913f630186e10dd209fc371418589fa06122dfc66b0cda15dc33845b58272121a22bc6350b6a115c2298698823b32dc08e83c302d907a60b681e9092d0a36146827b0eb9138e329865b04fe0a4432844418b6215545eb41a78882138c0d342d785b60b5c24b44e38e6e138a2adc94d17b22baa14cc05f1286251460088ee822b063430a40d7822a03e406a81750ab6) (q (ReplayFast.packedGroup 6 0x19ec240867702ae15ec317415788aa2b4c557899f097a30f20a7c12d0842004c028804d02ea070c12887b70512005c0c6816b0b8612540b4814e82a7060412f815303960c0410482cf051612620a9c1570552094417a412d866a0cc412182030842004c028804d02ea0a3400b812d004e0a546718a7f02a6308c5848845100230344154153888a05a4242815285172cf426284cf0a8d04b60098315040605d4009828b08420144026812d16761f8c11b89f502fa07a2146c28b040610840098051051a0132096c12d0cc90a5659987e304950a3618c866504561f8c096c67b0cf21944096428b84061084009817503860a2c023818d193605440b48b33088a0872145c2430f6e05d40e184210026014414481e3176a084c0b2843f031620ca144c01302ea080c0e18319084208741448051009a1f8c328428982a22ccc3904243866a0cc412142798f3e175c3b74243848610840098051009a0fdc3f1829d04d72bcc08e415782ae05a43bc4243840610840098051009a05d4121826b04f20a140b68493087a131426783310a8d0a1661d82db05030b6403b4279866a072c198853702a20a741fe86b919aa17941dc426b82ea10840098051009a2ccc125c48502a1090e0ba8203066a0854210801300a20134115821f0356090c22b8af68487005c5998b3b120e09a4025421f802e2f7c5c983bb0fa21de210acc2f02e9080e210801300a2120402641378cfe04dc2d741cd8a3a050653c8a6d1742250209bc57d0b021dc2096c59115c1035e13c8501051a11343b482810ec501460318840809b004c0ba8421009a014406b855704a220840b68493066a0cc44eb8141090e05a421e81ab099e09cc3fa82a702aa03f400b831d05162aca06bc0d700a201340ba8137028204b40138ce302df0be40a5c61705f504b60ba801300a2035c00b813702820944243879d03960824096413782ea035c028804d0026208424184f90ac21574637813702960bec1308362829705d402680131042158427c80d70aba31bc09b80510906105c00b826a8283070c24340d786620cd4009831d00a2144c210829d13ca19f42c1867a80a30134009817500a2155c2d685ab104205b424983f319260cd44eb843d098a0c5420f856905ca173a028c175028201343db80d7004e338c0288c2316110146009805102820c540ba84870396070c19880130842052a06bc421002605d40288335090e070c02681410f6e0cc40e580d70ac217ac18a8017029604d458487f702dd052e15b87210295035e0ba84870386004c0b6849303d210f4122861f09aa2dda028c013062a013406b8141004e338c1988175002e004c21087b710420cd42ae829d18de04dc0288c3f0ad6100429882ed0c1d0506009831d0281069e17e8a2482df03ec04280d50dda1c0413f86f282972b845658aaf15ae05bc29487b082830cc40098421066a0a7433c86650b1619f206bc0d70026108427383350662132c14e40d782ea004c21080d7090e070c10140d7890615ac19a80130842087c10e820b03ba14c2042c92f17b22b22026c01302ea108404281ab039a070c0e580d7002e050402682510fea18e457b412d920e1cec0aa87d102561de2026c013062a05d406b812d0f6e005c026412d802604b40d383150295069e11b8559103616ac262850c829710840098175010a070c0e681ab0396050414a87b70662035c00b85bf029604d409e8b090fee03ec06a84fc8297052c0d0c4e909c5052e3908af6828305d400980850386072c06b814b0282108414a81a1062a014c33e865516f60a14164865e83431084009808502ea070c0e58295029604bc23984e30bd60c5410a40d782ea02140e581c3025a004c21080d70fda04f42bd81a7052a099c0d085aa81af05d404281cd0356035c0098319084218bc33c867708a62bda06bc175002602140e581c3039a10840a58295063218bc33e86550536017c06b8b43127508ae18c82038cee1994317867908a6081455741a18bd6138a042c175025a121c3db8013048620842aa8c6f010a080c09bc017032204dc0d08b088407004c18a8175010a1edc24380130486005c02787ff1761035e02f891e810b10840098085025a121c198822b0632208406b859f0af6207a06bc0130632021421086650cf218fc101824a810b05d409687b70026021400b818d01ae0a24178816b092a05a45f3428982ea004c243882101ae17ac042818d066a0cc4210820b092200dc14484e908ca03f4225837c81af05d40968085031a121c0098821066a0cc42108d090922035c0a3c2ef0991035e2ce86d1062a1e6c1db85e0810b05d409687b7090e004c410855504860cd41988421053217ac06b82130b3e0bc40a381e3176a01e45958247022e03f404241478632207c10e40d7802605d40a381370bd2116c04e8ce1176a035a14cc335090e05d4198801308420bbc1098145057e031c14c424b95522ab4505412d866204b204ac02700e60fa400b823b0496025404e813517810ade59983150b7a2ca4172416f897212f4569412d866a04b40ba816f03960be42108013025a0d9418282b715e60ff43078175002e004c27b83c4856f05d40b781cb035604b4009842106ca0adc1c38ac305c20cec29482f90cdd0cee19d8ace870f297c538833b867632520b7c16f090d034e068893701a6) (ReplayFast.packedGroup 6 0x193431d86470c8a095426f82c30a2e13ca042c037009a00d40ba818f0832275c0a14035810600dc026801308420cc40ba818f066a021457981a707fa0a1401a80fd08ca20a201ac195066a10640e5853701ae0af435c8cd5006902160428083009a004c2108331050a0c5c1fb813715090216041804d006e1ddc0ba801308420cc40c7833508ba02140d8817d16e612143a687510afe1d1a042c037010605d420c81cb01f5020e0ba8037009a004c21080510f6e0cc40b88c63010a2e7c04184c90a1202541264083810a020c06985b0810700dc0268085173e05d463181ab12de1054009842100a21edc0b883350a12141c18b8ab3049a00bc06985ad1906155426d8083027202b2069c33107f102160ba804d006e25bc069801308420cc40c78085004e2bcc0d383fd05c61d642b382c70ee502160ba803718c606ac009842106620cd45b983170109034e0ba803718c606ac0098421066a034c2b78b7281a700dc249845d02ea318c009842106620cd40d58b73010b2bcc1fb878a809b00dc069804d04a205d40098085083204542ab811b0bde0bd412f825904c215c448380ec8237155c12884190295034e069804d010a00dc0ba83350832047408d414587c61e0a0a0c58704ad028600480a0825b08fc096413d80b2339a096c247049104ae1ef8b58823b275c29b862d0229034e0428175006e1084009833512de034a076cbcd062d02160268175006e1ecc276823c809b0cc401b81750832021402689d701d9046e210801301a50136042804d01db1084009833501a706c45ba404d806e05d420c804d032a03b423584330842004c19a8c33002e01440e5896f057a14dc4fa879105622f7c1b48cd50236034c08e812d049a2dfc1e680d300be24dc1cd88d8823b2bcc1fb870281db021401b8175083201340ca801717c2241c0aa812b0ef211743ef40d78832072c07d896e810b01340ba81c318e101361988037010a05d40098317083211bc0c980d7009a108419a81b1028a04f4559408581da00dc08e855702da2df406b804d0a1205145a080850b420f22042c33500261084042411d81ae03b401b842100260cd4026811d028205442ae814f09962cd40d885eb096e2aca0a8c49308be147208ec0d702ea00dc026801308320474646814f866a1084009814302fa06ac2f58be10525021627484e30109047606b8335009a108400981cd01da013400981e9046e091430f83830a1d03b619880d70842004c13680ed023a04f60ba8013029e04f425b414f82ea00dc0c184210026035c19a804d03621de4230863e829b2ab455440ed82a203b406b8533089d04760a78175006e10640098c8c81db0544210801301ae09b40a780ed0a3a2cb428c8b35051e05341fb811c82a310840098175006e035c136814f0832318c26580ed0b5617ac271813d1919053e19884210026053c06b817d02a214cc136844f09d212da0a8caf301da0fdc34f414f806e004c210804d01ae0cc4136814f0a1205140d0414f97c22bcc07683f709c62cb434f41458b7e1854122826e828705d401b833500261084631833102fa124c22e81b10c7d035e0ba80370842004c20a841900a2072c4b7833113ae1edc33680d701f600dc009831702ea15c419a842100a20da409681590ac2147414e412d81062fea07dcbe11632064c0a840d782ea00dc20c89d70662108400980d701da0fdc13540ed95aa2b6465289a481af00dc0ba896f0832275c3bb845f006e05d420c81cb13ae0cc44b7833502a22f7c15882a101860ff457984ee809b05d461880378842004c0968051009a14f401b85a30b4a0c5410186510cea2b4c1ef8ad6806f05d4210801300a204b4026853f0406035c299844f066a00dc0d880fb0a7a0c5457b8741027a021407e846501d903ee06b842100260144026812d0a7215a2076c6fd0c06114437f40d7840603b407d80d702ea04b4210801300a2013429f8335006e06c429c8af7004e005c5a7863681f710840098051009a05d401b820302d6035a076c2030842004c028804d025a14fc0ba859701ae005c249816909d2055206bc4210026080c1158037866a05d40e1842100260144026812d0a7214fc01b859b05e2035c24b82070459035e09680370842004c028804d0b36208201bc175038610840098051009a04b4299853f0a7a113c3db8037173e078c5da821302ca062c03c8a81175a03ea01bc12d02ea070c01b84210026014402685390a7e03b42ab849302d2326c18c821d01ae15a432840ed825a05d40e180370842004c028804d0a7e14f42908143031a326c0b4849302fa11140768aca828700dc2108013063208740a2865081f7050c07d827d01090516210801300a20134096853f02ea14cc22781c30a7a168431f865f0cca19d413d8a7314e20f4456440d782a213a43904037825a004c41a81750842004c028804d038604b429f853d0a4205140c6820b03c2077428d803701da0c54595853109d2035a076cad315b624ec56b839507a203b41d34145825a004c10a845b084605d40a283190842014402681c30a7e14f4114412d866a0cc40ba842100260144026812d029e054c240815784a205ba0a9c1c303c61edc310414f825a10840098051009a05d40a78157002e12040a9848102d7121410f41578842004c0a78051009a04b42d1831905d6))))) (q (q (q (ReplayFast.packedGroup 6 0x19f432f847905a619dc126811302763372087cc3716de027c2ab8b6306c1034e1a680cd0242034c0a5408d8042036400f834d007a033417f810f0119052e1a6842d1329048621688c0822b0d34066814b0229043e61b8b6f013e155c1f9810f1892150408982cd0b59043e2ab8b63123e034c55840d9803e0d3401e80cd0272036402f8353021e048450b8a1d1429043e1a6810f132903664958a1d12510236054848e807b0cc4010c01f069a0084066803d141e2fa44c8403d869a0334652808c8043007c1a68013007a2b0419e8020807b007c01e408d8f7e25da01ec34d002628443df8a1680431d14507401f807a0ccc01e833101b2007c04682ff0042036400f808d029e2d5c0c4414f8bce053c393834d00ae0244664895912ba02946578323031e078c0d581ad0be203fc19281790082237c482817302122ee4143414f869a015c04880330e7225741de8836811b0bf40ba8091006628745a8891a80ab1ce4479401f834e0bfc01081a716ae015406c85e7003e05fc66481a7183a02344b3405581b20d342f3801f02fe332409781a70122015c02a808d83c62ee40a7815a80ab0154676896280ab0294221805507da22dc000835b01ba12cc1c9808c82b733a441985f1076601a41a683ed01560c7c4c083bf07861aec38f87550f4609a42dd815b04f206a200fc1a705fe007c010c02116ae24f200fc1a701b2007c5ab8909014a30744b3814f02f22582010c2ff0122243a00fc34d0bce03640d38033199201a404880571236078c0a78ce30be21b541c580b501fe10e4419824f069a0fb405588d1063e063c0938021003e1d5c40988110465069e50281a18122239a0bac7391479036601e8333007a23ac4c188be819f2a540098a96807b033c0ba803d01b20d341fc83b71921036606c89c70b9203fc0198cc101b21efc30440d9866a2a52067c03d019e036463d89c681b331ec09b40cf819e26fc5088c150f7e28fa067c175007a26fc0678409138e172407f8be30c11033e06781cb11ad033e50e89c9143a04ac06780d91445067e18b8724807b05d40cf81a1039200f40d380190397031c09541a7869a004c14b81a6807b271c218803d12e9072665281a0836333fc0d3c0b5063e19da0d0c983130d067e0cf81a114221efc4bf41a1994a067e4c38175137e2a540e485c483070cfc19e89a882eb060c0ba818b869a004c3da4175830605d40c5418f895e0d6a0a7c1e30066053c2f8418b869a060c0098913031e062c0c9c83f194a12bc465418f85fe243c2188ca5117600f61f3801b81560e441b8801b0079062e65288cc8307060c5ec8b5713fd060e4898a1103031efc47c416990a605a4435417d820227220bacc7b01f505c61f982e909d505be02b891a820f1594083853f0575036607280d9136505ae1d0834d07ce205a09cc33f027105a6434805710ad059608685c882b333f4434415781d6037c4414155838e14fc35182be82a7268c00989a082a325f4009897e829f10c40cf8498829b14bc20983a9064e11fa0a5c33918ad050e67a899082730cf44cb413785fe29f208eccf514d1046e25d84b51359045617f8ab1195e2aba087ca1d132d034e10b8060815b14ec29a401d815a1ce400e406d895e01b200ec01d14c501b64938c4306dd007600e873901590076546801d0666043a00ec0ad0e722a3408a80cd130a02b408d8349026e047444a801d16362a3c069806c823b04740564137823622543f28a8a823b0d1453d411b950e046c06680ad130a04745458c4313fa1ccc547411d896227f41ea83f906d21ef208dca7b015a03341a28984822b2204056410f96c22442081c0a9014e222207dc2ff121d03b61ce838481af02bc30340a1892a0b5c2f9401180220282056c0ad14cd03561ef852f074502b65008a8919462a6c5338a89015a03344d5833f01aa00fc45a40d585fe2b746218797161502b654480cd0159034e0ea8b22815b12d461e8988812b12d441f4085802a0c4408140358a9e0f642b687d308ce2ce401a860e8107004c552405181b6037c4aa404d81be2f3a01bc01314d500d62668563046e130c285401382ea004c01b842108320cd4026818f066200d404a808313ae06c4028851b090a2e8c42840518842004c01b81750832014402680350106063c4eb855709262df404a87b718c60eac04284dd0b4e1cb43fa89070ae2196c18b40858aae05c45ca8c230499020e01a8037009a004c210833102ea063c19a80830362069c17c82e308020214056810d0cb102b607c80d5090a1b6a042c083006e05d4009842100a201340c782f9006a02543db833102e20cd4611824d02b202140138c0f04b609c40ff4085834e0c5c4b64083806e013401a80950026108402887b7066205d40b884150832072c3368085010502560f38818810b043c1bd83c681071064126815913e900d601b804d02ea063c20c803504a2020c4eb808505e6097c12c824a810b00dc0ba804d031e106404189d7006a09441988c6305e61fd41538263120e0fe404a83aa810700dc026803502ea063c20c8156806b004c2108083006a00dc02681750832275c5cf8331031e0cd404284850b3206c40d386430c7a1a6416f814c812b286403a40858106121401b817500261084026818f066a106401a89d70362020c299844f0ada122404286490c7a) (ReplayFast.packedGroup 6 0x22c046834d0016004c63683e7152d02361a6800b00260cd447c408b869a000c023800b00260cd44954037803600dc651834d0016004c19988f8806f000c033804700360d3401b800a80cf006c01f834d0016004c4678063866a002a00dcc1d00c6006c63540638006002c19a803f18721a2201fc74f069a002c009803f187a018c033807f8fde285a031c069007e0fac1a6800b0026281c61e84a5140501560748a0e807f002c19a8055187a00fc005833f066a018a033c4ab13ed018e17e8003005a0c441848435085e1d2c1bc837f030a002c031834d002623e425584a911d223ec0338406807f30f40058335069a002c00988f9094a23d2005c03f00060d34065800b131500fe3a78a05001700fc5b0800a807f002c001834d019600fc03f808b0fb60bfc048898e80ff002c03f8003069a032c01f8ced103901fe0058003069a032c01f807f16c225da01fc33f157e000c01f808b00fe1f6c08e408b80162ecc523807f8f6a002a033c2e907e602b40b8403f939a002a01ec1c504e900864e089b2802b06dc075814c801700f43df803f00160d340108015019a000c09b8c4303062afa01fc03d001600843df8a64807b002c1a68021002a033400182fd005a310c1888309084e00fc01e83df12ea0cfc629403d896a25ec01e8a38807f000c17e8c43141e285c09c849f19150056005834d019a008400a87bf0042002c1a680cd002a33ac0a18abc802b27fc04a8a0f02d625dc509833f06ad002e0108067007e005400580030fb6271a005c0150f7e000c1a6800b062a00b45dd80a30032031c06a8003011601fc4d989c1014900560018047019e27fa005c1c1031a00543ff805300161b0a01fc00300ce0054046871700420bf40698749007e058c1628003002a1c5c02381f50072313405b89c113320ce434580df014e2e1c0a28a551372023c002800109c211dc099815d060502de00180150e2e066c02381f5081625c40e28339137209d44b9403f800606d452489c1016e00fa069c003008e033e3a78986816f02dc17f89ba811b008404640a5943e12bc34b8354811b02d467f8cda80db16cc1bb40678042019c00182ff008e0da433983111525019e00180470042064c0018047119233d44a840418a4a2952010c33300420d3406680fb117e0cfc0018355096a01b2010c333004100fe001834d101d00860018021007e310c020806719da1a22033c021000600fc621874f0083000c02388bb067e20e201fc2fd0006011c17f88c48043008450e803f096a2dc4503403f943a29aa01ec1d70919008619980030072008447c874f13a5008600180470e2226d200fc5030289006e25584a51425000e00d80210005006e00d82ff1126007c199803c803f006c01f801f0e9e221a01fcca5003d008625a8c3d003d000e00d80031131007e001834d003e07d400d89c2803f00fc00d802101c2007c0208871038a2d445888007005e019c0778cd7022d010600d808d113500fe00f83330036038400f82ff007e21cc45184090e920e6c43c403f811a006c01080e1003e0bfc01f8c7b10de1efc43a403f914e21dc019840900e60ccc43e80ff17920fc200fc2ff0082006e00f803f00060d3400f81f5019a006c25a8b7112e9006e001834d003e07d4066808d02a2006c39389aa80370d340468003003e07d4066815101560fb400d80af16e2181c25e83f31361006e1a681f5019a26bc17f815302a2269c1f3834d03ea033441f801b0862046a046c0a506662874046800311121efc45840a5814a0cf455f8003011a2262052c2ff011a010601e889280070bfc02080031125010619a834d0026000c44d87990079000e1988003003e0d34009808d01b228e40528b7104020102001c0cf003e0d34009808d01a603644aa8a39039e2dc41a68013097612f45818b070a7e31644b7840d0006297206cc08d019e0d3400983350301034e1a68013011a034c51c89191599034e41f808d188a0d34009834f0f7e0c843868a22819f0cc4046834d08e62f64067408d8f32007a01ec021003e023401e89d50662053c069403d803e216c00f8021011a00f406987d7021d00f601e8863182a219201ec34d002603640898c2b01c60cf401e41138e4e22ba06cc8871422222a046c021003e023419880d90f6a04aa06cc3310226036409d812101220562089c113069a01a40b480911112307445c412b82ae215a046c01f004204ac087808d0f7e036209dc03303c60dd2095c34d00260232089c7b50e2221ac4da886881c3044c19980e0822b088c06e808e81c30bfc010801f069a052c009813b069a052c00981150042007c09580e101b2062c0abc74f10a5038606c80e103c600cc1ba89d4829f02444f7414b85fe007c449801f10fe052c60e88a08297007c0a589d501c221fa0a5c115003e059443f874f10e104560898333022904ee42f8091114904ae610885c822b007c08a8b570243032442a4115803e21fa089c01f112e007c0ab812a821f218c04888b081b30d34009885701a70244444408d912e21fc1f38b17113500f609588b28043224400fc03d003e00845368831069a260c4ca402180420ccc00f834d007a007400f834d007a03342b680210bce0fcc06c848916de30dc2ab8b6501fe027c046810f022a0c7c090814b01a61f7433f8061036209dc2a081ab03de)) (q (ReplayFast.packedGroup 6 0x2c5443f402998ee27ea010c0a900761ab2002c00501522ef4002c029000a008419781b700b60f8c1d0812f03ea0da405780a701be1a9c07e8277037e1ab401b8869037a15341d285b70d8e219c1cc85ed14aa023c2518c5a806f008419781b700b60f8c01480af07420da405386c501be2f1443283f5008221b2014c021000a2c540c68069065e07d42f38489005201b40e18213041a0b2c1148c77100200da014cb15031a005c014406d800a008458a832f01160014010832f011a016c0db812f01be06dc5e283e3014e295423483a5170e023c292839700fa051408c8c7318ee01b2046c00500422c540c68017091200a40028021065e06dc02d83e3162a06d4045405b811a0086005802100ce034c1d08369015e029c19a80df0d4e0f8c0d8805b029e03bc0da820881a73134069820901b327040ae40d3866a08fa04ac3e303690086005833300fd005606f80a707c6295404785250a5e04640a24005802a0cbc03481b7074200fc1f18005002a110c1b4802110b202bc05386c501d2037c23d8bc510da0fd44324021865a066c189805306be01a40db803f07c6110c01080e903360c4c375805306be01a42448413012a33941ca81db036a016405684d316961b240cc40ad91be0fd44714059886e29e2010c069036e0e841b4803f1212037c5e2890507ea242c24e85250f8e2cfc202401580160014221805907420da401080ad01c202bc05380df0d4e03a4115801501de0822056c3e30886066c05680e9082633940ed81b50412270401e8150815b0cd41f181ad00b6055c52a80a5938214bc10440218042038a02cc00b000a029411681ef03e6034c06c83350e5e060c08780c900b202b40a940e981be029c1f183a514aa023c1cc8223028a05040944005800a0cbc034803f036e0f8c1d0800506d203a443380af014e329c362886507ea32f443640e9865a06dc1d080e90202020c49e40e980d206dc1d08369007e0f8c05a838b0f7203a40cb8bc512b211ec1fa896481d30e2c05a83690371001600280e10286038a06cc22d01d100160028335022a008406c89c1047e0822100cc4d02b503661f18ce502b9008619a80d90326005402d80210411045600280a5045a034c0648153022a02b64e08208800b01a401f81b7019e02b463b8113005a044c20883e3040e080465380a701be0e942348827011e0c9c1cc839706e2001403e822506ee0c2c2e584270806176a014c31304a600a4658423f87c606d40d5419d843a193a01ac4890069028627d80a082ab0bbc0aa414987c611a200ec013003904b611c812c8117022c4b0405b869611c402d413d836606aa04ac34b027900fe01f88e707d624c201fc19d007e0cb43da8148807f067404a88e511ea31dc476803f163a215a01fc8f518ea109c04188e9094e00fa11ec38b0d0506e624d87c2833b02540058bd900fd05260a48a4116c2284a0a4c731033a2c9450a81b9029106764f4819d13e508ce1968012845b0ccc0db422b8192053a08ac0a70229050e18f80af0286029c20886b706d61af20a4c49b029106de0db89128453070c0c6820d04260b2c0fa85e7102a00da10fcbe910b506de195800a820331dc4b04059836e104c238834b00b200941a28d010a5a148c194866116620dcc215848b098201c4080839e8057239c1978066805300ac01482f6843b075c4864003800618aa10bc0030de1085600185d481cf000c073420b80062bea104c00314e1081e00188028407000c4a542018006201a0ffc003129107ce001884a83df000c42341e9800628ba0f0c00310c1077600188ee839f000c46d41cd800625320e5c003109d072600184be8383000c57a41b1800622b20d6c00314b506ae0018a8c8353000c57741a780062bf20c9c0031459063e0018ab68317000c55c418980062ad20c2c0031285060e0018ae68303000c572417f80062baa0bcc00315c505de0018a2a82eb000c578417380062ba20b8c00315fd05ae00189dc82d3000c518415d800627120adc00313bd056600189e082af000c4de41538006276a0a8c00313c5053e001887a829b000c4ec414b8006273a0a1c003115504ee0018aec8273000c57c41378006298a099c00314f504ae0018a888243000c548411d8006261208dc003151d045e0018ad08227000c49a410f80062b3a07dc003108503ae0018ad481d3000c45440e380062212070c003111d036600189ea81ab000c52540d38006295a067c003120102de0018920815b000c4a340a5812a27fa051c1ed0c9d02561958066811b0cbc473408b98ee24f2042c0031129020e1878b15065a1bea03fc003150d019e00189fc807f10440bb4037870207ca00dc0031419002e488800380062d5c1a68003011600dc00580131259000e033801b00060fb401f891705fe00dc1a6800b00260cd449f403f869a000c0058473006e00fc0a883ed00360bfc0a98311005a2b1c1834037983a000c03f8047126200da03fcc1d007e25d2031cca712ad00de031806707da0cf401b84ab06a100de001803700ce0fb400d8917000600dc0238ac480cf00dc001801b05fa02144734037801600fc504401b806e006c1a68083001500de00d803700ce022c1a6800b0026000c023807f181a2a5a045c331001501fe1a6800b002601fa033c01b007e0d340058013131900de00d8067006e) (q (ReplayFast.packedGroup 6 0x28c42d406d81a2085a012c06d00490216048847c810704446654081821a2e6a03ec51102220a0203dc039015d01c61b48c1280df0f844e8405b96ae016c01b83330015016e02d808480db04f409b406b999203ea000c00103b101a600088be80c700044ba405b8086004c0654037800200da012c0b7004a07fa021c001023900fe0bb805702e900f60008013006d00ee1868a26806f0474010c07f0086008401b8047033d00de023803707c6029c057803b02ca1eea01dc047006e02bc05383e300660fa466481f50bce016c1b48063041200ec01f83f91846061c01e405b806e0cd407283e30376080201bc5c901fe011c05780e3015218240b2836907f205dc1e786c48043010c010803700a307740b781fe8043016c0288047015e00dc0ee80a707c6037c03481c703c20da4010803f0d4e15340674069808e02bc01980fd0d521a9c1fc82c7021a0dd42fa84d880c70da4362405b809230341018343022501463ec81dd189a073a024c5e303d101160ba8343022d0076055801c8087010c03f403b807610043624043819a00dc19a800a80830a8c5d180f4807f0c7c35b4037981a019a014c5270a5e05fa00fc4c7178d0006014832f006e000400f40378052000401b832d0f6a23da01bc0010341006e3da801a80530004033401f91ce000449840058bca309a001c5e5005100060008335000a007c001832d0001000e0018203181a05ca016c0e700bd007e1988000800b08cc000c01f00020b7c016800503ea029c1b4803701ed00060028001000629da002c02d014e03dc0168005000201a45a4800306d205f4313402981ea309a002c005065e00b405380f70006007c000802d00d207d4014803f00a2309c1b480af0cce193c0fb81f90c8218c415180450092010c2a88ce116a900fe3d7844901021412016c32b000b000400240258366002a00ec3f90c0e0f6c1f1817880030004036801586d2016a000c025003e01b41b4800108860cbc00a8183007e03240d4802d02b500561b48c43065e110c05381f5019200740168153029a0f8c06f8b8f002a2c4c094832703fa06ba016c02d10760824077861d01be01fa016c3cd07c61744020400180da009400f802d065e029c0c183e301be00fc5c78a51170e0e440d48321034e00041b88bff00d500b61b4832f005900de3298666805b00b4053803703020f8c06f82b50292049441e8138806f029c68580a700fe04841f180df0292155c1a38124805b0fe4037802d062a00dc1f1878e805b00b4031406f830200fc09d406d86660092031c40f096204ac05383db020a0d241c8812700de0dc40fc8458804b022c1b480a718262d5c045802506d2002c1898672804b2d5c00f808b00da002c0538369004a25440cb896107c629541d28b8707221494190800106e225941fa87ca804b029c031895307c629441c8802512d101b6038806d148a254a038c951194e2562036c36900c712c4342405980c6257a026cb570225007e00f833316ae002c195801f96ae000c00f804d1256000c197818a809b2d5c00f804d065e04da026c923014e0f8c05b8ca714aa0e444928447004b0dc4036401f96ae000c00f8a97004a0cbc03f402581a6029c1b481850192237402689510106342c49b8957004a0d0403e894e809b061403483130336310c35b835f0dd624dc4698b3105ae32cc1e089ca803f2d5c0698003009a007c553832f07c6000c6268a55014a056200fc01f065e06aa00fc3e3065e313402c8071036a08244e08a55003e0514290815109fe051a038c16b138202541044059865e110c1f180d90412058c00a404d96ae000c02c896700060f8c038804d12b901c610183e314aa14842978525126625ac1fa82ef0b6213fc0a2405996ae01640ff83e314aa1484297852504120734177814509fe132202cc05916ae329c48a405996ae034c02c83e308d20dc444e893d1662051421384ff00e2327403e896880e30c4c236405987660da41f1807101fa037c38183f500b21524382407187660da41f18b57189a01c41eb80f514aa1c0c29280ac80e32d5c0698369011e06340df820d03aa037c5c78b87064201ec000808d00e1023e1f1808f08d229541b8852500da242a047c3e30006029c06f8a55011e051460c852b0442038403e891c81c3110c18982150f25034e10f8be901470cbc042408d81fe234a03ec55707ea0f241af816d17960c3c249809f0e2901b61fa8bca80b314bc292805880830604621810e800b046c001c005065e000c03340058006001447380030fdd0016001800513ed000e001807d00ba08b4020806c80fb000c03e406d800600145ab822d14c9000e0368335000501b61d0836900da12240028069014501b60028c0d0439000e036800301170e8403ecb57036d01b60368003800601060eb8005091201a41b480a70081016e05786d68007001402d8003065e063a001c05b000601b61d0805d0459000e02d832f000a0da4244806903120f8c67280df0296025452f80ef03da000c36f405b80b60e840db80db00b60e8402f81b680b70014034836900da06dc053819d0912075402d406d800a3034532405b87420da4020c64f0052181201fc0df0af100a661f81f1048a2d1a002c00516ae00a201dc3ef07c605fa01bc10f0f8a05e2014c983000a01a44fc800500ba01a401f80670052) (ReplayFast.packedGroup 6 0x10c018816100e9002e1ed83cf11e1000e0e88001800600040058b571365002e6168003801a002c001400d801600340088001129e237c62688f280170cac005400d80160cac02180010766002c00d85c9001a00cc3bd809f13020c340968c7b161e10ec262850d03ea179c6208cc90f420db41ae84f480370044042890e800700440014019865601ba008c32f0017002c008806700022f440ae40118256010c0108043000204b403581f50bce020c611824d03c620bc0088209008e022c033815d01120352008c043008e06640e2838e801b08ec5fb40018146000400580a3001a00b2000c0a3066a003400883330002064c0d3818301362e32000c001018e028c006801106660824014807f0242305c03340018086028c19a800d00220ccc2a482090002006446b80b503560ff4579802919fe1f32006c043001a006c5a880ef038a31e200dc0430036028c0ee80350226011c5d3808a806b010c63d800d8086028c00680218666008200dc0430036028c023808b00ce2e9c099401b808600d40f1803306ea006c6328043014600441fe8047015e00fc033401b806a03cc02181e300660dd4051805d0022011c1ff80af003600fe00880a30242029c1f7808c806b0174006c0010022028c04780f300fa0134006803f00920ffc1ec8035008a07a2026c331011d01263e4820b09460702006c0430022028c0b4804d02e1000600680a30666000419880908003010c00881e3000200cc21885f1106e2c9c24c40018086078c008807d0002125c59681a300c90006021807d03ea028c2f381e309f601e400683330912110c00880a500ae012424b8bb5165a117403280a104ba098c00d80a707fe1acc00085950d7d029602180a30022011c0458169174e03aa02bc04300fa02940f184fb001a004424b8b2d0c5a019402b868d04c202b41d883af09e902b6051801107fd0296051801107fe004a032cccd0085004e3078589002616342c28784802716243c385930fc1003603e80430146008400680a300260cda006c043002207d42f3808f03c62d440d2800d092e2cb403280c2811f010c051802080af010c0fa85e7176a157c21980ac809b015c0d340498086011c13480a300d607d42f380790165000636586af0d6a1ac436682c10522162c0e485d30bb216e42e3800104620b9a008c04303ea028c2f38011006e078c27d807900fa0fe40238b5118f62c445d780b7073a042c04780ac80230044051804906660242008c04900fa14f400881c705de03cc08382bf02aa04c4631822e8023028c0338043008e028c104804d011602ac00883cd01ba0494031c0ff00a1013602180a3008e022c19a8ba7009901462e480428093010c0518333008e022c00d804900a22e9c08940518086011c05180110666006c04580ab079a2e62024c0a306662d5c00dc013003501160218047011602ac02880af011900fe021803f03510046021833300fa028c023801101e602bc1048063008a172405d802f0086011c0578067008607d42f38045025a33241748043008e022c05586070c0217fc1ed827f007e183429e81a8808b010c023808b0092011405583db0c0d018e02181f50146179c00981e3175e00bc27d807705d2042c0524011808601f40fa80a30bce011c00881090216018c0f18b5118f62ebc07684fb016e2eb4047c18716a6099c1c4406380860cc40088109066607d405185e7008e022c0318cc9025a0ba4047801b015617dc30381230c01018e02180a300fa011c0458049008a02ac1ed80d68023010c03e80a30b9202fc060800d00222d440318044803707d400d81dc816f010c0188d0680f3010c11d8245021201e2056c043175a01e2035c04300d60d0c4c981ca814b084410785e903a5028e0218047015e010c023808b01520cac07b409b8a52149453a408f8086011c05740858086011c0fd808a805f010c017810900e50206278880a80e3003c07a406f865e000a02ac08b015201c200fc60b0c0208142fd4003801e000a00acb5700be1fbc4db807d00a9003e003807d05a2010a003c043011e303c195800f002a001a007c1650085001e021807d046601bc02e80a30102026c0ef808f065603f404a810d018a0a8c60780af010a2d9c10d80a50636308c6608c0b16ee001c0078c87003e17f423a8102814b02bc04580a90d550206021805d011e08cc03e810d06b20f2c1ae8ba311ae209404a863e80df010c047832b181e022c0378359015e0da41ae8a2080df010c047832b181e022c04083710136077c05280ef11f601bc47840a58086028c08680c503be02140f3808f0656020403e82730bd60be419782c70e5223ea051c043021a01da04aca050e46239a047c043046601f40664085854a2f6a03ec043012a01f4010810d162101f60218095011e00bc006810d16ce086c041832f00fa061c469407d8086043403b81e3011e0034062802f0066336421482d5113e010c047802f0066043403b81e300fa2ddc26a8cd9065a131c20e800d03be03140418273053e0a942ef832f0a22135c113856f12ca0214586407d808604341ac83cb07ea01f204ac0431746235c05e80948123010c028809116ae064a04ac04303be03cc08680c50bd60eb41e4408f9982010a034c30f0115018e2b283b48087010c031832f00d1018e5ab8062811b036c354408b9a1e)))) (q (q (ReplayFast.packedGroup 5 0x104196800307f60abc014801b0026154c1af401b814a019c2b683fb002601e4483801b00d6007c054807480f315ac231835e808f029401480330ada00141fd8b2d05722f840094005814a0012014c0a5006615b41598029000b011c0024029992e068c0144077814a309a019c0a500ce15b401980a506d21a1c33385810d010136052856d009a0fec03b86710cde15cc334407780ee1a942c6869480ef15d42c08692809b029402080470bca189430c85750c4500fe02180670ada013403b803f014201e4156826304c2025c05780a506d215b41fd8087050502be052806f00cd025e052806f014a0284130826300fa0fec04b862c80eb0294033856d07f6325c2b384c306be01d400940ad814a179203ac09109ad010e021864d00ea18f42bf864680eb010c326856d0142098c32485770c8d010e32380a500ce0cb403a863d0b22162c32480430c9501d603380750c9218fc2c7835d0c85029e19a801480cf029401e806680830104052c32b0662019a051c027016a1cd400b804a804b005c012409991ce1fa404c40a180ee00d204fc05f00d632dc010405780ee015a04ecbc514a5026e47381b3013301844734093927a07ec4ad408d91ce1fbc018405f86560cbc049808d018e0d9c02f835d0d01017e02f880907c61fe2049c3670ce5023611a824104320d9c058808d010f195c0438604811b0d9c30e407380020182019c06f07f5009604d804a8003000400ac32f00cd0006012809300020cac0d98073002a1c2c0194045811a01140b081670d86012a000c0250656024c54a8c0d0001024e012832b004a244c0378915194e0002044c23b0132024c04e804b026a0222022c239046e011204ac017012a0244027408b804e006a027c04f0115012e025808a80a7014c045409b8322022a04ac19501150246189808a802f005c0454027804e022a020c04101f9023e0478b8a8087165c2a2403b808600ea027c027009d012e013804a811f05ec018407f995618ca02bc25f0069015606d807e80730cc401c403180620cac01c402d80460154018832b005901561d0803980720152021c30d00ad000600080948077000401d8042811b000432e8042804b000401240418082010a044c00102bd02163bd804281070004171407f8002203203ec001104501e6000879c80ef1734021407580020792039c0010c5101ae1f4804280cf010c00080cc80cb2eb402140578bba010a026c001055501265d78042808f235c0214045800207aa01fc00105f100d600082fa806700045334031800204da016c0011555009e0138042805301dc021402180e6010a00dc0750085004600089f6801b) (ReplayFast.packedGroup 4 0x199a01bc0010cd100d60008774806700043b6402f8002049a00ec0a514f90066052895080230cb4033400f80ba2d5c046400780e6005400380a50002254c473895b07aa02ac049805101fe049a003c0a500ce0cbc4738953001e3134470400380be019a000c0a5000200f400a80a50022000402d8037015601ec0018071000e01b42fb4003814a0044000805b00f60072000c0a5002200041b4807b01e10006197832d003202941b480010006190200cc0a506d2004400c8095006a00bc00b808b000200fc019807700aa047c3028685016208141328630806702940198369005e009c01082dd01fa02e43208049002e009c02f82b3027e012c027835d00fd00fe0138044806b029400b8027004203d42f28085011200043094033814a0044015832f00de0294002805880572f6400280a51531004601587ef002100a61318034803f02941fd401b8036019a002c067000a006e19680008027028402b826100a5001605380a5007e010c033856d002600141fd80290066007c018801b0cd1007e00f804c80670294196854880530f8405283ef07b228ca00dc56d01060262002c0a5001e03e40024013807e010c0528033008e010407a802f0036007c0098030803f009c045806b00e9006e058807b046e01d40454013814a019c019856d008e)) (q (ReplayFast.packedGroup 3 0x2d41c58034802706dc056809c801f01043fd4005800a0054003800f007e00cc3c785a70f5e1e5402986b7001a097c1c680470f1900160158005014e00f2002c019000e00fc0578005003e0f6c01b801300fa00a4224804513e10066007806a802b0084007c027000f001c2398015003200b404d8be3001d00660188019000e11cc5b0801511cd006600783e30156018c017400f807200740078019011e239a00ec0230076007201cc00708e60052003c039000d011e04f8066808b01a403340438122019a020c0a50101002e052800a807700ec0334005800a2a82001c00300c900fe0528368807b001447d40018002) (q (ReplayFast.packedGroup 1 0x18405780a7122a002c0038015000a004c021803f001e000c3d780008007001c00880030096002400b80a30479000e00a800700220034001802504be) (ReplayFast.packedGroup 0 0x36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17816 : (runProg 6 (evenMask 217) (s17816,get4 s17816 0) p17816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s17816 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6068,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1214,(R (R (R Z7418 u21 21) u80 80) u85 85),Z1214,Z1214⟩,(R (R Z2487 u80 80) u108 108),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R Z6781 u80 80),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1505,(R (R Z7602 u21 21) u85 85),Z1505,Z1505⟩,(R u102 Z2796 102),(R (R (R Z4869 u8 8) u42 42) u72 72)⟩,⟨⟨Z726,Z6951,Z726,Z726⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z7836,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,(R u44 Z3066 44),(R Z5155 u36 36)⟩,⟨⟨Z1018,Z7091,Z1018,Z1018⟩,(R Z2219 u108 108),Z3274,Z5736⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6258,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u10 Z1321 10),(R Z7441 u80 80),(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R Z2591 u98 98),(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨(R u91 Z558 91),Z6837,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,(R (R Z7626 u21 21) u85 85),Z1533,Z1533⟩,Z2863,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z790,Z6974,Z790,Z790⟩,(R u37 Z1879 37),Z3158,(R Z5376 u36 36)⟩,⟨⟨Z1037,Z7142,Z1037,Z1037⟩,Z2329,Z3302,(R Z5772 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z6570,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1385 91),(R Z7483 u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2646,(R (R (R Z4804 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6889,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1558 27),Z7676,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2929 57),(R Z5018 u36 36)⟩,⟨⟨Z922,Z7008,Z922,Z922⟩,(R u37 Z1969 37),Z3200,Z5443⟩,⟨⟨Z1133,Z7317,Z1133,Z1133⟩,Z2418,Z3570,(R Z5800 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z6723,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1426 91),(R (R Z7569 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2683,(R (R (R Z4845 u8 8) u72 72) u120 120)⟩,⟨⟨Z685,Z6929,Z685,Z685⟩,⟨Z1621,Z7793,Z1621,Z1621⟩,(R u57 Z2950 57),Z5115⟩,⟨⟨(R u91 Z967 91),Z7031,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2093 121),Z3257,Z5606⟩,⟨⟨Z1183,Z7375,Z1183,Z1183⟩,(R u44 Z2447 44),Z3859,(R Z5869 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6078,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1238,(R (R (R Z7422 u21 21) u80 80) u85 85),Z1238,Z1238⟩,(R u121 Z2529 121),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R Z6790 u80 80),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1509,(R (R Z7607 u21 21) u85 85),Z1509,Z1509⟩,Z2806,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z761,Z6956,Z761,Z761⟩,⟨(R (R Z1814 u97 97) u103 103),Z7843,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z3096,Z5175⟩,⟨⟨Z1025,(R (R Z7102 u21 21) u85 85),Z1025,Z1025⟩,(R u44 Z2229 44),Z3278,Z5750⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z6300 u21 21) u80 80) u85 85),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,(R Z7462 u80 80),Z1344,Z1344⟩,Z2600,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6857,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1539,Z7652,Z1539,Z1539⟩,Z2867,Z4914⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z6979,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z3174,(R Z5383 u42 42)⟩,⟨⟨Z1041,Z7161,Z1041,Z1041⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),(R Z3311 u120 120),(R Z5776 u36 36)⟩⟩,⟨⟨⟨Z187,Z6606,Z187,Z187⟩,⟨(R u91 Z1391 91),(R (R Z7490 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2651,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),Z6895,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1580 91),Z7699,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2934 121),(R Z5026 u42 42)⟩,⟨⟨Z926,Z7013,Z926,Z926⟩,(R u37 Z1973 37),Z3208,Z5462⟩,⟨⟨Z1137,(R (R Z7330 u21 21) u85 85),Z1137,Z1137⟩,(R (R Z2432 u103 103) u109 109),Z3620,(R (R Z5813 u42 42) u120 120)⟩⟩,⟨⟨⟨Z300,Z6728,Z300,Z300⟩,⟨(R u91 Z1430 91),(R (R Z7574 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2693,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u10 Z689 10),(R Z6934 u80 80),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1641,Z7806,Z1641,Z1641⟩,(R u121 Z2976 121),Z5125⟩,⟨⟨(R u91 Z977 91),Z7035,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3262,(R Z5667 u36 36)⟩,⟨⟨(R Z1195 u85 85),(R Z7399 u80 80),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2451,Z3874,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6085,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z7429 u80 80),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u34 Z2557 34),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R (R Z6806 u21 21) u85 85),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1513,(R (R Z7611 u21 21) u85 85),Z1513,Z1513⟩,Z2850,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z770,(R (R Z6963 u21 21) u85 85),Z770,Z770⟩,Z1854,(R Z3102 u108 108),Z5184⟩,⟨⟨Z1029,Z7112,Z1029,Z1029⟩,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z3282,(R (R Z5755 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6404 u21 21) u85 85),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1364 27),(R Z7467 u80 80),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2626,(R (R (R Z4790 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z6871,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1545,Z7657,Z1545,Z1545⟩,Z2872,Z4984⟩,⟨⟨Z894,Z6986,Z894,Z894⟩,(R u102 (R u101 Z1939 101) 102),Z3180,Z5405⟩,⟨⟨Z1109,Z7171,Z1109,Z1109⟩,(R Z2378 u109 109),(R Z3316 u120 120),(R (R Z5784 u36 36) u120 120)⟩⟩,⟨⟨⟨Z191,Z6654,Z191,Z191⟩,⟨(R u27 Z1395 27),(R (R Z7498 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2658,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u10 Z676 10),(R Z6917 u80 80),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1590 91),Z7771,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2940 121),Z5083⟩,⟨⟨Z931,Z7023,Z931,Z931⟩,(R (R (R Z2032 u36 36) u38 38) u168 168),Z3233,(R Z5472 u36 36)⟩,⟨⟨(R Z1144 u85 85),Z7337,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2437,Z3763,(R Z5848 u120 120)⟩⟩,⟨⟨⟨(R Z326 u135 135),(R (R Z6735 u21 21) u85 85),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R Z1494 u85 85),(R (R Z7580 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 Z2703 37),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z706,(R Z6940 u80 80),Z706,Z706⟩,⟨Z1650,Z7810,Z1650,Z1650⟩,(R u57 (R u27 Z3003 27) 57),Z5136⟩,⟨⟨Z985,Z7059,Z985,Z985⟩,Z2170,Z3266,(R (R Z5713 u36 36) u120 120)⟩,⟨⟨Z1199,(R Z7407 u80 80),Z1199,Z1199⟩,Z2455,Z3881,Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7433 u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2580,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z6815 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1518,(R (R Z7622 u21 21) u85 85),Z1518,Z1518⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),(R (R Z6968 u21 21) u85 85),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1867 u98 98),(R u121 Z3132 121),(R Z5317 u36 36)⟩,⟨⟨Z1033,Z7119,Z1033,Z1033⟩,(R u37 Z2284 37),Z3293,(R Z5765 u36 36)⟩⟩,⟨⟨⟨Z141,(R (R Z6418 u21 21) u85 85),Z141,Z141⟩,⟨(R u91 Z1380 91),(R Z7477 u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2639,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z645,Z6881,Z645,Z645⟩,⟨Z1549,Z7665,Z1549,Z1549⟩,Z2877,(R Z5013 u36 36)⟩,⟨⟨Z914,Z7004,Z914,Z914⟩,(R u37 Z1959 37),Z3195,Z5431⟩,⟨⟨Z1114,(R Z7304 u80 80),Z1114,Z1114⟩,Z2392,Z3536,(R Z5796 u42 42)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6717,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1421 91),Z7541,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2670 u36 36) u180 180),(R (R (R Z4834 u8 8) u72 72) u120 120)⟩,⟨⟨Z681,Z6923,Z681,Z681⟩,⟨(R u91 Z1597 91),Z7786,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2944 121),Z5090⟩,⟨⟨Z935,Z7027,Z935,Z935⟩,(R (R (R Z2036 u8 8) u36 36) u168 168),Z3246,Z5587⟩,⟨⟨Z1173,Z7362,Z1173,Z1173⟩,(R u44 Z2441 44),Z3832,(R Z5853 u120 120)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z6770,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1501,(R (R Z7587 u21 21) u85 85),Z1501,Z1501⟩,Z2771,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩,⟨⟨(R Z721 u80 80),(R Z6944 u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1656 u80 80),Z7814,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 (R u91 Z3038 91) 121),Z5145⟩,⟨⟨Z1005,(R Z7071 u80 80),Z1005,Z1005⟩,Z2207,Z3270,(R Z5723 u42 42)⟩,⟨⟨Z1206,(R (R (R Z7412 u21 21) u80 80) u85 85),Z1206,Z1206⟩,(R (R Z2483 u80 80) u108 108),(R (R Z4734 u8 8) u72 72),(R Z6042 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6069,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1216,(R (R (R Z7419 u21 21) u80 80) u85 85),Z1216,Z1216⟩,(R (R Z2511 u33 33) u177 177),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z6782 u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,(R (R Z7603 u21 21) u85 85),Z1506,Z1506⟩,(R u102 Z2798 102),(R (R (R Z4870 u8 8) u42 42) u72 72)⟩,⟨⟨Z728,Z6953,Z728,Z728⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z7838,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,(R u44 Z3069 44),(R Z5158 u42 42)⟩,⟨⟨Z1019,Z7092,Z1019,Z1019⟩,(R Z2220 u108 108),Z3275,Z5737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6286,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u10 Z1324 10),(R Z7442 u80 80),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2592 u98 98),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z565,Z6850,Z565,Z565⟩,⟨Z1534,(R (R Z7627 u21 21) u85 85),Z1534,Z1534⟩,Z2864,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z793,Z6976,Z793,Z793⟩,(R u37 Z1880 37),Z3167,(R Z5377 u36 36)⟩,⟨⟨Z1038,Z7143,Z1038,Z1038⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),Z3303,(R Z5773 u36 36)⟩⟩,⟨⟨⟨Z175,Z6572,Z175,Z175⟩,⟨(R u91 Z1387 91),(R Z7485 u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2647,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6890,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1560 27),Z7678,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2931 121),(R Z5021 u42 42)⟩,⟨⟨Z923,Z7010,Z923,Z923⟩,(R u37 Z1970 37),Z3202,(R Z5444 u36 36)⟩,⟨⟨Z1134,(R (R Z7320 u21 21) u85 85),Z1134,Z1134⟩,Z2427,Z3575,(R (R Z5803 u42 42) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z6725,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u91 Z1427 91),(R (R Z7570 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2687,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z686,Z6931,Z686,Z686⟩,⟨Z1622,Z7803,Z1622,Z1622⟩,(R u57 Z2953 57),Z5116⟩,⟨⟨(R u91 Z970 91),Z7032,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u121 Z2106 121),Z3258,(R Z5612 u36 36)⟩,⟨⟨Z1184,Z7376,Z1184,Z1184⟩,(R u44 Z2448 44),Z3860,(R Z5870 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1249 u120 120),(R Z7425 u80 80),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R Z2537 u97 97) u117 117),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z6791 u80 80),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1510,(R (R Z7608 u21 21) u85 85),Z1510,Z1510⟩,Z2813,(R (R Z4877 u8 8) u72 72)⟩,⟨⟨Z764,Z6958,Z764,Z764⟩,⟨(R (R Z1817 u97 97) u103 103),Z7846,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z3099 u108 108),Z5176⟩,⟨⟨Z1026,(R (R Z7104 u21 21) u85 85),Z1026,Z1026⟩,(R u44 Z2230 44),Z3279,Z5751⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6316 u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1351,(R Z7463 u80 80),Z1351,Z1351⟩,Z2606,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),Z6859,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1540,Z7654,Z1540,Z1540⟩,Z2869,(R Z4956 u36 36)⟩,⟨⟨(R u65 Z859 65),Z6980,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u102 (R u101 Z1933 101) 102),Z3175,(R Z5399 u120 120)⟩,⟨⟨Z1095,Z7164,Z1095,Z1095⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z3312 u120 120),(R (R Z5779 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6607,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1392 91),(R (R Z7493 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2652,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z673,Z6897,Z673,Z673⟩,⟨(R u91 Z1584 91),Z7701,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2935 121),(R Z5038 u120 120)⟩,⟨⟨Z927,Z7014,Z927,Z927⟩,(R u37 Z1974 37),Z3210,(R Z5467 u36 36)⟩,⟨⟨Z1139,Z7332,Z1139,Z1139⟩,(R (R Z2434 u103 103) u109 109),Z3718,(R Z5816 u42 42)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u135 135),Z6729,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R Z1469 u21 21),(R (R Z7576 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2695 u120 120),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩,⟨⟨(R u10 Z690 10),(R Z6935 u80 80),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1643,Z7807,Z1643,Z1643⟩,(R u121 Z2977 121),Z5127⟩,⟨⟨(R u91 Z979 91),Z7036,(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3263,(R Z5670 u36 36)⟩,⟨⟨(R Z1196 u85 85),(R Z7403 u80 80),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u44 Z2452 44),Z3875,(R (R Z5978 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6087,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7430 u80 80),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u34 Z2560 34),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z6809 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1514,(R (R Z7618 u21 21) u85 85),Z1514,Z1514⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z771 u80 80),(R (R Z6965 u21 21) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1863,(R Z3103 u108 108),(R Z5187 u120 120)⟩,⟨⟨Z1030,Z7114,Z1030,Z1030⟩,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z3283,(R (R (R Z5757 u36 36) u42 42) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6406 u21 21) u85 85),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1377 27),(R Z7474 u80 80),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2627,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6872,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1546,Z7659,Z1546,Z1546⟩,Z2873,(R Z5002 u36 36)⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z6990,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,(R u102 (R u101 Z1940 101) 102),Z3186,(R Z5408 u120 120)⟩,⟨⟨Z1111,(R (R (R Z7294 u21 21) u80 80) u85 85),Z1111,Z1111⟩,Z2382,Z3339,(R (R Z5785 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6713,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1398 27),(R (R Z7499 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2660,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u10 Z678 10),(R (R Z6919 u21 21) u85 85),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1591 91),Z7772,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2941 121),(R Z5084 u120 120)⟩,⟨⟨Z932,Z7024,Z932,Z932⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z3236,(R Z5490 u120 120)⟩,⟨⟨(R Z1146 u85 85),Z7340,(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2438,Z3826,(R Z5849 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z6739,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1495 u85 85),(R (R Z7583 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2753,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩,⟨⟨Z707,(R Z6941 u80 80),Z707,Z707⟩,⟨(R Z1653 u80 80),Z7811,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u57 (R u27 Z3012 27) 57),(R Z5138 u36 36)⟩,⟨⟨Z989,Z7067,Z989,Z989⟩,(R u44 Z2172 44),Z3267,(R Z5718 u42 42)⟩,⟨⟨(R Z1200 u85 85),(R Z7408 u80 80),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2464,Z3884,Z6022⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z6118 u21 21) u85 85),Z88,Z88⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7438 u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2585,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z554 91),(R (R Z6816 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,(R (R Z7623 u21 21) u85 85),Z1519,Z1519⟩,Z2860,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z775 u80 80),(R (R Z6969 u21 21) u85 85),(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z3138 121),(R Z5342 u36 36)⟩,⟨⟨Z1034,Z7122,Z1034,Z1034⟩,(R u37 Z2285 37),Z3294,(R Z5769 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z6420 u21 21) u85 85),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u91 Z1381 91),(R Z7478 u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2642,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z647,(R Z6886 u80 80),Z647,Z647⟩,⟨Z1550,Z7673,Z1550,Z1550⟩,Z2878,(R Z5014 u36 36)⟩,⟨⟨Z918,Z7005,Z918,Z918⟩,(R u37 Z1960 37),Z3196,Z5432⟩,⟨⟨Z1115,Z7311,Z1115,Z1115⟩,Z2401,Z3539,(R Z5797 u42 42)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6718 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1423 91),Z7543,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2677,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u10 Z682 10),Z6924,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1598 91),Z7787,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2945 121),Z5091⟩,⟨⟨(R u27 Z941 27),Z7028,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z3247,(R Z5588 u36 36)⟩,⟨⟨Z1180,Z7371,Z1180,Z1180⟩,(R u44 Z2442 44),Z3835,Z5854⟩⟩,⟨⟨⟨Z406,Z6771,Z406,Z406⟩,⟨Z1502,(R (R Z7597 u21 21) u85 85),Z1502,Z1502⟩,(R (R Z2774 u38 38) u182 182),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z722 u74 74),(R Z6945 u80 80),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1657 u80 80),Z7815,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 (R u91 Z3040 91) 121),Z5146⟩,⟨⟨Z1008,(R Z7076 u80 80),Z1008,Z1008⟩,Z2209,Z3271,(R Z5724 u42 42)⟩,⟨⟨Z1208,(R (R (R Z7414 u21 21) u80 80) u85 85),Z1208,Z1208⟩,(R (R Z2484 u80 80) u108 108),(R (R Z4735 u8 8) u72 72),(R Z6044 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6070,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1219,(R (R (R Z7420 u21 21) u80 80) u85 85),Z1219,Z1219⟩,(R u121 Z2516 121),(R (R (R Z4742 u8 8) u42 42) u72 72)⟩,⟨⟨(R u65 Z450 65),(R Z6785 u80 80),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,(R (R Z7604 u21 21) u85 85),Z1507,Z1507⟩,(R u102 Z2799 102),(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120)⟩,⟨⟨Z733,Z6954,Z733,Z733⟩,⟨Z1799,Z7839,Z1799,Z1799⟩,Z3074,(R Z5163 u42 42)⟩,⟨⟨Z1021,(R (R Z7099 u21 21) u85 85),Z1021,Z1021⟩,(R Z2221 u108 108),Z3276,(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6294 u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u10 Z1327 10),(R Z7453 u80 80),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R Z2593 u98 98),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),Z6853,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1536,(R (R Z7628 u21 21) u85 85),Z1536,Z1536⟩,Z2865,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z6977,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,(R u37 Z1881 37),Z3172,(R (R Z5378 u36 36) u120 120)⟩,⟨⟨Z1039,Z7144,Z1039,Z1039⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),Z3306,(R Z5774 u36 36)⟩⟩,⟨⟨⟨Z181,Z6580,Z181,Z181⟩,⟨(R u91 Z1388 91),(R Z7487 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2648,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6892,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1566 27),Z7679,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2932 121),(R Z5022 u42 42)⟩,⟨⟨Z924,Z7011,Z924,Z924⟩,(R u37 Z1971 37),Z3205,Z5452⟩,⟨⟨Z1135,(R (R Z7324 u21 21) u85 85),Z1135,Z1135⟩,(R (R Z2429 u103 103) u109 109),Z3596,(R (R Z5811 u42 42) u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6726,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u91 Z1428 91),(R (R Z7572 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2688,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨Z687,(R Z6932 u80 80),Z687,Z687⟩,⟨Z1626,Z7804,Z1626,Z1626⟩,(R u121 Z2973 121),(R Z5117 u36 36)⟩,⟨⟨(R u91 Z971 91),Z7033,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2112 u97 97) u109 109),Z3259,(R Z5615 u36 36)⟩,⟨⟨Z1193,Z7392,Z1193,Z1193⟩,Z2449,Z3861,(R Z5871 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z7426 u80 80),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2541,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z6793 u21 21) u85 85),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1511,(R (R Z7609 u21 21) u85 85),Z1511,Z1511⟩,(R Z2829 u183 183),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z765,(R (R Z6959 u21 21) u85 85),Z765,Z765⟩,⟨Z1850,Z7850,Z1850,Z1850⟩,Z3100,Z5177⟩,⟨⟨Z1027,(R (R Z7105 u21 21) u85 85),Z1027,Z1027⟩,(R u44 Z2233 44),Z3280,(R (R Z5753 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1356 u74 74),(R Z7465 u80 80),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2621,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z6860,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1541,Z7655,Z1541,Z1541⟩,Z2870,(R Z4957 u42 42)⟩,⟨⟨(R u65 Z866 65),Z6981,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u102 (R u101 Z1934 101) 102),Z3176,Z5403⟩,⟨⟨Z1107,Z7167,Z1107,Z1107⟩,(R u102 Z2370 102),(R Z3314 u120 120),(R Z5780 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6618,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1393 91),(R (R Z7495 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2654,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z674,Z6898,Z674,Z674⟩,⟨(R u91 Z1585 91),Z7721,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2938 121),Z5040⟩,⟨⟨Z929,Z7015,Z929,Z929⟩,Z2011,Z3211,(R (R Z5469 u36 36) u120 120)⟩,⟨⟨Z1140,Z7334,Z1140,Z1140⟩,Z2435,Z3724,Z5841⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u135 135),Z6730,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1477,(R (R Z7577 u21 21) u85 85),Z1477,Z1477⟩,(R Z2698 u120 120),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z691,(R Z6937 u80 80),Z691,Z691⟩,⟨Z1645,Z7808,Z1645,Z1645⟩,(R u121 Z2979 121),(R Z5128 u36 36)⟩,⟨⟨(R u91 Z980 91),Z7054,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2168 u74 74) u98 98),Z3264,(R (R Z5708 u36 36) u42 42)⟩,⟨⟨(R Z1197 u85 85),(R Z7405 u80 80),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u44 Z2453 44),Z3879,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6088,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7431 u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2571,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R (R Z6810 u21 21) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1515,(R (R Z7620 u21 21) u85 85),Z1515,Z1515⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),(R (R Z6966 u21 21) u85 85),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1865 u98 98) u108 108),(R u57 Z3106 57),(R Z5189 u120 120)⟩,⟨⟨Z1031,Z7115,Z1031,Z1031⟩,(R u37 Z2278 37),Z3284,(R (R Z5758 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6414 u21 21) u85 85),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),(R Z7475 u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2630,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6875,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1547,Z7661,Z1547,Z1547⟩,Z2875,Z5005⟩,⟨⟨Z910,Z7001,Z910,Z910⟩,(R u102 (R u101 Z1941 101) 102),Z3187,Z5409⟩,⟨⟨Z1112,(R Z7296 u80 80),Z1112,Z1112⟩,Z2388,Z3515,(R Z5789 u42 42)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6715,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1401 27),Z7507,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2662,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z679,Z6920,Z679,Z679⟩,⟨(R u91 Z1592 91),Z7775,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2942 121),Z5085⟩,⟨⟨Z933,Z7025,Z933,Z933⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z3239,(R Z5544 u36 36)⟩,⟨⟨Z1148,Z7342,Z1148,Z1148⟩,Z2439,Z3828,Z5850⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z6742,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1499 u85 85),(R (R Z7585 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2764,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z6942 u80 80),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1654,Z7812,Z1654,Z1654⟩,(R u57 (R u27 Z3015 27) 57),Z5141⟩,⟨⟨Z1001,(R (R (R Z7069 u21 21) u80 80) u85 85),Z1001,Z1001⟩,(R u44 Z2175 44),Z3268,(R Z5719 u42 42)⟩,⟨⟨Z1201,(R Z7410 u80 80),Z1201,Z1201⟩,Z2469,Z3886,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6238,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7439 u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2588 u98 98),(R (R (R Z4759 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z555 91),Z6820,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1527,(R (R Z7624 u21 21) u85 85),Z1527,Z1527⟩,Z2861,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩,⟨⟨Z776,(R (R Z6970 u21 21) u85 85),Z776,Z776⟩,(R Z1869 u108 108),(R u121 Z3144 121),(R Z5363 u36 36)⟩,⟨⟨Z1035,Z7140,Z1035,Z1035⟩,(R u37 Z2291 37),Z3296,(R (R Z5770 u36 36) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z6438 u21 21) u85 85),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1383 91),(R Z7480 u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2644,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z650,Z6887,Z650,Z650⟩,⟨Z1551,Z7674,Z1551,Z1551⟩,Z2879,(R Z5015 u36 36)⟩,⟨⟨Z920,Z7006,Z920,Z920⟩,(R u37 Z1961 37),Z3198,(R Z5433 u36 36)⟩,⟨⟨Z1121,Z7312,Z1121,Z1121⟩,(R Z2404 u175 175),Z3540,(R (R Z5798 u42 42) u120 120)⟩⟩,⟨⟨⟨Z247,Z6720,Z247,Z247⟩,⟨(R u91 Z1424 91),Z7555,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2681,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u10 Z683 10),Z6926,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1606,Z7788,Z1606,Z1606⟩,(R u57 Z2947 57),Z5095⟩,⟨⟨(R u27 Z945 27),Z7029,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u102 Z2048 102),Z3251,(R Z5594 u120 120)⟩,⟨⟨Z1181,Z7373,Z1181,Z1181⟩,Z2444,Z3840,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z6777,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1503,(R (R Z7599 u21 21) u85 85),Z1503,Z1503⟩,(R (R Z2776 u38 38) u182 182),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6947,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1658 u80 80),Z7816,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 (R u91 Z3041 91) 121),(R Z5151 u36 36)⟩,⟨⟨Z1014,(R Z7079 u80 80),Z1014,Z1014⟩,Z2211,Z3272,(R Z5734 u120 120)⟩,⟨⟨Z1210,(R (R (R Z7415 u21 21) u80 80) u85 85),Z1210,Z1210⟩,(R Z2485 u80 80),(R (R Z4736 u8 8) u72 72),(R (R Z6050 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6071,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1232,(R (R (R Z7421 u21 21) u80 80) u85 85),Z1232,Z1232⟩,(R u121 Z2523 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u10 Z471 10),(R Z6787 u80 80),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1508,(R (R Z7606 u21 21) u85 85),Z1508,Z1508⟩,(R (R Z2801 u117 117) u120 120),(R (R (R Z4875 u8 8) u42 42) u72 72)⟩,⟨⟨Z739,Z6955,Z739,Z739⟩,⟨(R (R Z1813 u97 97) u103 103),Z7842,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z3089,(R Z5174 u120 120)⟩,⟨⟨Z1022,(R (R Z7101 u21 21) u85 85),Z1022,Z1022⟩,Z2222,Z3277,(R Z5748 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6298 u21 21) u80 80) u85 85),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,(R Z7458 u80 80),Z1329,Z1329⟩,Z2594,(R (R (R Z4775 u8 8) u42 42) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6854,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1537,(R (R Z7630 u21 21) u85 85),Z1537,Z1537⟩,Z2866,(R Z4912 u42 42)⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z6978,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,(R u37 Z1885 37),Z3173,(R Z5379 u36 36)⟩,⟨⟨Z1040,Z7160,Z1040,Z1040⟩,(R (R Z2353 u38 38) u174 174),Z3309,(R (R Z5775 u36 36) u120 120)⟩⟩,⟨⟨⟨Z183,Z6605,Z183,Z183⟩,⟨(R u91 Z1390 91),(R (R Z7489 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2649,(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨Z671,Z6893,Z671,Z671⟩,⟨(R u27 Z1571 27),Z7685,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2933 121),(R (R Z5025 u42 42) u120 120)⟩,⟨⟨Z925,Z7012,Z925,Z925⟩,(R u37 Z1972 37),Z3207,(R Z5454 u36 36)⟩,⟨⟨Z1136,(R (R Z7329 u21 21) u85 85),Z1136,Z1136⟩,(R (R Z2430 u103 103) u109 109),Z3619,(R (R Z5812 u42 42) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6727,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1429 91),(R (R Z7573 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2689,(R (R (R Z4850 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z688 10),(R (R (R Z6933 u21 21) u80 80) u85 85),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1628,Z7805,Z1628,Z1628⟩,(R u121 Z2974 121),(R Z5123 u120 120)⟩,⟨⟨(R u91 Z973 91),Z7034,(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2164 u98 98) u108 108),Z3260,Z5661⟩,⟨⟨Z1194,(R (R (R Z7398 u21 21) u80 80) u85 85),Z1194,Z1194⟩,Z2450,Z3864,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7428 u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u34 Z2553 34),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z6798,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1512,(R (R Z7610 u21 21) u85 85),Z1512,Z1512⟩,(R Z2830 u183 183),(R (R (R Z4885 u8 8) u72 72) u120 120)⟩,⟨⟨Z768,(R (R Z6962 u21 21) u85 85),Z768,Z768⟩,Z1851,(R Z3101 u108 108),(R Z5183 u120 120)⟩,⟨⟨Z1028,Z7109,Z1028,Z1028⟩,(R u44 Z2242 44),Z3281,(R (R Z5754 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6402 u21 21) u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1357 u74 74),(R Z7466 u80 80),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2623,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z6869,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1543,Z7656,Z1543,Z1543⟩,Z2871,Z4972⟩,⟨⟨Z883,Z6983,Z883,Z883⟩,(R u102 (R u101 Z1935 101) 102),Z3178,(R Z5404 u120 120)⟩,⟨⟨Z1108,Z7170,Z1108,Z1108⟩,(R u102 Z2373 102),(R Z3315 u120 120),(R (R Z5783 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6624,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1394,(R (R Z7497 u21 21) u85 85),Z1394,Z1394⟩,Z2656,(R (R (R Z4817 u8 8) u42 42) u72 72)⟩,⟨⟨Z675,Z6899,Z675,Z675⟩,⟨(R u91 Z1586 91),Z7770,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2939 121),Z5081⟩,⟨⟨Z930,Z7022,Z930,Z930⟩,Z2019,Z3219,(R Z5470 u36 36)⟩,⟨⟨Z1141,Z7335,Z1141,Z1141⟩,(R u44 Z2436 44),Z3739,(R Z5847 u120 120)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u135 135),(R Z6733 u80 80),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1489,(R (R Z7579 u21 21) u85 85),Z1489,Z1489⟩,(R Z2699 u120 120),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z705,(R Z6938 u80 80),Z705,Z705⟩,⟨Z1647,Z7809,Z1647,Z1647⟩,(R u121 Z2980 121),(R Z5134 u120 120)⟩,⟨⟨(R u91 Z982 91),Z7057,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3265,(R Z5710 u36 36)⟩,⟨⟨(R Z1198 u85 85),(R Z7406 u80 80),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u44 Z2454 44),Z3880,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6090,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7432 u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2574,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R Z6812 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1517,(R (R Z7621 u21 21) u85 85),Z1517,Z1517⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z4890 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R Z6967 u21 21) u85 85),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1866 u98 98) u108 108),(R u57 Z3118 57),Z5190⟩,⟨⟨Z1032,Z7116,Z1032,Z1032⟩,(R u37 Z2281 37),Z3291,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6416 u21 21) u85 85),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),(R Z7476 u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2632,(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z640 u141 141),Z6878,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1548,Z7664,Z1548,Z1548⟩,Z2876,(R (R Z5012 u36 36) u42 42)⟩,⟨⟨Z913,Z7003,Z913,Z913⟩,(R u102 (R Z1957 u98 98) 102),Z3193,(R Z5412 u120 120)⟩,⟨⟨Z1113,(R Z7301 u80 80),Z1113,Z1113⟩,Z2389,Z3534,(R Z5793 u42 42)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6716 u80 80),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1403 27),Z7540,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2665,(R (R (R Z4829 u8 8) u42 42) u72 72)⟩,⟨⟨Z680,Z6921,Z680,Z680⟩,⟨(R u91 Z1596 91),Z7783,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2943 121),Z5089⟩,⟨⟨Z934,Z7026,Z934,Z934⟩,(R (R (R Z2035 u8 8) u38 38) u168 168),Z3245,(R Z5545 u36 36)⟩,⟨⟨Z1158,Z7347,Z1158,Z1158⟩,(R u44 Z2440 44),Z3830,Z5851⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z6746,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1500,(R (R Z7586 u21 21) u85 85),Z1500,Z1500⟩,Z2768,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z6943 u80 80),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1655 u80 80),Z7813,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5144 u120 120)⟩,⟨⟨Z1002,(R Z7070 u80 80),Z1002,Z1002⟩,Z2196,Z3269,(R (R Z5721 u42 42) u120 120)⟩,⟨⟨Z1203,(R (R (R Z7411 u21 21) u80 80) u85 85),Z1203,Z1203⟩,(R Z2482 u108 108),(R (R Z4733 u8 8) u72 72),Z6040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z6242 u21 21) u85 85),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7440 u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2590 u98 98),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),Z6826,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1529,(R (R Z7625 u21 21) u85 85),Z1529,Z1529⟩,Z2862,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩,⟨⟨Z789,Z6973,Z789,Z789⟩,(R (R Z1870 u98 98) u108 108),(R (R Z3155 u109 109) u117 117),(R Z5375 u36 36)⟩,⟨⟨Z1036,Z7141,Z1036,Z1036⟩,Z2299,Z3297,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z6440 u21 21) u85 85),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1384 91),(R Z7481 u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2645,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6888 u21 21) u85 85),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1552,Z7675,Z1552,Z1552⟩,Z2884,(R (R Z5017 u36 36) u120 120)⟩,⟨⟨Z921,Z7007,Z921,Z921⟩,(R u37 Z1962 37),Z3199,Z5441⟩,⟨⟨Z1132,Z7316,Z1132,Z1132⟩,Z2415,Z3564,(R Z5799 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z6722,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1425 91),(R (R Z7567 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2682,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z684 10),Z6927,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1620,Z7790,Z1620,Z1620⟩,(R u57 Z2948 57),(R Z5106 u42 42)⟩,⟨⟨(R u91 Z964 91),Z7030,(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R (R Z2062 u72 72) u103 103) u120 120),Z3252,Z5596⟩,⟨⟨Z1182,Z7374,Z1182,Z1182⟩,(R u44 Z2446 44),Z3858,(R Z5863 u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z6780 u21 21) u80 80) u85 85),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1504,(R (R Z7601 u21 21) u85 85),Z1504,Z1504⟩,(R (R Z2778 u38 38) u182 182),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨Z724,Z6950,Z724,Z724⟩,⟨Z1765,Z7817,Z1765,Z1765⟩,Z3052,(R Z5154 u36 36)⟩,⟨⟨Z1016,(R Z7080 u80 80),Z1016,Z1016⟩,Z2214,Z3273,Z5735⟩,⟨⟨Z1212,(R (R (R Z7417 u21 21) u80 80) u85 85),Z1212,Z1212⟩,(R (R Z2486 u80 80) u108 108),(R (R Z4739 u8 8) u72 72),(R (R Z6052 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17816 ok17816)
