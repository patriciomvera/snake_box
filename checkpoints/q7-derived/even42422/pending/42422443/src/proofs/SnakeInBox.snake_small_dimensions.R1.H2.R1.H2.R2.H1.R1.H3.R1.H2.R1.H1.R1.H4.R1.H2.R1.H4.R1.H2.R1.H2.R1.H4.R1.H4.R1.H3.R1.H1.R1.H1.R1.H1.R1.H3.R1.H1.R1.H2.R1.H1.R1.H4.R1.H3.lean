import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s26781 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 900818891990007836) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 1112519965682810988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8657838173) (lf 122059079008326) (lf 8657838173) (lf 8657838173)) (lf 1157564759124213952)) (node (node (lf 1237015) (lf 8265006135112823734324) (lf 1237015) (lf 1237015)) (node (lf 9150449853405299277976) (lf 8117504215927661133832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 62129454227497) (lf 8191345248612301635616) (lf 62129454227497) (lf 62129454227497)) (lf 3178813)) (node (node (lf 18144022421519) (lf 1117019159479058534) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557171377) (lf 8781442889593360089100) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084186161) (lf 9445804936808404729936) (lf 70926084186161) (lf 70926084186161)) (lf 3449251)) (node (node (lf 57727649128457) (lf 14765416540) (lf 57727649128457) (lf 57727649128457)) (node (lf 134155184283858) (lf 8781442890692871716878) (lf 134155184283858) (lf 134155184283858)) (lf 17114816699) (lf 138550948364346))) (node (node (node (lf 4764917767) (lf 9371954882630858309662) (lf 4764917767) (lf 4764917767)) (node (lf 864788446912544936) (lf 78074452492296) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 141302345474209) (lf 127558247841886) (lf 141302345474209) (lf 141302345474209)) (lf 3195149)) (node (node (lf 101165808427158) (lf 1008911877164236864) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064438813) (lf 9445804897225986129928) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255283307) (lf 8191246178216592326704) (lf 8255283307) (lf 8255283307)) (lf 3162443)) (node (node (lf 7010483411371519295630) (lf 12013633548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2654308) (lf 8707800028486463782924) (lf 2654308) (lf 2654308)) (lf 2023651) (lf 94568200896536)) (node (node (lf 1342130966965370924) (lf 1071941381091909658) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8120885273) (lf 8191345238716696985614) (lf 8120885273) (lf 8120885273)) (lf 141304224719069) (lf 14227996756))) (node (node (node (lf 92919001325701) (lf 1035920280788975656) (lf 92919001325701) (lf 92919001325701)) (node (lf 1098981675520925874) (lf 120955406614536) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 860261) (lf 8781496940485470027802) (lf 860261) (lf 860261)) (lf 3293467)) (node (node (lf 102265185861787) (lf 1117015866312949856) (lf 102265185861787) (lf 102265185861787)) (node (lf 139101174472861) (lf 103363488743436) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104127590573) (lf 8117459208518689669180) (lf 139104127590573) (lf 139104127590573)) (lf 3490139)) (node (node (lf 123705863954585) (lf 1062947927746248716) (lf 123705863954585) (lf 123705863954585)) (node (lf 876635) (lf 9445795892225754628108) (lf 876635) (lf 876635)) (lf 16712114357) (lf 95668786282536)) (node (node (lf 7315267629) (lf 1071955129416925232) (lf 7315267629) (lf 7315267629)) (node (lf 12839492374438441861204) (lf 129752707727386) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099734106334) (lf 6346391613663047041048))) (node (node (node (lf 11543879812) (lf 109962706419756) (lf 11543879812) (lf 11543879812)) (node (lf 9076653869361316282518) (lf 8117288043145546956808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 108203214755541699262988326) (lf 8560289133987883630618) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309867)) (node (node (lf 121506840682651) (lf 1026937270790029396) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114341567) (lf 9445426597056309575692) (lf 17114341567) (lf 17114341567)) (node (lf 13503584177088541573166) (lf 8781695123058330501190) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3178861)) (node (node (lf 160535408967720) (lf 1062947927880466446) (lf 160535408967720) (lf 160535408967720)) (node (lf 22549495889) (lf 8707556835206096961550) (lf 22549495889) (lf 22549495889)) (lf 8658034793) (lf 105564793733166)) (node (node (lf 7449485359) (lf 990906273405468723) (lf 7449485359) (lf 7449485359)) (node (lf 12913153249393756520478) (lf 120958090969136) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 70926889590897) (lf 7896161310237346398232)))) (node (node (node (node (lf 1335429) (lf 954873082634993692) (lf 1335429) (lf 1335429)) (node (lf 62125695688745) (lf 76974940848136) (lf 62125695688745) (lf 62125695688745)) (node (lf 8657838161) (lf 140750776959046) (lf 8657838161) (lf 8657838161)) (lf 3195139)) (node (node (lf 5838725143) (lf 1008916279774150708) (lf 5838725143) (lf 5838725143)) (node (lf 4228341787) (lf 8191345235418162102280) (lf 4228341787) (lf 4228341787)) (node (lf 13282196226605860028456) (lf 9445723845626832846880) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178821)) (node (node (lf 52228882882575) (lf 806222407751811080) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115288670369) (lf 8560136003903971360780) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454063665) (lf 9445732885811436437596) (lf 62129454063665) (lf 62129454063665)) (lf 3375485)) (node (node (lf 128104447402121) (lf 15570231400) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151175) (lf 8781496933888400261134) (lf 5839151175) (lf 5839151175)) (lf 70926889492573) (lf 12885819456))) (node (node (node (lf 11208302727) (lf 6420241649148895789096) (lf 11208302727) (lf 11208302727)) (node (lf 105564995961000) (lf 6936615357632695353352) (lf 105564995961000) (lf 105564995961000)) (node (lf 1153045214564941984) (lf 129757942218856) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326221)) (node (node (lf 1269787) (lf 1116998268758130752) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 6936615359831718608908) (lf 33538661785629) (lf 33538661785629)) (node (lf 909419) (lf 8117504237917893689392) (lf 909419) (lf 909419)) (lf 3293515)) (node (node (lf 8191210140627843072142) (lf 846775145632071692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167271430) (lf 8560280119092047478796) (lf 179226167271430) (lf 179226167271430)) (lf 2056403) (lf 116558433779736)) (node (node (lf 401453) (lf 936836688792412192) (lf 401453) (lf 401453)) (node (lf 8120967193) (lf 8781650056275731136526) (lf 8120967193) (lf 8120967193)) (lf 139104664527069) (lf 126458870415456))) (node (node (node (lf 900803497552822404) (lf 7084333445201925619756) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 417831) (lf 130851011411976) (lf 417831) (lf 417831)) (node (lf 130307766132963) (lf 8707755000186771390490) (lf 130307766132963) (lf 130307766132963)) (lf 3178785)) (node (node (lf 18143888236557) (lf 126457259884646) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401632412) (lf 122055186694156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16913375404) (lf 8781695117560772362300) (lf 16913375404) (lf 16913375404)) (lf 3342685)) (node (node (lf 123708011454621) (lf 1153057303689166860) (lf 123708011454621) (lf 123708011454621)) (node (lf 1958097) (lf 96766553096206) (lf 1958097) (lf 1958097)) (lf 16443547829) (lf 13423149096)) (node (node (lf 7315365933) (lf 990895278289027123) (lf 7315365933) (lf 7315365933)) (node (lf 12839492374438441811996) (lf 103364830920736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9408965512754617893054) (lf 7822194189957278826520))) (node (node (node (lf 1215997190170861574) (lf 864786793483468846) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8120639529) (lf 9445453616455050592264) (lf 8120639529) (lf 8120639529)) (node (lf 9076870068535266394310) (lf 7305703374689027883040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211569)) (node (node (lf 103914654638221) (lf 9150593984532266614870) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819226783) (lf 8117288045344570212364) (lf 12819226783) (lf 12819226783)) (node (lf 70926084202605) (lf 8560280156475442823248) (lf 70926084202605) (lf 70926084202605)) (lf 3342701)) (node (node (lf 6912598055) (lf 12013797408) (lf 6912598055) (lf 6912598055)) (node (lf 15034097864) (lf 8117288046444081840142) (lf 15034097864) (lf 15034097864)) (lf 141303956185273) (lf 123156980039726)) (node (node (lf 4228243471) (lf 1071971067906097203) (lf 4228243471) (lf 4228243471)) (node (lf 1843297) (lf 130853695766576) (lf 1843297) (lf 1843297)) (lf 70926889394241) (lf 9150539907251877609496)))) (node (node (node (node (lf 9463472261) (lf 9371720695450234617886) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 7305541231908302716936) (lf 62126769446953) (lf 62126769446953)) (node (lf 123710025212113) (lf 129756331606096) (lf 123710025212113) (lf 123710025212113)) (lf 3318163)) (node (node (lf 14429642899) (lf 8265006138411358617658) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8560289124092278980616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835899561) (lf 9445732852826087604256) (lf 136904835899561) (lf 136904835899561)) (lf 3293509)) (node (node (lf 88521357615247) (lf 846775145363636232) (lf 88521357615247) (lf 88521357615247)) (node (lf 7121298999747529801888) (lf 8191246158425383026700) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007667) (lf 8781695136252470034526) (lf 1007667) (lf 1007667)) (lf 3359103)) (node (node (lf 128105521160329) (lf 15972810803) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108003719927611542) (lf 8781541969884674048014) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727329366077) (lf 14228717652))) (node (node (node (lf 13356032135) (lf 1035937876733116456) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 8707502788712033533960) (lf 417811) (lf 417811)) (node (lf 7181492323) (lf 140753327095916) (lf 7181492323) (lf 7181492323)) (lf 3260687)) (node (node (lf 50031738707987) (lf 1008922878186094676) (lf 50031738707987) (lf 50031738707987)) (node (lf 95509714816837451367415836) (lf 8190993956846249820172) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68726792478821) (lf 8781587024572645507120) (lf 68726792478821) (lf 68726792478821)) (lf 3244369)) (node (node (lf 53328528793629) (lf 990890333708189708) (lf 53328528793629) (lf 53328528793629)) (node (lf 128107132035271) (lf 8560289126291302236172) (lf 128107132035271) (lf 128107132035271)) (lf 1728691) (lf 136349643374616)) (node (node (lf 499757) (lf 1044923082466983968) (lf 499757) (lf 499757)) (node (lf 1549304248956256280) (lf 9445804900524521013262) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445872513899808129212) (lf 15301738596))) (node (node (node (lf 1155085) (lf 8264979109117012951084) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 7674539163777948139528) (lf 1515687) (lf 1515687)) (node (lf 134156258156770) (lf 8191291202118238208026) (lf 134156258156770) (lf 134156258156770)) (lf 3195173)) (node (node (lf 51129237069837) (lf 139651399532656) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 140746884644876) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574827) (lf 8781587036667273412678) (lf 69826572574827) (lf 69826572574827)) (lf 3277151)) (node (node (lf 1008911880453079192) (lf 16577052686) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630351) (lf 120955809267726) (lf 1630351) (lf 1630351)) (lf 974951) (lf 95669054717996)) (node (node (lf 130304007577741) (lf 936857586157355078) (lf 130304007577741) (lf 130304007577741)) (node (lf 123160135106716) (lf 122056528871456) (lf 123160135106716) (lf 123160135106716)) (lf 70927023841377) (lf 864774698855563288))) (node (node (node (lf 1215997190170861574) (lf 1008916279371497518) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622745) (lf 8560081958509419560968) (lf 12416622745) (lf 12416622745)) (node (lf 1908841) (lf 8707655924293503942688) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 846764701413228684) (lf 1135030259722092640) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221944865) (lf 8781370831999322030092) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129856913489) (lf 8560289163674697580624) (lf 62129856913489) (lf 62129856913489)) (lf 3309935)) (node (node (lf 8486285992611741450374) (lf 12617932860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 8781370833098833657870) (lf 14295916691) (lf 14295916691)) (lf 1121531563521933496) (lf 105565196386356)) (node (node (lf 97318524477583) (lf 1071977669606621276) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332690051105) (lf 120958896275516) (lf 53332690051105) (lf 53332690051105)) (lf 116061638510494949099438144) (lf 9150548914451132366872)))) (node (node (node (node (lf 4764803079) (lf 8265006123018195828766) (lf 4764803079) (lf 4764803079)) (node (lf 97318524526761) (lf 8559919828922833928200) (lf 97318524526761) (lf 97318524526761)) (node (lf 123710025113761) (lf 127558113624156) (lf 123710025113761) (lf 123710025113761)) (lf 3211529)) (node (node (lf 2214797321) (lf 954873085050912832) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026805) (lf 8707908112678497615880) (lf 35738222026805) (lf 35738222026805)) (node (lf 9150634525732254580904) (lf 8781713116566119088160) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227975)) (node (node (lf 105014166282383) (lf 1112516660436992008) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933327044768) (lf 9445624755439914237964) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2007267) (lf 9445795942803289505896) (lf 2007267) (lf 2007267)) (lf 3309953)) (node (node (lf 1044936279962468488) (lf 990876586591281178) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120885333) (lf 8560226076996030562318) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672658288700) (lf 16644636792))) (node (node (node (lf 145137145552902) (lf 8412679160297501147176) (lf 145137145552902) (lf 145137145552902)) (node (lf 1466515) (lf 96766150443016) (lf 1466515) (lf 1466515)) (node (lf 7315693667) (lf 8117360110635189665818) (lf 7315693667) (lf 7315693667)) (lf 3490067)) (node (node (lf 10404369013426366930962) (lf 1144030867007455316) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472891) (lf 9445372553860781031436) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429734148749317144620) (lf 8781641067768174051376) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162451)) (node (node (lf 10625756967207516209176) (lf 1044912086343639052) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 114362699792520) (lf 8707908114877520871436) (lf 114362699792520) (lf 114362699792520)) (lf 8389566517) (lf 95668115193886)) (node (node (lf 7315365933) (lf 891809487940640816) (lf 7315365933) (lf 7315365933)) (node (lf 6376087579) (lf 114359544709146) (lf 6376087579) (lf 6376087579)) (lf 70927023726687) (lf 17046683760))) (node (node (node (lf 147337511141389) (lf 954873083708735532) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466519) (lf 8707556831907562078216) (lf 1466519) (lf 1466519)) (node (lf 61029942616103) (lf 9445669799132769419290) (lf 61029942616103) (lf 61029942616103)) (lf 3522857)) (node (node (lf 51131384602653) (lf 9150548947436481200212) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523341855) (lf 7674539165976971395084) (lf 8523341855) (lf 8523341855)) (node (lf 69826438324327) (lf 8707854103567829532742) (lf 69826438324327) (lf 69826438324327)) (lf 3408231)) (node (node (lf 6778363945) (lf 936847138313863182) (lf 6778363945) (lf 6778363945)) (node (lf 1071978771065127054) (lf 130851414065166) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2023655) (lf 11543642156)) (node (node (lf 129754184654988) (lf 999907980940656710) (lf 129754184654988) (lf 129754184654988)) (node (lf 1826911) (lf 140748226822176) (lf 1826911) (lf 1826911)) (lf 70927023808577) (lf 1008916277895102488))) (node (node (node (lf 10109185075051814371347) (lf 1135002771931398190) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16711688377) (lf 8781496930589865377800) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642343) (lf 7674737335355692335136) (lf 66528037642343) (lf 66528037642343)) (lf 3522871)) (node (node (lf 990895282853224588) (lf 9372081019704308629600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 141300197744829) (lf 8117360102938608271372) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129856716849) (lf 8707908152260916215888) (lf 62129856716849) (lf 62129856716849)) (lf 3506547)) (node (node (lf 7046832169) (lf 13959299123) (lf 7046832169) (lf 7046832169)) (node (lf 6241820755) (lf 8117360104038119899150) (lf 6241820755) (lf 6241820755)) (lf 8523833435) (lf 138550545711156)) (node (node (lf 1071961176731410598) (lf 1071978769118249054) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 70925010329681) (lf 130854501072956) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751809) (lf 9298275989428408090648))))) (node (node (node (node (node (lf 17314234374) (lf 900822190524940316) (lf 17314234374) (lf 17314234374)) (node (lf 1450033) (lf 1153052355081388083) (lf 1450033) (lf 1450033)) (node (lf 6510321697) (lf 127556637229126) (lf 6510321697) (lf 6510321697)) (lf 1157564758855778496)) (node (node (lf 2080579607) (lf 864790092018352180) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8191291192222633558024) (lf 1531963) (lf 1531963)) (node (lf 66527500738601) (lf 8560280130087163756576) (lf 66527500738601) (lf 66527500738601)) (lf 3309885)) (node (node (lf 34636831121423) (lf 1135043453861691504) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557105825) (lf 7305757406889440149516) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129722499121) (lf 8560289170271767347292) (lf 62129722499121) (lf 62129722499121)) (lf 3539321)) (node (node (lf 89464347826477860678582280) (lf 14899634270) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16376365269) (lf 7305757407988951777294) (lf 16376365269) (lf 16376365269)) (lf 2072701) (lf 13423345728))) (node (node (node (lf 4765048839) (lf 1026907583976079390) (lf 4765048839) (lf 4765048839)) (node (lf 864788446912544936) (lf 5682236760618164142088) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 141302345375905) (lf 129757271130206) (lf 141302345375905) (lf 141302345375905)) (lf 3244301)) (node (node (lf 101165338640520) (lf 9150593972437638709312) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977645) (lf 78074720927756) (lf 35738221977645) (lf 35738221977645)) (node (lf 893035) (lf 8560181059691454447664) (lf 893035) (lf 893035)) (lf 3195211)) (node (node (lf 8191075032088930599054) (lf 16577036300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 21744091220) (lf 8781587004781436207116) (lf 21744091220) (lf 21744091220)) (lf 2023635) (lf 95667712540696)) (node (node (lf 163834346553388) (lf 1071955127940530202) (lf 163834346553388) (lf 163834346553388)) (node (lf 8120967253) (lf 8707854072781503954958) (lf 8120967253) (lf 8120967253)) (lf 141304224653533) (lf 123159664394326))) (node (node (node (lf 110511187370117) (lf 9150620980841263448104) (lf 110511187370117) (lf 110511187370117)) (node (lf 134152768102578) (lf 122054918258696) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852630117) (lf 7674737332057157451802) (lf 7852630117) (lf 7852630117)) (lf 3326235)) (node (node (lf 102265051635858) (lf 1035953272043389028) (lf 102265051635858) (lf 102265051635858)) (node (lf 7084401006900703232156) (lf 108861046964236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16913375460) (lf 8781541995173441486908) (lf 16913375460) (lf 16913375460)) (lf 3178845)) (node (node (lf 123708011454623) (lf 1071955127001006092) (lf 123708011454623) (lf 123708011454623)) (node (lf 22146793562) (lf 9445804899425009385484) (lf 22146793562) (lf 22146793562)) (lf 16980549861) (lf 98967321215016)) (node (node (lf 33538393350157) (lf 891816085010481203) (lf 33538393350157) (lf 33538393350157)) (node (lf 12839366271999406669852) (lf 130852219371546) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099734106302) (lf 900806797093486616))) (node (node (node (lf 11544002701) (lf 1117002670294368300) (lf 11544002701) (lf 11544002701)) (node (lf 3825639465) (lf 8191075019440519381000) (lf 3825639465) (lf 3825639465)) (node (lf 131407277777123) (lf 8707863086577828479002) (lf 131407277777123) (lf 131407277777123)) (lf 3326251)) (node (node (lf 103914386186381) (lf 9298185950421209350228) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 6493974566855176880140) (lf 12819325103) (lf 12819325103)) (node (lf 17114718383) (lf 9445777909713082318918) (lf 17114718383) (lf 17114718383)) (lf 3195245)) (node (node (lf 160535408967724) (lf 1071955127135223822) (lf 160535408967724) (lf 160535408967724)) (node (lf 184725470445649) (lf 6493974567954688507918) (lf 184725470445649) (lf 184725470445649)) (lf 8121032761) (lf 13423198254)) (node (node (lf 26941189316623) (lf 999913478498795600) (lf 26941189316623) (lf 26941189316623)) (node (lf 12913288357932669026334) (lf 122057602613296) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 70926889590849) (lf 8265096191712208519192)))) (node (node (node (node (lf 1204359) (lf 8265096193911231774748) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 5682227753418909384712) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223393) (lf 120960238452816) (lf 6510223393) (lf 6510223393)) (lf 3227907)) (node (node (lf 10268893331) (lf 109963243290676) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 8707854069482969071624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108608659657) (lf 8560289137286418513952) (lf 128108608659657) (lf 128108608659657)) (lf 3195205)) (node (node (lf 52231030431759) (lf 12013600776) (lf 52231030431759) (lf 52231030431759)) (node (lf 141300197695665) (lf 8781496932788888633356) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926083956785) (lf 8707908158857985982556) (lf 70926083956785) (lf 70926083956785)) (lf 3391869)) (node (node (lf 101716705222793) (lf 16577790056) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376054855) (lf 8117459183229922230286) (lf 6376054855) (lf 6376054855)) (lf 70926889492541) (lf 136352327729216))) (node (node (node (lf 13355786375) (lf 963880282695057448) (lf 13355786375) (lf 13355786375)) (node (lf 105564995944616) (lf 7305550239107557474312) (lf 105564995944616) (lf 105564995944616)) (node (lf 9445746397716005126304) (lf 130857453863016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162383)) (node (node (lf 50031738724379) (lf 1135012667536048192) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 7305550241306580729868) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941613) (lf 8191291214212866113584) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 8191210140077751713934) (lf 1112492471449255948) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 179227241013254) (lf 8707854071681992327180) (lf 179227241013254) (lf 179227241013254)) (lf 2056371) (lf 123155503644696)) (node (node (lf 4094042157) (lf 936847139521822752) (lf 4094042157) (lf 4094042157)) (node (lf 1549304248956272724) (lf 8707908115977032499214) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139104127525053) (lf 15033303136))) (node (node (node (lf 900812293645844612) (lf 7822203208151649861676) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123072213014) (lf 140746616209416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134706081112293) (lf 8781541976481743814682) (lf 134706081112293) (lf 134706081112293)) (lf 3211553)) (node (node (lf 33537319477275) (lf 1117019164847833190) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298010295745849426076) (lf 127552744914956) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138554371768492) (lf 8117504250012521594950) (lf 138554371768492) (lf 138554371768492)) (lf 3162463)) (node (node (lf 864779649745649816) (lf 9529876494) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1712271) (lf 103363622961166) (lf 1712271) (lf 1712271)) (lf 16443416757) (lf 116559507521576)) (node (node (lf 7315234829) (lf 990895284127760444) (lf 7315234829) (lf 7315234829)) (node (lf 139103322218653) (lf 108862389141536) (lf 139103322218653) (lf 139103322218653)) (lf 2105473) (lf 7822203197156533583896))) (node (node (node (lf 148436083138566) (lf 9298023799943902789678) (lf 148436083138566) (lf 148436083138566)) (node (lf 8120639513) (lf 7305703361494888349704) (lf 8120639513) (lf 8120639513)) (node (lf 9076870068535266394278) (lf 8117360113933724549152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 121506840682637) (lf 9150621006130030886998) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325167) (lf 8191075021639542636556) (lf 17114325167) (lf 17114325167)) (node (lf 62129856946257) (lf 8707854109065387671632) (lf 62129856946257) (lf 62129856946257)) (lf 3162479)) (node (node (lf 11745435815) (lf 16577200160) (lf 11745435815) (lf 11745435815)) (node (lf 5704933395) (lf 8191075022739054264334) (lf 5704933395) (lf 5704933395)) (lf 1153058410315284712) (lf 11677859886)) (node (node (lf 7449600047) (lf 1071971072536854608) (lf 7449600047) (lf 7449600047)) (node (lf 6510338141) (lf 140749300564016) (lf 6510338141) (lf 6510338141)) (lf 70926621089889) (lf 9298113859841822457880)))) (node (node (node (node (lf 9396355205) (lf 7084333437505344225310) (lf 9396355205) (lf 9396355205)) (node (lf 11216124826914795126824) (lf 7674476113383164837896) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 141302345490653) (lf 130855843250256) (lf 141302345490653) (lf 141302345490653)) (lf 3326211)) (node (node (lf 14429708439) (lf 864793390553235514) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 8707863076682223829000) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904835670185) (lf 8707908125872637149216) (lf 136904835670185) (lf 136904835670185)) (lf 3342661)) (node (node (lf 105014166282395) (lf 891811141637423112) (lf 105014166282395) (lf 105014166282395)) (node (lf 9445602264933595545776) (lf 8560181039900245147660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 111830139851395718072385586) (lf 8781713150650979549278) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707)) (node (node (lf 828759099802173576) (lf 15973376110) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1108007568553853078) (lf 9445624756539425865742) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68726792364093) (lf 14362935382))) (node (node (node (lf 7305658333200028598407) (lf 109962437984296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482931) (lf 8781289765007005958152) (lf 1482931) (lf 1482931)) (node (lf 15504023779) (lf 140753461313646) (lf 15504023779) (lf 15504023779)) (lf 3293455)) (node (node (lf 10404224882845128286226) (lf 1035944475950366804) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 95509714830349899516968988) (lf 8559928838321111941132) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68727060930661) (lf 8191345257408394657840) (lf 68727060930661) (lf 68727060930661)) (lf 3260753)) (node (node (lf 53328528777241) (lf 999876089398845452) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147913) (lf 8707863078881247084556) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056518695862450) (lf 138548666662936)) (node (node (lf 368653) (lf 1062947929088426016) (lf 368653) (lf 368653)) (node (lf 6376104027) (lf 87971265249306) (lf 6376104027) (lf 6376104027)) (lf 9335178535360133824700) (lf 139653278580836))) (node (node (node (lf 17985404941) (lf 837764096207568940) (lf 17985404941) (lf 17985404941)) (node (lf 1515671) (lf 8117261021547782684680) (lf 1515671) (lf 1515671)) (node (lf 134156258181349) (lf 8560226083593100328986) (lf 134156258181349) (lf 134156258181349)) (lf 3227941)) (node (node (lf 51131384569883) (lf 8265105231896812109908) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 5903651734897633214476) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574823) (lf 9445669823322025230406) (lf 69826572574823) (lf 69826572574823)) (lf 3318163)) (node (node (lf 1008911880453062808) (lf 806229005224329230) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1958111) (lf 122055320911886) (lf 1958111) (lf 1958111)) (lf 974935) (lf 102266124582956)) (node (node (lf 130304812884109) (lf 990900775847247923) (lf 130304812884109) (lf 130304812884109)) (node (lf 1135030266232471708) (lf 127554087092256) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841345) (lf 9298023787849274884120))) (node (node (node (lf 11745353871) (lf 109962840637486) (lf 11745353871) (lf 11745353871)) (node (lf 16711622837) (lf 8781442887394336833544) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243941) (lf 8781442900588476366880) (lf 62129454243941) (lf 62129454243941)) (lf 3408183)) (node (node (lf 990879889489084556) (lf 1144037459111051360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 70922862567473) (lf 9445453618654073847820) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856913457) (lf 8707863116264642429008) (lf 62129856913457) (lf 62129856913457)) (lf 3342703)) (node (node (lf 1384489) (lf 13288128563) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 9445453619753585475598) (lf 14430134419) (lf 14430134419)) (lf 1153058410315186360) (lf 13423247412)) (node (node (lf 105015240155279) (lf 1153042462899437660) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510338129) (lf 122058407919676) (lf 6510338129) (lf 6510338129)) (lf 141304359002305) (lf 9298122867041077215256)))) (node (node (node (node (lf 1543626759) (lf 864777997390446622) (lf 1543626759) (lf 1543626759)) (node (lf 106114751783085) (lf 8707493781512778776584) (lf 106114751783085) (lf 106114751783085)) (node (lf 141302345490593) (lf 129757136912476) (lf 141302345490593) (lf 141302345490593)) (lf 3227913)) (node (node (lf 88520954929289) (lf 1008916280579457088) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311931) (lf 8781695088973470040072) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117020816129196200) (lf 9445804910420125663264) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260743)) (node (node (lf 122608365609119) (lf 1062947927477813256) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602263833815416992) (lf 8117504218126684389388) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2007251) (lf 9445804952201567518828) (lf 2007251) (lf 2007251)) (lf 85772107743256)) (node (node (lf 1044936280432255112) (lf 990890334647713818) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5839167513) (lf 8707800029585975410702) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672121417788) (lf 17047289982))) (node (node (node (lf 145138219294726) (lf 8486529186987256873000) (lf 145138219294726) (lf 145138219294726)) (node (lf 1482805) (lf 103363220307976) (lf 1482805) (lf 1482805)) (node (lf 827491) (lf 8191147086930162090010) (lf 827491) (lf 827491)) (lf 3162395)) (node (node (lf 10404369013426501148690) (lf 1008923977697722454) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916399599773) (lf 84671790792716) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429788193594314407980) (lf 8707863098672456384560) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211609)) (node (node (lf 88521357631641) (lf 1044933529236733964) (lf 88521357631641) (lf 88521357631641)) (node (lf 1044949476249747592) (lf 8781695091172493295628) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16980582645) (lf 102265185058846)) (node (node (lf 7315234829) (lf 891811144321777712) (lf 7315234829) (lf 7315234829)) (node (lf 104576584825608357357961242) (lf 120956614574106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138711704186634747966) (lf 138555109113976))) (node (node (node (lf 95118293049477) (lf 963880282963492908) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564839) (lf 9445426594857286320136) (lf 1564839) (lf 1564839)) (node (lf 61029808365639) (lf 8191345245313766752282) (lf 61029808365639) (lf 61029808365639)) (lf 3162411)) (node (node (lf 51131384569869) (lf 9298122900026426048596) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 8191048000041778364428) (lf 12953575611) (lf 12953575611)) (node (lf 69826438291503) (lf 8781641079862801956934) (lf 69826438291503) (lf 69826438291503)) (lf 3457383)) (node (node (lf 6778429481) (lf 990890333842407438) (lf 6778429481) (lf 6778429481)) (node (lf 1712209) (lf 140747018862606) (lf 1712209) (lf 1712209)) (lf 2023639) (lf 139649520484396)) (node (node (lf 129754989961356) (lf 1044943977214443590) (lf 129754989961356) (lf 129754989961356)) (node (lf 53332690001951) (lf 103365904662576) (lf 53332690001951) (lf 53332690001951)) (lf 70927023743073) (lf 1026930676404617240))) (node (node (node (lf 10403111059) (lf 1144009971320356910) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 8191246156226359771144) (lf 12416524441) (lf 12416524441)) (node (lf 62129454243881) (lf 8117459193125526880288) (lf 62129454243881) (lf 62129454243881)) (lf 3391803)) (node (node (lf 1302559) (lf 1035953266137808996) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8191147079233580695564) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084186217) (lf 8781695128555888640080) (lf 70926084186217) (lf 70926084186217)) (lf 3539315)) (node (node (lf 3825541129) (lf 13960110160) (lf 3825541129) (lf 3825541129)) (node (lf 761941) (lf 8191147080333092323342) (lf 761941) (lf 761941)) (lf 8523833403) (lf 105565599039546)) (node (node (lf 1071953480082833550) (lf 1153043562411065438) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332689952801) (lf 140750105870396) (lf 53332689952801) (lf 53332689952801)) (lf 141304224555201) (lf 9372062965723380514840))))) (node (node (node (node (node (lf 1106053) (lf 9150422815860589019164) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 1153052358504087662) (lf 62125695688749) (lf 62125695688749)) (node (lf 70925010313297) (lf 129755660517446) (lf 70925010313297) (lf 70925010313297)) (lf 1157563659344150720)) (node (node (lf 2080563219) (lf 9371810779537410097204) (lf 2080563219) (lf 2080563219)) (node (lf 4094124059) (lf 8707800026287440527368) (lf 4094124059) (lf 4094124059)) (node (lf 66528037642281) (lf 8707854082677108604960) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 52229017165839) (lf 1144050653250650224) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197728433) (lf 8117414146134136815628) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084153425) (lf 8707863122861712195676) (lf 70926084153425) (lf 70926084153425)) (lf 3187075)) (node (node (lf 97318121824393) (lf 15570108467) (lf 97318121824393) (lf 97318121824393)) (node (lf 1761367) (lf 8117414147233648443406) (lf 1761367) (lf 1761367)) (lf 68727732019293) (lf 123158187999296))) (node (node (node (lf 9597689991) (lf 1116979577060458526) (lf 9597689991) (lf 9597689991)) (node (lf 97318457409704) (lf 5903597689503081414664) (lf 97318457409704) (lf 97318457409704)) (node (lf 1153045214564942032) (lf 130856782774366) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685)) (node (node (lf 828750302635278472) (lf 9298167925027583557696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 5903597691702104670220) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960547) (lf 8707755012281399296048) (lf 7449960547) (lf 7449960547)) (lf 3244363)) (node (node (lf 8191210140627843104918) (lf 720652909616037900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9445669791436188024844) (lf 1630279) (lf 1630279)) (lf 2023603) (lf 105563317338136)) (node (node (lf 163834346553390) (lf 1153019921233346586) (lf 163834346553390) (lf 163834346553390)) (node (lf 6510256153) (lf 8781641049076476379150) (lf 6510256153) (lf 6510256153)) (lf 141304224653501) (lf 14362214486))) (node (node (node (lf 110512261111941) (lf 1116985074618597416) (lf 110512261111941) (lf 110512261111941)) (node (lf 134153036538034) (lf 127552476479496) (lf 134153036538034) (lf 134153036538034)) (node (lf 893029) (lf 8191246166121964421146) (lf 893029) (lf 893029)) (lf 3440927)) (node (node (lf 102265185853586) (lf 125357748256868) (lf 102265185853586) (lf 102265185853586)) (node (lf 9298023808194401697964) (lf 114358605185036) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 138554371768492) (lf 8560280145480326545468) (lf 138554371768492) (lf 138554371768492)) (lf 3195229)) (node (node (lf 106113677893785) (lf 1071933685114978316) (lf 106113677893785) (lf 106113677893785)) (node (lf 1712327) (lf 84671925010446) (lf 1712327) (lf 1712327)) (lf 16980549845) (lf 102265856147496)) (node (node (lf 59926672416781) (lf 891816092325429308) (lf 59926672416781) (lf 59926672416781)) (node (lf 12839492374438441861148) (lf 140747824168986) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099733975230) (lf 8264852997332330070040))) (node (node (node (lf 94568470126724) (lf 1008900882047959084) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120639541) (lf 8707583853505326350344) (lf 8120639541) (lf 8120639541)) (node (lf 131407277777095) (lf 8781650062872800903194) (lf 131407277777095) (lf 131407277777095)) (lf 3408175)) (node (node (lf 121506572230797) (lf 9298276022413756923988) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 7305631306099873546252) (lf 12819325087) (lf 12819325087)) (node (lf 139654017630382) (lf 9445804931310846591046) (lf 139654017630382) (lf 139654017630382)) (lf 3244397)) (node (node (lf 3154452519) (lf 1153019920428040206) (lf 3154452519) (lf 3154452519)) (node (lf 184725470445649) (lf 6936696425724523053070) (lf 184725470445649) (lf 184725470445649)) (lf 113643749955258445950943288) (lf 116559910174766)) (node (node (lf 34637904994319) (lf 1062963873282097232) (lf 34637904994319) (lf 34637904994319)) (node (lf 12913288357382577635358) (lf 127555160834096) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 70926889525345) (lf 8412670144302153367576)))) (node (node (node (node (lf 1335443) (lf 9298113862040845713436) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 6493884492663606050824) (lf 62125695672361) (lf 62125695672361)) (node (lf 8657838113) (lf 122059750096976) (lf 8657838113) (lf 8657838113)) (lf 3252619)) (node (node (lf 10671562903) (lf 9298167918430513791028) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 8781641045777941495816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835915977) (lf 8707863089876363362336) (lf 136904835915977) (lf 136904835915977)) (lf 3227973)) (node (node (lf 86441664369572614550798358) (lf 806229004821676040) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695649) (lf 7674737324360576057356) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007733) (lf 8781713149551467921500) (lf 1007733) (lf 1007733)) (lf 3416479)) (node (node (lf 128105521225897) (lf 15839158380) (lf 128105521225897) (lf 128105521225897)) (node (lf 1108007568553951430) (lf 8191246159524894654478) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889361469) (lf 138551351017536))) (node (node (node (lf 11208351879) (lf 1008916278968844328) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 8190993954647226564616) (lf 434227) (lf 434227)) (node (lf 1153045214564843680) (lf 140753058660456) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211535)) (node (node (lf 50029859659795) (lf 1144019866925006912) (lf 50029859659795) (lf 50029859659795)) (node (lf 95507501207548606221221916) (lf 7674485122781442850828) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129722712165) (lf 8560226095687728234544) (lf 62129722712165) (lf 62129722712165)) (lf 3178833)) (node (node (lf 1318945) (lf 891811141905858572) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 8781641047976964751372) (lf 127008023060679) (lf 127008023060679)) (lf 1859795) (lf 125354526933016)) (node (node (lf 3288702989) (lf 990879885126164512) (lf 3288702989) (lf 3288702989)) (node (lf 1549291054145634328) (lf 8781695092272004923406) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445872513900345131196) (lf 136354475212896))) (node (node (node (lf 900812294652502150) (lf 783720900679024684) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515699) (lf 6493947543058389352456) (lf 1515699) (lf 1515699)) (node (lf 129757943210210) (lf 9445624763136495632410) (lf 129757943210210) (lf 129757943210210)) (lf 3277089)) (node (node (lf 51129505521691) (lf 136352864600176) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298023808193998979228) (lf 129751768203276) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1957999) (lf 8191291226307494019142) (lf 1957999) (lf 1957999)) (lf 3211615)) (node (node (lf 1008894837821505688) (lf 12013649934) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1827015) (lf 108861181181966) (lf 1827015) (lf 1827015)) (lf 991351) (lf 11275206696)) (node (node (lf 103915728511117) (lf 1071960072789655603) (lf 103915728511117) (lf 103915728511117)) (node (lf 139103053717661) (lf 114359947362336) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841401) (lf 7822284261949826400280))) (node (node (node (lf 148437156880390) (lf 9371810776238875213870) (lf 148437156880390) (lf 148437156880390)) (node (lf 12953526453) (lf 7674638242969750470664) (lf 12953526453) (lf 12953526453)) (node (lf 9076870068535266164902) (lf 8191147090228696973344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326257)) (node (node (lf 121508719763613) (lf 1144031961552912470) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 8560009903114404757516) (lf 1581121) (lf 1581121)) (node (lf 62129856946225) (lf 8781641085360360095824) (lf 62129856946225) (lf 62129856946225)) (lf 3211631)) (node (node (lf 15503532199) (lf 11811577904) (lf 15503532199) (lf 15503532199)) (node (lf 12470404365078758055954) (lf 8560009904213916385294) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 9445854497302812360888) (lf 138550143057966)) (node (node (lf 7449468943) (lf 999920075568562268) (lf 7449468943) (lf 7449468943)) (node (lf 53332690051153) (lf 108864268189756) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089857) (lf 9371900836136794882072)))) (node (node (node (node (lf 1105927) (lf 6862999530218191224862) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 8117197971152999383048) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123710025212065) (lf 140751448047696) (lf 123710025212065) (lf 123710025212065)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 9298167921729048674362) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 8781650052977196253192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117020816129425576) (lf 8781695102167609573408) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162439)) (node (node (lf 122606352326811) (lf 990890333439754248) (lf 122606352326811) (lf 122606352326811)) (node (lf 9445602264933595545760) (lf 8707754992490189996044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023669) (lf 9445804944504986124382) (lf 2023669) (lf 2023669)) (lf 3408255)) (node (node (lf 1044936280432255142) (lf 17181335680) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9076798001593970114710) (lf 8117504219226196017166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658419804) (lf 15302459492))) (node (node (node (lf 1122313) (lf 1117002670025932840) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 84671522357256) (lf 1532083) (lf 1532083)) (node (lf 126459139874978) (lf 7305703371390492999706) (lf 126459139874978) (lf 126459139874978)) (lf 3326223)) (node (node (lf 10404368998033204142098) (lf 116561655234644) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187757) (lf 8707502790911056789516) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129722662957) (lf 8560280138883256778800) (lf 62129722662957) (lf 62129722662957)) (lf 3293521)) (node (node (lf 10625756950164884652056) (lf 999897532962947084) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128107132035209) (lf 8781650055176219508748) (lf 128107132035209) (lf 128107132035209)) (lf 8389599349) (lf 139648178307096)) (node (node (lf 892973) (lf 1071955128343183392) (lf 892973) (lf 892973)) (node (lf 8255152219) (lf 96767358402586) (lf 8255152219) (lf 8255152219)) (lf 9445872510601273245884) (lf 16643981424))) (node (node (node (lf 17985536013) (lf 864785693971841068) (lf 17985536013) (lf 17985536013)) (node (lf 1564851) (lf 8191047997842755108872) (lf 1564851) (lf 1564851)) (node (lf 1892455) (lf 8707800036183045177370) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 33537319477261) (lf 8412679184486756958292) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228243487) (lf 6936669403027247153164) (lf 4228243487) (lf 4228243487)) (node (lf 62129856897071) (lf 8191345269503022563398) (lf 62129856897071) (lf 62129856897071)) (lf 3342687)) (node (node (lf 124256760676515) (lf 806232303759261710) (lf 124256760676515) (lf 124256760676515)) (node (lf 1826959) (lf 127552879132686) (lf 1826959) (lf 1826959)) (lf 2040055) (lf 105564659515436)) (node (node (lf 103365905588364) (lf 990900781685899334) (lf 103365905588364) (lf 103365905588364)) (node (lf 138553499295900) (lf 129753110380576) (lf 138553499295900) (lf 138553499295900)) (lf 70927023808625) (lf 954873082366558232))) (node (node (node (lf 95668115988614) (lf 954858786031042606) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953526441) (lf 8117414143935113560072) (lf 12953526441) (lf 12953526441)) (node (lf 66527500755045) (lf 8560136014899087638560) (lf 66527500755045) (lf 66527500755045)) (lf 3424567)) (node (node (lf 990895282853224602) (lf 9298276029010826690656) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 70922862567457) (lf 7305703363693911605260) (lf 70922862567457) (lf 70922862567457)) (node (lf 70926084202577) (lf 8781650092559614853200) (lf 70926084202577) (lf 70926084202577)) (lf 3482023)) (node (node (lf 2751782921) (lf 13289021510) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 7305703364793423233038) (lf 1744981) (lf 1744981)) (lf 8523849851) (lf 116560312827956)) (node (node (lf 131404458762415) (lf 1112516666208354398) (lf 131404458762415) (lf 131404458762415)) (node (lf 8657838175) (lf 127555966140476) (lf 8657838175) (lf 8657838175)) (lf 141304358772929) (lf 9371909843336049639448)))) (node (node (node (node (lf 2617368583) (lf 1117002669354844190) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783081) (lf 8781280757807751200776) (lf 106114751783081) (lf 106114751783081)) (node (lf 141302345474257) (lf 130856648556636) (lf 141302345474257) (lf 141302345474257)) (lf 3326217)) (node (node (lf 101715631349897) (lf 109964048597056) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504349) (lf 8781713103371979554824) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117020815994978472) (lf 7674737344151785357360) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3293511)) (node (node (lf 87421577519247) (lf 1153019920025387016) (lf 87421577519247) (lf 87421577519247)) (node (lf 21744091220) (lf 8191291194421656813580) (lf 21744091220) (lf 21744091220)) (lf 2007219) (lf 86871619387416)) (node (node (lf 163831125229612) (lf 1044933530176258074) (lf 163831125229612) (lf 163831125229612)) (node (lf 8120967255) (lf 8781587005880947834894) (lf 8120967255) (lf 8120967255)) (lf 114852675792886373586534460) (lf 123159530176596))) (node (node (node (lf 145138219417609) (lf 1026913081534218280) (lf 145138219417609) (lf 145138219417609)) (node (lf 11363716799950966136882) (lf 108860778528776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7315726437) (lf 8707655920994969059354) (lf 7315726437) (lf 7315726437)) (lf 3195163)) (node (node (lf 837756402579759250) (lf 1117010368754810966) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021037) (lf 87970325725196) (lf 139100906021037) (lf 139100906021037)) (node (lf 13429788191944845590572) (lf 8781650074967428808752) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227993)) (node (node (lf 106113677910173) (lf 1044912087350706188) (lf 106113677910173) (lf 106113677910173)) (node (lf 127556839325832) (lf 9445777877827245113356) (lf 127556839325832) (lf 127556839325832)) (lf 16712114405) (lf 125354929586206)) (node (node (lf 4094042157) (lf 891809491229130800) (lf 4094042157) (lf 4094042157)) (node (lf 1810525) (lf 122056126218266) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894) (lf 139654620758136))) (node (node (node (lf 94568470126724) (lf 1026930677746794540) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564823) (lf 6493974564656153624584) (lf 1564823) (lf 1564823)) (node (lf 108203214782563847118798918) (lf 8707854079378573721626) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195179)) (node (node (lf 88521223397517) (lf 8412724220483030745172) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 8559982881516640485388) (lf 12953575599) (lf 12953575599)) (node (lf 13503584177088541573222) (lf 8781650087062056714310) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539303)) (node (node (lf 6778429485) (lf 999897533097164814) (lf 6778429485) (lf 6778429485)) (node (lf 184725470445649) (lf 6493947546356924235790) (lf 184725470445649) (lf 184725470445649)) (lf 2039929) (lf 98967723868206)) (node (node (lf 1433647) (lf 1112516664597741638) (lf 1433647) (lf 1433647)) (node (lf 69825364451359) (lf 108863462883376) (lf 69825364451359) (lf 69825364451359)) (lf 70927023743041) (lf 109961364242456))) (node (node (node (lf 14161240211) (lf 8264979113515059462196) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 8560181037701221892104) (lf 16711622825) (lf 16711622825)) (node (lf 66527500754985) (lf 8191291205416773091360) (lf 66527500754985) (lf 66527500754985)) (lf 3440955)) (node (node (lf 18144022454287) (lf 9150621013826612281444) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197744817) (lf 8560081960708442816524) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129722695761) (lf 9445777915210640457808) (lf 62129722695761) (lf 62129722695761)) (lf 3252619)) (node (node (lf 7046766601) (lf 13959618640) (lf 7046766601) (lf 7046766601)) (node (lf 14765695186) (lf 8560081961807954444302) (lf 14765695186) (lf 14765695186)) (lf 17114833147) (lf 13423296570)) (node (node (lf 1071961176731410574) (lf 1062977067421630568) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 70925010329633) (lf 114362497499206) (lf 70925010329633) (lf 70925010329633)) (lf 141303956119745) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 1204357) (lf 9371810766343270563868) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 5239505895649074839560) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555735073) (lf 130855172161606) (lf 53332555735073) (lf 53332555735073)) (lf 3162371)) (node (node (lf 5838659603) (lf 954873084245606452) (lf 5838659603) (lf 5838659603)) (node (lf 8254890043) (lf 8781587002582412951560) (lf 8254890043) (lf 8254890043)) (node (lf 13282160193960349040680) (lf 8781641058972081029152) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567)) (node (node (lf 52228882915343) (lf 1144052852273938544) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197728417) (lf 8191201122429109239820) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084153393) (lf 8781650099156684619868) (lf 70926084153393) (lf 70926084153393)) (lf 3219847)) (node (node (lf 128104984289447) (lf 15570722920) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376054867) (lf 8560136005003482988558) (lf 6376054867) (lf 6376054867)) (lf 68727732019261) (lf 125357211287616))) (node (node (node (lf 10134560903) (lf 1144001175227334686) (lf 10134560903) (lf 10134560903)) (node (lf 105564995961004) (lf 6493893499862860808200) (lf 105564995961004) (lf 105564995961004)) (node (lf 1013431976714698912) (lf 140752387571806) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293453)) (node (node (lf 101165808427144) (lf 9371954901322555981888) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723839311901) (lf 6493893502061884063756) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255299691) (lf 8781541988576371720240) (lf 8255299691) (lf 8255299691)) (lf 3260747)) (node (node (lf 8191210140627843104910) (lf 720652914179440652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179227241136199) (lf 8191345237617185357836) (lf 179227241136199) (lf 179227241136199)) (lf 2056419) (lf 13423018008)) (node (node (lf 1417261) (lf 891811143248035872) (lf 1417261) (lf 1417261)) (node (lf 8120868889) (lf 8560289127390813863950) (lf 8120868889) (lf 8120868889)) (lf 141304224522429) (lf 136353804124246))) (node (node (node (lf 756688309476966532) (lf 1144006672785473576) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 516147) (lf 129751499767816) (lf 516147) (lf 516147)) (node (lf 958565) (lf 8560181047596826542106) (lf 958565) (lf 958565)) (lf 3490079)) (node (node (lf 1286173) (lf 1117018065336205412) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697948) (lf 120955675049996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906668716) (lf 8781641074365243818044) (lf 15906668716) (lf 15906668716)) (lf 3277149)) (node (node (lf 123705863938201) (lf 1153019920293822476) (lf 123705863938201) (lf 123705863938201)) (node (lf 1827025) (lf 87970459942926) (lf 1827025) (lf 1827025)) (lf 16443547861) (lf 105564391079976)) (node (node (lf 4094009357) (lf 891816088298897468) (lf 4094009357) (lf 4094009357)) (node (lf 12839492372788973043740) (lf 96767761055776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881518900173848766) (lf 7822176175558769311768))) (node (node (node (lf 1171471) (lf 1135001672419770412) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 8781370829800298774536) (lf 4362543145) (lf 4362543145)) (node (lf 128108608413863) (lf 9445795899922336022554) (lf 128108608413863) (lf 128108608413863)) (lf 3178801)) (node (node (lf 121508719730843) (lf 1008923971792142422) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 7674566187574735667212) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946281) (lf 8191345275000580702288) (lf 62129856946281) (lf 62129856946281)) (lf 3309933)) (node (node (lf 6912548903) (lf 12013748250) (lf 6912548903) (lf 6912548903)) (node (lf 184725470445649) (lf 7674566188674247294990) (lf 184725470445649) (lf 184725470445649)) (lf 141303956283625) (lf 117659421818926)) (node (node (lf 61026184060943) (lf 1112518864292118608) (lf 61026184060943) (lf 61026184060943)) (node (lf 1144037465621446814) (lf 129754184122416) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889525313) (lf 954846691403137048)))) (node (node (node (node (lf 89070240841860) (lf 6862963501421172195358) (lf 89070240841860) (lf 89070240841860)) (node (lf 62126769446957) (lf 6936606350433440595976) (lf 62126769446957) (lf 62126769446957)) (node (lf 70925010214945) (lf 127557308317776) (lf 70925010214945) (lf 70925010214945)) (lf 3293443)) (node (node (lf 14429659287) (lf 1135006070466281524) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 9445723832432693313544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 136904835899593) (lf 8781650066171335786528) (lf 136904835899593) (lf 136904835899593)) (lf 3260741)) (node (node (lf 88521357615255) (lf 806232303356608520) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197630113) (lf 8117459182130410602508) (lf 141300197630113) (lf 141300197630113)) (node (lf 958515) (lf 9445804943405474496604) (lf 958515) (lf 958515)) (lf 3441021)) (node (node (lf 128104984289417) (lf 16577822828) (lf 128104984289417) (lf 128104984289417)) (node (lf 1108007568553951382) (lf 8707754993589701623822) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366109) (lf 139650862661696))) (node (node (node (lf 13355835527) (lf 1026930677478359080) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 8559928836122088685576) (lf 483379) (lf 483379)) (node (lf 6913040483) (lf 130857722298476) (lf 6913040483) (lf 6913040483)) (lf 3244303)) (node (node (lf 50031738740763) (lf 9298276011418640646208) (lf 50031738740763) (lf 50031738740763)) (node (lf 95509714830349899919622172) (lf 8117206980551277395980) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68727060930667) (lf 8707800048277673082928) (lf 68727060930667) (lf 68727060930667)) (lf 3211601)) (node (node (lf 18144022470681) (lf 936847138179645452) (lf 18144022470681) (lf 18144022470681)) (node (lf 1035945575462789254) (lf 9445723834631716569100) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1859763) (lf 10201464856)) (node (node (lf 7315267629) (lf 1044923081459916832) (lf 7315267629) (lf 7315267629)) (node (lf 1549304248956272664) (lf 8781713106670514438158) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445872513900345000124) (lf 139653010145376))) (node (node (node (lf 900812294652502148) (lf 810742498443296812) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564857) (lf 6936669400828223897608) (lf 1564857) (lf 1564857)) (node (lf 134155989721314) (lf 8117504225823265783834) (lf 134155989721314) (lf 134155989721314)) (lf 3326241)) (node (node (lf 33537051025421) (lf 138551887888496) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (node (lf 62129856929895) (lf 8707800060372300988486) (lf 62129856929895) (lf 62129856929895)) (lf 3244383)) (node (node (lf 1008911880453079196) (lf 9530433550) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1958087) (lf 114358739402766) (lf 1958087) (lf 1958087)) (lf 1040503) (lf 138549740404776)) (node (node (lf 130304812916909) (lf 1071960077420576828) (lf 130304812916909) (lf 130304812916909)) (node (lf 138553499295956) (lf 120957017227296) (lf 138553499295956) (lf 138553499295956)) (lf 70927023841393) (lf 8412580072309605793816))) (node (node (node (lf 148437157003279) (lf 954873083842953262) (lf 148437157003279) (lf 148437157003279)) (node (lf 12416622761) (lf 8191147077034557440008) (lf 12416622761) (lf 12416622761)) (node (lf 9076870067985174806694) (lf 8560081971703559094304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 121508719730829) (lf 1117015860944175200) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222010401) (lf 8707583855704349605900) (lf 35738222010401) (lf 35738222010401)) (node (lf 70926084202601) (lf 9445723872015111913552) (lf 70926084202601) (lf 70926084202601)) (lf 3285391)) (node (node (lf 15503581351) (lf 12013928496) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 8707583856803861233678) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664) (lf 102266661453876)) (node (node (lf 91277957943850287122137102) (lf 1044956071842349148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 70925010329693) (lf 114361826410556) (lf 70925010329693) (lf 70925010329693)) (lf 70926084087873) (lf 8265105198911463276568)))) (node (node (node (node (lf 1006706695) (lf 900822190659158046) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333661736) (lf 8190984947447971807240) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 141302345490641) (lf 122060555403356) (lf 141302345490641) (lf 141302345490641)) (lf 3178761)) (node (node (lf 1253401) (lf 1135009369001164858) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 9445732839631948070920) (lf 1548349) (lf 1548349)) (node (lf 1049465172316979368) (lf 9445777888822361391136) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211591)) (node (node (lf 88521357582479) (lf 1044933528968298504) (lf 88521357582479) (lf 88521357582479)) (node (lf 9445602264933595480224) (lf 8781541968785162420236) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056437) (lf 8781713156148537688168) (lf 2056437) (lf 2056437)) (lf 3441023)) (node (node (lf 1044931881915957384) (lf 846761396367941658) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510272597) (lf 8191291195521168441358) (lf 6510272597) (lf 6510272597)) (lf 114852675792889672658419772) (lf 1638512))) (node (node (node (lf 1188972293469052934) (lf 8412670153098246389800) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466531) (lf 87970057289736) (lf 1466531) (lf 1466531)) (node (lf 1876069) (lf 7674638252865355120666) (lf 1876069) (lf 1876069)) (lf 3391763)) (node (node (lf 10404369013426501156891) (lf 1117009269243183188) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187741) (lf 8781289767206029213708) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788193594314408036) (lf 8707854091473201627184) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673)) (node (node (lf 10625756967207516225564) (lf 1112511163147206668) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127557309112518) (lf 9445732841830971326476) (lf 127557309112518) (lf 127557309112518)) (lf 8121131061) (lf 86871887822876)) (node (node (lf 4094009357) (lf 1153019921635999776) (lf 4094009357) (lf 4094009357)) (node (lf 6241869851) (lf 103364428267546) (lf 6241869851) (lf 6241869851)) (lf 2089087) (lf 16912449648))) (node (node (node (lf 147337511141389) (lf 9371810775139363586092) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466535) (lf 8559982879317617229832) (lf 1466535) (lf 1466535)) (node (lf 61029942616135) (lf 8781587012478017601562) (lf 61029942616135) (lf 61029942616135)) (lf 3375401)) (node (node (lf 51129505521677) (lf 963886876006727764) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 7305604284502109274124) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 8560280150977884684358) (lf 69826572574767) (lf 69826572574767)) (lf 3514795)) (node (node (lf 3557138473) (lf 846775145766289422) (lf 3557138473) (lf 3557138473)) (node (lf 1958031) (lf 129751902421006) (lf 1958031) (lf 1958031)) (lf 2089207) (lf 13423181868)) (node (node (lf 129754989985965) (lf 990900777659367494) (lf 129754989985965) (lf 129754989985965)) (node (lf 138553297895580) (lf 130852622024736) (lf 138553297895580) (lf 138553297895580)) (lf 70927023808609) (lf 963880281621315608))) (node (node (node (lf 1204243) (lf 1008901981559586862) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 8191201120230085984264) (lf 12953526425) (lf 12953526425)) (node (lf 57731273498665) (lf 8781496943784004911136) (lf 57731273498665) (lf 57731273498665)) (lf 3473719)) (node (node (lf 990895282651873420) (lf 9372063005305799114848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862469153) (lf 7674638245168773726220) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926084202545) (lf 9445732879214366670928) (lf 70926084202545) (lf 70926084202545)) (lf 3391859)) (node (node (lf 3288670217) (lf 13288529990) (lf 3288670217) (lf 3288670217)) (node (lf 696403) (lf 7674638246268285353998) (lf 696403) (lf 696403)) (lf 8389615675) (lf 12080513076)) (node (node (lf 855780697969049742) (lf 1071978764487606323) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510338081) (lf 129754989428796) (lf 6510338081) (lf 6510338081)) (lf 141304224751841) (lf 9150593950447406153752)))) (node (node (node (node (lf 4764852231) (lf 1008893185466564638) (lf 4764852231) (lf 4764852231)) (node (lf 106114751766697) (lf 9445363544462503018504) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890896033) (lf 140752253354076) (lf 123709890896033) (lf 123709890896033)) (lf 3178765)) (node (node (lf 87971199107208) (lf 8265096213702441074752) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860085) (lf 9445795890026731372552) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 8117459201921619902512) (lf 7449976939) (lf 7449976939)) (lf 3342663)) (node (node (lf 105014032031887) (lf 806222408020246540) (lf 105014032031887) (lf 105014032031887)) (node (lf 2654292) (lf 8560226075896518934540) (lf 2654292) (lf 2654292)) (lf 2056439) (lf 92369177608216)) (node (node (lf 163834346455084) (lf 1062947928685772826) (lf 163834346455084) (lf 163834346455084)) (node (lf 6510272537) (lf 9445669792535699652622) (lf 6510272537) (lf 6510272537)) (lf 139105067180253) (lf 125358553464916))) (node (node (node (lf 110512261111943) (lf 9150611973642008690728) (lf 110512261111943) (lf 110512261111943)) (node (lf 103366442524850) (lf 114358336749576) (lf 103366442524850) (lf 103366442524850)) (node (lf 7315726437) (lf 8781442897289941483546) (lf 7315726437) (lf 7315726437)) (lf 3277083)) (node (node (lf 86871888846994) (lf 123158725001312) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115557073053) (lf 96766418878476) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788193594314358828) (lf 8781695110963702595632) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277145)) (node (node (lf 106113677910169) (lf 1112516660705427468) (lf 106113677910169) (lf 106113677910169)) (node (lf 127557309112456) (lf 8781713105571002810380) (lf 127557309112456) (lf 127557309112456)) (lf 16712114389) (lf 94569274638376)) (node (node (lf 3288702989) (lf 1044933531652653104) (lf 3288702989) (lf 3288702989)) (node (lf 51133398294557) (lf 127553684439066) (lf 51133398294557) (lf 51133398294557)) (lf 141304358887647) (lf 139654889193596))) (node (node (node (lf 10470137988) (lf 1035937877001551916) (lf 10470137988) (lf 10470137988)) (node (lf 1368215) (lf 6936696422425988169736) (lf 1368215) (lf 1368215)) (node (lf 108203214782563847118798886) (lf 8781641055673546145818) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244331)) (node (node (lf 103914654638235) (lf 9150593983432754987092) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575583) (lf 8781343810401557757964) (lf 12953575583) (lf 12953575583)) (node (lf 13503521126143666995246) (lf 9445732873716808532038) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309929)) (node (node (lf 160535408902184) (lf 1044933529370951694) (lf 160535408902184) (lf 160535408902184)) (node (lf 22549364817) (lf 7674539167076483022862) (lf 22549364817) (lf 22549364817)) (lf 8121131113) (lf 102266258800686)) (node (node (lf 3288719375) (lf 1062958375723958342) (lf 3288719375) (lf 3288719375)) (node (lf 12913288357932669026390) (lf 114361021104176) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 70927023611969) (lf 1117002668952191000))) (node (node (node (lf 945853788618670227) (lf 837768494254080052) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622809) (lf 9445624753240890982408) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642341) (lf 8781587015776552484896) (lf 66528037642341) (lf 66528037642341)) (lf 3506491)) (node (node (lf 52229017165851) (lf 1117018059967430756) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197744801) (lf 8707655913298387664908) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084186193) (lf 8781713142954398154832) (lf 70926084186193) (lf 70926084186193)) (lf 3424633)) (node (node (lf 31339370061833) (lf 16577593424) (lf 31339370061833) (lf 31339370061833)) (node (lf 16376307922) (lf 8707655914397899292686) (lf 16376307922) (lf 16376307922)) (lf 16980598971) (lf 12483166266)) (node (node (lf 8781505959783715618958) (lf 1071986465699643500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510321745) (lf 120959567364166) (lf 6510321745) (lf 6510321745)) (lf 1157564759124410560) (lf 8486285986010308657180))))))
set_option maxRecDepth 524288 in
private def p26781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc12546398cea092a31bc673049501e631c80788c1318dc03c40038c12000a309c6130005183e30780028c17182c00146078c0e000a6b8c0dd00bd35762aa8d8e89af0b5c26b41fd8aae07f213ec27d1ae11fc62aa8d5c8fd315543f845c98aaa1fa20b6c55902d917062ab85c0852b08d414a4293846a0a4a2e3c5570b91170e2ab85c28ae315542b8456d8aaa15b22b5c5550ad5156e2ab85c680ff08e403f416f8ab205ba237c55908dd11a62ac846888db15642364155846e05521c6c55b07190e562ad8394871f156c1c743938ab60e4a235c52508d51f4e24887d28aa715342a94e1f86ea0f42368c6ef0da1387634586188de31b4c3784e1b8b72138270cc1cb1c2f11146a84e158c3218b401c806b012e03ec0a641f585f607d41144e1388aa125a708c3210fea12e2707c0eb1ba51876342861c8c53014c31486850d6e0d82027c18f009b0134002804e9c1b164c1e241398132100c09c4e0b803237ea37bc24b0a261bdc339419183220982320c6610c8119e612586870cf118f6383863c9c1309d41884e07893a126c219846e8acf159c3024e058a063012701c6190c431c1c3104de185ee2fea148c23505211b1e36386ef0d1d196e6f0865a9ab3356410a4e01862e1e226ffc0d5159137f630c8dfb813200e26fcc78f0f0a175c3c54df785e208526facac501b6302a336c6850cd915a613085690bfd37ce1428c588c8f1b5c3234df181321c926f7c0cb177137b620183c29bd7026401e4de98d8a1aba6f3cdbb00a937961bd8d7c9bc709741884de18e0a1a226efc16b03f13776345864a851f08d41474ddb8d6e193e342864e9bb30bc409b42ff85fe09842b486049baf1f3c4294dd58afe0a3a6e9c01100bd37461fb8dcf813204e26d2cda50cb5373613b83109b970fbc1e24dc99aae1b826e3c6850c511936377864c9b8b196c38286668d8b1c1c36243918ab60e426e1c40b06cd37066a683c49b7f103c1b34dbd88120d9a6ddc6290d0a1adc1b34db981d6017a6dbc1771b6b0d9c10b8db38cd61ad2235c2570a5e11aa480c0ed02a518fe377863e861b240402a42ff85fe0c341304db1847208dc0074901920212ea6d7c3ff0816320267bc3ff164d33be14287528cd71b4c3354401880233bc1f983ff1a1133be2008cef07d633da200c3f5081210046734dad800e0192024c04b009209ec0504dab822e04641304da9880e0d9a373c6d30dcd19c62ab82e70ce117162ab85c489af15d42a785cf09ae16ea146c2350519369e01c862b8c56369638286169b47094c127812a9b4310541ea4d9f802e015431087070c3200e2355c6ab068536761af8d9b863e366634586ae9b2f01546cac35f1b2718a434286b6851b0b94146456f8aaa15ba1c1c5550705186e37e861a8ae715542b94d9186ea0f3a371c7070dc534ce2aa8d329b1f09fc699428b845e0a2a389c253049e0482388c7130e2136362aa827d0ad9362e1dc8107016936260a483169b0f0dec18f4d859aee01526c1c62d0d171c1c3454d818b560f526bfc63b0c3d35f66bc80528707124c1c14d7b80aa35e618f8d778c521a143494d7584be04826b9c6990dfa18ba337c7010cdd357e2aa827d1abd35c62aa84910ad935be2aa8d5e847b08b411e4d6d8aae15f42e04d6b81fe2d126b4c10717651bfe38086fe848b08cc1224d6781922eda093cbb3019e2f22091c12304ba049a6b2c1351ac71884383864a8deb2edc0688bf08db71bd436d4d618aaa1504139856c8ce316042e246158c2a19c41254d5f8a7615b2694c52b04c12bfe2a48242848308cc12042438466090a482c1b3036a2bfa0fec57d0b8507ee0fd825b03f9240e1b7837e8b6b08d4147851f04c108fe119823e8b6316d428b85b08fdf08d42bf82928fa7155429e87e88f9f08d414644538fa21f3c25987d2889b15543f7431b889a146422940a786f62d4204fc0a704a6027a18bc31b049e0c5a454c34300b234a435047fb8b4618141e7827d0a7e15c23fbc8a711e617b447b46df9152240c2e9890485fb0c2c17e8260890f1a4424386118c221b7a21fc43f1aa61fd6372868d8dfa1a32189c25b06251fc613c85728d771a2c38386ba8a3715541c1c27d0ae5066e0cd825d0b8d0df61be851b0705066e2ab838f0a5217020b6c16d08d9065e0cb825103351fa613e85708fc31f843f487f1072e1fda3f7c27f0ae11f861d187ef07321f8a1d1c39d07461f823f6c7fb0fea0e643f64d5d8a7a15aa6adc2131ab3188438386689aaf1c1432d4d558c3e1a2418f837500b2031c1eb4d53887a0c826a8c0550c1b188c306868d0641353e3128d4d8dde1b1a6a5c445064135260be803a8cc318443304d4784ea064a6a2c32102c6350e34886558da619526a0c3490696080232ec7070cb934fe00f8d3d83ce01b269dc06d1a43348432e4845908a015269cc1771a6f006401d4d35895207840cf4d338a7615ba698c18f00950656025804904f6065237bc70d0ded1a5638286949a5f13b425c4d2d894612e2695c65b1a531c1430f4d27803e01b2692c7050c55348e04d82608c771c1431d4d218e0e18b2480c6e70da6189a422c15f0c46194e37e8652887f10fc25c429185ce1604148416f82de11ba421c84512021204421484588e611dc4224d1f88e62332475c18d030e09822a9c5510aa623aa68ec42f08bd) (q (ReplayFast.packedGroup 6 0xe9c1cf839b11bd0e9e46c83a511d10e8e1d383a30742234a240c82f0902231424188cc8903120424288c6905f20cc41a847f105d3e56003800501293e4e24f86729f23140c1b14f8f9e420d8a7c6c0d71af93e2e1d986769f13188c310868d0d5e0c7c1af837507d20f4a7c3c01f06553e161ff835e9f0703240e280569f0300447704f7f8b720f8a7bec0ef1ef707340314f79800e017a7bbc303044d3dd607080be9ee71b1c1e34f71850a1aac33181a09edf0dec7b6c31f0d8e0f0a724ce49017d3dae31380549ed3128c0d14f6780320ca27b2c3ff06f636727b1c0d100a53d862ad85c1049e145c2b745bb85ae16ea7afc1e103413d7607583d09eb7180c300853b0b913d6628a852306fd20c67ac8835106211d44174f599eb2120c23e88c29eb3232c23b88c69eaf1ac41b04f558a060d827a9c3611e4601b26e5c3b31b953c0608383b91e0201aa7a8c4f106c13d3e00c8f4d8e1a13c478983609e9710147a4c4f506b93d1e2c184c89e8b03841e84f439e460d7a7a0cf3f1b27364c78d4f3f81ae014a705c40b1c163cf678b835e9e7703ac75b4f398506030a725ce4b0c2d3cde1a18d4d07813cd62aa84949cf306cc73c4f3381c23cca76ece3d07663b72754c5a31d513cce08a814e9e630154796c6211e5a3cbe357835e9e5b006430f86230d2a186c01c839f06513cae187822a9e53101c793c0fd1e4b3c7c1af4f238c6a1ada790c6730d593c7e3568d2508c53c7607e806a9e37101c1af4f198d5a0d7278bc61d0d6d18de00186090c6d3c1e783832a908b05f40d988449e2b168c1e74f0f9e163a7c7874f138d321ac2788cd9300a53c3e00c86190d2e3c36195847b1a6d3c2e1b08d9300a93c261db86769e0f11dc69b46679a4a199a782c41307a9350e6a183209e071a2c18f4f018c6a1aaa2a4c54904813bfe77d83209dfb0e2c1f04efb9a86057a6f6c37b1bda1b1c18f4ef982e6089277bc6e70ce93bd622283229de7007c0354ef18d321a82777c62d0d8a37b2776c6351d8904d604c81349dd7079c0374ee9894606bc0cf4ee78946067a75fc0c31d7e02fa772c0e500bd0996132854c8b8707b469345818cb60c82173c58105ce170a771c2ed04513b860e880609dbf07b47204edd9a9a0d0a76dc62d0dc61aea76ccd8b1a42349a76bc39706513b5607e8462826b005c09a4ded86f637b2697c4450d77127c6974191863e1aec1d6418983120642769c1f300e9183630680589da3035c6f2437386e60e42719ce0b00320e2c7194e539ca61862767c0ff077202d2766c4a9033d3b2e690806e826b04141fb8ec5026a3b2632686309d8f185c6928ec5820a01aa761c2e5051d3b0624f84d509713afe17286849d7b05f469b4ebb8c1a014a75cc1df00d9183e330860e9d6f07440314eb588ce0cba759c1bf00a93ac60f38eaa9d5f168c6994ea19d42349a753c38b1d4d3ab602a877302ae1d22755c10700dd3aa621083d49d4f115c1934ea5837e3a8e2208d509d4318b474fc62100a93a7608a80be9d37168c26446118366362a244c61109113a661c583289b1712a46c54e97895219da74ac43706413a4e33b86cc9d2338a401bc62b006d3a3e0df81771c070154701803a9d1b05f472e8e8b9c3a00ea744c2e30d093a1e0df8d391d0b380c02a4e839a4a39aa740c65d1a6939fe2d184c29cfb01646958d349cf739ac316862100ad39e63038e729cef171c3004e759aae39ce30f80589ce31154195457d8c0a180c2be85c69cdf0b9c2c085c69cdb399c1904e6b83be349a36dc1ed0df9092e36d824a9cd334ac0cf4e67886e131a732c3b70171348e04e8d229c7b0ecc71e4e639b8e014a730ce5f063d39662208e589cbf1a543444e5d88820c8272dc1590641396619084570d121a541954e5787c23956368869a9ca718840294e518d2a185a727c68d1b0d3936346831e9c9734940354e498226030c723c28f0d0a39162948e438a2e0dfc1eb4e4180e238fe690819e9c7b0fac1e14e3b8056003a71cc62d00d938de25186769c6b38741904e338c2e1a541944e318d56198c309819f002a077403a4e2f876638b60cf8e2b8cc61aaa714c0171a79389e187814a9c4b0c3c0a84e23890200ea710c37b064537560c782289b1f13541954d8b83da067a68fc3b30d5534761878228920b18e438b4719876e19ca386c45706551c2e19584df0e0f1bc434e4705802e00e2380c38b0da5118e00b806a886b118c21a46fd802e01b237dc58105ce0a3a37cc1071b161bbe000806a8dd7127c0f384e08daf06140c582608da7007c19446cb9a4a01b22ccc6d90d7e1662360c1a91209066e2ab819a87470ea41d145658aa23472230c55108c111762a8845c88bf154422f454d8a9a15922dec54f0b7916ee2a785ba8d0f11d468f4685846a375232cc6870cb118e638086388c271a1430946638d0a198a321c6850c8518d634286348cef1c1c33b40038e0e000a328c7070ca10eee36b83ba80f31b5c03c46098e1a182235fc70d0e1519ee386867a8d7b1b4c38c46838da61a0a35cc6ef0d7d182e37e860a8d531bf435e46998dfa1a621b6c70506d919ce38286728c0f1c1430346a78e0a1baa352c7050d95144e37d85128d471be428943bb8d820eea1b6c6b906d90d0e35383428d431a941a146778d460d0a33ac6a9068519ce35083428497) (ReplayFast.packedGroup 6 0x25cc83281a700aa189c0f78f6506ae26a20f7c6830cc2069c2888249048e143c117822d095627244d680d505620ab4843819d05ea07bc2ca86bf0cc925b683281cf12d926662a3837e932f26646bf80db132d26664e480cf13310d961fd8364a04f409c18f5083a10612a41ab8990a10708bc0d690831d6542863578fdaa13f198c35b509d9b76014a14ac0df0529149e28b8527089d1fde2dc87f69e6b156479a508583ba0672834c11d11d5273611789cd095206cc8424e75888241a20b0c22d02c1350e2d580ed1b4105866a1816093c31a9c35649a997de27a44f089a9036e421c06b8e74a05f40bc5f7509b8b721ee284cc0db1bc9425e212814ea12b40cc356509392e6252a848c3211b324132832c4c7086e08b40d98d449c9f393c32f502fa10e06dc8324ecb9ada40ba73ec1ed1d9534c60d68e7c8dd713b43754609866a34c20c0c509030115362f0854c80f308c403c45bd84621822169c2d30b7910be23b842e91bf108446f45f78bee35723ecc2710fb109f629e827ca11f08bc846c4a903451efe3de878f0bc61efa845d08106c14226181822aa10f12a483e508580aa420e69581a2a10336641904fe38c4e12a47f1507f83da0414765507d845e06dc0d144cb886e132a83dc0e107a941e60a08f74a0ef357424e507585ee0852839c2dd03fd41c63578fa6a0c716ac831506f9f523ef67de86aea0db13b426f4973836608c402a86270c3e19843038611003e25cc4c8506b9d6606fc313865502c541a61908d991ea1419e0d980549ec7182c3174973869e25ca732c6891b0d35fe0688f631afe08c41178e6485f7044c17d814e9fa713f47e94163845a058a70fc31f1c3e014a4d0c0b91341184e118801706c2184c35b50658cc23daa01cc019007134be0e08d2ea0c7039c1eb506189e2417e8138e5ca0bb045406f80bea0b7074c0304efd87ee3bf2804c01f201234fa82cc56f0a3214f42378496a0af075426350558a121f7a774c6af0cba077c774505389d63e4c78c50518ca6197a827c37b1c79385600b8e14a09b0fb41af504b86ea35ea824c3b30789211622088449d8f005c7638dfaa08f13ac1b04ef983ba3be2822c1db0ead410e3588fa6a083006474c4fb39a9a3eca81fc17d1fdd3c7e78f8f1aa07b1a24349868d1a4a1874358806d007608241b0503782ee005c81b803aa07705dc7f750398d16361a81bcfaf0c2d40d61b7838ca0670ecc339503189fa0d82744c2bd1d1140be2ad867105c20b22171c2e303ed153629a84850a9934ce2fc82791a6519be0da8aee847b19bc11e502d85d6156a815c5ab039e0b32814cd5703393b2e7658d8aa04f36641b1502587ae10dc1ba8322a047169c1ea502184be08022dec57b0b79394e00b8e53007509be1378afea03f10dc75d50178a82405a80ec01b003a18e280dc2df0629406669286fca02f09cc2b8424184e61504120501583ba08a2809c1b31b2d404617187cea01f16ac2644e7b835a39ea806c68d0d410d9e27c8366a01714fc22650099ae61c3236ac6350da9401e15f83168ccf01bc3338214a00b0ecc77e42678426099c10a4df7837a37da801c0e500c93fb61ff83628303005c0c08feca003015431086af1f5100be017800e9fff3ae469288bc82730bc406c81389fcb0bcc7f24f5f89523d7a7fec6b11b853fee138823e9ff300ac0254ff7803e1c3209dc0251ba604ec03a4ff589521c626f4cde907893fce00d810100d53fc62ef84e08de7137c234c6630de510ce21984689fdf005c7f6c3611e2e00ea7f5c3611e2e34da7f4c01100c11d8e0f687629ca3006469b8e510e193f9e012818b030a36ac03a4fe58b1a0aba480c30312013f8e33081a29fc303a40e6805c9fbf03946e9410f80f6043c05f4fdd84de08fa7dac4a91f693f6e1f683649fb307b44744461867e0d1419e442f82ce10bc2304f078d5e1ab4358868b0d2a186c78383209faf13ac1b14fd5881602647d547178e2e16f27e9c5371aa53f4625181b9050a3f3e33a8fcd8cc23da211dcd4b0d2219843738445036a128c6a28f69097a08ec141858305953f2e0e980629ddb1c0400f8eed0d3d0ca600c838b1cae0ca27e4c3b7019a02d2706c0d907e20ecc7064fc781aa01627e2c40906bd3a3600b8e8c9f8700641954fc182ee00ea7dfc1c500a9387e0638e1e9f7b18847594fbb863e1b1c1e04e218d1a3882731c3c51cc61b227dcc68d06393c562d284c49d6b104c78a403180623ad27dbc0e507a13ed62dc84dc9f671acc1af4fb18a160d9a7d7cd251d71369e00b8da708c53eb60648052856705640ad82b29f57005c79e80389f5313e41b04ec39d8602fa7d3c40b06bd3e961fd835e9f470fa41af4fa1820e118a7cfc1c700b13e760758062975711042228baa9f3703bc032438f87220d341c74f99871e0e8a725c0171c9600ea40bc107050a205a7cbc3f306bd230611a82331181159e2d085669aef38d401c408b8116003a474c0171b4e01b246fc0ed0b4e0f4a460c0ed060e169c16348bd8d5a0d8237cc63b1a4a1be231fc63f0d6522ee6bb80588fbf007c7a947d98a96090a034c01700d11f5e3eb88bb0fb20e743ef48bb87420e7c46047d791761f5c1d488bc91b309342b848d3803e01c2417c3f306c914de6cc836084cb14dc13247e1803e005c53543a7802e00ea1d1c7e10746))) (q (q (ReplayFast.packedGroup 6 0x3b41e94d719f7a0d8221fc4fd087d30e61fd8d968b0b3c6461c858522062ee4631cc631ae13c66882910320a6004461c8f18a0a716148818c391b7244141ab9053076e431487c510f86f63dcc6c3510598723042881cc39158943e68a28cb0a1eb3e4c344505399da42fc6544f19947e3bec5ef4c5d893e137a61cc58521ea317489f910506ae3c64631835520a643e47ce8c39221e13ac5f450f9834e43e461f90fd89d643f287cc4a321f21afc2759102a28b127c8a24f19a27e44141ab8d711b723c646dc913f220a00d41a8833917c2361c1bd83ff0d1a1ac41be88b108360d7427f8beaa20b44fc2819104a27f2f9c1ab8c2f09f2441601a879706a20ce287cd147187d414e65e8c3b1a961114275849f0d12384488281a71f3a32ca631c0070222037405f44bf9a9611140e484be98bb161487a835718ba318c8298a7309d60d548998a6ea0a70d5c62e8c630a060d5489990f898c70d540088e0f1ae2318c78ccc3922a630ec65e8e3787fe44142758f18987332cc61c8cb907e60ee48294c63802235c4631850306f60ffc88783551c6e43de1db8bbc98c700446b88e0f18c6140c41786af227e2eea631ce0f06aa305a62ec357148e2f9c0088d711c1e0d5462e8c6307da455c87b835ca2af1ab43328c2e98c7318c68983b709f20ffc682c4a91f1d31766828d0d18ba13e41dc915589523c844174f3783ba435a71bc4a31c6e19cc79b86af0d120d74259831ca2a70ecc71b914ca2a33c4c74c41899a46062402350f9a1f22a5225fc593097d453e0f084a91c594536357904ca29711040d48efe8ddb19dc37651498946451e1dc9145a01a352a8a1d11106c145061a98b10a27f0ee471b510f86f60ffc41786af221e3e2a89ec5f303f944ee0888f74a2731ac44175133a1a220ba863c409166d37ae1f987aa926f14a42e3467d926e24d46d5458f85ba07e22c2d0c71bd644ca11ec5850b1e0a2c11e867ca26744cc5ef5137864212f63fa84bca26b1a548205133947e3bec608513186a22ff2767c63d1d9d443669a8dc522193bee6a58445038205dc77d512f819a44b61db8deca25719ac88651298f121ee488fc2e10ab537ae8638deb223e0d5c8738c73224f13ac29b512583ba4352891c1dd09c944867b28c9ea23f37ac5f3450f81960a14287502786f60ffc8134deba1c637aa88ed1111ea9446e1b08bcb22231abc345831f0d62186c356869500733d9c1cd80389bd72f548888fa70d62186c0bb8deaa233128c0d784baa22f0bc48865115835634d2889cd87183544468718a46a21f0d0434586c509630c7425883c0a21b0784885c1ab042943d655f8357159a2b3c8688fa8a18f431c5ef90f5218b43146a5510987723f42862d0c50d21441e1dc8e93217143d68638c10a1cb028402350c7a1ca43d486390e3178d44161db8f92a1f3127c87c51038d5a20ba880c37d074512fe34886e7097d432e2228efea18f432c27590c706ae2fa287fc37b17c1432e8638355219543f622290d2a1f743441ae50c786aa140c87890c6a1f311140e08e10a1eb43d487250c7884e431a87bc4f9185d43d687890f39eca306a878c0111ba6018407781d68c7f115c31f50ef8a1641d2876c50921d70d846cccd991cb943a612f8251014143968728acca1cf352c821c68d2085439655f90e38a0614da870c38b2171437e56490dd8d7e2aea86dc08d04c143661a88ac2a1af352c348866121ab128c0da819e8a6f14dc6a550d3893e3842868c6af219f1a2c6a550cd876e3f42865cbe3105e128c35786ad1f161afc5f08fdf176943266cc882ea18f1eac856c3fb1b5d18fe25490ac817318fc05c50c5888a34b60e086e7094643140d78d2ca18b198432a815f0412067a1e1c3b7019a0f0a861c08d00f602fa85ec1c1094642f485950c181ca0f5a85fc1e1216b06bc85a50bd9b92067a7afc1ab01960a147af86410a1d42ee37384bca17303fc1dc83e0a16f039406050b59d9a372469750b3888a070425c50b18dc634ba857c0e7018142b60f084dea1570b7c18850a981aa04da853c2f5026d429606a8bcc9acf03546b350a38882303a849c0d1210e423e6a78058a10f0edc06883c4a10b002c062508386060b3262fc1110181310662080cf01b6317a620cc4101a2331a83ecbcf01b62f22835cc7701b6321a832c0cf146936f627a8dbca05f12a432e867701564232721c11101c202fc060800b00fa35fc14786851c853f8e6bc80589e0f033c1428fe300b135fe0f9811900e92a5e1f68405152d29a6181830f17f5280e184818d045527de1bd898093d3073c4e6c5ab0989272653384f514d126b61f68405192126a62208efe93430cdc0254997839e403a4b9c4f106b925b600c8f068e1b42047d246bf877219ca332c3b3095219ca2cac0190e1914461db83b318a1143e1dc80ff016d0ac611982350595092611c8235018507be1fd840f1a11058e849834b049207bc1ab81630b460ac481789e8856341940d3805506aa0d5c31086af0c4e198484789f714060ab61fc835e82c741940d380550c4e19541238162849325b40f785ab20d6091e21b84c283df0d2c0f7423186f635ea0f7d08303de25b41189065034e015430f863b0c4e19841178357139a091c4cb907d210e0d044d042478462015430f8607002a189c330822f0222421403a41ef92da) (ReplayFast.packedGroup 6 0x2d1a01cc1b3031e00e24a8c18f20ee013a341c0011d3117be03e837e807327a46bd8375169e2d2c8828b53082a45741e8858301c20abc5a2400d8bde00340d9803922e2470a01cc0550c46186c30f86951af600e48b88349068a301a2f7c00d03660154311861b0c3e1a546bd8a21068a00e45a644358d1a39b2089c1a7098d00360068a3f022600340d980550c46186c30f86951af600e421a8bfc8a670dec6054435a2e20d3c6094113969e00360d98069001a46cc08991b305673d94520411380aa188435786230d1a0c8421b84c30b463f14525400d836642640348a2122ce2d2c02a86230d1a0c8421b800d168e0354089400d80aa188435786230d1a0c8421b8b4b1af60dd40068113822639fc5ad411380aa188c3468321086e18843578dbd16b2130c2c18113069e2d32089c0550c461a34190861b0c4e1a0c7858d371b2e17bc159400d969625444a680c7019e3aa45a28b5b022636f41eb800d00fa2d642d4859f086a14ca84cc0550c461a3419084370c421abc03481cf139a478c8b3835f236629042028a4a9bcb088c547c251151d1e567688c0a82af055c5f790991815055e7b281b717e104be262901f07a901a670c8069031e47bc0978157066a015430f86230d2a1a341908437092e11547c38de482af063c0d3822b066a013413b874902b2055c3ca8aff0ee504be0978e9ea08b06dc5f74e9f9c32367e5ea8c1102673e9c35781b31d3d04be03491ef1c3201446088f65183604bc6cb8d7b202a10241ba8c0518620ccc46f9044825f38640c781a7211247c2034ce19148e01a48f78e19025e04cc6cf8e1f81322f52099ce1917aa04cc06b8c1b002e38646fd86190c2e18843458d251c3e3b142088c22825f386409791b3182104be70c8bd5025e3042034ce1923ea47bc0348a4700aa187c3118d7b0d2a186c01c8de5868a3012034ce19148e069c70c91b71836444c6f286890d26031c8f98d250c3a0c0c03451b79c32107c1a28347180a47746118e1f236e1c028fac1b323de38646088e192366291a8f9cbf701b6306a8f8c1b717ed47be70c8b56992f130c2d180550c421abc8818fc5192d2a5e6ae8d3302a52a3e127820095132a5c54483f9151d412e82583d6a3db063c0e79088a3d7035c06d8b64a11f036c84791e98b1a372a8f2c0ff16bd044e05f80c3022647928f3c9e923cb1a1426151e3839e3c52709c4371c2541661b491cd083a0d2482c8e06a2e312a48b8501f818e407a8f0c41107a1477e70e8d86a0e310dc3864e53819241c4029413382663aea098c6930c3a37ea097c1a7025e0d7c8ee8321026204ce0ac8e52826304c40998da6a3bb1a243498d250c3a3be600b83a71df201b28edc6b11f893dfe1dc81071efd476606a8bf8a3af0d2461551d584fe02828e9c3531819448e22a9122a3a30e5c36950a5a14a2fba8e7cc0f234e304a838c62120e147362ac85550935472e182822aa393410c19051c781aa28ea8e2cd2709aa3e1a8e1c349149147060be815e917741f445d51bf860208a28dec0991b4d46ee06380c2a3731a3474a51b78d2a187a8dac305044546ce6cf8d7b074a365a097c6af0d5a1ac43108d250c36014c231812f0e0946c618282269bf316dc6fc85d90bbe1eb28d7c44521aa4146828815ea35b0c3c6ea51ab822203128d4c0df02953d6e1a88ce08b93036c0678c4e8afb15f47ad85c90a2e171a8d3c49f087a139c70851a5847208d406251a38cca036c7394e658cca39928d0c65b1d99467e2c1915c8933172c24c84fb19f545fe0dd917ea33b0d4419b519b877238b28ccc6c31b95465e89a8d86a32b111489b5193804a35fc79a8d2303e246466ea813f00e9463e19c8756a31b0fe41ae49198dce12ea24cc4e709d233f21e3c45109310cbe1a18d4d078d00ae015832e922f246448b82609c9b393432f44b7893e13a425b518b883e0f52034c0170e0a00ec04b817300d2052a843c405210d462607d907494ef0ecc53b518786f62ffa8c2cbb9055f033c157501580aa007c30f8d971af61a5476b441988320da2771d0d5202a057a157c0590c4e1a0c814828503ba3b8c157518387a20f542a285ad0a520dfa8c0c0db16a1434e27490d2a2ff13fc8bec4091bcd45ee34686b11b7945e621b8d508c07031c02c45578aaa155c3015177a2ee054a034c069044545de046814ea2e70c3c8b95175866a45ba8b9cf371ba912ee24f84eb097545c60f68e699cd201528b7c42306d13b9e02a86270cc23b9a6cdcd9b06c145b619a8368a2d718bc34c87009ff30ccc7fc48a981a20edc454516986f6036c7f15167814e35ea8b2c37b174901a607d81dd00d144d689a8688a0530a1406790291ce5458e310868b1c3d40560b990148763025c2ae83b0a2c30944051515d879e0f541ba80c71fc5153e1bd8bce89bb153c2a884dca2b3039c1ea4e1788220f3a2c2ce1717ce16140dd91591c2e1614882915d22bf2f8c1a98be8a2bb13ac785515997be385e8ac8585038a385a8adc3f721c145668ac8c10a0930fc482451598b0a06b42c2835700aa18843578fa91e16140c6175157850a40a219fc33f0f2d451e1f99145835a365a89fc1c50a063c2a882c3f31b2d440e2058d96a1f3303435f8bb8a0eb038406042b9829e0b6c15c868480f301e4351505381c2317a7dec50120e9356e6ad8fbe9e33)) (q (ReplayFast.packedGroup 6 0x47b46bf8075235a08a408b81110612050c1c9830b0a7e09840b8848d07460dd418f86930d1a371c35880590aaa36f45fc80cf1785155653480cf178914fe298851d06fe15bc1d1430b8aaa3d641d142218b721eba093c1271d3d05063458112824f06cc29f8355031e050409381dd06ae0c2c28c9103085a088469486a886170d5c09381dd236e05060d9804102820d44185453fa33a01020a0c35502810ebe20983ae8283049c1ab81411b3d14660e791ca8a2b168c300447380e603120a0c12703ba0d5c0a081cf04560c1421682210eae197c346854f063d08862d5915c82830d5c09381dd03e607c4020802500e614540ee85b50666086c2398141000e10b4023915d044214fc2d4849508de14b41bf83d1018e14622dad07d0a33016461c86268a2b131c21b8c41064111ce0ee805104360504216915d1d12031407883d106ea310418f41418282168c26183d70896123c1bf89370bfd049e1a880410616049a236c0d7182d049e09381a704490f1e0e791b0824f0d4402081270617063c19b412786a2010419b804106a200941aa88b900ea01448c082250452011c0e78007001204fc09383c704a60c2c13c8393085a440c85280590c461a3418f837507450f1e16f8355062a05040b681251ace024c02c86230d1a0c8418f843706ea130c69985fb0745049e0128051008201d41aa8229044a073c8c08047000e002409f835106ae049c129830b04f210b4110849508de14b428c837f1f31088621b84c10642457445d412785be0d5418a814102da04940498221098610dc19086931b8e049c02c42219a66168c2fd910082db04742da80c28283014406380f900b2168c31191b9098504fe16f825f04a205c409283150916130c34285a301f2030a020c1b3008102f60128075027e0882020c0bd02820d441ab83c702da11b410c886110be010423c847310c61f4c42e404188da087410c8351004a35fc1aa8e19008201cc0a580c700b2188c3468321086e131c61440418082026c6d883930dae216c4ee838b13e911b60b989a9130e262c7f343c7817a05041a880251afe0d5c026880903e211b41e380251afe07c44c38514a147031405f80df051d20260a0804d089b009403a813f04510f1e1e38d230a3a14bc22688088a2b262c6914141836605021e3c5150a421554404414182820f1c05e910306ae367e5e981dd1cba31063488c398cc21d5e7668bd682830d5c70c80bd078e07740a09189039e1d5a418d1a11cb920262278830828333fc8d08140878f06cc1e39103017a430c0b989a917a50f1e05e83c702e620221e3c02506aa02f41ab804b000e0f1a45cce19187120268518efe892f16ac8ac43c7981e304c72e84a90d221a2434990f90cc2371c8468059050646ea1d7c5a322b9050672e8cf8817b38640128357031e01340258007075e0d546bf8351013a026c6cf81f10a3e171c1e391ed051e47347038d230a621474297837f0ade05bc1878497045610dc26083210c021a341f484210282051c358897b13ee02f4404835d117222cc2698c40878f0f1c4c68d229b3f0ebc0c7804d004a46421d7c18f009a38641ab918503ba07c46cf91cd06a2381c2ae81a7039e0ebc8dbd10323134294354cd5d182515761158d3309910ebe8e681f106a2381c2ae835503ba025c5e68bd717962f44766838b07e6197c35483aea30b063c861d181009930e66088bd51872308a6aec0591a563b3215dc5a722b10ade06280bf056e0aec115455981ce430a29fc27f085a14fa1e3c5550ab2145429083c683df101c0f74d2981ae302a28fc51f1a5114fe6ae856f0a7e0f3a8c0c02500ea08a4046827784ee02828b3d1c7146d444e8f58b6901aa2e1284cd065147502de05b83410345422601c8fc983663a8a206c2f5081a04da782ce1918213ab600f8e58992f110475d4c2d86f6306a4a8cbd501aa2fda377c50517f517de0838c2284df3a3452341f581fa1bbc7e44039801a00e40d98d7b06f630620abc6990cbd00e60ab8039001a17dc0fa8c0f22e2475a0fac26f034e07d421b8ebb17a603548078bf483eb27a40fa45f7801a00e40ab826f0bee0154311868d064210dc64b45f7807200344cb81f48997168c782426f80d22fd40db80550c461a34190843722e230ac1a484c32146168c6cb8409185907d60db8bf482af00345aa411389960c82034c0ed0606073c2d582cd13d209bc8444039801a3864614400d80d200340c78039066a0d141a48369009a044c0d39179098617dc24e4113844a131c26484490bee05bc24d4039822600e40d98d7b0a6635ec881854e807301a408980390366015430f8d2502ae2f348b88c13069e2ff400f8ec523a5055e02a86230d1a0c8421b84c30b46015431086af22063f145ec411380720034034811323da055c6bd8533202a3d945ff834f22e23072089c069001a00e408991ed031e0154313861f0c461984692868d064210dc4a88bef0c22304c1a781f509862ff48f385831de646248c2495180aa188c3468321086e188435790150986168c4a883331f8a3022089d1ed031e069c0898a03044a10dc11f81dd06421a243498d251b8e349c0e38ead06662fb201cc00d00d200e484c8b4f168e3d045a85099a3da2d445a5837b230235f201cc069001a00e421b907786421a4c6e39066807300e40d98b4f2206) (ReplayFast.packedGroup 6 0x248401280091afe348c02180731b560c246ea4043801247b41aa8f810082009403a814b03ba10dc19086910d1219842548ecd008606c435f8ad4811b06c45814081834e14641158081011a0bf20aacadd15c22b6c2778e1a823b1afc56440a192e62b2a046c1b1125102060d8892a808706c4583400980823e041a58ac500823e041ab8acf00823e0402183550012069c26384c9086e0c84344868d0d6202042d180a1011713c40b24081823a199404640438012069c0c7822500e607c4040835506960d44020802506ae3e0456781a7098e10dc19086910cc21a240c78225089205bc0aa84c90aba126c7c08ac5034e08940ee822b036212a433981a50506010c1c9808b06fa109c13b83a28117403c560404384a606240b68043011505b60b690ad008e001c7ca80c5070a2aec88383b7164d062680785a30629060e2c08ecc82db2bac1d98ae880130d2c004413fa34202aa093c40707da2baa08ecaeb164e2cc42039060811b2ba40468b28812b0dec563407f895238ba004c35700823e041aa8acf00fe109c00480ab0d22198404a81dd1d9902560208f8100fe0d542138351158a0024055868d0d620d5c5678127012a060c56583c709e20282004c35700823e041aa8acf004a063c004807503ba047455d813f01f202fc5638077095238c41d98ac8827f073c15b822b000e01ec18090e4823b12a471683b707722c9a004c18f01020d5c0208f8106a20d54567837d004a01cc8c082250452013402381cf000e002407c813f03062aec08e816d072609e41d14183959212a41dc86ab0cc642341428ac082cb13d459e40ab9cba2b2a03fc351015601fc0128337024e0594003807b0091059603981f3017e11cc073828f0a4e479a093cf810082009403a811f023a049c0b989a9127624fc36b4127866e430a055c07f031e02041aa8f81008200941ab812703ba07c403980ab086e131c79a91e70986086c06084730b460f2c0fe8007047201ec023826104fe2b1455e840b159e2b243fb8ad0824f009403a811d031e08a44cb835506a23e040208357230201340238007001204fc5628abd159e0e4c5618ac9124624841fd82fd071610b456884f511cd02f62828b4281430d740508365081e2cda050caf3231a2baa04acadd15a62b7c56d8ad9011b0fec830407f80fe0d447c08041066e023412e824f014201340b989a9159502360208f8106aa2b141ab835100fe02f419b808d03ba265c0788095015605cc0938ffb0099049e220815b16122bb4065880081570c8432d80aa817b2b745698adf0127102c830408d80823e040128075024a0234049804d02e602541e3851b085a1f5a04ac09501e21f3c05e8803050a26a458440bd93522c240658aec812b26a456e407f831e01fc040c02503e601d416f822880ff01047c08355031e0d44012835700fe07c403981dd132e03c455d8081012a10b41e88375063e1a443308ecd033a0a1458540ab9d9a2b3a04ac5a30992130c1eb821b08963d641bf85290a62171c2b44081932e094c04083d107aa15142d18eaf06fe0c54296822b02de130424a408187d210b42d184c909860f5c10d843708960dd4481832106fe1a3c29483710d72171c04a83b10bfd01fe4cb87cf1f0203c40c7847106aa01040128357006a080c03a918104520494026808104a6024c18a85cb0b46130c1eb8437091e122c1ba855306461a4432a866101e201fc55d815f1a8a02ac0b381650ffd02ae11682630306195c32c86150e060a24132880480ff057c6a2807f1d9a067414e8b0a80ff08b413181650306195c30a81eb159d01061a58041233a01fc0d38127017a0c0c0c7822a80ff01fc70c8357185e38640c4807f185a0c7c3448127095219cc348866103b6031c84682830156317c5e04189836601048ce807f1c320d5c17f8189185d0bfe03f8f0483130bfc09380bd060601fc0128d7f00823864088838d2276156403a8043047207c44c7818885ff049c05e80ed060601fc70c852301360bfc5e0848d0d5e36f461842ff804a35fc8d688df1182169c21081f11eb20bfa291ce1902a60c2c1f48bc1091a1abc1ae84f518611236310902f00b102f670c807f017a47cc8f881db80b230b46bc40bd808246741ab8127031e01fc0128d7f1c3201442918047013a026c0ed80bd03e2147c14790530aaa06cc246455593fe280413045238366049c003913b06ae01fc70c8c2f091b38645e08f0717ed1136282918c871b04448d4414b8296131a03fc04100fe46720b8cdbd01ef1994356407f8366049c8f6818f004a35fc1ab807f17de03dc0038239008e027404d844d03e225fc13040f7982645a47838c0b22762ee203fc12723da063c0128d7f008203dc04e809b008611340f8851f051e063c22681f1013600946bf8db11a46464c2908523086e0554190800f0d2601fc6e3860318bd03de093804123da05c407b828183e2063c0128047000e47b41998d7f06aa044423990a30d0a14a428b84c909860e34122821b091e0254140851e81ef07741aa805106ae12342aa807301ed15562da85551ab903de7138e25084203da2dad029178515560678bc517863b3429fd09f1b7912365db8bf317f212a48cd430b861e10840a941518dea033c06d8bba8297130c10d814b02a20f2c07b4171831e0094023800906ae049c1aa80410666)))) (q (q (q (ReplayFast.packedGroup 6 0x1ab478d415d80221232090c98d01fa08dc11c815d0022003c00a806b0c5a34943568121130105764c0815d121512be69286ad1f4d057607e84631a4a1ab431681218d8a101c06683b71b520f1425786768153095412c80a90242095c12689210116057425bc0ef060b073411d415d896e03f42ae40f392d2126c4b7825504b208d4119815d0a3e02a40908e53123e03f40798569039e16ac16582c5018e0bb41828947081e04dc3248d250ab115a649482850ab903ce07e80a91262033407987368abb08d439d41f59a4a18ec0fa451f82ba25a424d851e8ab301bc77981ed125a0d3c4a145558b4a0b122a9c1b722e1147e28f8235047224844a689670492031c07380c512e203ec0db80570c3e3494779806f12ea07b4291c34f1325147e4908f411301057624d896912de07447c0890b0a3e05744c085218916259a0aec25504b202a4090851f046a08cc4a6898101fa3b54158862d12e21a2c1428321101e057440a451f8a3e259c794894c8a3f08d411c894d1e3e146e07d80c4899f0e7c1af44b7850a25c224dc96f06b60d5c1a8899300f225d2246c237047238ea245c0e5049111ce07382488897102c3c2406583a60192158c0ef0b56074c1584449836e468a223ca7714e910fe30f8f3e830b03640c24301860215ba21acfd315950f1e70c8a0885fb449c70c8ac484cb3e7c6a783c8845b3d9464241899b1e3b3207ac1b1033d01e6004822d146e0f1c116807905fa2f5425480f51efa2f3c1aa8bd11f16199435786891e960c845ec843723c503d60e880191cb22f4c030800500c612a44b4896b179206c421a8bcf01ea0d54132818917a110d60d880e517660a1484684350cbd0b960728ee5000e02fc06182e51c8d0ec648c869086d73e2c850422d878e0ec417e800906d6291c0e8822d00c510ee2d284c8845b031c0048a41045a0d5452143c7a24e01e21d8c2fd00f200241b58f7d147606c487e8a4703a2018c0728a35050a423432f868d064210dc26287ef0796102c4284385836233ba1b5ce0b00f10c267dc862285ff13c431442fd80f20bfc17e80091c16282217fcabd05fb04cc004816f146d02d605a904085df168c26242b789aa3b3214ec009146d0a26846828301890a1e3788fb484ef103c7a4416f9e5a419a0b1c38b208216e434d86d107bd01e60b78079179a058c60881d104ee018a140c6891cd909de0638355181608b460641639efa2fbc60881d100c603945dc816306421a44330821b8362086a0b1cbef086e06c414284c50fde1d4a043c0ff07c501e603c8bcd0f2a2b1203cc16f04ee304403c8bcd039e16ac00c81411bf901e65e68ac517de06c400c90a502c639e47e38f071d7635f41b586270c3e111c21d897d0cc21a548468f67050e021c03c4277801228fa132c227044a01d416f9068845b3d1c0b6421b850a423210cc17d1ca107f61d98ef1208107ae6a98e5f0b29076e2c484b683170734071806283130ecc0ee8e2c830b164c1e4416f8696002451f84451a961a4434490d7036a1b9c34a8ec11f8505b633286c320910596177890482ab0f2c264414b864e133c417413f8e321b0a09ec4f1016a3a9a09dc4a90de63b3205ac6992271023e0478392816710b4479409d836a057a021c38b01fe42e41dc80cb0d9a1b3c31e86990d0602d2020c64101650026004802506ae0104021834b013a30bc2228d4b0d22195433090d7036a07747718dd3027a01d204ec0410086318c1aa809d093e352c34481b521fa43e204ec09d008204ec1a88011004a268410c80608277010402180251afe0044004835100ea268408b818b030a022a04ec041008600440128d7f0012063c023809d013604ec0f8808b931e263413040438696010c1ab808b182502be0e682248117022c0578043008200441ab8061034e128c21f8c2a811702bc79b818f011502be021800901430d5c61740438696010c0509127008200441ab8061034e473a050c043001230440048c2901262f52021c18f0086352c3488661224a022e0208011004a46040234043801230441aa8041002200940c78047012e3fe40048c23180a2f54205838b0952441c0c88bc11fbe30b2020c04306ae01045674081836a46ba021c34b06aa0104562800900822b2456684eb226500261a58f8100820d5c5678009008602040c78185031600946bf811100ea086405784c7099208e403d854304c2148422740818086063c0208f81004a00246bf835506ae02ac34686b10d12020425480a11576022c35f90c706b90286187857d07d20282057c0251afe044406290a30a4e15fc2614081963e2c7456c84a90d7e1a2472e40439f0201041ab8acf004a002402180411f020d5404081f100ea044405586890952437a040c351004a002402189a1066e013404d809d000e35fc28f80810222428a040c0411f020d4402180ab0d221984378868900120cdc026809b013a00941aa814b00ea077409f84a901020694339857302aa02bc1dc881d1662158459b414b80823e041a8804301561a240048337009a02741aa867d09524372021c351004a00246bf83551f0201041ab804304be07c41c991ad0ab62b3c5628ac315922b441c584f50b7223b2021cf8100820d5c4918acf0012010c0128d7f0222052c04e809b1a46147c11c90a28297009408880750502013a021cf810082) (ReplayFast.packedGroup 6 0x97c8b04233837645c2109c74d0e8e082c3a041af8cc6068a017cd211d99004e4c68213046e004c0178231036e25c2017c98d0426180c0098237001e08d411c802f035e11c401c8233055e06dc1ab89f11e0e46ac4cd42af9cfe003c1ab83510aaa131c26181a70b06015431186210c361abc4858975132634dc6de8173055e2692119c9cb0366015431086af1cfe2fec6de8357139d06be4c68213002625c4017898d042608dc0db8237002606bc119884513dd08ce11b800f06b608d42aa8ea300722674142877d06a20cea0d7c25704aa093412c8911122e06dc751402f931a084c11b80090b6a110401c4013846e004c00782c3018e014c31086af060606bc239802f13e60ebc4f7402f80a61884357835f080a2652009c237001e0b0c06380530c4a3534311861b01be073c11a823306060b142c181af08e6014423891ed0026187401c802f045605cc69b89748c3b245448690871239180e21b85b5931a084c83b8236875f14141b042c3846a08cc1614237846e0eba161c303039e0b0a0d7c1cf035d08de21b8921001e074479d823706421a24349868d1a4a187435885b506aa3be44a645b5930241344c1452381ba3ada1d7c4c703a224820ecc2350472076211bcf811215084e1d7823712de242c10984f90a45084e126825703260d6c297851d0a62096419c83910426113c2b88481137e276c0bb9111105620d41ce835e842725bc12682570326084c69c86190c2e1a2c34a83211c263f0a109c24d04ae064c10987488b2f16ac78c458182f2452a2b9cf230b8508de11b83af0ae6242c8a189748aef03a47e5457386a2242c2b98963207627022b9c3610d5a349436d894c8a3706b48b84237869e25d41d79143121500be11b8239005d0ebe4c6851b03660eba2aac0e104910ebe02a86210d5e3d947e29105130226541d789828a372484007801102ba416c02f806101ba069c4ba851b129a25bc2aa862d1cd5155632e897112ce077c142819c8a7300242c241f7846a08cc0e681f68a3f03746e94473846a08cc0e7855486331df43b982990f050b2e0d98f0a8427147c4dd41f786060b0a0ecc115018906be11a82330b5603b416540579a6a078400acdc50425003e00a820306320d6c2c2800f002a06bc02b81df123d015e18c801503b225544b081c503ee1abc31080571f06031c124895283ef005418c81d912c2140c6e1895483b300540ef81af8632003c00a81d9035e06b44a041d9802a080c007825704aa07dc18c81d90ea10c6632c86210d5e0c642398969002a14e42b98363081e07845024573802a196431386610cd60c642b9896921de3b3450245398cb20c64239863b12d2005431086af0ed614e46d481e113e114e600a89690ae611cc31383190cc2188435783650a72104c239896908161eaa29ccd3513f10c661ab8015095616d414b863b08e60c642e585a50c0613342c08969046a08cc3bf87770ed61edc2bb85390b2e3acc38486210e221abc2dd83650f7216fc4ae460383be1daa18cc603002a080c12a824d063208d411985b50b560b1c06389950ae6160402b86210d5e11cc6df89688c0725a423986590c421abc1b18da9081e27ca239c5810b6a25a400a820304aa093428584730632180c4f98d930cb1180e11a82330c9111ce32d86290b6a196c239801509f216042b989691346032402b86210d5e180a32dc01509f2196c7b289f08cb7196431086af12d23c6c32d80150b020d3c4ea8e7b06ae256a32dc58112d2035c4c046598b023acc00a46579bb604da324c5ab0986407c163463b84ae0054101825503f20d5c0fb46298b6a16942b98969001e130c21b86150e1a0d4c49a46159d7601540638f888c073e941d789f88b6b0054007820303aa16d22fdc0171d7116d64b8801512d215cc1018255049a0c4417887548ae715cc2c0c00f124115ce0d680148a3700442b9400f8a3600440078573804a36c2007c0150a36057400789a712aa156600f8e6b0c5a18bc692868b0d321ab424dc31f1dae0d7a007c0150406095c12a81f70a3615cc0ae824d0b020c4400781df0ec20bc44e284af1a4d003e00a820304aa09342b9851b0b020c440088237046608e44ab82f11fd215643c1800f098200fc24d87868b03146c2bfc01120b515ce28d815d002a080c1ad858521c626cc4ef8961095e39aa28dc01504060d6c2b9857f03a6146c48d85850a0624240ef90bc8a3700542b9857f03a6069c12682570406064c0bb820306b6095c12a8585219607dc28d89608aff242c1268257002a080c0c9817703521cfa2b9c971002a15cc12682570406064c11a82330afe05dc3a182990e8915fe00a857304060954126831104ae064c2bec1770e8d15ce1018255049a0c4412b81930a5e1474119890f122206f41788755093615643c384c108a115a67748f548abb348486a4559846a08cc290c7710ef60a7c3c6451f82ee244a28dc1df0e81126e3a3815b0ee107d60ef905482430a9414d887e81e7183c7b4401592de126c4b480f3002902a673884e4802b253484480a91242048428f851b002207d400a8db083eb349403580fb234a267c86881f48a37147c290851b002e242a28dcd25046a08e428d806a8a4302a44b3451f82421ab478d8980891b095c12a824d04b2022a0facf1b133504864908521015302a4090893103ea)) (q (ReplayFast.packedGroup 6 0x964298848108ea0cb40be883f106e0e6441c400f807e242c007896f0e2e0d1412b8259007e11ac019852f0a3a12ac228824d0a62028c1bf812b00b627dc09a81cd07ba1f943f384b50f9104d61ee839480b709642988345072212ac295851d04aa09347be834700b610742b785c50b5a0c541ee84830fda114c23989b713f625945fd82a70269016e12c8531068a0e4428e824d06d20e8c6d883d1092615bc1e7805b0bf208aa095c25504b20d1c0fb83a1091603ac20f812b02990e8612c8531072212ac295851d04aa27dc2d98395063e2354344869509ba0e84211830f069239da1d0c51d049a15bc38383a111c911ae1a5800e87bb02644b44395895614ac28e89f70b661f943f384b30fd5003e4bd896f001e06d425184450702384486b90cb09fe07740b98a6904510e060da84450946352c8ca8d450d220a7c7e641d9839243f20aec1b322e103160f681b3106100fe4b780092112248401f80c5099a25bc004852f0a3a095c7c0815d08a2200c2378fe9034e0e042bc81d88703095426682570012080428e824d031e12542b791ad001e07664ac81ed21ad00fe06284cd03b211ac297851d089e25bc004839502e600fc46c847912be0f740f6808107010f76004895f095224ec0f68045836639a201fc395008a00fc6d84395818a13340ec846b0a5e1474227896f001209342b8847512be00e40f6893b21ae0e067c089fc83b325bc06284cd04ae09542928335031e0da41a28d411c0e08a42fe83dc818b0764009897b068e03120ecc0c5068e031448a81d91c3224844b7801103ee36e44bd89811226259a062c0c5100a0e044908e190f010e064b78f81100614ac0fb851d002236e42d9852f08a2057428e8531070209641ca89f711aa260c1c5897491ab235446d84b311ad20161a48992818b003c48c80c513c60d144ec40c5923225d40078919018a0d14497815d13a1031648c800f018a27ac1a789d0818b20144b78259001209540948235047203141a4896310ba268a402c919100a0d144d34919923220141a489b49233260c0078eed12de00244ac834912c5245e4a68983026a46940648966922b003c4bd4913876e004c7e88970922319dc71c4419866a106246cc51d11b111de36d862d0c5e1a2c30d84770641243e3088d210db524360f68f528e2f38644904579930e469c00944dd93da41044ea447788ee0e9a1eec51d049a15ba167c49f0dc21a9c26e86e90cda34940f386eb1a7a01bc10a8267059e3e4c1ee901d0af21c5a484c6e11aae0dca3c0c01312f51de63bc82990f01241e2048bea8abb077c2ae8e6a816302c47b449059b0a0c8a463c1b3118d240e17085c491ff06cc59148fd835232ba475c01100b9232e16f82dd08fd20462dc8810919334a45e648c783522be23afc2090ebd11fe012807488f311fc23c48c587e636ba461cbef01a62ee223dc0090b6a2aca0a8c15108f62b02421caf100f22b92343c8eb093911fe34388cb08fe2322078c0c501e111ee0a88abb01a62b1a23cc8c7118611e4462447588ea210c47f847b11f9121606c81f18392164c242402d805a07c403a432d865a0e4247dcd991f2d23b608283f107661552473c5b917f515ae01c8b088a7715ac3f8853b0985234e7748f90918303940e88dad1d7e132245dc1051dd522e6344868d1a4a1a543588ef30da60f6c1af48618b463ad41ea837510c10f4e21085a307a51906142850f0c823da2457c7011cbe352a446c8d3108334840ce483d89523b7a41dc1ed020e3902379c1ed0de51aa61fb83b901fe438435486cd00023b3a3fcc88d053222923f9c46106d112166a591950d1e0d046e044298bfa10a2241c7f90fd60e643f9447b88f620fa23ec10501fa318223ac48508fa20f423a884088fb120c23e88fa890b121423c847f1075096e12d824f032521fe6be8621106a3cba431cf431de521860638d7c90bf0fcc792485d81921be430f8fac90b703fc0648d651f5921460da8d8a906b1e5430f481786e2030a2cec81717f5166e3458e5c8a1b166c286859c9057007c40ecfa51e463b12239c5b708e520560968078893313fc24c480f825a42b2404c4071359153620a8f5c86e706a469a41f781d207da134c2690a9902460488372900b003c4d54803802627923fdc5570ff50a1e2ca8457050e1a72400c61b0d1a388c19047ff876e3db23fbc6ad1f2d1f5e08383b907e615523dfc6fb07cd1e5634a91d08f0f0064367c3f30d9d1dfe1fa83b902c51dde19883688ee7105c5f947719a4e07748d647579d362fea3aac3210d8e0f123a8c177074d1c161b08f170e091d2630d868d1cb60e9a3a3cd390c32185c30d868b0d2a1ac418f8f67072e0d7a39fc49f1dee1aea02bc4f300ad1b9669784451c421b9239dd1df1a711cde71490390c591c660f681828e0f16242c98bfa8e07036c7cf46f5838645a2379cff70e0e139c22b8c5c8dbf0024844404b800e002c02546d78f7e11ce37986df0dae11ca379c5d50bba173c45746d78bda17642f1890686130c2402c46cfa2a20d7a354ce991caa3bf2342c3f306be3c4c3804683838a077c773467d9a42069232dc1d31f35196629384c28c9306bc355463b822a3dd2098cd87002e04c2314c1d30875187607e8ef28c0706a48a745b5801200e22aac38b1cae1b4a239c5cd0f190abe6fc87ae846f) (ReplayFast.packedGroup 6 0x477473642e188e208b43a38bcb003218e43228677125608968ee8e950032131436e87ed0c2e00ec0b9822504560774170806d0c5e1a647e184d30eb605643d946dd9fd61d640ac87b08cef00e4578464580722a9231cc747123a24da116c22d17aa1d1c0e88bcb0c72132426383531d36167c21b83570c8a0d7c33b8321059e1a240b9893f09c6240c111467796d60fe45b9464583a2131c21b90808c731d1c0e88bcb003225045a3911106c22f5c3f68dbd0d123a5417789e917f6117e0d8891e85ab24c45b6410d96da08645b8408980321abc35686b11a4a1a5430d8d271de63f0c7b3803b02d20b54044817b0c7219e432286dd08be10c433b8f8b076e0432116cbcb0e8e250c1168f6503a2131c21b832106ae2da41a988b91901250e5e587471eca0d6c643807916d200644a1891f0e9218ba4a1cc8700f2170c5b444738d5a1ac434a861b08e525063a3891d17ad24fe00c8d250d2a01b48918fc2927741341a98c8a926f3d946434747978e446c2818bd50e8e2f1a267cd770d121a3434a86b1099e3d9a3a3cbcb0e8e34e430b86950c361ac430c868b02ee3fac7d4835f0a160c8418f843723a239fc64d835716e51ffe28584f915e2326c48b81ad0ffd24d628184f919311d1e5e58f650e8e31aa498ce5d1c3a3af2497c321125b1fb4344492b834e247a494d1111f51248e78b904c924313c481f491f83da34ec6c5491d86b6246e03c8bca802b07840bb81a90029246625481e10ddb1bb470d49178b4604bc0d3915c922b14146df40b18946352c34886890cc219cc058860692273c8c45d490b9e2209da173c2e706a619c2482c31320e5155608383f50aa923be1838604854f127c15384b891cb041403748e387da218a195c35f1e260caa07bc0f7209909b6136823e84a7094c6f148db81962ef246cc0e300c9235e0f38ea08feb3bd43fa90b291ab06dc5ed487f83c207b45bb45b3888a32ba268c0ed09a1035e06b85b290c3074c4e6483f801228ea170c2e1227920e68e68e06906f06dc78348058a8a0dfa401d12b0d690c4e1288312900306cc6f347ff87d2365a3f9c1ad03be3a823f6cd250d2a4712374c0d90dd11fae2a5824485570aac6a247df9eca2cba3e0c87f00a51e060ef87de8eab03a402f4717863e1a4c6e38f9e8e271ab4692870783da01ba235c46b16591ba600f810500d63b246ec404387ee010a36dc0d923d11ace69f8f231f5119b61d9866c8a570ecc29546a7982a0fbc60646a1835a2f7a33fc50517d519be23983608cdb0fbc73143cb87963afa325cbfb03862faa323c4ed038a079c6ad423584f608d22fcc2ed0422084a1d0cfb90d41087610e83a084eb3a4c1f14145828a373210fc275043e0c4213ec27d0989171638990aa8b6703645604579839a3fa22b7c1c700a9150617981ab221914c682883728a5f19cc1db8c3a8a570fbc1bd8fba8a4b06fc118423582d608d212cc2590645147647788f10bc6228226ec4210c0913462109022896b36ec759419986ea0662259c14f22ee124e6d180a2891f3ebc30f448d9c322fda245c6af034e0502244c253049e04a2241c4a3036a12e2240c25b1c110ac60bb82b088f313242638583086e1d5223bc5ab201e130c0d3917885a30b44145810d0c8e19fa16fc2df0251002e89d8111001601d223ac2f322150f163628f47078911ce00c8f0c88d707b40da8ed888a722e41a98bf2884716c438388e2881b071435d86e91b8e3efa1eec6db0c661bc43178017095207b423b880109bd0f2684f8fa8805f07b4036832d005d0e8e00b903c874309d40b58192872b06cc33743918d623e8a1b7c41310c10cb600b87490c5e01b2167ce35074d0b0e22b813b83c204ea00ac01506e50ac600b83a70c5634f2153c1e70a061b8437486e7059e1a9c33686b50dd608542ef8fd6850f3a1475e42738ac20966244869084af1a647fb4255886e060a126c37b063e1a4c6e38eb3178d090e06887fe847309e42b6423585d2436a0fbc54104e6090a0b1c36f071d05466b684c8829b00440a5c18f1ff104ae0778d80824b03bc7e540f1800e02fa052c38b06820fcc05286d107be134426c882f1e260c9a052c38b0d361acc0a5403f87ea058a007c00f04ae0954126825901161474298896f029a03c41bf824d04b200fc0518347014a04ac1b48f99091e016a052c96f029a029479d81d10a3a07dc29584230b5e1322078c0f112410296078892102a2096401f824d014a0534007896f04aa25a44c683dd03a208d44fb848b05620d1c4b38971024a260c07f81b10f8108d60a883dd0a3a14c41bf8259007e0934052872882a300fc48540f182a203c44b48ed1130103c60a6834b02a20534143851d0a620dfc028823504720a9c2088e171d6a47848b185ab018e192c078897112d2265407d840c854f054401f825904aa04a4485891712d105460a6803f12de0a9c01c815108e2092620f87f282a327dc153896f050e053401f805100720c7c238868f0d261fcc6a68dc707d2054402c81a70992160c1e4898082a325bc06382c304920542153c34b02990a1e007848c833310dc482414d801e1e0209ac4a90d5504ae4b7800f0a5e147412b8255049a0964227808b00b70744263403389de0a1a007c03f121600fc12b824d001e0664222852f0a3a12ac228853106fe261c28e824d0ae2))) (q (q (ReplayFast.packedGroup 6 0x24bc84547ff862e16fc44d444b889624741ad8b570a721ffc2c2444b889602244a1c6452391250632e893a927f10dc17745bf8b7e2fac17a8bda889724fc0e881d3062e02241ad8941085a112c5f58bdb081e0bd43c2444b8b7e112a4a0c1d106aa2d647d386af0cba0dcc5a4493f923a0d6c1c8893f1f02292403c8a20927f3fa451c8a491476292c27c8540872304ac1c882d092772df41b98bac8c8b10dc73f421f9196087a2b9c4691c35138e2718fc088d72fac27c8c3285a316ac0e98112815f022449f857312760b44057808908d63bb4322446b85a202bc49f846b127524fe16880af1eca2caa49dc93f127615cc044493f85a202bc044835b155e382c29c8a1492770b440578089156a0d6c29c8e0b143524de8ea883891a7101c4694573888a15ca475c1a903be38fa057cf65015d19de0e680e311d505be29c8bae815f19dc04489371832306c2b4853709fe13ac05781b5003e435c1a9816f103a432c0ee8cb31a1207340b991b4815f32e486b8381031e07740578cc6926f19dc04490e706b614e45d1491d9c160222445c45f17ed19de04486771e361abc3458e0b1a96291a41aca310fff01e454e467781123e9c357868b1c1619da3cac31f1a721e5430b46779a962a2a168cf6505a115ce8408f1a85a30b4404487ff1f020024557801f0cee2cb42b98fa68fff02247058a408cef0d5c33b8aae8c730d6c03c8c1c85a33d9416886388cef2074322c353164d0b460448fa706ae0b445f046399eca02245f08fa70d5e19741b98c1c8b7f0bc46f044e39e2e3ec221dc2d506c50f6e0ad888a85a31ab46928e6b16a102260448bca842b3fc410a4127803e1912042c607010a0b42044c0891c3219da044c08906b619dc09385bf0cee049c27183db0b6a073c31c850508762f62126c8091911049e5ea812709c619dc12686158b5604be09781a7048e1852097c1410d5e0d7c1f4812e849b09343ff45bf94ca14e4844424d8b7e06b480a8357049a2da23ffc70b20de16fe2df8c6a8e1709346434677824e2af2322c1ed09521c2a09dc1ab0275138e271812701122af433b86df0c8a29923e0c1b11b15138e093835b157a138c3ff853912a21f045b747ff906a0b2c3ff891d0ade24d6311868d124f0c8421b9056923b2f6c0d68357202a2d923ffc7ff178d20d683e854f1af91d5e72e86931b8e11042b780552116069c28287568c8b297c0e3856f1b2e3c2c6bd862307d21a3448b8e5d139220d41ab8644921b11040e3860c8cef19dc00485b51cea110472e8ebb0d26444c8358dc711720d4c2b78bf28cef022452f8a61038e036c6cb87c107da28941aa8a628c73399c84545bf849a2b8a271c12703aa02241ad8a5d14be06f48c7429d9b16372425d4127824e0a740448f7d146e3e041cacbd507022f2214ecbcb024e0f6c6e980ef1fbe2ecc008829d072a2d1c03081a706a62f245e38bd108a7077c3d84395824e0f6c6e980ef0022018414e845316c631cc00f892a824f2f2c1ca83db024e18e42df81cd11d6038c5d98bcf09c60d4c5e845bf87b618e4093839502de00447708bd4872b0f6c09386391796004477083950b7e073447580e317662f5471b8bd68b7f00447708bd512060e0463b4395990e240c64241278b7e2f1c0938639003e0f6c0088061072a24ac6394395853a19dc1ca8c6a9207170c791904691c713d426485a317d5210e8b58e6a8f670fe423a8db306c51ec614288411d550e46346839088a71ecc3d887b3053a114c7358d250d5a18b434581ab003e247c1b083210a1610dc73f8c9a8f670a741168b708cef19dc31c47b1926a1e023adc4eb1219049e31c8bcb06a6049c3ad904d1b5e0d7a3adce830d591d1e74086ae8dbb3ea4357865d222919de7358d250d5a3e121cac39518f518e614e8b468be71be435645bf9eca31ea271c10711c5133e25481e1035611ce1db8e2c83ff0ba46ba81fe88a72d943598c76872b2da43598c86853b022414e835707290f6e0448a3687930dec1ff8f6c872b2f5c170c22d178d0b5635782878cba0dca116c3c906e508960c691be826b12a41db8285035e04d2044cbcb011200646a58445099d05be1c084531a95049e3428c80821b07347cd4089979608b409382d5024e02241168747179605bc112810d132e0b841ca828700aa365c30f8d250d2a3bcc7b3835307b6322a1cac1a7038e3a6c63a8bfb0a0a40fa170cb6d16ca071c787410d8dba243c086422595da3af410c861715e21a547b3835307162baa0b7c127045a1d6a093c22d179618e42388747024e0d5c01c822d1579049e11687471796049c0b7801915e22a94495822515e1049e3a3822d05c102261168bcb024e022416acaef19260e5478740898e8e2f2c33b875b0b7e0b540448ebd02fa40fc78786171c9611cc28281a70d2a24fc1a984c906be3d9c27183db044e17cc6484089899a26c44d78c83011224ea2dfcaed15d22a9475e903f08e61414826861715e62bac2df893e8eb70d5c33bcbcb0eb6043433b8219121e2bb233bcc950cee2bc23adcbcb0e8e0d6c48e88430dbb325433bc1b31e1d049e1168bcb024e18e657783951e610b865e5835b02de210a093c74708e208b45e582e1099a18e40d383570c8a0d4c33b86dd0072049a36ec03915d119de6cb835f124e24940448ae88c7311c41ab864509a7) (ReplayFast.packedGroup 6 0x2bc05080e501720c9402881011d52383c3c0850b206e292a05cc46b17ce11ac35980b908d60d4c19280af1c1e02244158c2288d711ac1a980af01720c947078089003e20742b48be2870b17bc75f40b98172291c5f38d390f2a3cf205cc385223a449c05c40918c76105408a80c101221efa258c341096111ae2b4846a895b077c142884084330ecc1f68de91fb502be10c8f65015e02845a88c6306ae18e210ccf65043243b45f042199eca02bc0508051064a04046318b50815f014419280af01120404256895b0b3a0864497459d80a20c9405781010112256c00f8353103a305a10ccc1d04321b3a1bbc377185d12b60288325015e126e7e98100815f126c05080dd015e3adc879449b9eca2552235c90317d102e68af88b91a9502be0578f65093502be050851f0565028623580b91efa02bc0508381176d02be0508bc10b3a0c9402880af08d612b405080b903a2131c8078437176e06c4328459d88d6028405c8f3b178111ae050846b176912b6256859d1f0202845e0459d814228d2256c0b908d60284256846b01420c940448051015e16745ae8357187e0d5409e8c3a8b3b20ac61d8353187e13c47fb86991ff912b670780eb149a3adc52c40a1814212b4096832500a23f4c05744ad864a022425680b901d6383c05084ab08d60d6c2ce8f7d00c6069c3378019016116762c28b48895b02e4192808901d6383c050859d1efa19bc2568565082a153470a83751e0519be1c08a3a8b3b0284235859d224e2fa22cec3250112133405c8e0f08d628e405084ad22bd02862ce896b12d21f5c05c80a1148e00440048dd3021a01845ab80c717ee069c4a840a1825a0d6c3378b5700f20282337c61d0c5e186c75e459d92d63e044b487d7025a02e41ad859d0cde245403c8f7d1492259c5fc491594423d3c5ac466f83a20d5c1a984c720e22d4a2cec35b12d211c44b58f81064a0cec0e887d7025a02e430e862f1a4a186c34c86ad1fee24542ce866f14911676033835309923a6c4cb81230fde1674613496b8fae11ac4b489539cea11045f4870d12a525a63eb812d064a014408049678362110432847d7864a02243eb846b017225945ed857717cd25967be8f3b17ed25862c28b7e8faf0c94044846b01721f5c4b0896306aa2d2479d8b5692c302e4235878712c11f5e05c846b064a022414b80eb1c1e0d6c14283390fae258c6d087ef0ef9258e5f18f3b184525867078a3912bf3cec523495d81de374a235c46b064a01442c080ae88d711ac88e895d08d612ac05c8e0f04060d6c2c2856914452576235911d08d602e40758e0f0a060d8435786e30d5a128c88c86bf0b06368452147dd8a161f72235c20306b625742c280b912ba03ac7078357040625843ee8ea90a1611aa4aec0b901d6383c4ae895f16ae3aa430d8b5b0d62142c1b0495d8172383c4ae903712c308b4524495d8172383c1a98e6b0c5e186c34c870112b9049e22b8126907f20fc514406581d201924afcd391441257669c8a428bef17dc5e0495984120e9a05cc051064a02e4080895d12be2d4473a895892bf25740288325017204040448bbb0c3a166c316495d80a20c9405c81010112256e6cc8f1a92b30d5c60e4957a1fe366a05ccf65017225568938d4b183a0d5c5a888b906a6305a4a9c35317c50e168718a3881733d945dd8f651836254c7b280b91dc200142bb81d117e2134c5a88d7f0f9e0e124a9cf650172126e00c849b17c102e605c8f650d9f306c7c08a40817302e42accf6517c102e615980b91eca2eea05cc0b906aa3d942ac8b5081733d9460d8c170aee0fcc1dc86cf1ba62fc41af8001018e0a1405c48bd9ec639aa256c01911723e8478083211a4a12b445e495181fa18744a6c285016e18b224dcd390c32185c30d868b0d2a1ac424d494781ba3a72328c0191a92186432891c0925f397445c801f1e9a43b4659835319711e561d1879489630ffc1bd84b0923b425482648eb870229e2445c3811711218e1c08cc68fbb05dc7f546b38d6630ba36cc00915451af633591168203022405785c3099a0d5c0808aa28be30d5c50345c38be202bc0448fa70d5a34942e18ace8c0f28344f4845f141d17c60578aa3015e0d6c5678079157e02241ccc2d51f4d02be057844b0731136e4758e6a88970224225835321ce007c40e84db1c16308c7c08a4289b7007c40e8fa70d5a349469381df17c502de31e865d016d112e1cd808906a60d6c705844b06ae17c40728b531f4a1abc345831f06ea3edc1eb842d0b462d5a225c44b09b517c61ad835702462d4c1fd8fa50e1a1abc35684370d161a942f882d11cfe10b42df83171ad620622f8d15b16c116f61ad858516ad136e1ad84db16ad15961c08bf289b714e4523444b86a607441ab8f81098e41c4516439987320e6e8738088873302bc044844b003e05a461783991efa222a1cccbe709f234fc7918dc28657027c04c83390e4d05a6057844b01120d6c48e816906563e0419c809f1f4e1abc356868b0d2a1fb418f86d307361f72195c6b30112007c40e8a390022196c2058fa706561abc35a86ad0d161af469286950fda0c7c69386d306ea0e6426d85651d6a2f8a2b2cbeb0b7e17c21bbcf81149105a60448101803e102c431835f065603f408086af0d5a47243458d25063e349c1bb81690aca1b642de86069137)) (q (ReplayFast.packedGroup 6 0x284a374c651007617c470780110cb62fbc37486b31de618c436881ab09b6077c1a087b11dfa2eca374c03b0ca217c4008865b17de0d4c7078c5118fa06f433880fd01962532001c01f0dd23bcc31681df0006223403b8f388dd3007c07d80bf00ee22f2359c1051ad119461ab86b30ca11b660678bb88d671fcc3744199898606641e7461d8ac21e9a256c03b181612b401d86a1046112b601d8c0b0e4e12b430e4685a06e294230ec03b0db22f7a256c7270be2004400f803b17be1a145dc861d179a01945f781a9095918761db80cd1dde1872342c0110a3e0d4c46c8bcd181a1a145f74671803e00ec762861d18a1166e359867100ce1dc401c87710d6619c401d87810b3618b469381dd025e4114751478180761e048528c968f03073c01d88c91cce3aea3b8c6b30ce200ec3b88c0f00761e023c3c0e91d6d1e067468a3e8ee300ec7c08ac48d671acc374472780761bde1ab8b4e8dd300ec5ef44ad895a3ae236cd037147d1ace01d8581181d1a161f886e88ce30d5c1a4865180762d3a303c03b147d17c601d8ac48bdf3a2c190459d9a2e13d468c456b8a0a346a2b1ca3b01b629022afc357211108d60a78153046a089a225c50b1ae10e7e0db8f0a873b43fc6ce43979412410456443598b9610b2147ce7f17d501ae34b8fc2807700ec498806a811f158c2af86f680d70a3c01d808f00d60d641a988fb142d0d66147803b011e01ac73a8a1c851f0a3c01d847106b60c9472e83370d121a3434a86b10da60d7c1ce839f072e1e64393900b0f210ab68048abe851f0a3c035808f0db10a3e047803b00d60a3c2788509154e0d5c580428fa1d600ea0cdc0cf17e502be0d381c71d36265c5fd408f9f9200ee04780af03360ab400c835911360a3c01d8159123d0d66035835515450a3e30b861b0fda3d5a0cdc0af011e01ac3c38ac8820310943d540af864a023c08080af00d6066c50c828f166201ac50c800908f6170c035844b1672350c2b58359003e117a225c06b224e0d661a98b3a851f02bc035868508f5066e192808f020202bc1ac806b0336112c50d8355140e080c147846b9eca2852147c06b051e007c035889b086e181a225c19b00d6449c147c3531439066e0358a170896286c0cd8685140d066e0358a1706ae28740cd828f1429066e1ab819a889701ac6a59127117217c450e4359864a023c08080af00d60d64225859d08d516f61a98ace8b3b112c1ac859d0b7a0ab61a982ac8b7b007c44d84371256131a235c009156a16f400491ed155211ac20a81b10ca217bc55c4651a35a3ad40ee83751c9a3b32225c00908961a140358ac88c2b01dc7ba435980d614dc6a5912709fe1a243468d250d620d7c1f983590c2a01ac29b84ff1a961a24692868d0d620d7c1f98359224e349c1a981dd235a2d0a30ac00906a62ada1acc00915621dc459b419b80d628741928a1707160fcc1ac8a1f0b7213d40cd45ef881216d627a87aa889701ac551408f815e16d41ad8325067200e483383250c46188434686af063e0d7c1cb83a50f261c9c1aa808e82d3001c75f412f839e3dda057c0af02d217bc09780af202a071c5ed8f650c2a112a097c5ef015e01ac097865106aa3d9465988c7220919467b28b78825f04bc2d585a317b62fac0e384091b2d17be70c80af00d60d6c4b086c1202911562108dea815f08b48718455015e16722e1cf65165102be03585c3015e17bc34283530c733d9459345ef80d6126a057c5c300d60ab42f78321086e02ba2f7c06b11720d4c56445c380d616f65678357154516760358acc89373d9459640af898e02bc261446b9eca2aba22ac49b08d6115224dd06f08d640546bd849b06ae35ec1bd910506a62e8224dd16506aa0dec8828d0688d744fc0df90151aa216f40358437025e16ac82b44559eca112e03588c683371e940cd87b886b310842d187a3206a0f3a156c06b159d0a3e052891c84df0ecc30141f5850e18b20b4c06b157d02be2d581d4814306fc28584051bcd01ae035835b051e374c0b481f5014202bc1378eb7106909be05780a1064a01441478169020202246e98f4f12da24547d28355184902be050832500a20a3c0b481011ba6007c7a68e8d1491028614781f500d602bc1ab826f014207348078b56814309bc057806b051e0c940288169020202841ab81f51ba623045fb8967146109be057832500a20a3c0b48101011207d40358dd3003e207413781cd201e3a341a98a9284df0c94028828f02d20404050806b015e374c0fa88c104dd0a3e05780e5014107d60288325093605a603580af014202e66dc80071efa3922048ce45051d01ae05c809101420144192806b18c602244a985c280d701ac0488b488173024403583571691024605780a11fbe024403580a100a20c9405c90ed0b8502e66318a2112522d62048c0af01423f7c05780a1064a0244631844a812301ac05780a101ca024487680af00a20c940808ea914421f745ad409180d62d5c88e8a2080d701ac0fa80b90956014419280910112254c0b44091864a02bc05080b903ea0ab45f180e51a860242156c06b00ce0d6c19283d906b101ae0fa8051064a01ac0448953020101ae05780a101ca02e4754835303ea12ac0358963015e039475482ad17d501ae00f86ad1a4a1a54035806d1f0e03ec0ee8455018219c427241f583ea) (ReplayFast.packedGroup 6 0xfbc60545d38ba60fbc2028caa8ba732cc1fc8ca88b9b1ed43dc85cd0f6d173e47988f10ba622822e4c7850f5617743d745238bd6176c3de417b82f63052147c28f0a4617b42ee87bc8b3737d45f745238f6a17643dc45218f6e1ed42f187888243048428ec89311060a7c4554407880a0fe4593861d1a050f5e28e83d711ea17b445243d78bce17942f088a286f3173c2f288a6854b06dc57b429b85361fe444a429b85360a9414f8890853721f414d888085cf1e5c2ee879a851f1e243c585d50f1d09363288b1e824304844478299112d0916290877905360a943b7422f97de17241eb8b1a83df00e458f417b83de0932001c0030b3502be57f82cc811b18ac0364003811a0d3c0018a3d02f602bc092834f00060de4122867f06ae0de40928353045e0a3c0bb903705ce191477f428f986a2dd40838fa11b060a3a122c003069e05ec057835706a60de41178bdd02ee039409282451d5240dc173cb8305ce2e4a122c0e5024a02243868ee5086e001c1224379824a0d5c1a98f3b118207440448e9b0aaa148c5a686b31e490a3e792832107f210dc14742e7837a0bcc28582e682f70d4c046800302f60d3c51e417b80060d3c5ff834f015e05ec0e98003098e10dc1bc8357212208ba1bcc1d30f0e131c04484370e1a30020bdc34f02f6000c0468a3c82f70d4c1ab834f000605ec2038003169a08bc1bc89bd137205d2203cc9f206e2e2a117cb8d206e32820bdc003069e0d5c05781d1098e10dc0bd8b8b23ba0c820bdc0af03a21324001834f06ae05ec20387ef03621d4c1178b4d180225dc0ba4523971a3c9c6224407815e0744264858300060d3c1ab817b080e148c044440781b2101c6008fb3209105ee6608b8317e6271c4e1817582f605d2057c0af0b37000c1a78bfc87db361c70e8fc0815f0fb40468003015e0d3c508859b06ae003453581bf1e16365c28583e9122e29fa067c10501aa033a2cdc08d000602bc1a78a1114fa166c5358eb30a1218843578353105e29ea2cdc08d015e000c1a78a1107da265c3ab8a7c875f0bcc173c3f91b6902ee05d800100e102be1a7800315860fb4057835708e200e430640af815e0fb400183af11f60b9c65181bf1aa23c2c21b850b0d0902be1f680af0c190ebe1a98845184102be1a8803902fa39742208eff0d1a02bc35883ae8a9706b48d940d181a230ea28ccd250fed0fb61a7859a874f142c813437992461d420bdc10707da3c920bac01707da413479286af0d620424085868b0c360c7c1d3837902f605d431b408d86ae02321d4c3a917dd143e28c87d30bfd02361a7808d0a1d12be244901a811b000c5a6854b011a3e041a98089000612bc5ee8c010d03077c4724555881e0fec66f408d8006152c04685550006022434085ab098610dc8e446818d021a9a2aac9970d4e06cc2aa408d8a960232353c0891eca440c58746859cfe338a340c1b303522bd233fc1b103522f6a046c003011202348818ac2811b06cc046454b869e000c5fe854b1c1e000c7b28bfe8ce32fac654908f195519466748cfd211e33c21d4c1c7075118f65598ab11572113622090810899181e3038ea28c53036c84e461d8bde3c2a303c441038e1bbc84545ef8a1219fa2a5c34f0a1e17bc001854b0c0e183623b81b3126a0152303caf50c0e03b42d58ea909862c6421b850b2115181e8a083f306be1abc34589268bdf152c2cd85ee8be3075426245ef80062c3464e81bf0462332a2cdc0030aaa000c0d9859b220a0d4c66a459b836608c22aacf65161d152e00186df158514ee0df850b1bcd143e0018bfc895b06cc88240d3850a034a229c3b70791034e0d580d31fca455c34043a981b60a8a192c0e11c910a8e220860c848b3afc26140a987721552001c7270152000c1a98f8100760c9419c8245132e18a43c3842706fa100429988b0848b12b4054800303a21324263854306a6114c213803b17de3e041928339048a0df404f853310b222c444387d50546226469983a9116d12b6229803b003e02a40018f810c0e302c00180a91d6e037406381d1098e0d4c21b803b0bde12b40b98f2a895b1444353847888a700ec5f780a900060d4c79d88c108a618b431e8bcd181a143c5dc40a9815217c2229cef30d6600ec3388c7c8153000c05489970b3611c4173c357007102a601d8ac505ce02a42cd803b00060d5c238845285cf02a4001859b00ce0032054c0a90be1033e1fe90a681530d5c1a9803b015241145a784ad003e00ec6928bcd1d8a3032054c0cf01520c940708ea9021e0d4c01d83930a76303c6068c1507161872054c0cf0152187c01d904500a902a62388357000600ec229801f01c23aa469286951de6349c07d81dd20ea0b9c05440cf8076033c5dc44ad8c3e01521f0cd23009d033e1a9835700762d3c01d8ac500762fbc067904507c23032229c03915590f8637c8e7287af034c56c4003895a00ec00186f6833b09142a585a907ad000e01d8bdf0ca200ec22983530006210c342400386a600ec606819d07c2004480181a701ca000a374c529102e01f476143e180763bb4573419d8076147c0708ea9164a0e2c1fa81a91cd6136c0ef862d0c620d0432e86d107c2067407d828320e9114e328803b0dd21dc41a98c0d007604942298bee8d0b40dc54144538d0a06a4229468580761a123b8c03b206e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc67a81591956146c5cb4171814205640ba817105a213dc2dc887f0b96000c2bb8bef05e60ddc816890511590dde43d911f10d10b460b88175014205645bb82d11c1e15dc5368bdb002e2ddc43f81b109521f04720865f01f6041c3058615186d0b465bb8ca9076615dc14a8bda82eb02840ac81710b7205d427b887f055f12a42e68372849b070c162417582b2028457b8b7702ba05c61d480a182b2000c050817102ea383c2bb8bf3049a13d415782f305a228b40de8177042e36cc7d442d189ea079c23a82870cd10abe5bd840714dd093665e8ba9152a142c81d417582e205640018175049a0abc2718ba0855f0934001815902e205d427a81e703f61daa126c00302b205c40ba84f5204e32ca0baccbd074e341a0b8c0a107f205c427a81751c1e15dc12682af05a20bcc27a880306c50b4600a8a28855f16e427a83f903ce0d8c35a86f109521382126c1591692056405081710aee2f6c27a82ae82eb05c40ba84f507f210ea0bac17102b205d412642af895207b42b987c082eb0564050817109ea0fe41b186af0cba05d4123c7c117b505d62dc84f507f2172c00181d302a20aba0b8c0a102b2000c0b88e0f02ea142c1238a3302ee422c21b8861171206a41d742478006383c0ba850b07f20d8c35786b10d16186c168875106ee29e20bacb8102ea29ca0b8c0a102b2000c5f4850b02e2409c5d2417197d2142c2bb8377204e331a050c159000602840b8824703521d1c6de453b9d66189c3308372858b356402a424796f6057457d4171997a112c59a40a18142056400183f902e20b1412344ad91e6447c45042c589ea10ea123c159157e000c0ac80a102e213d41fc880082e30fe416283f902e2142c25a824716160dde0ef87b2848f16ac123908a82e312b458040a182b2000c0b880a109ea0ddc5bd8ab11742101425a437786ee146c59384e385aa3d2a1bbc4f50ba6200457d40a1997a2cd40508d06849b13d41b58b7882e3056412684f507f210ec0ac824d09ea0fe4400817115f10dae254836a858b2e0429d8ab6849b000c24d83f90a763d9465c417587f2005c2718be882b305643c38eb71f0203740ba8bef181a000c6098b4f147e005c5dc81ef895206c441d417582b2000c0e8878702ea2fcc61284f503621d620bac5cb000607440a88eb701ba3cec1fc817509ea0b120bac3f916b212ac1bb8f25020e2f0a0acc1ef158a07bc0018175049a2b2400185cb159e13d42dc853d031e15b44238aa309ea4634357865d0d160c840ac8d8a8a7b2a8c4cb845f94122b04203c01708bd09361268b3504ca2cc2126c44d159507be006824d181a09345a7824d075207bc2dc85ce8753000c609424d801a0932132d17b1cb9093600185eb059508e63308d8a838f17046b6865882eb000c0ba81c704722c6c5568b23163a0ecc12691ed052a2fba126c1750472071c0018b1d164616e458f84ef080d08e60e381750b960934673823923da2fbc200858d01b60dec1324239838e09346738cf104720ea2126c1c70a7a16e411c8bef059a2e5400685cb049a173e27784a903da18442e6c46909c1101e20387b88a7b071c0018ced059a08e45f741c782ea000c0e3853c8adb447c8168dd48a7b101c31c85070935071e0ba80030472101c0e38bf30a2e13d4290815d1741148620286288a2f3d9468341c7838e141e27a909a838f3d9466381c72209101e2e5911f0b8235b48168dd50a2e14846c68228847305d42e591ed04710fbe0838f7f0daa01c214ac4a903da06c4716417582ea000c14a8a1316362ab45918b1d0766005c25481ed12210a56006829482eb0a54238800302ea00e423584071b7a069c35786ad0d620fbc32e86651b162aba0bac99102e9101e27a85cb0006422c21b84c51ada18e427a85cb07f20b121f7cab1002e1d2448f417580722adc50e8945165a05d459a42c58b720abe21288f2852b172c0018239055e172c00185eb052a0b12157cbef049a0abc5408a83150e112450942cd81b61634336424d849a071c58f42c5858a0d8c357868b1cba0b3450c42c5a0be00e2157c44102fa3a3477f81b3155908e611c82c50606000c6b682ae859b00e431e8b31165224f449c8174858b0c0c0e78239000617b214aca8907f210145d08e8d1a0508e62bb85d7000608e4290911f0a0e173211cc7e90006175c11c8507034e175414a84250b9d0a5628381fb080e0fbc43f88790bd2174211ccd61098a149c29e856d0472093c16282950599175e00181cf0606131429385c10fe21b5a283c5d70a0e33ec5cc8b1f0a3632b22fccb251a02146c5cf45ef836e2cd22f6cd5f1bca35ba1f7cced07de33d2157c401084a0aba2f5c50509ea00e459d45dd83c21daa109c5eb19a1081e10982070bf21772103c789040e1daa2f5cb230fe62e72283c4ef0a0e32c22ebc50b0bde13d465f45d58ab6170412785170ad9148e2ea85230f6a175c3dc45d58f5e1eb42ea87aa8bcf13cc31f40b981ba02e214ec1b505390b0e0d482c286f3179c1bc42c389e60b0a26ec30f09b9150627b85408bcb06d43204147828e0132247c055002e123a2eec2090ec10b9e17387828bb3022463c451d85e614722e8c86b0ba221b20bdc5d902f5176e35991e516cd148629085db0bce17b43dd45db8f1617843c645d98bb6176460645db881e20241fc8c808bb3) (ReplayFast.packedGroup 6 0x284117806b0b9610ac0438003075216e41fe8281095a0bdc654827915ed0a061d4827d89ee2f7a111c5cb095a23cc1768d6d205a0f5c13e8222810f073c11783fd01420a041d485b91f96031c071828f18160f145dc86cd010d0a260828b4e850308bc05083a90502399458d4281981609e6332843e845f01ac0508bcc825710b4095811281a3015402981a7018e409426240a180d6028428580d0831310b409540a180d60284068c5cb085a0342059c827095e22b2050c0b3014201ac00184f517d213d41fc8003031208540e8812500c6055477080050b9607440a885cb0a46172413c901b1da60c5210ac003159d062600184f517ae062427a8b591f0213d41fc81051e4a29220c4c00309ea2b3a059c06b0b9610ac05980d082270c5c2df88a081a30fe43d540b380d6172c21580a1000613d45f484f517ae02cc1fc8bd706be1c3435784370d8a016c59686db161502ce0e783f90b961c3421b84c51ada126c7e582c10b91028603580d1014202cc089815980760d445ee411387f2000c089807901a6242c4cb80d506a22fb2089c2151b2e265c0ac40d386a20222059c0d100d613d40598003026631ca059c4f507f2000c059811307f2000c5fc80d501a5044e83889e88167365c089835e8143034403580a1031216e41fc85cb00060d8c357862100aa069c0a880b283130fe40018189042b0d8c84e86af0c4201540d3900f23b106266f383630227069c357868b022616ac0acc1b718ed0286068806b0b96000c27a80a1170231cc42e8c3f02ea05645ed4175885a125a0acc0cf1ac615ba068c06b0b9610ac06883f90b69034603580d081a7365402940d180062f5c7a08c1c8143141401c406b80d6303403580a101a2318c0698ac881a301ac050800301a605640688bf30a160bcc6128bf310063ea2068c06b17c6000c03580d101a605d4050815917e63cec56d853f043505d665e8f3b166905662bb803b06a22c42069c06b0142000c0698bf3042a052601d835119b9034e23b80d180d6303405080d100d6034c6318ac881a7000c050806b01a2034c5f98149042a341a0a4c405029213d4290414998c6000c2f78d9681a7000c050806b01a2034c0a48159196505260c4902681a7037c08885cb0606425a068c06b181a01ac00180d10292305c6128bf303c2034c5de41498006028403580d102ea2fcc61284f5029232cc5938c5b03a23b840028285036235fc6eb4149800601ac0688bf302ea309427a84050b1a000c5f98c25095208bc0d8814918760edc142864882933adc0e8886510ce05243f788550456214c7ee8299109d08be56d83b71a0905d65f98175042b13d41cf417580a2341c63284050b1a17bc84940d180d6000c2bb80d1164e2b6c59a8405076e13d468240d180d6000c06881598a1606b475986270c4219ac37886af02b212a40f0821506cd05661188d0681a305d40c4806b0b96000c2548281039e0c0c11780d102b10a066598c3b036622a2068c5cb0bbe42740d980d1084a2192117c22f03662154068c1cf01a232ca117c1b310aa01640e7861f0a5e32ca0bac06b000605d20c4c06b000613d40bacd07080a404a080cd6d049e14742a484c280d70404035812f89ee16e40f082ae82330ecc27b891880d701ac08c8bde80d704bc08c81010142265c1a882e701420464001812f132e2fbc2e581010b7201ac0048e4306a206dc41b8a51188605d46b68280825f04645ef806b023204040508189025e2fbc254822f18c62c6c819858d1bea4662117cbef045e0a24147c5110772313a144c4a90cea0d0c3308d4d23d2086c627422f818e3adc117412f8aee04bc58d81dd09520ecc37641898142040408c828f03122fbc0288009089206dc5408ccb003220dc62781111bea016473c862700ee1984144418985a20402035c11902020284035818906a20adc5ef82e780123cec7218a13161a1dfc56c42b781420464035835103122f7c0508e43001204640808bef036e20dc5288c43056e1b6402c42b78c4e187c3308695056e3f0a0c4c577132e16ac076818915ed0a0682086951aa906260d9904a80d7046408080a1051e0a040c48bdf0012302c5f783b300d6318c46191e90cca1b0a035cb0d142606c4035418982320a045f7828f020202842e58189036e19c20c4cbef00a20024822908f19962a0400c8df500b2189c30f86610d2a0622035c4a91c5a3a5c26a806a8503040408c857705ce2c6c1408af685cf046408082d11cca32a2168c1cf025e07740d98255098d0a060e7866505010a3e1a880a08233040405085cb000613d4147911f1ada04641a88f610672233446785e311390a3e283810082eb0ce446841198ab640b408c847e82b31ee488f902d044d04061d4815900060fe408081751f3a383c0d38a490a16080c2e581771b6e1e5c3a682ed0706096c2ad828e82eb142c1fc84b5159d04061fc850b0b9604020acc00318260284001815902ea2fa40018f3b159e0fe41af8d970d5e069c3458e6c82eb000c5f4817507f20b4475b81d1018e30741d9847885a32cb4585858d0a5505d61fc803b1b2e0d440db8cc282e3000c5f4415987f2000c0ac857720262c020acc5cb0006073c181812f205a08ac2e5828f07060b9a050c159014205c40ba8cab17e6000c2a08cf482eb02840b881750aee2c720bac0a102e2)) (q (ReplayFast.packedGroup 6 0xad65ef82b50583108448b42b58006304c15a8b951cca2e5a15ac003055f146c6094281a1da2c92117c1bf11ad05960b3812917cd00761f883b31c1a00747c986c2803b04141d98e0d01b21b0c3648d250d4a19cc3278ec51fe601bc1f184a1026e00742dd82d702c9059e0b3812917be088e8688f9683ef00ec5ee418981ca3edc16083d482f703b421085a7060e088c30081f7045d04a62c282d116ae0b4415782b50502059c0bd818902521acc42f8a4683130abc0bd82b505a2059c0c48a6514360fec8a24189802e20745ea417b856a0b44157816702f62a7c28c85fa82f70ad414082d1055e06242108a47074605ec18f418982ce0a0415a82d1055e062454f8b41002e3a3a0c4c2c503122fda162c45505c60b1456642e39436070c88242c5802e070c02a8e030c3e082480c42af85a216145ab816705020ad416882c505c60d3c1f98bd5055e30ba171c2b505a209f216fc3fb055d0b1670782c5228e2d02162ce0f05be0b1427c82e3069e451c59f42c588420b14171ce0f0076451c58a42df9c1e43b48a38b3885a3438c15a42c5866609d2094c58502510ad68628c1082533b94072800700c6030c05f84890252097c0c981d7056a0b8c103412982520b7c12d82c4858f127c3fa42c585d2081a160c5a107090ade3418ac4854b383c562428185020a9460d42a98076336487682a91a150abe489836685530ccc1be8c2d0f210a967b282a4854f0dec7308700854b0a0460842998ad22e2a140d0e305010a3e00b83ec851307ec43a42819816059c1d9819a833b0dec77a86c70339066e222819a84fb00ec602427780762b0a13ac3f3117d099e21080ed060e088c46f900b02a508be73782c6844710842d388ee828b232c0a24221838213b424f89090971071e0d7869e833b0ecc1f585930781066e2518d2d0ce90666183838c8313108407683070b4e45dc0a9860504fe028a0bdc3751eb905b62c28ab082cf2f8c61190e31819052628181c1088a0a9a095c3330f2d044e21388c50f55006e0e284ed093e079c20686471a7a1bac69f8eeb04ce137c0b3842f00360b6412541019bee2fca059c1b103662c2a043c087181a0284059806b0b9605b42078101022613d4095411382da02cc2e5806b01420404043840f000632f4285812a820305b4043806b0b96000c2158c2509ea103c3d540a18166021c0358003014233d463e8b1d195613dc068c2f7019f07840d682c4814302cc03585cb019e103c0a484f5014210b408940a181a20404050414981a2021c05980cf014201ac2e58003197a142c17b8e01020301ac0ce40d1810e02cc0678003020213d40688bf304ee1ad43358149222e2bea0a4c0d51215034600180870166033c08080a10b5609dc35786210d1603445644101881e32f459a8c650a16032484e40cf80d602cc043800315d6323c8378c6c8167021c606810101660744043800302da06242078f81132e2fcc17a88db019e103c01d82770d6e193c09b814914aa29ec07e8351145905265de8c011e4e0d445a940cf9f0205240674101810e3034059808700d6172c080816d02ea2fcc6ff808702da000c612890b159105b6043806b17a10406059808700d6000c080840f02da2fcc17a817b033203540658ada83332fcc17a840f12162b6c0cd8ab10012066450b419b881e03f432b827683330d7c35b864f1b9d05ee59a8c651f5a00ec3128cdd0c9a42a407e8351175105b64cb80b282032bac6478bb309ea10244cb819b213902ce043806b0b96000c0bd842b01663032067cc65152a3c9c5d440b38b6a3092050c0871592021c05080030a2e11b448540a180d6021c0018c8f18fa320427a9026810f01ac2e58003014208bc04380b3019e05b45f783170b7e304c2dc810117bd0626072806282db172c0c440cf8166021c11783fd014201ac2e58003075216e40b6819d17de0c5c2df81990202033c57b41018b9613dc456855b1cde0402067c1a70b9616fc18b83590006033a0ccc5cb000605440cc419d86b2125a0b6c0a1045e02cc1d484a902d9066642b88ad09ee0a920b6c5b907fa05b40978c36819f229c6b681988167021c11783fd014201ac2e58003019e2fbc17a80b3182616e40e3800303a205445f7822101ca36b40ce80bf0912406c403885705522212110cbef000637bc2ed812304ea088a059c0a100d6000c60980b3038f01e489840b380060284117808700d6033c5f78c130b720bd42e5822108e213bc0e38289016508861ac822084eb05440aa87fc8443000c6098221034e00e483f8aac8447176c0918223223e2062110c003019e2fbc60985b905ea0ff42e58151114e00e41108aac8447176c0918820819f172c00183fd075216e421680ce82db0ee407f8274819f172c0e781510b5627a411183cf11f2151c2f08379060223da043c22f07fa028403585cb000610ac0438bef05ea033c089831702da16344528d6d114e16e4609416d99da13dc65440cf845e028403585cb085605b40674221820a12bc410416d83a2172c001815107fa08841d440cf845e02840438bef05ea05b458d80d5019e002454080530c4a19346e840cf963603545ca80531ac6033a0b6c27d01b216340b6427d87fa000c6768b23076603642c68e62810f01ac2e5842b045e0ff40508003010e0ea42dc828103a6054413e88f28503) (ReplayFast.packedGroup 6 0x3d941e28b5100da3f545e7406d86b6000c1a98c1b002e0d6c2228d4b059e1a2434681731a4a1ac4036835f03ba347420043ed8d1a1a2c3588fa31c290f167b28b51078a0fb41f881d109a50fc6686802f802e00ba1f6d1271a962e948ee81cd10c50f161e2855f07da3d941ad83c500062cac18a90d106bd0fb61a983c5878a3d940bdc03b02f50f5e3328b30878b0f147b28c1c878b0f1401c84f11b36248405343c59eca2abc1d7c1ed0753005c0368f43002e23a403683a7874a3c0c316439f8076449c58b4387813e1caa1c2c3f317c50ae60f68cbe8183038420a811501820ae46d0419f94ea20dc52981110ac6067a1c1c0fd1cf90de610d83b91c5502be18181cf01da27a42d58a03015d0dde547857086870d0c2ce436b9faa2f5a1b3c11520e90d662dc9128868713c42b540bd868613c405e434386b6021c59e4341965a13c459442c99cde3b2c2d282c8865f0fcc2058c8c862b0fcc67b4309826a30ea10cc099178d05961ad84ff02c9067e0db8f9f1a56067a00ec0d904320072180c03b14790bd61db8a3485d32fcc1578a5485cf0d6c0018a4685c70d6c0018a4885af19843e042d1a13e1f02154c2a91545067e254819f211a0774141908500e908662c484ff04310b161ad808717f50ade0018acc855f0edc2548e2b04350aa600b875a853716547898972843f19843084145888a0c6c39e4047804a087c0a280468513164c2228ef505121a441a090ba85133dcc77a4281973a11040bc85308037006c5c5427586e62cd2121c03b161d08be373848281770ee408380ba82c707845d6402b8056058c1e842139c3627848c6419b95822b241f9829a8097013402590788333306c2b48b50803733647df861f1a4a189c378866b13a6006c66c4097a04e2aba032c0650336025c1a6806a80cb01940fb8bdf00cb066c001809700d60194109850b1c1e350c1aa803b03322aac5c88b8305e6033a0ccce0f0332146c13b41998076142c7078d43162e330c17981990499084e04b819b00d601946a18bef05e6383c1aa800304262ab45ce84f7019d084e04b819b00d601946a18bef05e6383c1aa821309ee079c1178d3f225618ca117c24d161901960cd8003012e01ac1aa80650a1600ec0fd876b033207845c8406580ca2b140cd809700d6000c1aa8065048609d427b81e706fa08bc1bd828884eb2c8c2928cec84872ab42928b9480cb066c04b806b06aa000c008851f00ca2fbc0d581fb04862e745ca828116bd090e60981e709ee1daa117cccb045e33b20cdc24317ce066c12180970b96241c27f90fa848709d40cd82431c1e3d941544275a1c6066a121c24317ce090c55f819b22fe025a121c24303362b3422580968487090c29c8aa30ad2066a121c19b012e142c0e2917c83372f7c60880970a02066c707837d0a661e820cdcc11056e14e45a7419983ce301a085c03b1699025e04b834d0332090c6e980c70a3e000c707810b06fa066c13a8be0833700ec0cd84f9180d090e04b834d0216066470780970a3e090c15786af06a62f845f48fed09d62f9a157c6c50d162f9c5f08bb509623c22121c37d007638140cdc03b230e1e820ccc10b033606645688beb000641bc61941998486042c0cd8097069a00ec57a836f0331090e04b834d021609dc085819b0006025c837803b1eca0dbc66d419b83362f9c0cd810b012e2afc1aa8b49048608cc5f44243869e07da00dc9d70035066e085809703360d3413e419b812e042c0cd83550ad22a8a0cdd13f0215006e00d8cda82172f7c085819b0022019428f80031c1e302c5f781ab17720a04609419b982a025c20d810b1c1e090c18380df03364314675419b98222ee41db819a8487042c7078c0b17de147c60890cd1771048630086050522405c09042138006084a085c10b17bd06461bd832e82172b1404b810b055e064206fc11501be053a0c8c355169d042e1a9809782ca000c04b851f1ba6383c085819104862f820c8c0c7032209d215ac3b30529090e1218c1c8323031c0c884f9204d0a0625481e108e504f65f18be917ca04f45ee427588a62ed2121cc1717760ee4301419188a62f0a085c0971ba6031c707851f1816144460683eb1edd042601d8b16814b3a9c34e86f10bcd025e04b8abf0216025c0b28003021206445648acf09f220bc56886ad1d521084070827515760ccc35f80a51585064604b81650212042c001837d012a2b3c27c88b5066609da085c097157e042404b81650006042c1218ac903222d0c59e813d06a22c620c8c421159e13e40c84243812a0df456784f9233a22d2085c097021205940018243021610842d18281166a13e46c88d9a8503168c210907b07e60d7c3568d25159e2a8c7588aba8217025c084863902ca025c08480030215090e1408b3c82172b3c56384f906d5042604b8ac4811f0f7c0858109070e023a0ccc03b224106468ce827482f70d445ff409782ca05ec04b82c117d5025e0bd809702ca000c0c882c120de34520c8c16507e644141af81a70d5e05042d585a30c9505ee04b8559012e0594001817b20de145a0bdd147012f2f7c04b8165182a10842d1907b000605ec2f88bef086e070c36c8d910611025e60682b5182a090c1a88bfd18160e2c1bd83eb0dea06445f780970331090e6058bb906f60fac12142b582ca000c15a85f917d5))) (q (q (ReplayFast.packedGroup 6 0x1403680bb146a061c52f883f14f203f43898fa6830f03dc51b8285144203f406d8a4882b3001415940db895207b433e8706817701b400280db017602e47218117a1122822087c4a903da084a05dc005147601b406d80bb1e76056205dc10f000a02ec08b8a0f06b6000c53c8bf3149e12a435f861f0366426402c40bb821e036c036800506b6061c5058a17050a0ee40c68a0701762874001819e81770ee425481ed0d5618d432180ba831b282c50b83b9050a06340cfca1b0372128c7e7418d942e0ee41ad800306f2287450c84f122a9061e844835b20ca3864486818714b220dc1ab8a9c830f000c0c38a9b106e295a0c3c003074e0284550883714b5043e06d8415031a061c070811506ce18ec087807d0df60e3c1f3418d81b601b4002818d12ca03ac1a9883f1b4229e42c1829c831b036c20a806d000a0d6c08b8a0f000629e41aa84050071061e06d8005030e06347ce80eb0a9a0d4c0d38da106ea160c47583b1063d06360c38005078d061e06d806d000a257c036800503620d540c38a09054600e20c3d0991411036e0028a3b01b6056600281438702291a08bc48d141d03de1a8830081b7036c03684ab000a1b3c75b80dd018e0bd41e440db80da001408b814301b603dc50a414394120d6c0018143033e2a320a1c56314760dec38b411786b6000c1aa814281ef285c1ad800301ee287206dc35b000600e408b8159151a036c53c415989e23c2c6cd8159036e29d20acc3bf0445045e02981170c422a348a68a94828711ac2b18a49022f0bfc01c408b8dc2120a03ac3fb1b2e3e940d386af01163c42036ca39000b0014036807517ce02d60b2853680eb0d4c002806d069a00ec6529127194d01ce21083ce80db00141ad807302b20014039811700ea01b405a85a32182050c0398123000a086404f8be3070a3eac38e8b5d01fe2d8a0acc08717d5050e0028158822f0dd418f868d0d620e141af40b581d63aa203ac00500e601b41ad807501422faa045c14101aa16ac5ed4075872a2afa039c00506b6000c5f4806d00e60e4400280750432027c04580b517d60c5c2df84f50fa102d675a837520860c7a045cbc700eb03ac2a68ea906ea2fac18f868d23b501ce1ad800300da00140398075160231cc1b78beb081e0a6a03ac073000a0d5403a8fd5169101d6571890f16c501ce1ad8003000a2fa4036800506aa350c5ed80730aa62afa039caa706de06dc5f584f51e1501b67b28be1000b0d6c036821b05260d440028f3b06550016036821b05260d441aa8073000a00ec602831906ae1002002c35506a23df46dc80eb18c63e7400281a706ae0a846bf8c23185e02d425481dd00ea460c08b83e90286061c1a1808b0451061e1ae8f8f0d5a0ee434a90411891022e0c68187011502d65fb84a9067e31240ec84f501690a861aa83571f3a069c7be90fd058a0a82039c35b04360d44039832a82d30394772816907a901ce036821b052603ac210830f061645dc0a78073014609ec114432b8656022218cc03b224e3012177c0990e5d0b166a584ff0d1a1ac48c685648543346c1c08bfa83b3319c0ec8bfa8527086c03682ef06aa0a4c01d8351054215541af86af0c421a2c1908437058a014c06a89e917d90b1601d835b01422c62150c03b072a2b0a14dc35b0006365c1af81a70d5e050431085ab23b2014a149c35506b6000c1a88089053600ec16082c506760a4c6728ce1089a3372149c35b00060b0401d831906c23c2c35781a70c42050402985ab0b3e35b472182930f361df415088e717e50c6627884f519c50b161ad8003014233940578e43058a20dc626429b86b6000c1a8810906b6000c1aa835101120de419d8319017a2b4456483f907520a6c56143a9816a2c4a18cc35b0006168c210830f04ce18143008e6f04820c621bcc00301420e9c59b8b43095202bc7218bfb06f22b821d3c5a3073f108418784dd0ace180426183cf09220dfc114852903e6171a18cc03b06322c0a1cac5a3122e0fa41af848b1b2d0bbe10d835104fa0d441ab8e19073d088e7a884a91e41086e036822304360e541d383a903a22d4c386843705de0d6c0438b5a87533cec5a343a780da088c10d8395074e2d5c0bd8b52874f0e9c0e683c516ad0e9e7ce8b46872b088c03683951faa3cec1ad8003005e2f5a1cacfd50436088c03683a9039a0e5407583ed01720e9c6a585f6875300bc7ce83af17ae3f4c7ce808917a22f4c1d483a708ca077407d86b309ca42dc072823b0df50ebe7ce8bd48437086c01d834d1699086e1ad806d0446086c2038003075e0daa203c06d0446101c10d835306d5101e893821b1c3e3f6210dcf3b1efa03ac2a6841500c636841ba80b9034e160c18f86910d161b9c3308e1506a6101c25d896504362d82203c88b175d088e8448222880b3d448b186ae8447088c551433f87723dc2154d1351a95088e154833f002e0d6c111840500060ebc578881d1669088e1118fd515d51016599881d15dd0cfe154806d067e0d6c0018acf06b602845688ea901da117a19fc33f04ee0d3c567433fa24e2b32154d08905510ade1ad833e85532a8c15483af06b60adc56743a79e4a369c1d3846285530aa470c85bc8553386415444018076022466e817b888a1c32036cf6502f601b21f8c1cd01d2018a1e2c38116950b3e1c08b8680db) (ReplayFast.packedGroup 6 0x49c565401d821600141ad8539003a02d401d8b8f069e08b40b7410b8296042c00e800506b602d4101806502ca0cbc09483630d5e1ab432e8d25069e007405a8681029105961a6814b803a09f20a4c3731a25042e05a800506b6007410181ce816b052405a810b00a21b048814149800a0d6c29c9089021700745f380b51f4e00ec357868b021600740028acd002239740a58c288217007460240b5800a0d6c29c810b2112042c7b280b4828b00447f0410b803a00141ad806518e102d600e80b51656007400280350d9d02d600e8bd5003a00147078acc803b386400e404180ce422200ec041003a02d2025c1cd23950076002804b003a00440a58041021605140bd8088828b00140088e0f1fc200ec8a980050022052c10b410b800a00440a5839b000a00447f0856480970104002835b0a72012c03281650076042c5528aa702da2aac1b2834f0d5e42c455b410b8082012c1ad800500ca042c0b2814502f602241a78af0828b086c1ad800500ca2b8c4928148821700ec4998afb16220d3c0a48b348097012c0bd819880972af40208ac9000a00741ad853900960fcc87d84ff22e62ae2025d13309d62b3c457834f158500ae199804f0136063c070804b00560bec23383e0803b010421a80b51fa607dc002835b0a720c6c2228145003a00145e98b5517ea0414085401d800a0d6c29c81f71fa605141118bd3183226145aa89890039088e0028011021a3f7c5fa9109177d05167e981451eca340a0a2c1f71fa6322c002835b0a722e9c7ef812308fa051210dc3fb21f507de0fb800500223f841c08bf483ef07dc27e913283ef308427e800500223f845f98e0f097e305a0ccc0411591042e39e8677024501060cc835b0b0a086c0fb8041069a234c085404183ee06641ad80410b0a0d3401d829883ef06641a681f6843706641ad800500ca084e1a68088833300140cc80110426052c1cd8f65000a06640088fe10426052c020803b042f0e0466042138082084c10b831b088a0df41bd879e842f352c34686b11f4e2f3a109c31b088a00140cc801100823f84109837d07fe0dec46e841b0845084e002819900223f8402083811fa633120f2c37b075906660208199000a00ec04a837d1a961e4434683330d623e14587419980820254565843d063a1a34358903080830d4c1ad8041224e16140cc856916b10666893803b069a329a0b1c0e507a90106002804102c600440864163869a09da084ce75159501061a6816301120014004810900223f7c0308dd3034e031c0cc803b09462e446258041050a330a0ccc005002201840d390fc821306640e490fd0211058e1a6816283c7097481041d9882a3cca0e7c06517a906be1ad8005034701945e3419980762c0a0b1c03b02c501ce2d1807283032f8c0218bb482b30564555417f83f617720b1c0051c1e2b0a0acc7c11605054e33f8d8a828713e42788c6e817721445bd40b787fe102c574408b850a06ba02bc1790352015a041d177029e124c0a9406d83be058a002c00502fe050a002c005010600ec05b8143011601b40c08067211212dc50840b7869e02ec002815914ce00140ac80b721ce2a720c0c0050565050e002814282ff15a4041c005007628f400283511441001605b80050346020c0bf40f181ca03c4772417f802e3ffc2818e1f03be23a2041c0050346005c05b808302523ffa041c00503460e8c18f83750642060400b803b02b20764281913f1ea610e43098fef0e0a0d840f181e502fe1ab469284630106066420a854d04ee2b3c15b81cf0aa2092c22e4199800a076428180b706b6080c2c290270331076600281a307460c7c1ba80b700760d347b28cd90a9a152c58a41cf88ca0e943d441a3800a02dc1ad82030b0a00ec5a68159000a02dc1ad82030b0a0d3c5ac412984060d6c285812882b3449c0ac8143816e291a08bc2f1049902de08b803b147a0d6c0018117149202dc0a18125045a022a0c6c2d506c1050e08b82b2816f02dc08b82e2816f02dc08b8a08816f41bc05b4117822e050c00241878006301a0a1c03b06b6000c1168c06822f045c0a1812506a205640c3835b0006068a0c3c35b00060d440a18159022e001407581cf06c2366c35a86b106ea19ac30d83d3030e1d440c641cf86b6000c2858ea9206e2ec20d1c36b16b1067e1ad821482870d6c001815902862b3a0c6c177042e2d2c1798b5a830f05dc0de8187171208147f74187865a06f45c44117822e05661168004828700140d68005200205640a1803b06b6000c78583950a1633920acc005035a00140a1906f00760d6c001823119b5050e0028351035a015430f8d250c46186c0a1906f06b6000c5ac41439e16256437e41179eca0d6c0018c1c8177001405d830081ef03b40e785ab210624043ec85968197073c16485a50a1e478a05dc08b00da001405b81cd01d21e1c11d8a46816f01b40028351022d022e05d800506b6022c00180b714be439c5fb40b787020b9a045c159019601b405b800501ee20fc53c88c103da2fdc86a84eb088a355c04540f79182050a065c0bb000a03dc5078a3722ce032a07bca370196035450440cb9f4e1abc3108053141102de05d8005030e02dc51d8a3501ee28dc065818d06b6000c5189109145902de1a98186808303f405b862d1e3a000402081a2831b3e9c2f98a42830f)) (q (ReplayFast.packedGroup 6 0x170c3ef818f06661c34416843702b6478c24e8241111101d6002801d1f0201a41a6803080d3057400e802b09f213d40348beb0b46130c2648437034e1c62034c005003a3e0401584f515a2004c205801d06be1abc32e868b1b160c840d3893e809f34941ad801d00061a04683402b8056013c00e835b0006409c60e402b80d20254027802b0026102c25a835b003a000c03a8cbc80d3013c015806900d643b404d8013009e025420583630d6a19ac00e80050022196c876802b00ce0d6c00180a1066601fa050ccc900da37da04dc35b003a000c002812b16750256027834d00d700ec1ad8187003901a600e835b02e1013e015804f045a255a027c2cb002600ac027806b00d101fe096801d06b6102c84584371cfe10b43ff406b803a0014008865b08160d8c35786b50cba19ac03581e705be0402035c01d000a004432d824680d3013c0098e7500560014034812b16620b7c57e404f8056004c027801d000a004432d806b1f521abc32e815280d72f6c20582d106b9013e009802b009e0014034833306b60074001806703f61d8a034c02b0076063457a404f9cea0074033835b000601a40fd8be503ce102c0274069845a2bf2027c12d003a0014008865b009e0c5c2df8868809f104c3b4402b80d6001400e8f81033e01ac0158005003a3e04009812d06b602dc1b186af0d6a1ab432e86f11a4a00c425481ed0f821c1c0d284e101fa0414081857b051619ec38a834d01420b4a018cf65048500ae03580130076102c1b186af0cba001400e8f8100ce422c21b802b031e27a40ac8333093a20cc12083da805739d4002804f0039004e1ad801d000600ac009803100d2057463981ad0a16326c385835b003a000c882836f191d01a6033802b001a00ac009835b003a000c0348fc9192901a60ae802a80630b2c0154013805601fc034803106b600140328067003a12ac00980030072397428284410d261a3475d8dc70d62031c02a835f034e0fa404a8f651a1d02561878f2b0aae08d2018c06709e200c2034c35b000a0194033801d00720b04034860680ff0d6c0028065005601ae03383610d5e1a2c72e803880630d6c002803900c900ae00e835b006200ac0018bd7000a007404a8f8106b600c403f808700560224035833300ce000c27c8c6d17d60fcc0fd81ed10e2109c4718e7f034e095204ac03100562af203fc0310056084a035c03100560074002806b1f02050c060406b86b600740018af109e22bb2015c005003a0d6c0328f81000601ac015809b159e00141ad8065003a47b47c0808700fe2cdc59782b517f501fe1ad800500ca063c00e91ed1f0246b479581dd034e0254582807f17e502561ad800500ca00747c08095063e0b5c348409b800a00741ad80651f020c5400180bd06820c3c04d8b35167611041d9837b07923eec06380cb161602cc155409b86b60074001834109e20f5c34480aa80570d6c00e806b010e00140328f810006026c05a8b43000a0d6c032801d23da021c5fd8f8112922cdc2558013095207b40d887c1067e197c570869900561c0460440b5803a0d6c002806500060c3c8d684210b46159c30082eb0b8e14a41bf807281370074035800506b601947c08003017a0c3c21082670b4641ec30086050522055a035c005003a0d6c0328f8100062b3c1ad8005003a01947c0806b00ce13d404d91ed015a2cbc5fd8e4f0f8102b61ad800500ca063c00e91ed000646b479581dd151e069c11f837d000a00741ad80651f0202543a5877502b6060a04dc4f509e20d6c002801d00ca3e04001834101562cf425486910d120c3c20d86610ce61f041db8b0901be2b72035c005003a0d6c0328f8100062b3c27a801d06b600140328d431f0201ac18f86910cc21f04560406b86ea3ad4568404f9f022b2a018c04f015a00c4044835b003a000c002809b066601ac462842702160d6c00e800300ce07ec813887103ce31aa035c005015a00c4044804f00d6026c199801100ce0d6c00e80030cb602d40fd810f18e6077c439410f86b60074001806703f6043c5ed82d1105d043e0f3800501120ccc43940b5803a0014008865b06b6000c6368c8f0dba2fca04dc0b5018101ae056803101120d6c00e8003000a2bc473a812b15d9013e0568031000a00747c08abc806300c40948005003a0d6c0328f81009e0ccc1be80951169013e002801d06b601947c08031062a0d74357868b015500c60028129003a0d6c0328f8100ce000c0878333009e01ac04d8ad10b460c3c8d684210c020bac2e382010a520e3c018410f800a00741ad80651f02000c0878b35167611340b28b42821f001400e835b00ca3e040a48165021e052a0b2c01d000a0d6c0328f810006168c18784210c0218141338e6f02af09040cd4149800a00741ad80651f022cc40a481ed10620c3c21081a70ff608aa0a5cb3d219239720a4cb3104ca2cda094c35b003a00140328f8104ed049e0ab87c0815b0d34056410ba04e321a060c35b003a000c63990ed192902d65e3805717a502b604480ad000a0d6c032801d1f02409c56340ad800a00741ad80651f02042c561801f003a00141ad8065016a47b47c080c115822aec0d887c1052a07b4142888d0cbe02b430540b586b60014032801d1f02042c05a8ac282170d6c0028065003a3e0410a40b586b60014032801d1f02) (ReplayFast.packedGroup 6 0x23fa0f5c00511f9077e00290a483b300146f941cf800a33fa0d7c00513cd067e0028bee833700145914199800a2c820cac00518fd06360028a12830f00145924183800a303a0c0c00519f105fe0028a8482fb0014667417b800a33ca0b8c005182105be0028cae82db00146544165800a33a20adc005163905660028c7c82af00145414155800a25f20a9c0051819052e0028c128293001460a4143800a25e20a0c00519e904f60028cec827700146804133800a32aa095c00518a504a60028bb88243001462a4113800a315a087c00518b1042e0028a50821300146214103800a30da080c00519e103de0028cd081bf001466640d3800a2ff2065c005161903060028cca817b001466940b7800a2a0205ac00514d902ce0028af6815f001458f40ad800a2d3a03ac005173501260028b768077107c1a387771422285c38088af0d2e286c32e80af0f82283a00ec01d00630cd4012c41f06d1007600282a4801b00345e7800d003a00c45638c19068a00945ff8be120122d42012c33d22de00940e880750a4e131a018c00d183200740188fe91ba603a41a2800d007601245ff405b83f61d92024c1a7001a115c02484f3201204ec5c24049801a016c8d38cb680773fa40d38035234e1b3a018cac7001b0074018834517a62af45a380ad0406012401d800c815b2f2c8048bc6806300740188345008900c6565801d00622a8c1a282ad158502ae30b80a183da1b2a018cacb003a0d1410180490061025e0938ff6803b013c03480050026303c002801d012e015c5bb4097803a025c04dc2b100fd025e0028e0f00ae29b204ac005147d0076101801c812705e42208258804b306c5208c1f09ce10f46a9817d04e50076002801d1e762f7a00ecf9d034e00740028cad234e32ba00ec0051f3a069c7be8bef003a00140124089888205e4243832280b701245638be106fa13347c0833d009e016c219852700ea320c2a78457116501d602d81d10992150c2bb916f0b5d013e0028c0a80930014024804f00ea32740228c6880eb3e040e88f3b067a018c03585d8809f2b0c024c04f00ea012403fc00517bd01d67c081d11e760cf4031806900d705541b44069800a2f32027cabf1596004c1a38997009e1a5c5518ac10cba1f02027cff71d4e2ac2006cbdd001a2f2a024cbc7008b107c707833d06d100ee7be800d17aa469c0f581a71fd2072452f400d9c1e0cf40064031959a00ae273843d1a9608bc3484025870233e200ed1a71821004e0028ac4801b03ac20f8f7d22de460a002c00d06a20014035400d86b600740158005806241bc0128005001a0024009840b07390096018906f002600140068009009e00c2009c35b000a0034004806505c1003601880130076009400684a904f201240228b7880930034012803120de013a01dc0310026009401d853b16f501160f08044807700941a6803b00260d6c00e800316ea13e40bf400d80620034018906f01290096018800d801a0092018c35b000a00c4004806500920d5403484f9022501a6002800906a20d6c0328355084e0224407837d21fe1e72024c0050062002400e8069009200441a8865b1fbe0d541cc8bdb00db06045ee4049809200c2034c075006300c4034806d06b604b4213840b004a001404d83330026029c1be88b080db00c4034806d00fe025c00280110125026e01d8013169901fe0098025000a2a9c27c803b0f2e0ccc555406d802600740028f8100760d345554069802600141ad806900ca2d1a034c031004a004c00e80051f022a9403484f5015a2ae2018c005003a01fc03680970062004432d84f90026370c35a86bd1695025e0098b4880ff00141ad806d00ca01fa04ac013000a0d6c0328b6280db0074009806d00090096012809506b600740018013175a00ec7ad4095804a02542c0835b000a002404b407586b600140048074812f05c400e4095804a0d6c00e802b8006004c5ac4025805641bc012409389f2004c20583630d6a19ac35786c5003a029c5a883c3222e2d1446c8b4a809300ec86c402586b60014015820300ca024c012810900220d4419b819504be0122049c02b0406004c1ad801d00063ea4357865d1cea24ea03fc013168d01d603280d2809f0074205910306be069c35781410b562352015c02b003a013c1ad800306aa0d4409e402b809e00ac009809316f9013e027802a80db3e04551404f800a00747c08013012611ea015c1af0056001400e8f81002611ec278804e80d3004c04b404f800a0024009902716a100ae0028013001200ac5a3403180262a8a015c02b000a00747c08013001211ec2788e5d0d1a1ac46de882f16b60dbc5a9402b800a00747c08013001211ec2788e5d0d1a1ac44b98dbd105e0fa455c8ab101ee0c3c2d18aa903b20482009c0751eca0254018801300fe01b40158fa7009e1ab2015c00500560ccc0098031012a102c1ad801d010e01a4096800301362d0c21680110cb61ffa04dc01d1286004a036c35b003a01a401881708057004c018809508160d6c00e802b00d2019c001835f0d5e1ab43458d2501361424688810500da01ba04dce5d197d02561a6807f806201aa034c06900eb04cc0094069800a00747c0819f00633d94034802b09f22f8401584f100ce00e41ad8069000a00747c0802b09ea13c4009812d016e00c403a84270c72)))) (q (q (q (ReplayFast.packedGroup 6 0x462c7a282fb0b5200f2039c3bd2112007202fc5a3061e01cc3fd8e7f0c0a08a42a38376807b0dfc2968817089e479a014c3490005007e006809b003e00a402f8137007a026403a8ec700870d1c5f1403d80be039401e80fb020a02fc521807d0822478440283d4807b039473e80db034e0a0c8018007018500a600f805f008600f40148a3501fa07d4775403d813200f403ac01702ee3a42014c0291499010e1a283471efa02ac51a8a3b147a010c521405f8156025202bc0990129007e002812d099a007c1a283351ba63f7c013834701de048c1b481fb083a36242df805703ce1d8202bc057020a03f461d405783da204a00fc0050022007c02b807f00be400c0d38075033e196c2548e7d09b604140be834d02f501d60d380e5052e075c73e8541020a0524265815280bf01fc02f819f0cb607ac1c1812080bf0bc414b8217099a07ec09687610b8a049c39c4057803e085c85a807e803f00447c0814d021a067c0b8814302aa007c069403d976a00a609680fd147208646d34005899a017c014800500ea2df451781770132015c01e4075800a065c5a48179025a027c38f804981322882002cb55002200141a28b4905862d32002c4cd009242fc03a865b033e06f4002405792821862014c05f023a015c266808d005212a40d484db1cfa29f4082834d1521023653882b90119015e02b80ab1471047602f8011023a196c0a38fdf068a059c5f282870c5a34fc77580fd188d059e02b809797b6025c5ee41478306015c03f411da1e2017e08e8f81028e017c05641479f02051c02fc46100bd051e7c081d1012a051c0728dad017e03ec8de4147a37a049e07e8128823b04745aa812706362eac7be812d013e051c04c84610fb5051e518883f0392469a093c011021a01840d38b57234e0b3a08ec11d1efa04b404f8126826f3df417241278636049c09b80ab1531049e0a38a470132049a0a3c4e705de19ba09bca4501321114396412788821cb208ec01100c2069c08d834503da047486b8c28823b435c6c5865f04ae301208dc1ed21ae05c2046c017011a37ea04dc09b158d041e0f68d3b10a102e620e82ba8137003404d8aa3141202ae00b80ab1bf5026e009800d01362a8c1a280b9020e046c19a8347023a13dc1008347083a168c73f83cf07aa10dc1ba80c7024e041445d83f70c62193409b82ed042218143e9882c824f2c444968322823b079c266811d024e2c4458c82f706b1049e0f384cd1a4e18b4317865d0d321c0413a411d825a10742d18e9b1cfe0f3c0d3843706ea0474588810507ee207c333887703fe0bc424b8b02823b349c316868b0645046e1a2834715f63bb457a4107868a2afc1a38107162a047459941078382046c5888445020d046e276849f03ce349c31686e32165041e76d88ba81732b2c02b8abe81372a8c009800d025a133404d8335068a063c02690e9016320e413f90588137004c01dc0371d5a2b2a01bc345158500a600b8e29013205dc01b401f8392111424f801f115e352c8ca86910d1216442c386e71a4a1a5433986d31f0e0e2422d8ec10d4601c407e83ba801b00745e7800d003a00a4027803b16a2026c5f082b11481026e1a3851f068a45d45ff8be1182e2eec60f81e7003e0fd41f7403b801a0074014804f16a200ec1a3809b0aee3adc06e8a41002e305c5f881ef1775026e60d8347068a2ffc4578c168077374c19a818f028e0da2014cac7003b003400e803b005101ae27682c680770d14034402980522d1c0348347178e2f2c08e8bd080532af40348b47068e00ec014805f83a201ac03140278022063c013860880770d1c19a802903a2018c74d80e517662f2c51b8bd10efe2f62014cbcb1efa00a46468bf7024e1c02014c8af17a1009e0268029004e24da00ec00d099a007401d80eb0136107c02f8345068e3e7400380b11e763aa42bb832501070f448c5854509822a5c1bf852d01060c4c2378d47092902c61a38345016202e4083811b217e2d5a08dcb7f16ea0aa45bd4107944e42fc51840b9820e0ac40758f9d034e02e4523410781d60d1c0588f9d034e017c0038345083e1f840eb810701860af40b14107817232ec61e8107107902e624f91950b06462a058c41f01d63df405c82252305026e056809501623cec04d40b1812a3e740d382b1001e046c058816f0436434c0b340b19f3a069c05c8171002e02c4094422581d60c3c259830a82373e740d380eb0a9a36847ac85830a8a08941bf85290a5a046a112c16f093e465208dc0eb0a9a36842a28451082a3df42d6834d061e0c2c19c814f22ee028c08d827f0d0d00ee006803b0025080659b8b19023b45ac69f403b803a00ec551834714120d145618abf072e35cc714403b899a007420f82011546047401d4201860603b44809177046e028c12782010449047620f8777023a0d1c118823515861c0434b868b1576038417d907b1e8a16a41ba837f0646205c21b91e6846b0d1c20f8adb20f63d142d4837f06e20c92118cac915860ee4083838b0e0200fc34d86d107ca16dc568830f0a2904765668347083e127c08e82310392352c8ca86890b061a5483d8ad70e022b6a118cbf3115e2c0a08ec49f1a9604743444005800a0a02117c0050a6508b6002859a84470014288421b800a16ca10bc00510fd085600286a08427001446141f7800a) (ReplayFast.packedGroup 6 0x24a00dc02f09da127c0f3806700360ef404d8fbf081a07143238117061a235c01c86270886023c375866b085e15d47de8598803700bc266806700e2026c02781c511ae006a038c37d005e13b41bd87a080370d1400d402f804e2f9c038805100ce00bc021c3bd003d00be0138be100e200bc0138043018e374c51c4043893e009c87f80311dba010a038c02717ce019c03883bd0466026a038c027157e009c086802721fe3e32026cbff0aba306a025cbe31dda2f7201cc6f11ed500c603f80278082009c0558031004e005c033800d0072074403180c71b0e1a44344868f0cc234946a6904f00e100c601380350062027c0258e1f00e60ef4026407380ce007c026c37d185a1ca2025c027002e041a01cc031157900ae33b8128804f00c4266802b0072012c013804d00e602d4523840306f60ef477a807d0d1e0ecc6a6818500ea073403180e3068e046a03ac347088d01ce2668031004e28da026c0310072012c266802b004e019c00f8a40809700ac01c8a0900ce026c1de8031099a0cd40c78369009a43a41a28839068e4754214808480771dcc5fd4039802600ac0398089012a100c1bd818f1f0205c424f84451dea00e4348868f0dce35340ed8185033e19dc025810e805700ac01d808d06f601d405081d100c60c7c063868f1a9a02c405ac1d100c60dec18f912f0d2219843e08a3b01c628d2058c37b1c7a00c41a38a62814300c41de837d06f60c6c522809f08821f9405880da80eb3fa40d380751b0d0236015803b00ce007c52083451f02023201dc03b005702540098f8100e60dec044802b0cee067c06c80f4805705c4201837b093e00e4015812a811300c4034407380ce017600f804e807304fc1e14027868a0cd401340318176399405d803100ba00e439b8be280bb00c405d805d076601cc3018a3880e7019c09680730176374c063837b0215017601c8a43099a00c403381fb00ba04b403980890aee00e45f980bb077a3fa41a2851f034e0df41bd830903ce028419a886e8143133c62282c318c10226044803101761cdc03f4089811200c60188017014202ea018c0bb00ba00c401c812d00ce01cc7c087871d6e03741a282e9054e28f2018c0bb00ba04b4033803104063e043c380b4817704b4033800d00a200c202ec067025a0174028800d01f602ec08280c5068a291c8cb8c0481f703ec05dc067025a0174028800d06f60454033812d00ba0144006837b00d6019c096805d00a2003401c811d1b0e1a4433080ba823b00e424f805d00ce04b4028800d0236037403181a7039a2fcc2c9919482370dec87b807c820b019c096805d00a200341bd80390022374c28f8755018e0414611810b89523b72082cdd3018e0dec24f8edd17e643dc08540fb8072308a062c10500ce04b40628051001a0dec01c80fb02360ecc03e817f051e05ba08dc1330e6e055a07dc067025a0314028800d007203ec732817a81f7019c0968051001a03ec0cf80e981d20c1208ac3b300f9042e24f85930321041603280c5028a067c033812d00a2003401c80fb056a05ea07dc37b093e164c2228ef5039212f2062c12d00ce03ec10180650a36031400640fb81f6041405940fb825a019c01c908902b600340cc83b321ea361a02ec12d00ce00c201cc34700ce04b401c8051001a03ec033812d00720144006805d1b0e1a247fa812901ba3adc03f40b5833e02d475b80dd055e042a02ec34700ba019c096803900a2003407dc73701f501760b88067025a00e4028800d093e361c3448673076e0174094905d000e3f8403f405d80ce04b401c8051001a067c2c9849f0236045406e80bf000e01740d391948237019c096803900a2003424f8d870d1219cc1db812881f703ec04a408f893e41b201cc08f0a3600e2086c233196d00e6033808f01f600e2082c23302dd03ee1a3812d00ce01cc0328f81023503d607a8170808f0afc02340f583920a2206dce1f148d00e61a3807f00720f7404a40c58e6e0632050cd8701421a22047c3470025023660d8bff0de63062044c065012902160f1822880fb127c046407183da12a407a81a500e219cc1db83b5010901ce0ae80fa806301f40188105021a01cc28d80890136023c39b826f142d023e04d837b04de45d419a8b3709ee0df445a4073806201f4082810d023a01cc5f04089818a0224292808e81270df402d408f837e3a9446b834519ad022604d837b01b60ecc1f582a701120d14589408982f213cc220816106460e8404480930d121294253855108b21364352808f07c5036e598834501b5031608e8073018a32d208ec09b15f60a9c1a28af4821b0d1c03e410581f6031401c40fb80fa026c73283471591036e7568b108163139c470408da01a3bd203ec0310026013c039c37b011a0c7a018c3bd003a00c40588073121e28e40f381bf1d420d1451e4073877a007403e803180e60ef400e80b101b600c45e381ad11ae0d145e540db8a36068a058c07308e20ef401c801c812f063c19a8345009a0da4058841f21d101ce03983bd003a01f4124890f146d01f6487809480e70ef400e807300fa025c28d8c6e812f0ef4062801c811b087c348407d80ca01f40468be5037e235c601408d9d4a023407680db012e16ac8c540db8396469a04bcead19490236752809680fb0d14032407584721a4201ec0e1083e)) (q (ReplayFast.packedGroup 6 0xf340308047052e01543f5808d048a0a34808847e80930154046800900920dd40378012809306cc0de80b2803f04a41db83bd003e37b200bc0170091036e00b893a814f005c05340d9802e2a8a06bc01716b5035600b8b5281a3005c5a240cd802e2d1a064c0171695031600b894a8177005c4a740b7802e2d3205ac017145502c600b8a28815b005c5aa40ab802e2d62054c0171705028600b8b6a812f005c516408f802e2eba032c017144101560468097011a002403f814b00aa052405084f701a2023a02ac08d0a72014c02a80a1011a0024032906303be34c40a5405580a602a475a80a1029606b402a861f025212a435f8152815314e404640a180260234004807f0136052c04685390afe067c008800900ca0274772835500d204a47af8152813b014c04dc08d012f000c29c4053802e014a049c06900260324094408f811a00240328068811b005c0564089822601e4084408582e2034c00180790295020e17e80f680fb005c0018052803f007c0274025877a01cc03e809b002e00941a38fe91ba63f7c0779007024616fc6b5881a80fb0ef4006407380d601c4039836880eb005c5ab407389ee005c20e8b5a80e30d2c036406f81aa3f8a036c017169101ae033834b002e13340294067802e2d4202fc0050019015e24f805680bb198c68f405b81ba3de44a3405789d2386a029c027015901160e390408083073c03c817c804f009c1a88040808704d40a5404180120df411783390f2100f60cc82fd033500de0cd8079019500c648d8194805705640a0881501bd009e027802700561612017c4ed002900ae03f802f00d200ac018857f002500c6117837d013e015c3f380310f92074c0094031841e083410287cd0f8e08743e5402f9da201a2015c07f0056067c034840305e200bc0098fe900220d546e98047084e0df4117889e805f01a40cf8095027237746c3402b80fe1bd40cf4027809e1614013802b0aee004a015c52500fd009e0a58027009e0d440328095033e004c63182af02121cec0814027833e01941a8802702da02dc060817706e6369469b40278e06189c330837300fd007e06681288037128c01b4017803e0d1c02e8027007a00bc00f802b00a6005c00d8031183a016c5fc81c3091d00be020802780be00f401a802b003e014c00b8067005e107c0358043008a03ac7ce812502d20d1c0138082808b014c00d90371601010e035801f002e0114021406b868a007a02fc01b00a6307400b802b00a6006c79d8ace807b00f400f834700bb0d14029801b180e0a9c612403d80a6006c60e803d00a6006c524801f002e107c8b6805d00a6006c5f48ea51855017600b8e0f0085016e2d580ed231500f6029801b183a014c00d8a49003e005c0158345083e0d1c029801b00ce00e401e805f184a301c5e180a9186500ae029801b185e014c00d814b00a60d141a3802a8087014c021401f80a6007a018c053006100be017805380520d240b8834906a6014c02e805b1df601fa02dc06d00de016c035406f81d2005a02dcf7d00b501b600b805b01ba3dea035c19f009e084c2c98223221d01760298095002e01940a2805b8702067a029c3490026014c0b8868300fd014e0208012802f005c00d8bd70692005c03440278b4610741ea4017802e007c1a3801b184a006c1a28eed180d005e0148053004e005c00d8c2f068a157460340538036009c0a5404d8a021cba013c349069e034c776835302a5005e00d802717d20d4c013801714723b1c5f1401786a6009c00b804d00a6374c0778bdb068a3f7c0364053804e01fa026c04d004f009c029801b068e052a029c0270036052c1a28c2f0057006c60388af1849009e00b802700560d1c7be804b833e0e040b8402b8692005c013802b02a63b1c04a402b9efa3f7c015819e8077158421e84fb104a1fc44114027804e0d2400940378372162c89b402b82e204a42f28152802f005c0188017069201fa00bc0270036005c01580371a1a2cb42bc8862806f0d24027402b802e006c01b802b185e100c00d85791ba6031c0f88bf8805700ac1a48170805744bc1a48403005612140cf4037804e004c01d8027159223b401b403b804e2b341ec837d06f6100c02580f901ae202c20b803b0b622032025c297225e0dec77a84450d22195433084a3036a435c04e91951ed235140f482630479005e025809f14820df400b80991bf61ca430c90cf1859012e00d813114920d4c1bd8403013e0df40258057084e1f8a025c3450262012a026c027157d012e51e88ed148500ee2c985890075010e00d8ace80730d2404b4027804e010401c834f068e012a01cc0410063006c5f4402f80363072013c067211201fa00fc14b0037019c00d803902ba003200dc0670072009c028801f0062006c01c802e8063019c013805100720172017c4a9068a136c5ff4027803600e4033851b0135006e01c801b004e2f8401c8067003d006e013801b0062014c30f8d2503da00bc037403181922ed200dc01b004e00c46be837521fe418c2a98bda8063009c0188039003603545ed8be1092e10441a2804a80730ef41be837b03da1334013806700b500be07e8bb48037019c01780510086006c01c8c1a805f006c566851b005d006e033801b00a2010c017803900d60d14026406b845e01aa01cc02f03ce009c266806706f6) (ReplayFast.packedGroup 6 0x140048045004a318c1a8815b030e02bc06583570066066a005c55f0015005e00780050305002e0288005002e0004002800b0222009c012800702e9002e000802701ce02fc012835100f601dc00390af050601440028009008a00f4181800b071a0774051827104f640ac11581a7003100f60128007000a10b424b803c805b12640e784ef0301003e000800506ae014c0008041000a318c00980010092010400581f303ba0d44012913b00f601dc0039053050604440168203000a003c1ab8c630012011400c81a70376280c0d782608093000402089971c8500660268019009212a430781a0809b03dc05e80df02fa015c23490d48093073c0fb80f2807b00040028031000e00240228025085a00ac01e8e330091010e0008007000a010c09d4041800a00340208007004a10b401e802f002d009e0008005004d010e03c80bc808300040028040800f0004002800700830d5c029400780020014021800d0082013400b80e51dca03c4003811f01860f2c048404d808200140068f7d002d010600e8001000a12ac02080848093020c01d404380020d5c000835100020014020802500120114018802b01320fdc1c3404180020014088830f06ae009c0708421029d00f67be81688077010400040398e5e1c94108871e803b0d440004017807a38640b840159c320212006c357000100161a58001804a001406a80bb018a000401c400580ce00ec0028017077a422400e80aa800b01b400b800d000a01d401d80cd0156023420f84ed0029001600b800d077a0364002803b003a023a01dc3490119001604680050085003600b804f011a033406a806d083e00341a2916d005202dc05680a501550036046806d001a036402283451d0e02da00bc04f01aa005c0228e33007302dc1a2808c802f00ec03a801701b202340268335007201241a4806d01ae0bdc1de808d015601cc067404d815a1104056804f01aa023419086890d2a0d1405b8ea700870d24055403b802e386406c4017809e035404680171fbe374c1a280d1018e1aa405b4017801a01d402780d507ee04b40468045013e005c021812301a20ee407f83290f861f1405b841d0662035c01d80ac8087003403a8137008601b402680d68087023420e8042809f0d1c0464015893e0052024c41d122d0116032834b0129010e05c8188804b0d1c1aa808c802b07148cf830c802300440118003004201a40a581290362005409a804e802b00840d880030296005403f800d01d60d547548153025e052200ac023025200840018f3b0086013a008c00d095604b4008801500fd007e01a809e802b0d440424011804200441788297002a3f74136857c802b00840118297003e013c178800d002a00943f785a30ef60d5404381d8804b0084178801100460a5c00f804f002a080c01a82450f9e096c2be40158022080c01a812d00060a5c24083170b4601143e78311002a09442c78024808b04b40088035052e080c24082db05ba0054012c0250e8608243ae40158022080c0018014804b009414f874f04121db2012c75f0e89008e03e80250046168c017c0870291008e0108297004a039486086e91332008a012c3550019008e0068c6302c639fc216401580fe00540a5402180460084092819e804701f4010c34b001b003401480aa801b02340068eb71f020084011834701ba0d1403280c901a2035405b81b109520a1402240238042023400681d1099a008c46083471d36048c0a880cd0192034406a80d7036203fc4084023804200347c081d100ca033406481b106fa027c04c80a70f9100860068eb7018e062c7be878700460332006c02f004201b401284cd03f600340bb83730352197c329815f086e213478a84f701ad009603680c9037a0784006806d00423fa40248f9d099a07ec1be80248093032426681fb03c206ac06682f1109212040bb88288047008c033402f83c201b2012c0a7109500860068fe900c900360368021025a0144006808d068e009404683450952019405b81fd01a900960468021005e45d420c8024805f13342c08e4f01b50086036802100d6393c1b940018002361a012c0d702320352010c08d00420144017833522da0d1c20e802501a900be1de805100bd00860e9808d00422f6c05883730cbe186c1a28d390151008603684cd03f6074c046802102e605dc1a281e1016a081c1298347012e0e4c1c587668043078426681fb03a60234028874109021d84178834709520dcc006805d01410016222822100da00840c58445000a127c0648593039244da010c021000a44bc0684023a25a0342010c0cd0042008c1f8805b000a03540ce80c88047008406e8063034e016c002806d01aa11141d9873e8043001401080d1019a433406483f100d90086372800580420014032802f00d900860338137068e127c6a580210d1100160468347000a01ac6e980c7093e029c76e80d4800b3fa40d3808d1ba601441de80e5001a001401c8071068e111424f86bb0dc2008606a86bf01a100061c5837b07d60ecc344868f0d2a1a9435c8d4d1d320c9c80283df075607941e080010042008c16c85750a6a09ac819836d0cf210c42894047812a0234023800900aa0dd410a8d7a808f0254008819f008e014c4ae8012808f026c04a40118022027404a4011825a02540468055001201247ef8dd30022))) (q (q (ReplayFast.packedGroup 4 0x7e2005c00703a900260c98007800a00041aa80130052014c0058007001216ac2d1819f010e043c41b813a8013002400981530052014c0058007010e043c09d81b309521afc6aa400980020034009800900520e7c029400d82a6001c0068128801300740098029029600040a9800f0772004c01480530956002c0048045010a034c820803f0d3e052413381b30952022c0cf400d801a01a2009c00b1c32004a006c3f70002002c004800d0089004e0028170801b026442d400b800a002c009800d00960c0c0e68227045605c40b981dd010100360008351000200341ab803a801b005c00691490029005e0008025003a0d5c01540158002001c044400f800e04a2005c0110025001e00080050036001c00c800b00060d44019400b800a005a003c00106ae0004005800500360054721822d0012003c1a88025033e001c0a481b7004500560008005003a005200cc0190001008e022802300b2187c34a802d0b1a009a016c1650b2a0302013c6251a9a187c34a80451b96037c2ca8100804704f4166814080370014011801782e200140058007033e005c21e801b0291002e000835700020d4400080270016003c0028009008600cc0118f7d005a0cec1aa800100860014018800700560ff421588be806700dc00040278002002c00cc00f000e) (ReplayFast.packedGroup 2 0x143438787090dfe1c44008849701261c6c15f8721040a083400340118bfa17d4398873504d2135c003c71f000e1c8a005c005002a168c008800b099100560a48025000a021a009c047025a007c6f8400d84a2093c0064009806a0022000c0050001001e0038dde800300040038584801f001c03f400d800e)) (q (ReplayFast.packedGroup 1 0x3c02380130132007c01c872f04161c8c006816b0011001e005830700d2002c18382970042011c17c85cb0006003c2d584ab077a026400f87330e5e) (ReplayFast.packedGroup 0 0x5000601f4000400380020014012802f0016134403480070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26781 : (runProg 6 (evenMask 217) (s26781,get4 s26781 0) p26781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u82 := (R u18 Z883 18)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26781 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5117 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1200 u85 85),Z6704,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2447 44),(R (R Z7260 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z512,Z5601,Z512,Z512⟩,⟨Z1446,Z6857,Z1446,Z1446⟩,⟨Z2660,Z7474,Z2660,Z2660⟩,Z3598⟩,⟨⟨Z729,(R Z5863 u120 120),Z729,Z729⟩,⟨Z1643,Z6980,Z1643,Z1643⟩,⟨Z2874,Z7817,Z2874,Z2874⟩,Z3861⟩,⟨⟨Z1008,(R (R Z6210 u10 10) u74 74),Z1008,Z1008⟩,⟨(R (R Z2168 u74 74) u98 98),Z7116,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z3144 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5297,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1248 u72 72),(R (R Z6731 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2477,(R (R Z7283 u10 10) u74 74),Z2477,Z2477⟩,Z3373⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5734 u120 120),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1508,Z6883,Z1508,Z1508⟩,⟨(R u37 Z2708 37),Z7655,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3661⟩,⟨⟨Z771,(R (R Z6034 u10 10) u74 74),Z771,Z771⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z7013,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2936 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6285,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2233 44),Z7158,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3196,(R (R (R Z4872 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z181,(R Z5408 u120 120),Z181,Z181⟩,⟨(R Z1355 u82 82),(R (R Z6758 u10 10) u74 74),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z7351,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3447⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5771 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1542,(R (R Z6906 u10 10) u74 74),Z1542,Z1542⟩,⟨Z2797,Z7699,Z2797,Z2797⟩,Z3739⟩,⟨⟨Z810,Z6090,Z810,Z810⟩,⟨(R u37 Z1885 37),Z7035,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2976 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u18 Z1108 18),Z6486,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R Z2350 u38 38),(R (R Z7185 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3258,Z4922⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5469 u36 36) u120 120),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1393 91),Z6787,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2618,Z7388,Z2618,Z2618⟩,Z3524⟩,⟨⟨Z701,(R Z5803 u120 120),Z701,Z701⟩,⟨(R u91 Z1586 91),Z6931,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2830 u39 39),Z7792,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3810⟩,⟨⟨(R u18 (R (R Z907 u2 2) u17 17) 18),Z6158,(R u18 (R (R Z907 u2 2) u17 17) 18),(R u18 (R (R Z907 u2 2) u17 17) 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z7065,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,(R u44 Z3069 44),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u21 Z1152 21),Z6605,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2404 u39 39),(R (R Z7232 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3275,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5148 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1208,(R (R Z6714 u10 10) u74 74),Z1208,Z1208⟩,⟨(R u44 Z2452 44),(R (R Z7264 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3319⟩,⟨⟨(R u27 Z531 27),(R Z5610 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1461 21),Z6869,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2673 u36 36),Z7478,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3632⟩,⟨⟨Z742,Z5958,Z742,Z742⟩,⟨Z1649,Z6988,Z1649,Z1649⟩,⟨Z2878,Z7836,Z2878,Z2878⟩,Z3873⟩,⟨⟨Z1025,(R (R Z6219 u10 10) u74 74),Z1025,Z1025⟩,⟨(R u44 Z2172 44),Z7126,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3172,(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5313,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6737,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2484 u108 108),(R (R Z7287 u10 10) u74 74),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3380⟩,⟨⟨Z618,(R Z5747 u120 120),Z618,Z618⟩,⟨Z1517,Z6890,Z1517,Z1517⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7661,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3668⟩,⟨⟨Z775,Z6058,Z775,Z775⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z7023,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R u121 Z2940 121),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z6317,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u44 Z2242 44),Z7165,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3201,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5420,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1368 27),(R (R Z6762 u10 10) u74 74),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2568,Z7367,Z2568,Z2568⟩,Z3469⟩,⟨⟨Z673,(R (R Z5779 u36 36) u120 120),Z673,Z673⟩,⟨Z1550,(R (R Z6912 u10 10) u74 74),Z1550,Z1550⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),Z7728,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,Z3749⟩,⟨⟨Z819,Z6100,Z819,Z819⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7041 u10 10) u74 74),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u121 Z2981 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u18 Z1113 18),Z6509,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R Z2355 u38 38),(R (R Z7191 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3263,Z4957⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5538 u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1403 27),Z6792,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2641,Z7425,Z2641,Z2641⟩,Z3546⟩,⟨⟨Z711,Z5820,Z711,Z711⟩,⟨(R u91 Z1596 91),Z6940,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2861,Z7804,Z2861,Z2861⟩,Z3817⟩,⟨⟨(R u27 Z954 27),(R (R Z6174 u10 10) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z7076,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,Z3096,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u21 Z1162 21),Z6621,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2435,(R (R Z7236 u10 10) u74 74),Z2435,Z2435⟩,Z3280,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5221,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1219,Z6722,Z1219,Z1219⟩,⟨Z2463,(R (R Z7269 u10 10) u74 74),Z2463,Z2463⟩,Z3326⟩,⟨⟨(R u91 Z554 91),Z5656,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,Z6874,Z1496,Z1496⟩,⟨Z2688,Z7482,Z2688,Z2688⟩,Z3639⟩,⟨⟨Z752,Z5986,Z752,Z752⟩,⟨Z1653,Z7004,Z1653,Z1653⟩,⟨(R u57 Z2925 57),Z7844,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3880⟩,⟨⟨Z1035,(R (R Z6225 u10 10) u74 74),Z1035,Z1035⟩,⟨(R Z2220 u108 108),Z7143,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3176,(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5377 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6745,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2499 57),(R (R Z7291 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3386⟩,⟨⟨Z637,(R Z5754 u36 36),Z637,Z637⟩,⟨Z1525,Z6896,Z1525,Z1525⟩,⟨Z2758,Z7665,Z2758,Z2758⟩,Z3691⟩,⟨⟨Z781,Z6078,Z781,Z781⟩,⟨Z1850,Z7027,Z1850,Z1850⟩,(R u121 Z2944 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z6335,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7172,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3208,(R (R (R Z4890 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z247,Z5447,Z247,Z247⟩,⟨(R u91 Z1380 91),Z6771,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7372,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3489⟩,⟨⟨Z680,(R (R Z5785 u36 36) u120 120),Z680,Z680⟩,⟨(R u27 Z1565 27),(R (R Z6916 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2808,Z7774,Z2808,Z2808⟩,Z3754⟩,⟨⟨(R Z828 u72 72),(R (R Z6104 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7047 u10 10) u74 74),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1137,Z6570,Z1137,Z1137⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7197 u10 10) u74 74),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3267,(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R Z5544 u36 36),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z1423 91),Z6825,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2647,Z7431,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R Z718 u74 74),(R Z5848 u120 120),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1620,Z6944,Z1620,Z1620⟩,⟨Z2865,Z7808,Z2865,Z2865⟩,Z3824⟩,⟨⟨Z985,(R (R Z6190 u10 10) u74 74),Z985,Z985⟩,⟨(R u121 Z2100 121),Z7080,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3102 u108 108),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1180,Z6666,Z1180,Z1180⟩,⟨Z2439,(R (R Z7242 u10 10) u74 74),Z2439,Z2439⟩,Z3289,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5261,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1228,Z6727,Z1228,Z1228⟩,⟨Z2470,(R (R Z7279 u10 10) u74 74),Z2470,Z2470⟩,Z3352⟩,⟨⟨(R u44 Z583 44),(R Z5708 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1501,Z6878,Z1501,Z1501⟩,⟨Z2697,Z7486,Z2697,Z2697⟩,Z3645⟩,⟨⟨Z758,Z6016,Z758,Z758⟩,⟨Z1657,Z7008,Z1657,Z1657⟩,⟨(R u121 Z2932 121),Z7850,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3891⟩,⟨⟨(R Z1039 u82 82),Z6269,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u44 Z2226 44),Z7148,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3181,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5391,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6752 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u34 Z2547 34),Z7337,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3408⟩,⟨⟨(R Z643 u5 5),(R Z5760 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1530,Z6900,Z1530,Z1530⟩,⟨(R Z2776 u38 38),Z7676,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3697⟩,⟨⟨(R Z803 u8 8),Z6085,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1866 u98 98) u108 108),Z7031,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u57 Z2953 57),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),Z6457,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z2291 37),(R (R Z7180 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3219,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z5464 u36 36),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u91 Z1385 91),Z6776,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2601,Z7376,Z2601,Z2601⟩,Z3515⟩,⟨⟨Z687,Z5793,Z687,Z687⟩,⟨(R u27 Z1572 27),Z6924,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2817,Z7784,Z2817,Z2817⟩,Z3786⟩,⟨⟨(R u18 Z896 18),Z6138,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u103 Z2009 103),(R (R Z7051 u10 10) u74 74),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z6582,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2382,(R (R Z7201 u10 10) u74 74),Z2382,Z2382⟩,Z3271,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R Z429 u10 10),(R Z5582 u120 120),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1427 91),Z6837,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2652,Z7453,Z2652,Z2652⟩,Z3579⟩,⟨⟨(R Z723 u74 74),Z5852,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1636,Z6976,Z1636,Z1636⟩,⟨Z2869,Z7812,Z2869,Z2869⟩,Z3840⟩,⟨⟨(R u18 Z1002 18),(R (R Z6201 u10 10) u74 74),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u34 Z2122 34),Z7112,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u57 Z3117 57),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R Z1196 u85 85),Z6682,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2443,(R (R Z7246 u10 10) u74 74),Z2443,Z2443⟩,Z3303,Z5054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z5128 u36 36),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z1201,Z6709,Z1201,Z1201⟩,⟨(R u44 Z2448 44),(R (R Z7261 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u27 Z518 27),(R Z5604 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,Z6858,Z1447,Z1447⟩,⟨Z2662,Z7475,Z2662,Z2662⟩,Z3603⟩,⟨⟨Z732,(R Z5869 u120 120),Z732,Z732⟩,⟨Z1646,Z6983,Z1646,Z1646⟩,⟨Z2875,Z7833,Z2875,Z2875⟩,Z3864⟩,⟨⟨Z1014,(R (R Z6214 u10 10) u74 74),Z1014,Z1014⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7119,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,Z3158,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5299 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1249 u120 120),Z6732,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2481,(R (R Z7284 u10 10) u74 74),Z2481,Z2481⟩,Z3375⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5735,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1511,(R (R Z6884 u10 10) u74 74),Z1511,Z1511⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7656,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3663⟩,⟨⟨Z772,(R (R Z6036 u10 10) u74 74),Z772,Z772⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z7014,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,(R u121 Z2937 121),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z6286,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u44 Z2235 44),Z7160,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3198,(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5409,Z182,Z182⟩,⟨(R (R Z1357 u74 74) u82 82),(R (R Z6759 u10 10) u74 74),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u34 Z2558 34),Z7362,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3449⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5774 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1547,(R (R Z6908 u10 10) u74 74),Z1547,Z1547⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),Z7703,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,Z3742⟩,⟨⟨Z813,Z6094,Z813,Z813⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z7036,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,(R u121 Z2977 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z1109,Z6497,Z1109,Z1109⟩,⟨(R Z2351 u38 38),(R (R Z7186 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3259,(R Z4927 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5470 u36 36),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1396 27),Z6788,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2621,Z7389,Z2621,Z2621⟩,Z3525⟩,⟨⟨Z705,Z5805,Z705,Z705⟩,⟨(R u91 Z1590 91),Z6934,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2852 103),Z7793,(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3811⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),Z6162,(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7070,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u44 Z3072 44),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z1154,Z6610,Z1154,Z1154⟩,⟨(R Z2406 u39 39),(R (R Z7233 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3277,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,Z6715,Z1210,Z1210⟩,⟨(R u44 Z2453 44),(R (R Z7266 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3321⟩,⟨⟨(R u91 Z541 91),(R (R Z5613 u36 36) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,Z6871,Z1470,Z1470⟩,⟨Z2676,Z7479,Z2676,Z2676⟩,Z3633⟩,⟨⟨Z744,(R (R Z5962 u10 10) u74 74),Z744,Z744⟩,⟨Z1650,Z6990,Z1650,Z1650⟩,⟨Z2879,Z7837,Z2879,Z2879⟩,Z3874⟩,⟨⟨Z1032,(R (R Z6220 u10 10) u74 74),Z1032,Z1032⟩,⟨(R u44 Z2175 44),Z7139,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3173,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5374 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6739,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2485,(R (R Z7288 u10 10) u74 74),Z2485,Z2485⟩,Z3382⟩,⟨⟨Z628,(R Z5748 u120 120),Z628,Z628⟩,⟨Z1519,Z6892,Z1519,Z1519⟩,⟨Z2753,Z7662,Z2753,Z2753⟩,Z3670⟩,⟨⟨Z776,Z6060,Z776,Z776⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z7024,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,(R u121 Z2941 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u21 Z1097 21),Z6318,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7167,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3204,(R (R (R Z4885 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5422,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1377 27),(R (R Z6763 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2578,Z7368,Z2578,Z2578⟩,Z3470⟩,⟨⟨Z674,(R Z5780 u36 36),Z674,Z674⟩,⟨Z1551,(R (R Z6913 u10 10) u74 74),Z1551,Z1551⟩,⟨(R (R Z2804 u102 102) u117 117),Z7770,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3750⟩,⟨⟨(R Z824 u72 72),(R (R Z6101 u10 10) u74 74),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z7042 u10 10) u74 74),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u121 Z2982 121),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨(R u18 Z1114 18),Z6510,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2371,(R (R Z7193 u10 10) u74 74),Z2371,Z2371⟩,Z3264,Z4970⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5540,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1404 27),Z6820,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2642,Z7428,Z2642,Z2642⟩,Z3550⟩,⟨⟨Z712,Z5829,Z712,Z712⟩,⟨(R u91 Z1597 91),Z6941,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2862,Z7805,Z2862,Z2862⟩,Z3818⟩,⟨⟨(R u91 Z967 91),(R (R Z6176 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2074 57),Z7077,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R Z3099 u108 108),(R (R (R Z4822 u8 8) u72 72) u120 120)⟩,⟨⟨(R u21 Z1163 21),Z6622,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2436 44),(R (R Z7237 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3281,Z5027⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z5224,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R Z1224 u8 8),Z6723,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2464,(R (R Z7270 u10 10) u74 74),Z2464,Z2464⟩,Z3327⟩,⟨⟨(R u91 Z557 91),(R Z5659 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),Z6875,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2693,Z7483,Z2693,Z2693⟩,Z3641⟩,⟨⟨Z753,Z5994,Z753,Z753⟩,⟨Z1654,Z7005,Z1654,Z1654⟩,⟨(R u57 Z2929 57),Z7846,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3881⟩,⟨⟨(R Z1036 u82 82),(R (R Z6226 u10 10) u74 74),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2221 u108 108),Z7144,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3178,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z5378 u36 36) u120 120),Z139,Z139⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6746,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2516 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3388⟩,⟨⟨(R Z639 u5 5),(R Z5756 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1526,Z6897,Z1526,Z1526⟩,⟨Z2764,Z7673,Z2764,Z2764⟩,Z3692⟩,⟨⟨Z790,Z6081,Z790,Z790⟩,⟨Z1854,Z7028,Z1854,Z1854⟩,(R u121 Z2945 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),Z6338,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7173 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3209,(R (R Z4893 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z5450 u120 120),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z6773,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2593 u82 82) u98 98),Z7373,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3491⟩,⟨⟨Z681,Z5789,Z681,Z681⟩,⟨(R u27 Z1566 27),Z6917,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2811,Z7775,Z2811,Z2811⟩,Z3756⟩,⟨⟨(R Z829 u72 72),Z6106,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7048 u10 10) u74 74),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z1141,Z6577,Z1141,Z1141⟩,⟨(R Z2378 u109 109),(R (R Z7198 u10 10) u74 74),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3268,Z5010⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R Z5547 u36 36) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1424 91),Z6827,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2648,Z7432,Z2648,Z2648⟩,Z3574⟩,⟨⟨(R Z719 u74 74),(R Z5849 u120 120),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1621,Z6945,Z1621,Z1621⟩,⟨Z2866,Z7809,Z2866,Z2866⟩,Z3825⟩,⟨⟨Z989,(R (R Z6197 u10 10) u74 74),Z989,Z989⟩,⟨(R u121 Z2106 121),Z7081,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3103 u108 108),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z1182,Z6670,Z1182,Z1182⟩,⟨(R u44 Z2440 44),(R (R Z7243 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3294,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z5264 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1229,Z6728,Z1229,Z1229⟩,⟨Z2471,(R (R Z7280 u10 10) u74 74),Z2471,Z2471⟩,Z3353⟩,⟨⟨Z596,(R Z5710 u36 36),Z596,Z596⟩,⟨Z1504,Z6879,Z1504,Z1504⟩,⟨(R Z2698 u120 120),Z7488,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3647⟩,⟨⟨Z760,Z6018,Z760,Z760⟩,⟨Z1658,Z7010,Z1658,Z1658⟩,⟨(R u121 Z2933 121),Z7852,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R Z1041 u82 82),Z6270,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u44 Z2227 44),Z7149,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3182,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5403,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1307,(R (R Z6753 u10 10) u74 74),Z1307,Z1307⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7338,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3441⟩,⟨⟨(R Z644 u5 5),(R Z5761 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1534,(R (R Z6901 u10 10) u74 74),Z1534,Z1534⟩,⟨(R Z2777 u38 38),Z7679,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3726⟩,⟨⟨Z804,Z6086,Z804,Z804⟩,⟨(R Z1867 u98 98),Z7032,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u121 Z2973 121),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),Z6458,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2299,(R (R Z7182 u10 10) u74 74),Z2299,Z2299⟩,Z3233,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R Z5465 u36 36),Z290,Z290⟩,⟨(R u91 Z1387 91),Z6778,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2606,Z7383,Z2606,Z2606⟩,Z3517⟩,⟨⟨Z691,Z5794,Z691,Z691⟩,⟨(R u91 Z1580 91),Z6927,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2824,Z7785,Z2824,Z2824⟩,Z3789⟩,⟨⟨(R u18 Z898 18),Z6146,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z2011,(R (R Z7052 u10 10) u74 74),Z2011,Z2011⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z6586,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2389,(R (R Z7227 u10 10) u74 74),Z2389,Z2389⟩,Z3272,(R Z5015 u36 36)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5583 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),Z6851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2654,Z7455,Z2654,Z2654⟩,Z3591⟩,⟨⟨Z724,(R Z5853 u120 120),Z724,Z724⟩,⟨Z1640,Z6977,Z1640,Z1640⟩,⟨Z2870,Z7813,Z2870,Z2870⟩,Z3841⟩,⟨⟨(R u18 Z1003 18),(R (R Z6202 u10 10) u74 74),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z7113,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u57 Z3118 57),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R Z1197 u85 85),Z6686,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2444,(R (R Z7247 u10 10) u74 74),Z2444,Z2444⟩,Z3306,Z5055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5135,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1205,Z6710,Z1205,Z1205⟩,⟨Z2449,(R (R Z7262 u10 10) u74 74),Z2449,Z2449⟩,(R Z3316 u120 120)⟩,⟨⟨(R u27 Z524 27),Z5607,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1455 21),Z6860,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2665,Z7476,Z2665,Z2665⟩,Z3613⟩,⟨⟨Z733,(R Z5870 u120 120),Z733,Z733⟩,⟨Z1647,Z6986,Z1647,Z1647⟩,⟨Z2876,Z7834,Z2876,Z2876⟩,Z3866⟩,⟨⟨Z1021,(R (R Z6217 u10 10) u74 74),Z1021,Z1021⟩,⟨Z2170,Z7122,Z2170,Z2170⟩,Z3166,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5307 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6733,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2482 u108 108),(R (R Z7285 u10 10) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3376⟩,⟨⟨(R Z616 u108 108),Z5736,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,Z6886,Z1513,Z1513⟩,⟨(R u37 Z2712 37),Z7657,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3665⟩,⟨⟨Z773,Z6041,Z773,Z773⟩,⟨Z1765,Z7015,Z1765,Z1765⟩,(R u121 Z2938 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z6290,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u44 Z2236 44),Z7161,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3199,(R (R (R Z4879 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z183,(R Z5412 u120 120),Z183,Z183⟩,⟨(R (R Z1358 u74 74) u82 82),(R (R Z6760 u10 10) u74 74),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z7365,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3463⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z5775 u36 36) u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1548,(R (R Z6909 u10 10) u74 74),Z1548,Z1548⟩,⟨(R (R Z2801 u117 117) u120 120),Z7719,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3743⟩,⟨⟨Z815,Z6095,Z815,Z815⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7037 u10 10) u74 74),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 Z2978 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z1111,Z6498,Z1111,Z1111⟩,⟨(R Z2353 u38 38),(R (R Z7187 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3260,Z4930⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5490 u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z1398 27),Z6790,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2626,Z7390,Z2626,Z2626⟩,Z3538⟩,⟨⟨Z706,Z5814,Z706,Z706⟩,⟨(R u91 Z1591 91),Z6937,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7796,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,Z3813⟩,⟨⟨(R u27 Z941 27),Z6166,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),Z7071,(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,Z3074,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1156,Z6618,Z1156,Z1156⟩,⟨(R Z2408 u39 39),(R (R Z7234 u10 10) u74 74),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3278,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5163,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1214,Z6719,Z1214,Z1214⟩,⟨(R u44 Z2454 44),(R (R Z7267 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3322⟩,⟨⟨(R u91 Z544 91),Z5636,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),Z6872,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2681,Z7480,Z2681,Z2681⟩,Z3635⟩,⟨⟨Z747,Z5966,Z747,Z747⟩,⟨Z1651,Z7001,Z1651,Z1651⟩,⟨(R u57 Z2915 57),Z7840,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3875⟩,⟨⟨Z1033,(R (R Z6222 u10 10) u74 74),Z1033,Z1033⟩,⟨(R Z2217 u108 108),Z7140,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3174,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5375 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6743,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2486 u108 108),(R (R Z7289 u10 10) u74 74),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3384⟩,⟨⟨Z631,(R Z5749 u120 120),Z631,Z631⟩,⟨Z1521,Z6893,Z1521,Z1521⟩,⟨Z2754,Z7663,Z2754,Z2754⟩,Z3689⟩,⟨⟨Z777,Z6066,Z777,Z777⟩,⟨Z1799,Z7025,Z1799,Z1799⟩,(R u121 Z2942 121),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),Z6325,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7168,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3206,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5427 u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1378 91),Z6767,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2590 u82 82) u98 98),Z7369,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3472⟩,⟨⟨Z675,(R (R Z5783 u36 36) u120 120),Z675,Z675⟩,⟨Z1552,(R (R Z6914 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2806,Z7771,Z2806,Z2806⟩,Z3752⟩,⟨⟨(R Z825 u72 72),(R (R Z6102 u10 10) u74 74),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7044 u10 10) u74 74),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨Z1135,Z6525,Z1135,Z1135⟩,⟨Z2374,(R (R Z7194 u10 10) u74 74),Z2374,Z2374⟩,Z3265,Z5003⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5541,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1421 91),Z6821,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2645,Z7429,Z2645,Z2645⟩,Z3551⟩,⟨⟨Z713,(R Z5834 u120 120),Z713,Z713⟩,⟨Z1606,Z6942,Z1606,Z1606⟩,⟨Z2863,Z7806,Z2863,Z2863⟩,Z3820⟩,⟨⟨(R u91 Z971 91),(R (R Z6185 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2086 u33 33),Z7078,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z3100,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u21 Z1164 21),Z6654,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2437,(R (R Z7239 u10 10) u74 74),Z2437,Z2437⟩,Z3282,Z5028⟩⟩⟩,⟨⟨⟨⟨Z88,Z5235,Z88,Z88⟩,⟨(R Z1225 u8 8),Z6725,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2465,(R (R Z7271 u10 10) u74 74),Z2465,Z2465⟩,Z3341⟩,⟨⟨Z560,Z5691,Z560,Z560⟩,⟨(R Z1499 u85 85),Z6876,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2695 u120 120),Z7484,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3642⟩,⟨⟨Z754,Z6006,Z754,Z754⟩,⟨Z1655,Z7006,Z1655,Z1655⟩,⟨(R u121 Z2930 121),Z7848,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3882⟩,⟨⟨(R Z1037 u82 82),(R (R Z6230 u10 10) u74 74),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2222,Z7146,Z2222,Z2222⟩,Z3179,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5379 u36 36),Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6748 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7334,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3390⟩,⟨⟨(R Z640 u5 5),(R (R Z5757 u36 36) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1528,Z6898,Z1528,Z1528⟩,⟨Z2766,Z7674,Z2766,Z2766⟩,Z3694⟩,⟨⟨(R Z799 u8 8),Z6082,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1863,Z7029,Z1863,Z1863⟩,(R u57 Z2947 57),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z6342,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u37 Z2284 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3210,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z5460 u120 120),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z6774,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2594,Z7374,Z2594,Z2594⟩,Z3495⟩,⟨⟨Z685,Z5790,Z685,Z685⟩,⟨(R u27 Z1570 27),Z6921,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2813,Z7782,Z2813,Z2813⟩,Z3757⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z6110,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7049 u10 10) u74 74),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6578,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7199 u10 10) u74 74),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3269,(R Z5012 u36 36)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z5555 u120 120),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1425 91),Z6833,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2649,Z7440,Z2649,Z2649⟩,Z3575⟩,⟨⟨(R Z720 u74 74),Z5850,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1622,Z6973,Z1622,Z1622⟩,⟨Z2867,Z7810,Z2867,Z2867⟩,Z3830⟩,⟨⟨(R u18 Z992 18),(R (R Z6198 u10 10) u74 74),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z2117,Z7109,Z2117,Z2117⟩,(R u57 Z3106 57),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z1183,Z6676,Z1183,Z1183⟩,⟨(R u44 Z2441 44),(R (R Z7244 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3300,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5274 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1232,Z6729,Z1232,Z1232⟩,⟨Z2475,(R (R Z7281 u10 10) u74 74),Z2475,Z2475⟩,Z3359⟩,⟨⟨Z608,(R (R Z5713 u36 36) u120 120),Z608,Z608⟩,⟨Z1506,Z6881,Z1506,Z1506⟩,⟨(R Z2699 u120 120),Z7652,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3649⟩,⟨⟨Z761,Z6026,Z761,Z761⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z7011,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2934 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6278,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u44 Z2229 44),Z7150,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3184,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z5404 u120 120),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R (R Z6755 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u34 Z2553 34),Z7340,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3443⟩,⟨⟨(R Z665 u69 69),(R Z5765 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1535,(R (R Z6902 u10 10) u74 74),Z1535,Z1535⟩,⟨(R Z2778 u38 38),Z7680,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3727⟩,⟨⟨Z806,Z6087,Z806,Z806⟩,⟨(R (R Z1868 u98 98) u108 108),Z7033,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u121 Z2974 121),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u18 Z1106 18),Z6459,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z2329,(R (R Z7183 u10 10) u74 74),Z2329,Z2329⟩,Z3234,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5467 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1388 91),Z6781,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2615,Z7385,Z2615,Z2615⟩,Z3519⟩,⟨⟨Z699,Z5796,Z699,Z699⟩,⟨(R u91 Z1584 91),Z6928,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2827 u39 39),Z7789,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3792⟩,⟨⟨(R u18 Z901 18),Z6150,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z7056,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,Z3052,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1148,Z6588,Z1148,Z1148⟩,⟨Z2398,(R (R Z7229 u10 10) u74 74),Z2398,Z2398⟩,Z3273,(R (R Z5017 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5591,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),Z6852,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2656,Z7463,Z2656,Z2656⟩,Z3593⟩,⟨⟨Z726,Z5854,Z726,Z726⟩,⟨Z1641,Z6978,Z1641,Z1641⟩,⟨Z2871,Z7814,Z2871,Z2871⟩,Z3854⟩,⟨⟨(R u18 Z1005 18),(R (R Z6203 u10 10) u74 74),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7114,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z3132 121),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1198 u85 85),Z6690,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2445,(R (R Z7257 u10 10) u74 74),Z2445,Z2445⟩,Z3309,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,Z6713,Z1206,Z1206⟩,⟨Z2450,(R (R Z7263 u10 10) u74 74),Z2450,Z2450⟩,Z3317⟩,⟨⟨(R u27 Z528 27),(R Z5608 u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1456 21),Z6861,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2670 u36 36),Z7477,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3620⟩,⟨⟨Z739,(R Z5871 u120 120),Z739,Z739⟩,⟨Z1648,Z6987,Z1648,Z1648⟩,⟨Z2877,Z7835,Z2877,Z2877⟩,Z3868⟩,⟨⟨Z1022,(R (R Z6218 u10 10) u74 74),Z1022,Z1022⟩,⟨(R u44 Z2171 44),Z7124,(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3167,(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5309 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6736,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2483 u108 108),(R (R Z7286 u10 10) u74 74),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3378⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5737,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1516,Z6889,Z1516,Z1516⟩,⟨(R u37 Z2714 37),Z7658,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3666⟩,⟨⟨Z774,Z6043,Z774,Z774⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z7022,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,(R u121 Z2939 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1095,Z6314,Z1095,Z1095⟩,⟨(R u44 Z2239 44),Z7163,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3200,(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5414 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1367 27),(R (R Z6761 u10 10) u74 74),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z7366,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3465⟩,⟨⟨Z671,(R Z5776 u36 36),Z671,Z671⟩,⟨Z1549,(R (R Z6911 u10 10) u74 74),Z1549,Z1549⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),Z7721,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,Z3746⟩,⟨⟨Z816,Z6098,Z816,Z816⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7038 u10 10) u74 74),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u121 Z2980 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u18 Z1112 18),Z6499,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R Z2354 u38 38),(R (R Z7190 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3262,Z4943⟩⟩,⟨⟨⟨Z300,(R Z5504 u120 120),Z300,Z300⟩,⟨(R u27 Z1399 27),Z6791,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2630,Z7396,Z2630,Z2630⟩,Z3545⟩,⟨⟨Z707,(R Z5819 u120 120),Z707,Z707⟩,⟨(R u91 Z1592 91),Z6938,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2860,Z7803,Z2860,Z2860⟩,Z3816⟩,⟨⟨(R u27 Z945 27),(R (R Z6170 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7074,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3089,(R (R Z4818 u8 8) u72 72)⟩,⟨⟨Z1158,Z6620,Z1158,Z1158⟩,⟨(R Z2431 u109 109),(R (R Z7235 u10 10) u74 74),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3279,(R Z5025 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5210,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1216,Z6720,Z1216,Z1216⟩,⟨Z2455,(R (R Z7268 u10 10) u74 74),Z2455,Z2455⟩,Z3325⟩,⟨⟨(R u91 Z548 91),(R Z5648 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z6873,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2687,Z7481,Z2687,Z2687⟩,Z3637⟩,⟨⟨Z751,Z5970,Z751,Z751⟩,⟨Z1652,Z7003,Z1652,Z1652⟩,⟨(R u57 Z2918 57),Z7842,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3876⟩,⟨⟨Z1034,(R (R Z6224 u10 10) u74 74),Z1034,Z1034⟩,⟨(R Z2219 u108 108),Z7142,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3175,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5376 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6744,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2490 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3385⟩,⟨⟨Z634,Z5750,Z634,Z634⟩,⟨Z1524,Z6895,Z1524,Z1524⟩,⟨Z2755,Z7664,Z2755,Z2755⟩,Z3690⟩,⟨⟨Z778,Z6070,Z778,Z778⟩,⟨(R Z1815 u97 97),Z7026,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2943 121),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨(R u21 Z1099 21),Z6333,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7170,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3207,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5439 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1379 91),Z6768,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2591 u82 82) u98 98),Z7371,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3475⟩,⟨⟨Z679,(R (R Z5784 u36 36) u120 120),Z679,Z679⟩,⟨(R u27 Z1560 27),(R (R Z6915 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2807,Z7773,Z2807,Z2807⟩,Z3753⟩,⟨⟨(R Z827 u72 72),(R (R Z6103 u10 10) u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7045 u10 10) u74 74),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1136,Z6526,Z1136,Z1136⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7196 u10 10) u74 74),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3266,Z5006⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z5542 u36 36),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1422 91),Z6824,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2646,Z7430,Z2646,Z2646⟩,Z3566⟩,⟨⟨Z717,(R Z5847 u120 120),Z717,Z717⟩,⟨Z1618,Z6943,Z1618,Z1618⟩,⟨Z2864,Z7807,Z2864,Z2864⟩,Z3823⟩,⟨⟨(R u91 Z980 91),(R (R Z6186 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),Z7079,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3101 u108 108),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1173,Z6658,Z1173,Z1173⟩,⟨Z2438,(R (R Z7240 u10 10) u74 74),Z2438,Z2438⟩,Z3284,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5248 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1227 u8 8),Z6726,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2469,(R (R Z7278 u10 10) u74 74),Z2469,Z2469⟩,Z3351⟩,⟨⟨Z565,(R Z5703 u120 120),Z565,Z565⟩,⟨Z1500,Z6877,Z1500,Z1500⟩,⟨(R Z2696 u120 120),Z7485,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3644⟩,⟨⟨Z755,Z6014,Z755,Z755⟩,⟨Z1656,Z7007,Z1656,Z1656⟩,⟨(R u121 Z2931 121),Z7849,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3883⟩,⟨⟨(R Z1038 u82 82),Z6249,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u44 Z2224 44),Z7147,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3180,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5384,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6749 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2541,Z7335,Z2541,Z2541⟩,Z3403⟩,⟨⟨(R Z642 u5 5),(R Z5758 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1529,Z6899,Z1529,Z1529⟩,⟨(R Z2774 u38 38),Z7675,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3696⟩,⟨⟨(R Z801 u8 8),Z6084,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1865 u98 98) u108 108),Z7030,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u57 Z2950 57),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),Z6346,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z2285 37),(R (R Z7177 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3211,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5463,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z6775,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2600,Z7375,Z2600,Z2600⟩,Z3508⟩,⟨⟨Z686,(R Z5792 u120 120),Z686,Z686⟩,⟨(R u27 Z1571 27),Z6923,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2815,Z7783,Z2815,Z2815⟩,Z3763⟩,⟨⟨(R u18 Z894 18),Z6126,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7050 u10 10) u74 74),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z6579,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7200 u10 10) u74 74),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3270,(R Z5013 u36 36)⟩⟩,⟨⟨⟨Z406,(R Z5568 u120 120),Z406,Z406⟩,⟨(R u91 Z1426 91),Z6834,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2651,Z7442,Z2651,Z2651⟩,Z3577⟩,⟨⟨(R Z722 u74 74),Z5851,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1626,Z6974,Z1626,Z1626⟩,⟨Z2868,Z7811,Z2868,Z2868⟩,Z3835⟩,⟨⟨(R u18 Z1001 18),(R (R Z6199 u10 10) u74 74),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z7110,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R u57 Z3112 57),(R (R (R Z4834 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z1195 u85 85),Z6681,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2442 44),(R (R Z7245 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3302,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z5294 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1238,Z6730,Z1238,Z1238⟩,⟨Z2476,(R (R Z7282 u10 10) u74 74),Z2476,Z2476⟩,Z3372⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5718,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1507,Z6882,Z1507,Z1507⟩,⟨(R u37 Z2703 37),Z7654,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3651⟩,⟨⟨Z764,Z6030,Z764,Z764⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z7012,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2935 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z6282,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u44 Z2230 44),Z7151,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3192,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z5405,Z177,Z177⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z6756 u10 10) u74 74),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u18 Z2554 18),Z7341,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3446⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z5770 u36 36) u120 120),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1540,(R (R Z6905 u10 10) u74 74),Z1540,Z1540⟩,⟨(R Z2779 u38 38),Z7683,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3729⟩,⟨⟨Z809,Z6088,Z809,Z809⟩,⟨(R (R Z1870 u98 98) u108 108),Z7034,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u121 Z2975 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u18 Z1107 18),Z6478,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2336,(R (R Z7184 u10 10) u74 74),Z2336,Z2336⟩,Z3245,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5468 u36 36),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1390 91),Z6782,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2616,Z7386,Z2616,Z2616⟩,Z3521⟩,⟨⟨Z700,Z5799,Z700,Z700⟩,⟨(R u91 Z1585 91),Z6930,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2829 u39 39),Z7790,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3799⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),Z6154,(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7060,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u44 Z3066 44),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u21 Z1151 21),Z6590,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2403 u39 39),(R (R Z7230 u10 10) u74 74),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3274,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R Z455 u74 74),(R Z5594 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1430 91),Z6855,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2658,Z7466,Z2658,Z2658⟩,Z3595⟩,⟨⟨Z728,(R Z5857 u120 120),Z728,Z728⟩,⟨Z1642,Z6979,Z1642,Z1642⟩,⟨Z2873,Z7815,Z2873,Z2873⟩,Z3860⟩,⟨⟨Z1006,(R (R Z6204 u10 10) u74 74),Z1006,Z1006⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7115,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z3138 121),(R (R (R Z4845 u8 8) u72 72) u120 120)⟩,⟨⟨Z1199,Z6702,Z1199,Z1199⟩,⟨(R u44 Z2446 44),(R (R Z7259 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3312 u120 120),Z5110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26781 ok26781)
