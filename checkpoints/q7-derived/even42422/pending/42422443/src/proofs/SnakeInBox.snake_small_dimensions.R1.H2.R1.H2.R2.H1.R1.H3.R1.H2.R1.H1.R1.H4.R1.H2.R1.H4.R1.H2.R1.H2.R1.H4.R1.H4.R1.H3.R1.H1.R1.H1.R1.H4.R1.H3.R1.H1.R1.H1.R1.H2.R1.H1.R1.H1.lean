import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495538143256) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 9371783744745506291740) (lf 16040583343) (lf 16040583343)) (node (lf 16711868569) (lf 122057804513374) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 1071978764487606286) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 95118293082253) (lf 1026927929101942830) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639465) (lf 1135039059036438572) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 84671522357256) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 130856782774366) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873855819788) (lf 1144037463741677664) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 12953575611) (lf 891787497708085256) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 882782497342078988) (lf 15503777959) (lf 15503777959)) (node (lf 3473719) (lf 882802294994272304) (lf 3473719) (lf 3473719))) (node (node (lf 10920724719606218145800) (lf 1116994971833925690) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794253) (lf 2023456) (lf 1794253) (lf 1794253)) (node (lf 1648386740300103726) (lf 76974404534284) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3506535) (lf 1071965571556163654) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1335443) (lf 878304192388087836) (lf 1335443) (lf 1335443)) (node (lf 132504104607919) (lf 1080958479172468766) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867118911640) (lf 990899678147739716) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816731) (lf 13153894432) (lf 17114816731) (lf 17114816731))) (node (node (lf 96766755176584) (lf 900827140340645946) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416524441) (lf 1080987067951611956) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 7305604282303086018568) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260685) (lf 882790197950447642) (lf 3260685) (lf 3260685))) (node (node (lf 104464276209814) (lf 1144052856904466556) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953575601) (lf 135799081385996) (lf 12953575601) (lf 12953575601)) (node (lf 16712081577) (lf 129751768203276) (lf 16712081577) (lf 16712081577)) (node (lf 3195205) (lf 108862658052166) (lf 3195205) (lf 3195205))) (node (node (lf 11879653513) (lf 1117009265485086804) (lf 11879653513) (lf 11879653513)) (node (lf 14966972615) (lf 2023504) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 655374) (lf 16175177905) (lf 16175177905)) (lf 3506547))) (node (node (node (lf 4764803079) (lf 1008913529518686238) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 9371846801737359360040) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 108860241657907) (lf 14967070931) (lf 14967070931)) (node (lf 16980484317) (lf 1343616) (lf 16980484317) (lf 16980484317))) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 12550840493) (lf 1080987070099095636) (lf 12550840493) (lf 12550840493)) (node (lf 8634112179769926238370) (lf 891802895300214792) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 11006902304) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225564) (lf 1116978479159509020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670170696942895236) (lf 76971183071244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726115) (lf 1071933684510359564) (lf 15906726115) (lf 15906726115)) (node (lf 3260753) (lf 8117459201921619902512) (lf 3260753) (lf 3260753))) (node (node (lf 15906250925) (lf 139654084034686) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 1112511164086730778) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 120952453333006) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3473789))) (node (node (node (lf 92919001391241) (lf 1116999921246863400) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515699) (lf 9150485875051465343020) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 8190984947447971807240) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1148553160883421374) (lf 13288210502) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 32437673615379) (lf 1117009268907638868) (lf 32437673615379) (lf 32437673615379)) (node (lf 864793395117523100) (lf 9372081021903331885156) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16443547813) (lf 990866690986868744) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 990900775847247904) (lf 3408175) (lf 3408175))) (node (node (lf 8412526037914533249156) (lf 900814493138354220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 84665818103822) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399468076) (lf 8781442889593360089100) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3195229) (lf 8781641078763290329156) (lf 3195229) (lf 3195229))) (node (node (lf 15906218125) (lf 6862963500321660567580) (lf 15906218125) (lf 15906218125)) (node (lf 12618104419007622332438) (lf 8590352416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 891820483057057806) (lf 16980549861) (lf 16980549861)) (lf 107215269789760)))) (node (node (node (node (lf 90119) (lf 900827138058944536) (lf 90119) (lf 90119)) (node (lf 35737416622125) (lf 9298113862040845713436) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852233) (lf 130853897535598) (lf 16711852233) (lf 16711852233)) (node (lf 2039993) (lf 11007115290) (lf 2039993) (lf 2039993))) (node (node (lf 918828892453732493) (lf 1135014320159031342) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362543129) (lf 9372080991117006307372) (lf 4362543129) (lf 4362543129)) (node (lf 12913288357932668993566) (lf 107761266884616) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3326211) (lf 891802896508174362) (lf 3326211) (lf 3326211))) (node (node (lf 14832345229) (lf 1135032463510175844) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 74774777298952) (lf 12819325103) (lf 12819325103)) (node (lf 16711999717) (lf 1062926485121253388) (lf 16711999717) (lf 16711999717)) (node (lf 3391803) (lf 999895885306118192) (lf 3391803) (lf 3391803))) (node (node (lf 10920724719606218145800) (lf 131954281414720) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925327) (lf 11811577904) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 990868892426141708) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309933) (lf 122054381387856) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1089541) (lf 963877533110681628) (lf 1089541) (lf 1089541)) (node (lf 132503030833297) (lf 1080969474288910366) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255152219) (lf 999906877402497092) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 14898937888) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 131954483085370) (lf 10403111059) (lf 10403111059)) (node (lf 1414197357163462682) (lf 1080987068756918336) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 53332689952801) (lf 8781343808202534502408) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 891797397205205018) (lf 3211535) (lf 3211535))) (node (node (lf 122058542669974) (lf 711654512695427100) (lf 122058542669974) (lf 122058542669974)) (node (lf 1614019) (lf 806229005090111500) (lf 1614019) (lf 1614019)) (node (lf 1117024664420122792) (lf 6493947545257412608012) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3211591) (lf 999920074561929308) (lf 3211591) (lf 3211591))) (node (node (lf 15772115117) (lf 1144031962760986710) (lf 15772115117) (lf 15772115117)) (node (lf 184724396580936) (lf 14898937907) (lf 184724396580936) (lf 184724396580936)) (node (lf 1007667) (lf 15972810766) (lf 1007667) (lf 1007667)) (lf 3408249))) (node (node (node (lf 10134560903) (lf 1135014319085289502) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 9298167911833444024360) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 135804585246814) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 120958090969136) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 16980074669) (lf 9298276022413756923988) (lf 16980074669) (lf 16980074669)) (node (lf 13134604257418382426180) (lf 1071946880395362312) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178785) (lf 990888681219162144) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 900806796556959774) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858498) (lf 990868890009886732) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16846282987) (lf 891802895568650252) (lf 16846282987) (lf 16846282987)) (node (lf 3424597) (lf 8707854091473201627184) (lf 3424597) (lf 3424597))) (node (node (lf 1417357) (lf 1080987066072563736) (lf 1417357) (lf 1417357)) (node (lf 1531287651155091538) (lf 11006828576) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131093) (lf 8590196750) (lf 8121131093) (lf 8121131093)) (lf 3408255))) (node (node (node (lf 7379382255801213173892) (lf 900827139401121836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2023609) (lf 8265096202707324796972) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 9126920200) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 130855172161606) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 85232590957989897410068490) (lf 1026938375871692886) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1135009372759752860) (lf 98415417606152) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 134705543946405) (lf 8191345235418162102280) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211569) (lf 120952453726240) (lf 3211569) (lf 3211569))) (node (node (lf 3154452519) (lf 1026915282704957484) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 108863664209934) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 8191237151226128269324) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211615) (lf 999906878006476868) (lf 3211615) (lf 3211615))) (node (node (lf 34637904994319) (lf 9150359765465805717532) (lf 34637904994319) (lf 34637904994319)) (node (lf 14967038151) (lf 107764153352260) (lf 14967038151) (lf 14967038151)) (node (lf 16443547829) (lf 1071964470836232206) (lf 16443547829) (lf 16443547829)) (lf 117660831580246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954482806808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381430828) (lf 1117024659453181980) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101141145) (lf 891811144321777712) (lf 15101141145) (lf 15101141145)) (node (lf 8389615675) (lf 10335420442) (lf 8389615675) (lf 8389615675))) (node (node (lf 1215997189164187654) (lf 954870335466537012) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8120639513) (lf 9371846805035894243374) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 122054918258696) (lf 140202699579551) (lf 140202699579551)) (node (lf 3383707) (lf 7305703371390492999706) (lf 3383707) (lf 3383707))) (node (node (lf 18144022454287) (lf 1135033563021803622) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 999873890375589896) (lf 17114325167) (lf 17114325167)) (node (lf 16175128745) (lf 9395503116) (lf 16175128745) (lf 16175128745)) (node (lf 3522875) (lf 999906880422395972) (lf 3522875) (lf 3522875))) (node (node (lf 11879653543) (lf 963880281084444744) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398220994) (lf 13154312260) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9372026984762366017710) (lf 8781713105571002810380) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3285391) (lf 8781713149551467921500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 131954482839580) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607889) (lf 7822194198753371848744) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 108859637760070) (lf 6376087579) (lf 6376087579)) (node (lf 14020102025499227619436) (lf 11812503600) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677910035) (lf 900827140743299136) (lf 1677910035) (lf 1677910035)) (node (lf 2056379) (lf 1080987069293789256) (lf 2056379) (lf 2056379)) (node (lf 70925010313249) (lf 882780298318970888) (lf 70925010313249) (lf 70925010313249)) (node (lf 3326223) (lf 1071941382300352538) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749209) (lf 810733704497758236) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 90169349136396) (lf 1613893) (lf 1613893)) (node (lf 1117024664285675688) (lf 8707556834106585333772) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3162443) (lf 1062971568856858718) (lf 3162443) (lf 3162443))) (node (node (lf 128655344107682) (lf 1117015862554853472) (lf 128655344107682) (lf 128655344107682)) (node (lf 5839167571) (lf 16577822828) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 891797393312530446) (lf 2056437) (lf 2056437)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 878307491728326696) (lf 13356032135) (lf 13356032135)) (node (lf 12416622757) (lf 7822257251347178405932) (lf 12416622757) (lf 12416622757)) (node (lf 51133398294557) (lf 76974940848136) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138711704186634747966) (lf 11812208688) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1261038683667218440) (lf 1117002671837872200) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16980123829) (lf 9150612004428334268512) (lf 16980123829) (lf 16980123829)) (node (lf 15369789637) (lf 8117450172732132589576) (lf 15369789637) (lf 15369789637)) (node (lf 3391779) (lf 891820483057057824) (lf 3391779) (lf 3391779))) (node (node (lf 1859747) (lf 1116979578671136798) (lf 1859747) (lf 1859747)) (node (lf 7896134315035445444742) (lf 1062947927746248716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1062939681409040396) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 8191246189211708604484) (lf 3359063) (lf 3359063))) (node (node (lf 97318390243469) (lf 7822176177757792567324) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804037) (lf 107756703342624) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 11006509070) (lf 8389566517) (lf 8389566517)) (lf 107212585435160))) (node (node (node (lf 7379454317793767399556) (lf 1116999921515298860) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564839) (lf 9371900847131911159852) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 792708304429236232) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590881) (lf 15838576720) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 981886983818403986) (lf 1144031966183538774) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592303) (lf 693629112828510216) (lf 4362592303) (lf 4362592303)) (node (lf 61029808136231) (lf 8781650052977196253192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 1062970465587003424) (lf 3391797) (lf 3391797))) (node (node (lf 15503532199) (lf 1144008873016803372) (lf 15503532199) (lf 15503532199)) (node (lf 1646789) (lf 122057803939854) (lf 1646789) (lf 1646789)) (node (lf 9298240007368015970476) (lf 891789697402585100) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3514795) (lf 8191345269503022563398) (lf 3514795) (lf 3514795))) (node (node (lf 11142112670088899641358) (lf 8412499009715336232988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15101255893) (lf 135802974928966) (lf 15101255893) (lf 15101255893)) (node (lf 974951) (lf 108860241657870) (lf 974951) (lf 974951)) (lf 16107307019)))) (node (node (node (node (lf 1597573) (lf 878288799225069596) (lf 1597573) (lf 1597573)) (node (lf 106114751783081) (lf 9372080982320913285148) (lf 106114751783081) (lf 106114751783081)) (node (lf 1008923978503880856) (lf 891820490371940420) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114833147) (lf 130852219371546) (lf 17114833147) (lf 17114833147))) (node (node (lf 9731932296) (lf 1116999922052169780) (lf 9731932296) (lf 9731932296)) (node (lf 16711622837) (lf 9298167915131978907694) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 693629111553441800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326217) (lf 7305793443383040573466) (lf 3326217) (lf 3326217))) (node (node (lf 52229017165839) (lf 139654083887171) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862583841) (lf 98415418540040) (lf 70922862583841) (lf 70922862583841)) (node (lf 16175112361) (lf 108861046964236) (lf 16175112361) (lf 16175112361)) (node (lf 3440961) (lf 990900780679266374) (lf 3440961) (lf 3440961))) (node (node (lf 101716168319113) (lf 1135017066924834888) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 16577511494) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 1343502) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 878294296917508126) (lf 13221601413) (lf 13221601413)) (node (lf 8855301943827363070096) (lf 9371720700947792756776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967087323) (lf 1112510067527876678) (lf 14967087323) (lf 14967087323)) (node (lf 16980599005) (lf 14765293660) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268893331) (lf 1026927930309902400) (lf 10268893331) (lf 10268893331)) (node (lf 12953542837) (lf 1144046260170244168) (lf 12953542837) (lf 12953542837)) (node (lf 6913040483) (lf 1062924286098145288) (lf 6913040483) (lf 6913040483)) (node (lf 3490073) (lf 120957285662752) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777241) (lf 954848892573876252) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940559313576148996) (lf 891789696731340812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 882782497342226444) (lf 8255283307) (lf 8255283307)) (node (lf 3342667) (lf 130852890607726) (lf 3342667) (lf 3342667))) (node (node (lf 164933992316973) (lf 1135032460087623780) (lf 164933992316973) (lf 164933992316973)) (node (lf 14430150867) (lf 882803943590625306) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 11006115854) (lf 2023603) (lf 2023603)) (lf 3375485))) (node (node (node (lf 9740205143286557491204) (lf 1008913530189774888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 466983) (lf 9297996777246626889772) (lf 466983) (lf 466983)) (node (lf 68725718556701) (lf 7231754255613330292744) (lf 68725718556701) (lf 68725718556701)) (node (lf 140203773386943) (lf 122058944790596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101165338640520) (lf 1008922877850550356) (lf 101165338640520) (lf 101165338640520)) (node (lf 12148121757) (lf 1144046261780856928) (lf 12148121757) (lf 12148121757)) (node (lf 16443613413) (lf 891787498379329544) (lf 16443613413) (lf 16443613413)) (node (lf 3457321) (lf 1062957271447273504) (lf 3457321) (lf 3457321))) (node (node (lf 125906229436549) (lf 900812294115098664) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 98415686975500) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 7305703363693911605260) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490135) (lf 990899676335702084) (lf 3490135) (lf 3490135))) (node (node (lf 130304007577741) (lf 9150341751067296202780) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364932) (lf 7986610208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980582645) (lf 130852890460174) (lf 16980582645) (lf 16980582645)) (lf 107213927612460))) (node (node (node (lf 1155085) (lf 878307492130979886) (lf 1155085) (lf 1155085)) (node (lf 2023575) (lf 9150611975841031946284) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 999873890375286792) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680482238421467232) (lf 129757136912476) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 51129505521691) (lf 131956428505155) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 135798813097992) (lf 4228341791) (lf 4228341791)) (node (lf 16040911075) (lf 9395355660) (lf 16040911075) (lf 16040911075)) (node (lf 3522869) (lf 122054381387808) (lf 3522869) (lf 3522869))) (node (node (lf 8486285992611741450374) (lf 131953476108340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 12013748250) (lf 876635) (lf 876635)) (node (lf 69826438324271) (lf 8781541968785162420236) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539301) (lf 8781650087062056714310) (lf 3539301) (lf 3539301))) (node (node (lf 16040468655) (lf 9371729701549977747484) (lf 16040468655) (lf 16040468655)) (node (lf 16711950551) (lf 120957285662771) (lf 16711950551) (lf 16711950551)) (node (lf 2023655) (lf 8590589966) (lf 2023655) (lf 2023655)) (lf 138551552508028))))) (node (node (node (node (node (lf 90117) (lf 878297595049787416) (lf 90117) (lf 90117)) (node (lf 1071961176731410598) (lf 9150485866255372320796) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101239497) (lf 129753378816051) (lf 15101239497) (lf 15101239497)) (node (lf 1693419988264583224) (lf 122054381387790) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 774704907479523460) (lf 1035935128356700206) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825639449) (lf 1144046258291195948) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932669026390) (lf 9127067656) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195139) (lf 14899216478) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 1035953271707844708) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 891811141637423112) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 891789696731037708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506487) (lf 891809494249029680) (lf 3506487) (lf 3506487))) (node (node (lf 1333096279248805926) (lf 1135009370343440442) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1925325) (lf 1343539) (lf 1925325) (lf 1925325)) (node (lf 1648386740300070958) (lf 8191345237617185357836) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3539303) (lf 999920069864292432) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597587) (lf 878307490923020316) (lf 1597587) (lf 1597587)) (node (lf 132503030849681) (lf 9150359766565317345310) (lf 132503030849681) (lf 132503030849681)) (node (lf 1794139) (lf 1112510067393658948) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 13288128544) (lf 17114816699) (lf 17114816699))) (node (node (lf 1204243) (lf 954870335869190202) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 693629114774667272) (lf 70925010329693) (lf 70925010329693)) (node (lf 3293453) (lf 8117459189826991996954) (lf 3293453) (lf 3293453))) (node (node (lf 122056462254230) (lf 783709907710230552) (lf 122056462254230) (lf 122056462254230)) (node (lf 106115624272048) (lf 12013633548) (lf 106115624272048) (lf 106115624272048)) (node (lf 16174882985) (lf 130851279847436) (lf 16174882985) (lf 16174882985)) (node (lf 3227973) (lf 120957285662800) (lf 3227973) (lf 3227973))) (node (node (lf 12416524425) (lf 1135023663994601556) (lf 12416524425) (lf 12416524425)) (node (lf 16040714439) (lf 14764703795) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 14764703758) (lf 132507124990128) (lf 132507124990128)) (lf 3539315))) (node (node (node (lf 1543626759) (lf 1026927928028200990) (lf 1543626759) (lf 1543626759)) (node (lf 417811) (lf 8265096200508301541416) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 108860242059334) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054703836) (lf 107763951239216) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642899) (lf 1144021520621748288) (lf 14429642899) (lf 14429642899)) (node (lf 12550840477) (lf 9150611997831264501844) (lf 12550840477) (lf 12550840477)) (node (lf 1876069) (lf 90169080938504) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 882802288551657504) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207516225560) (lf 1134992877669023772) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172895966150788) (lf 98415686582284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 76974404141068) (lf 16846266603) (lf 16846266603)) (node (lf 3293521) (lf 8191246178216592326704) (lf 3293521) (lf 3293521))) (node (node (lf 1417381) (lf 1135043455203901560) (lf 1417381) (lf 1417381)) (node (lf 51132995625029) (lf 1062947928685772826) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 122052099178510) (lf 2007157) (lf 2007157)) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 1135014319756378152) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564857) (lf 9298059827641410191404) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 8707493781512778776584) (lf 139103322218709) (lf 139103322218709)) (node (lf 9408965512754617893054) (lf 120959567364166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590831888008332066826) (lf 1135023667417153620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1135012671697354924) (lf 2023475) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15369543845) (lf 999873890375827464) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 1062958370958917664) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113556504708) (lf 954857688666898476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477220814650114056) (lf 16576151566) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139104396091627) (lf 7305793435686459179020) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277149) (lf 990899678751719492) (lf 3277149) (lf 3277149))) (node (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 8590909472) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 990899676335603726) (lf 16980549845) (lf 16980549845)) (lf 109960827043851)))) (node (node (node (node (lf 155655) (lf 954870333587488792) (lf 155655) (lf 155655)) (node (lf 35737416622121) (lf 9298167905236374257692) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295834777) (lf 11006902391) (lf 14295834777) (lf 14295834777)) (node (lf 2056315) (lf 96767358402586) (lf 2056315) (lf 2056315))) (node (node (lf 918828892453707908) (lf 1144021519413788718) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120705081) (lf 8412553062806469427246) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 108860778528776) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 990882088310505498) (lf 3416479) (lf 3416479))) (node (node (lf 120956816408716) (lf 1144039662764933220) (lf 120956816408716) (lf 120956816408716)) (node (lf 12819325087) (lf 990866690986631176) (lf 12819325087) (lf 12819325087)) (node (lf 15504023721) (lf 1071933684510212108) (lf 15504023721) (lf 15504023721)) (node (lf 3440955) (lf 891820489365307460) (lf 3440955) (lf 3440955))) (node (node (lf 1333096279248805896) (lf 1116998270368809024) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1794243) (lf 12013928496) (lf 1794243) (lf 1794243)) (node (lf 140203907735727) (lf 8707863078881247084556) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342701) (lf 130850474541136) (lf 3342701) (lf 3342701)))) (node (node (node (lf 872488965) (lf 1008913529384468508) (lf 872488965) (lf 872488965)) (node (lf 106114751733905) (lf 9371846796239801221150) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869851) (lf 1071964475467087940) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607277) (lf 15838576672) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14161207443) (lf 1116999922454822970) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 1144046259633373248) (lf 1564859) (lf 1564859)) (node (lf 70925010329633) (lf 693629117995892744) (lf 70925010329633) (lf 70925010329633)) (node (lf 3244303) (lf 999883785980477466) (lf 3244303) (lf 3244303))) (node (node (lf 18144022470681) (lf 756690508969213980) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630403) (lf 76969236758540) (lf 1630403) (lf 1630403)) (node (lf 1080990369708572840) (lf 7231817308207136849932) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3227975) (lf 1062970469345230940) (lf 3227975) (lf 3227975))) (node (node (lf 102266259734690) (lf 1026943870007279712) (lf 102266259734690) (lf 102266259734690)) (node (lf 22549241928) (lf 16577708126) (lf 22549241928) (lf 22549241928)) (node (lf 811091) (lf 1048590) (lf 811091) (lf 811091)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 1466515) (lf 9298185926231953539112) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 1071986465699643500) (lf 1810525) (lf 1810525)) (node (lf 70927023726655) (lf 122057602613296) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 18143619768329) (lf 1026930679290298440) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980074653) (lf 1080987070233313366) (lf 16980074653) (lf 16980074653)) (node (lf 1603345246266892386) (lf 8117360100739585015816) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211553) (lf 999895880608120864) (lf 3211553) (lf 3211553))) (node (node (lf 1351843) (lf 963857191340261406) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 990890333708189708) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1958123) (lf 90169349373964) (lf 1958123) (lf 1958123)) (node (lf 3473749) (lf 8781641067768174051376) (lf 3473749) (lf 3473749))) (node (node (lf 1941677) (lf 6346436651858344083484) (lf 1941677) (lf 1941677)) (node (lf 14832804051) (lf 96760446189600) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 96768029491214) (lf 8121131061) (lf 8121131061)) (lf 3441023))) (node (node (node (lf 7379454313395251101828) (lf 954870334929666092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1564851) (lf 8412670155297269645356) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 693629111150690312) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023808609) (lf 13288603718) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 837756402579759250) (lf 131955758227542) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1135012671294636188) (lf 9127223304) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9003074083391570215076) (lf 8707854069482969071624) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 122052099571744) (lf 3309873) (lf 3309873))) (node (node (lf 6912548903) (lf 131952939237420) (lf 6912548903) (lf 6912548903)) (node (lf 1646791) (lf 135802974158862) (lf 1646791) (lf 1646791)) (node (lf 9298240007368016167116) (lf 8707745985290935238668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3277151) (lf 1071964472044535876) (lf 3277151) (lf 3277151))) (node (node (lf 61026184060943) (lf 9297933718055750565916) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430036119) (lf 107763146350660) (lf 14430036119) (lf 14430036119)) (node (lf 16443416757) (lf 107760730013710) (lf 16443416757) (lf 16443416757)) (lf 123154966773827)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 1369129474381430824) (lf 1135039057962696732) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950489) (lf 1112497971423395888) (lf 16711950489) (lf 16711950489)) (node (lf 8523833435) (lf 120956614574106) (lf 8523833435) (lf 8523833435))) (node (node (lf 1215997190170861578) (lf 1008913530995081268) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12953526453) (lf 9298113871936450363438) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194702) (lf 129751499767816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178761) (lf 8117360110635189665818) (lf 3178761) (lf 3178761))) (node (node (lf 52229017165851) (lf 1144040762276560998) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 999897532694511624) (lf 17114325151) (lf 17114325151)) (node (lf 16711999657) (lf 11007000588) (lf 16711999657) (lf 16711999657)) (node (lf 3350935) (lf 1071964474460454980) (lf 3350935) (lf 3350935))) (node (node (lf 11342766217) (lf 1008916277358231624) (lf 11342766217) (lf 11342766217)) (node (lf 14832738501) (lf 16577495108) (lf 14832738501) (lf 14832738501)) (node (lf 8855513644349823500462) (lf 1071933685718958092) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309935) (lf 1062970466929311836) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 1116999920441557020) (lf 11074084997) (lf 11074084997)) (node (lf 7084346957107568115856) (lf 8412490009113151242280) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107586587) (lf 990900775847247923) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025499227619420) (lf 13154680900) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 16845856923) (lf 9371954905720602493000) (lf 16845856923) (lf 16845856923)) (node (lf 70925010214945) (lf 74772159660040) (lf 70925010214945) (lf 70925010214945)) (node (lf 3391763) (lf 96768029491232) (lf 3391763) (lf 3391763))) (node (node (lf 53328528793625) (lf 837755302262030364) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042054213) (lf 98417297686540) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 8781343810401557757964) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 1071978768111616094) (lf 3195211) (lf 3195211))) (node (node (lf 128655344124066) (lf 1135030261064368224) (lf 128655344124066) (lf 128655344124066)) (node (lf 6107603027) (lf 15972810803) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 990876586591076366) (lf 2007219) (lf 2007219)) (lf 3539321))) (node (node (node (lf 891803995751907463) (lf 900827139132686376) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16443154597) (lf 8412553061706957799468) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 5682227753418909384712) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634616894) (lf 108864805060676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330428900450345598984) (lf 1135017070347386952) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953428125) (lf 9298185957018279116896) (lf 12953428125) (lf 12953428125)) (node (lf 15369789605) (lf 8191237149027105013768) (lf 15369789605) (lf 15369789605)) (node (lf 3375401) (lf 107757508788256) (lf 3375401) (lf 3375401))) (node (node (lf 125906229436579) (lf 1134993977180651550) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1112518859728715788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478821) (lf 1071946880663797772) (lf 68726792478821) (lf 68726792478821)) (node (lf 3408215) (lf 8707755023276515573828) (lf 3408215) (lf 3408215))) (node (node (lf 130304007577765) (lf 8264898035527627112476) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443482325) (lf 107760126033952) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 120957285662734) (lf 7852564565) (lf 7852564565)) (lf 107212853870620))) (node (node (node (lf 106507) (lf 1135014320024813612) (lf 106507) (lf 106507)) (node (lf 1564823) (lf 9150548925446248644652) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 882780298318823432) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590849) (lf 15972810832) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 981886983952621714) (lf 1026943873429831776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592287) (lf 806229004821676040) (lf 4362592287) (lf 4362592287)) (node (lf 13208400242012121219110) (lf 999873892657643528) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424565) (lf 1071977664975962144) (lf 3424565) (lf 3424565))) (node (node (lf 11745419427) (lf 1008901983707070510) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 129749620252686) (lf 13490495625) (lf 13490495625)) (node (lf 9298226494919463764140) (lf 8117459182130410602508) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375461) (lf 8707854103567829532742) (lf 3375461) (lf 3375461))) (node (node (lf 11142328850567662002214) (lf 8486285986010308657180) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711868629) (lf 11006509107) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 120952453726222) (lf 974935) (lf 974935)) (lf 16107307075)))) (node (node (node (node (lf 1204359) (lf 878294296783290396) (lf 1204359) (lf 1204359)) (node (lf 97318524493969) (lf 6346436652957855711262) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867253227672) (lf 1112497972765573188) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599019) (lf 10335813658) (lf 16980599019) (lf 16980599019))) (node (node (lf 96766755176584) (lf 1135014320561684532) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953526441) (lf 9298185929530488422446) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918370892693662) (lf 738675010411118600) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178765) (lf 8117450182627737239578) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915343) (lf 139654084452478) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 76969236611084) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711983305) (lf 9395896332) (lf 16711983305) (lf 16711983305)) (node (lf 3522881) (lf 999907979934023750) (lf 3522881) (lf 3522881))) (node (node (lf 12416524453) (lf 1144024266179592264) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 655411) (lf 14832738445) (lf 14832738445)) (node (lf 16175194349) (lf 11811553294) (lf 16175194349) (lf 16175194349)) (lf 3391859))) (node (node (node (lf 13221798021) (lf 878296495940796446) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 7379535391378320605224) (lf 1466419) (lf 1466419)) (node (lf 14832853203) (lf 999907980940656710) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 14899511390) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671562903) (lf 1035935129564659776) (lf 10671562903) (lf 10671562903)) (node (lf 12953542829) (lf 9298276015816687157320) (lf 12953542829) (lf 12953542829)) (node (lf 6913024035) (lf 1071931485487104008) (lf 6913024035) (lf 6913024035)) (node (lf 3522841) (lf 122056797306912) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 1008892088102420508) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 891811141905858572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960547) (lf 990868890009731084) (lf 7449960547) (lf 7449960547)) (node (lf 3178833) (lf 8117450194722365145136) (lf 3178833) (lf 3178833))) (node (node (lf 11879686309) (lf 131956831551590) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 891811142845382682) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 96760244731918) (lf 2056419) (lf 2056419)) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 1026927928699289640) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 974905) (lf 9371783753541599313964) (lf 974905) (lf 974905)) (node (lf 12839492374438441861204) (lf 7305541231908302716936) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1148555360443678942) (lf 129755526299716) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269787) (lf 1026937276360065108) (lf 1269787) (lf 1269787)) (node (lf 16980025517) (lf 9298276029010826690656) (lf 16980025517) (lf 16980025517)) (node (lf 15906676933) (lf 8117459179931387346952) (lf 15906676933) (lf 15906676933)) (node (lf 3506473) (lf 1071964470836232224) (lf 3506473) (lf 3506473))) (node (node (lf 6641602578041397330052) (lf 1008898685172187176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 417806) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441399517284) (lf 8117360102938608271372) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539287) (lf 107760730112068) (lf 3539287) (lf 3539287))) (node (node (lf 11611185293) (lf 9297915703657241051164) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 120952453488672) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 11006902286) (lf 16712114405) (lf 16712114405)) (lf 107214061830190))) (node (node (node (lf 1206980094170578948) (lf 900827139535339566) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361316282518) (lf 9298185928430976794668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 1062924286097997832) (lf 53332690001951) (lf 53332690001951)) (node (lf 14167680482238421270592) (lf 130856648556636) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 51129237069837) (lf 131956429316192) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 98417297653768) (lf 8523341883) (lf 8523341883)) (node (lf 15504007367) (lf 76967961542668) (lf 15504007367) (lf 15504007367)) (node (lf 3359031) (lf 1071986461069115424) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 1486246157188874250) (lf 16577151002) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 69826438291503) (lf 891789700623810572) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359079) (lf 999907977518104646) (lf 3359079) (lf 3359079))) (node (node (lf 131403519221927) (lf 1080966175619760156) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255833) (lf 120958292885596) (lf 15101255833) (lf 15101255833)) (node (lf 2023639) (lf 999920069864292366) (lf 2023639) (lf 2023639)) (lf 139651064135806))))) (node (node (node (node (node (lf 155653) (lf 878300893584719896) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 9371846795140289593372) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 129754385907820) (lf 16711950549) (lf 16711950549)) (node (lf 1693423836756623416) (lf 129750962896910) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 918820095555379332) (lf 131954482987054) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 12913153249393756520478) (lf 11006967816) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 131956697751652) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 74772159815688) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 990868890009583628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 96768029753392) (lf 3522871) (lf 3522871))) (node (node (lf 1333091880732508168) (lf 900825488254632000) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695939) (lf 1466532) (lf 1695939) (lf 1695939)) (node (lf 140203907735783) (lf 8707854071681992327180) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178861) (lf 1071977664975962192) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1597603) (lf 900827138327379996) (lf 1597603) (lf 1597603)) (node (lf 106114751766673) (lf 9297933719155262193694) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376104027) (lf 999906875724562483) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 655392) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812127763) (lf 1008913531397734458) (lf 1812127763) (lf 1812127763)) (node (lf 1414197357364863026) (lf 1080987068354265146) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332690051105) (lf 8117261021547782684680) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326221) (lf 8191246166121964421146) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459926) (lf 900803498022076440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 16577036300) (lf 565315) (lf 565315)) (node (lf 16711753897) (lf 9396289548) (lf 16711753897) (lf 16711753897)) (node (lf 3342661) (lf 122056797306960) (lf 3342661) (lf 3342661))) (node (node (lf 6789194545579406164104) (lf 1008923973939626070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040845519) (lf 14765416540) (lf 16040845519) (lf 16040845519)) (node (lf 1007733) (lf 14898937870) (lf 1007733) (lf 1007733)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 131954482855966) (lf 2617368583) (lf 2617368583)) (node (lf 1482931) (lf 9298113868637915480104) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 999920075568562268) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 108863462883376) (lf 2089087) (lf 2089087))) (node (node (lf 10671546503) (lf 954873085252239432) (lf 10671546503) (lf 10671546503)) (node (lf 16980074677) (lf 9298185950421209350228) (lf 16980074677) (lf 16980074677)) (node (lf 59930162520133) (lf 990882087102545928) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490077) (lf 891809487940616224) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516209176) (lf 1144000076923781148) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630279) (lf 76973800554508) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 792723703766319116) (lf 1941739) (lf 1941739)) (node (lf 3342673) (lf 8781541988576371720240) (lf 3342673) (lf 3342673))) (node (node (lf 11611185293) (lf 9150395792063801491480) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045637) (lf 1071955127940530202) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389599349) (lf 129749620097038) (lf 8389599349) (lf 8389599349)) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 1144021519011135528) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515687) (lf 9371846803936382615596) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 8781280757807751200776) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841401) (lf 122059079008326) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 85232590957989897477251082) (lf 1144030866671910996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1135012671697354908) (lf 806221308240166920) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134706081079493) (lf 1071931485487497224) (lf 134706081079493) (lf 134706081079493)) (node (lf 3522863) (lf 1071965570347876384) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113757855876) (lf 963864887921655852) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 12013830158) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 882782498147827724) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342685) (lf 8707863109667572662340) (lf 3342685) (lf 3342685))) (node (node (lf 26941189316623) (lf 8264916049926136627228) (lf 26941189316623) (lf 26941189316623)) (node (lf 14967038163) (lf 96768030072880) (lf 14967038163) (lf 14967038163)) (node (lf 16980549813) (lf 999906875724562446) (lf 16980549813) (lf 16980549813)) (lf 109964250185800)))) (node (node (node (node (lf 548871) (lf 1008913529116033048) (lf 548871) (lf 548871)) (node (lf 35737416605737) (lf 9150611967044938924060) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711852185) (lf 16577233024) (lf 16711852185) (lf 16711852185)) (node (lf 8523849851) (lf 107762474844186) (lf 8523849851) (lf 8523849851))) (node (node (lf 25840603750407) (lf 878307492533633076) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825541145) (lf 9150422825756193669166) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 9127460872) (lf 123710025162911) (lf 123710025162911)) (node (lf 3514795) (lf 999889287565262874) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 131956831969382) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 990890333439754248) (lf 17114325179) (lf 17114325179)) (node (lf 16712081639) (lf 76974403993612) (lf 16712081639) (lf 16712081639)) (node (lf 3473723) (lf 107763146031172) (lf 3473723) (lf 3473723))) (node (node (lf 92919941079177) (lf 1144019868133081152) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 13153894451) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 8781650055176219508748) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162479) (lf 8781650099156684619868) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630585349) (lf 1026927927893983260) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 1080987066475216926) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087635) (lf 108857020432435) (lf 6376087635) (lf 6376087635)) (node (lf 70926889558109) (lf 15972810784) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161240211) (lf 1135014320964337722) (lf 14161240211) (lf 14161240211)) (node (lf 16845889723) (lf 9371900862525073948744) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313297) (lf 90169080545288) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260687) (lf 8191345245313766752282) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749213) (lf 774704907478728732) (lf 35736342749213) (lf 35736342749213)) (node (lf 1728707) (lf 98415686189068) (lf 1728707) (lf 1728707)) (node (lf 1117019166727536808) (lf 7305604284502109274124) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3293511) (lf 1071977668599988316) (lf 3293511) (lf 3293511))) (node (node (lf 128654538801314) (lf 1035951069262037088) (lf 128654538801314) (lf 128654538801314)) (node (lf 22549364817) (lf 15838576691) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 90170288455694) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 878300894658461736) (lf 13355786375) (lf 13355786375)) (node (lf 169328549208114) (lf 9298275998224501112872) (lf 169328549208114) (lf 169328549208114)) (node (lf 68725987057755) (lf 130853897240686) (lf 68725987057755) (lf 68725987057755)) (node (lf 70927023595583) (lf 129754184122416) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 31338296188937) (lf 1035937878545055816) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953493677) (lf 9150621006130030886998) (lf 12953493677) (lf 12953493677)) (node (lf 1603345245797105732) (lf 8707655911099364409352) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3277089) (lf 1062946276330831904) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 1008893187614048286) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 1112510063635562508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925347) (lf 990882087370981388) (lf 1925347) (lf 1925347)) (node (lf 3490133) (lf 8781650074967428808752) (lf 3490133) (lf 3490133))) (node (node (lf 15906218125) (lf 6420223628153316507676) (lf 15906218125) (lf 15906218125)) (node (lf 14295916741) (lf 96765009592352) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 107763145932814) (lf 8389566565) (lf 8389566565)) (lf 3539327))) (node (node (node (lf 7379454317793297612932) (lf 1026927928967725100) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466535) (lf 9150539918246993887276) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 74768938287112) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808577) (lf 14764703824) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 981871590655615122) (lf 1117010368419266646) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 12013600776) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8781641045777941495816) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 8590589984) (lf 3326257) (lf 3326257))) (node (node (lf 6912598055) (lf 1116987275252531244) (lf 6912598055) (lf 6912598055)) (node (lf 13490512009) (lf 12013142030) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167084) (lf 8781532961585907662860) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3318163) (lf 1071965570347958342) (lf 3318163) (lf 3318163))) (node (node (lf 61026049777679) (lf 9371720694350722990108) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631495) (lf 135802840711236) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 990900775847247886) (lf 991351) (lf 991351)) (lf 123158389719136)))) (node (node (node (node (lf 1204357) (lf 1135014318682636312) (lf 1204357) (lf 1204357)) (node (lf 106114751783085) (lf 1144046257217454108) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711753881) (lf 990888681219186736) (lf 16711753881) (lf 16711753881)) (node (lf 8523833403) (lf 122056126218266) (lf 8523833403) (lf 8523833403))) (node (node (lf 9961448981879698046982) (lf 1026927929504596020) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12416622761) (lf 8412724199592309817390) (lf 12416622761) (lf 12416622761)) (node (lf 8265145767599913156766) (lf 130851011411976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211529) (lf 8191147086930162090010) (lf 3211529) (lf 3211529))) (node (node (lf 18144022421519) (lf 136355549569144) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581121) (lf 1062947927477813256) (lf 1581121) (lf 1581121)) (node (lf 16712081637) (lf 96766418878476) (lf 16712081637) (lf 16712081637)) (node (lf 3375425) (lf 107763146424388) (lf 3375425) (lf 3375425))) (node (node (lf 97318121808009) (lf 131954818285640) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480325) (lf 13288128563) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762365821102) (lf 10334978062) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3342703) (lf 1071978765695696990) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 1135014318951071772) (lf 13221568645) (lf 13221568645)) (node (lf 8855301943827497320616) (lf 1080958479843557416) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255135771) (lf 990900781685899334) (lf 8255135771) (lf 8255135771)) (node (lf 14020088513050675347548) (lf 13288898630) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 12819325083) (lf 9371972920119112007752) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 990866690986475528) (lf 15101321437) (lf 15101321437)) (node (lf 3375385) (lf 107763145932832) (lf 3375385) (lf 3375385))) (node (node (lf 53330676293663) (lf 864776900026302492) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940565910847266882) (lf 90169349693452) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449976939) (lf 90169348980748) (lf 7449976939) (lf 7449976939)) (node (lf 3244363) (lf 122056797585502) (lf 3244363) (lf 3244363))) (node (node (lf 1417261) (lf 1144037460319125600) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 2023552) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 1071941381091704846) (lf 2056439) (lf 2056439)) (lf 3187075))) (node (node (node (lf 1122313) (lf 954870334661230632) (lf 1122313) (lf 1122313)) (node (lf 1098979476296319140) (lf 1080966176693501996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555767837) (lf 630578716770140168) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204578824415) (lf 13153992772) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10268893321) (lf 1144024269602144328) (lf 10268893321) (lf 10268893321)) (node (lf 16980123821) (lf 1117024664016584800) (lf 16980123821) (lf 16980123821)) (node (lf 130307497681093) (lf 8781532959386884407304) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408169) (lf 990899676335603744) (lf 3408169) (lf 3408169))) (node (node (lf 125905692598437) (lf 1144001176435408926) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 1071955127001006092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930565189677) (lf 90169349767180) (lf 59930565189677) (lf 59930565189677)) (node (lf 3424599) (lf 8781541999571487998020) (lf 3424599) (lf 3424599))) (node (node (lf 11879686285) (lf 8412471988117571960860) (lf 11879686285) (lf 11879686285)) (node (lf 16443416773) (lf 135802974158880) (lf 16443416773) (lf 16443416773)) (node (lf 7852564533) (lf 122056797306894) (lf 7852564533) (lf 7852564533)) (lf 107212988088350))) (node (node (node (lf 122891) (lf 1144021519279570988) (lf 122891) (lf 122891)) (node (lf 2023615) (lf 9150593961442522431532) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 74772159512584) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889394241) (lf 1048656) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1286173) (lf 1035951072684589152) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 1112473779482869768) (lf 8523358271) (lf 8523358271)) (node (lf 13208400238163494748198) (lf 1062924287440945160) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473717) (lf 120954869743648) (lf 3473717) (lf 3473717))) (node (node (lf 11745419399) (lf 1135002773273673774) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 12013535246) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007367613317292) (lf 8191246158425383026700) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3391845) (lf 8781641079862801956934) (lf 3391845) (lf 3391845))) (node (node (lf 11879702695) (lf 9150368772665060474908) (lf 11879702695) (lf 11879702695)) (node (lf 14430150809) (lf 12013830224) (lf 14430150809) (lf 14430150809)) (node (lf 2040055) (lf 122052099571726) (lf 2040055) (lf 2040055)) (lf 16107724944)))) (node (node (node (node (lf 1335431) (lf 878296495806578716) (lf 1335431) (lf 1335431)) (node (lf 132503030849705) (lf 1080956280149180446) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117010369560772760) (lf 107764152664132) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980598971) (lf 1343520) (lf 16980598971) (lf 16980598971))) (node (node (lf 11812348044) (lf 1144021519816441908) (lf 11812348044) (lf 11812348044)) (node (lf 12953526425) (lf 9298276001523035996206) (lf 12953526425) (lf 12953526425)) (node (lf 9371950412022486253726) (lf 6493947543058389352456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195149) (lf 8191237158922709663770) (lf 3195149) (lf 3195149))) (node (node (lf 52228882882575) (lf 1135043458626453624) (lf 52228882882575) (lf 52228882882575)) (node (lf 11806208975238511067168) (lf 98415686041612) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16711983273) (lf 120955675049996) (lf 16711983273) (lf 16711983273)) (node (lf 3547567) (lf 1062958374717325382) (lf 3547567) (lf 3547567))) (node (node (lf 11342749833) (lf 1008922874427998292) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 1466448) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 13153894414) (lf 132507192107185) (lf 132507192107185)) (lf 3424627))) (node (node (node (lf 1105927) (lf 878307491057238046) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 8412553059507934543912) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 1071965574978715718) (lf 16846135515) (lf 16846135515)) (node (lf 16980549869) (lf 15839035500) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893319) (lf 131954483134528) (lf 10268893319) (lf 10268893319)) (node (lf 12953542813) (lf 9372081006510169096264) (lf 12953542813) (lf 12953542813)) (node (lf 15504023779) (lf 74775380885512) (lf 15504023779) (lf 15504023779)) (node (lf 3162395) (lf 129753378816032) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 1026906486611935260) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 891789700019830796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255299691) (lf 999876089398689804) (lf 8255299691) (lf 8255299691)) (node (lf 3211601) (lf 8707746005082144538672) (lf 3211601) (lf 3211601))) (node (node (lf 1450157) (lf 136355549151352) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 1112497969947000858) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 107756703186958) (lf 2056403) (lf 2056403)) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 1035935127954047016) (lf 84122371432583) (lf 84122371432583)) (node (lf 974887) (lf 7896107278036934131756) (lf 974887) (lf 974887)) (node (lf 12839366271999406669852) (lf 630578719991365640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1148555360443678910) (lf 130855037943876) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 32437673631771) (lf 1035944475614822484) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980025501) (lf 9298276031209849946212) (lf 16980025501) (lf 16980025501)) (node (lf 15906676901) (lf 8191246156226359771144) (lf 15906676901) (lf 15906676901)) (node (lf 3522857) (lf 107760730013728) (lf 3522857) (lf 3522857))) (node (node (lf 8412526040113757855906) (lf 1134999474738790440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 1466382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639370194860933164) (lf 8191147079233580695564) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391835) (lf 8191345268403510935620) (lf 3391835) (lf 3391835))) (node (node (lf 15906218149) (lf 9371702679952213475356) (lf 15906218149) (lf 15906218149)) (node (lf 52232641372183) (lf 130853897093152) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114389) (lf 891809487940616206) (lf 16712114389) (lf 16712114389)) (lf 107214464483380))) (node (node (node (lf 1206988890263601156) (lf 954870335063883822) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515577) (lf 9371972904725949218860) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 1071931485486956552) (lf 69825498701855) (lf 69825498701855)) (node (lf 14167680482238152835136) (lf 14764998748) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 51129505521677) (lf 1117015865977405536) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228243487) (lf 806241099449761800) (lf 4228243487) (lf 4228243487)) (node (lf 16040911047) (lf 90169348833292) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 129750962896928) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663433) (lf 1026922979286351930) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 417824) (lf 1695949) (lf 1695949)) (node (lf 1648386740300103782) (lf 990868890010124300) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 3408231) (lf 8781713137456840015942) (lf 3408231) (lf 3408231))) (node (node (lf 131404458762415) (lf 9150422815860589019164) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868617) (lf 120957285883996) (lf 16711868617) (lf 16711868617)) (node (lf 2039929) (lf 1062970465587003406) (lf 2039929) (lf 2039929)) (lf 878287699444989976))))) (node (node (node (node (node (lf 548869) (lf 878307490654584856) (lf 548869) (lf 548869)) (node (lf 26941189365801) (lf 9150539909450900865052) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101239449) (lf 129753378906220) (lf 15101239449) (lf 15101239449)) (node (lf 2040053) (lf 10335027226) (lf 2040053) (lf 2040053))) (node (node (lf 918828891648401540) (lf 1116999921649516590) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932669026334) (lf 96766150443016) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3252619) (lf 15838740588) (lf 3252619) (lf 3252619))) (node (node (lf 14832345243) (lf 1117018065000661092) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 98415418146824) (lf 17114341567) (lf 17114341567)) (node (lf 16175128805) (lf 999876089398542348) (lf 16175128805) (lf 16175128805)) (node (lf 3359035) (lf 990888686051360816) (lf 3359035) (lf 3359035))) (node (node (lf 1333096278779019272) (lf 1008911879311720512) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1794255) (lf 2023588) (lf 1794255) (lf 1794255)) (node (lf 132507192058063) (lf 8781641047976964751372) (lf 132507192058063) (lf 132507192058063)) (node (lf 3195245) (lf 120954869743696) (lf 3195245) (lf 3195245)))) (node (node (node (lf 873787397950718084) (lf 954870333855924252) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132504104607917) (lf 9371720695450234617886) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869907) (lf 999906881429028932) (lf 6241869907) (lf 6241869907)) (node (lf 9372081034554964132026) (lf 14764703776) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10109185075051814371347) (lf 1026927929907249210) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11585104751532957909018) (lf 9150611983537613340730) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329681) (lf 8191047997842755108872) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162383) (lf 8781541976481743814682) (lf 3162383) (lf 3162383))) (node (node (lf 122058542669978) (lf 1008889889079164952) (lf 122058542669978) (lf 122058542669978)) (node (lf 581699) (lf 693631311851765772) (lf 581699) (lf 581699)) (node (lf 1117024664420122824) (lf 738675010679554060) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3162439) (lf 130852890460240) (lf 3162439) (lf 3162439))) (node (node (lf 12550791341) (lf 1026938372449140822) (lf 12550791341) (lf 12550791341)) (node (lf 184724396580936) (lf 16577691740) (lf 184724396580936) (lf 184724396580936)) (node (lf 974931) (lf 15838576654) (lf 974931) (lf 974931)) (lf 3375481))) (node (node (node (lf 4764852231) (lf 1116999920575774750) (lf 4764852231) (lf 4764852231)) (node (lf 1532083) (lf 8412724196293774934056) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 1071977669606621276) (lf 14698569883) (lf 14698569883)) (node (lf 70927023825007) (lf 11811815472) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 14429708439) (lf 963880284506996808) (lf 14429708439) (lf 14429708439)) (node (lf 12550774941) (lf 1135039061720793172) (lf 12550774941) (lf 12550774941)) (node (lf 64328745918533) (lf 999889286357303304) (lf 64328745918533) (lf 64328745918533)) (node (lf 3522845) (lf 96762392346656) (lf 3522845) (lf 3522845))) (node (node (lf 1306097771362959395) (lf 774706006990356510) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 56630687899719) (lf 135799081926668) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943843) (lf 882795696313892876) (lf 16040943843) (lf 16040943843)) (node (lf 3391829) (lf 8191345257408394657840) (lf 3391829) (lf 3391829))) (node (node (lf 15906218149) (lf 9371846792941266337816) (lf 15906218149) (lf 15906218149)) (node (lf 12544308438262509879364) (lf 11006271520) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131109) (lf 130849265942542) (lf 8121131109) (lf 8121131109)) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 878307491996762156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515671) (lf 7896161321232462676012) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 630578723212591112) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841377) (lf 129755660517446) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 85232590957988797898440714) (lf 1008923977362178134) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1135012671697289372) (lf 1112466082901360648) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 130307497435301) (lf 74775381278728) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 108860241657888) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 1008900884195442732) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 107764152565774) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091565) (lf 8117450174931155845132) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162463) (lf 8781650085962545086532) (lf 3162463) (lf 3162463))) (node (node (lf 61026184060967) (lf 1080958479038251036) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134471) (lf 107763145932851) (lf 14430134471) (lf 14430134471)) (node (lf 16443547861) (lf 1062957271447273486) (lf 16443547861) (lf 16443547861)) (lf 116561319952468)))) (node (node (node (node (lf 548883) (lf 1026927927625547800) (lf 548883) (lf 548883)) (node (lf 1369121227842879528) (lf 9298185919634883772444) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950537) (lf 882803945067020336) (lf 16711950537) (lf 16711950537)) (node (lf 8389615707) (lf 108861986488346) (lf 8389615707) (lf 8389615707))) (node (node (lf 1215988393071165446) (lf 900827139937992756) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8120639529) (lf 9298059828740921819182) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 120955406614536) (lf 140202833862815) (lf 140202833862815)) (node (lf 3547567) (lf 1071946881603321882) (lf 3547567) (lf 3547567))) (node (node (lf 18144022454295) (lf 1117019164512288870) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819226783) (lf 1112510063367127048) (lf 12819226783) (lf 12819226783)) (node (lf 16175128777) (lf 84671790792716) (lf 16175128777) (lf 16175128777)) (node (lf 3506491) (lf 990899681167638596) (lf 3506491) (lf 3506491))) (node (node (lf 11342766245) (lf 954873081829687368) (lf 11342766245) (lf 11342766245)) (node (lf 1925339) (lf 13154803780) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017742) (lf 999876091680899084) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3211631) (lf 999920072146010204) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630618117) (lf 1035935127148740636) (lf 4630618117) (lf 4630618117)) (node (lf 132503030800529) (lf 6862963506918730334248) (lf 132503030800529) (lf 132503030800529)) (node (lf 8255168603) (lf 108863664291910) (lf 8255168603) (lf 8255168603)) (node (lf 70926889492573) (lf 1048608) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 945853788618670227) (lf 1144021520219095098) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1532059) (lf 9371909869724328706120) (lf 1532059) (lf 1532059)) (node (lf 53332555735073) (lf 792708304429383688) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 8707854079378573721626) (lf 3293455) (lf 3293455))) (node (node (lf 53328528793629) (lf 783712106733486108) (lf 53328528793629) (lf 53328528793629)) (node (lf 1859779) (lf 76973800161292) (lf 1859779) (lf 1859779)) (node (lf 1117024664419893416) (lf 8117261023746805940236) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3490121) (lf 120957285957724) (lf 3490121) (lf 3490121))) (node (node (lf 128655344124076) (lf 131956428898400) (lf 128655344124076) (lf 128655344124076)) (node (lf 184724396580936) (lf 15839158380) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023669) (lf 882790193923571726) (lf 2023669) (lf 2023669)) (lf 3473785))) (node (node (node (lf 13355901063) (lf 878304193193394216) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460663054386) (lf 9372080988917983051816) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718605909) (lf 630578715562180616) (lf 68725718605909) (lf 68725718605909)) (node (lf 69827243663455) (lf 130853695766576) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1261038684137005078) (lf 131954818703432) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953493661) (lf 1080989269927690336) (lf 12953493661) (lf 12953493661)) (node (lf 15906676963) (lf 882780299124572168) (lf 15906676963) (lf 15906676963)) (node (lf 3326241) (lf 1071953475719790624) (lf 3326241) (lf 3326241))) (node (node (lf 1368227) (lf 131951999713310) (lf 1368227) (lf 1368227)) (node (lf 8486466157489772093634) (lf 999897532962947084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056427) (lf 999889286625738764) (lf 2056427) (lf 2056427)) (node (lf 3539285) (lf 8117459212916736180292) (lf 3539285) (lf 3539285))) (node (node (lf 11879686309) (lf 6862945485923151052828) (lf 11879686309) (lf 11879686309)) (node (lf 121510330785989) (lf 135801497583648) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 108862657576974) (lf 8389566549) (lf 8389566549)) (lf 3309953))) (node (node (node (lf 7379454317793767399558) (lf 131954482970668) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466519) (lf 9298113870836938735660) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 90169080397832) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023611969) (lf 14898937936) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 981886983952629915) (lf 1135024766928781398) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592315) (lf 16577003528) (lf 4362592315) (lf 4362592315)) (node (lf 61029808365639) (lf 990866693402886152) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375413) (lf 999920069864292384) (lf 3375413) (lf 3375413))) (node (node (lf 11745435815) (lf 1135001673762045996) (lf 11745435815) (lf 11745435815)) (node (lf 13490512009) (lf 120958292295694) (lf 13490512009) (lf 13490512009)) (node (lf 8855504637150434525356) (lf 882782501369053196) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342687) (lf 108860241739846) (lf 3342687) (lf 3342687))) (node (node (lf 61027123585039) (lf 6862972507520915324956) (lf 61027123585039) (lf 61027123585039)) (node (lf 9076798001593970114710) (lf 108863664980038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 1071965570347876366) (lf 1040503) (lf 1040503)) (lf 125357412974692)))) (node (node (node (node (lf 1335429) (lf 1144021517937393688) (lf 1335429) (lf 1335429)) (node (lf 132503030849709) (lf 9298275991627431346204) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867253227720) (lf 990888683031461936) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8255135803) (lf 129752707727386) (lf 8255135803) (lf 8255135803))) (node (node (lf 97316510998665) (lf 131954483036212) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 1080987067548958766) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194654) (lf 9127854088) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227913) (lf 8781442897289941483546) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121423) (lf 138554572824700) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356162593) (lf 1071955126732570632) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175112393) (lf 107761535320076) (lf 16175112393) (lf 16175112393)) (node (lf 3408193) (lf 108862657658950) (lf 3408193) (lf 3408193))) (node (node (lf 11879653541) (lf 1117002668415320136) (lf 11879653541) (lf 11879653541)) (node (lf 13758931085) (lf 13289021510) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762097385646) (lf 262158) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3482023) (lf 1071986462277091436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 1144021518205829148) (lf 11074117765) (lf 11074117765)) (node (lf 8855234388183685070992) (lf 9297933724652820332584) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 104576584825608357357961242) (lf 990900777659367494) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599021) (lf 1343568) (lf 16980599021) (lf 16980599021))) (node (node (lf 5838725143) (lf 1008913531800387648) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 9371981927318366765128) (lf 16845856923) (lf 16845856923)) (node (lf 15101313244) (lf 999873890375434248) (lf 15101313244) (lf 15101313244)) (node (lf 3408153) (lf 108862657576992) (lf 3408153) (lf 3408153))) (node (node (lf 35736342732825) (lf 900805697045331996) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953868501719538221060) (lf 1112496869495832588) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742819) (lf 792710503452639244) (lf 7315742819) (lf 7315742819)) (node (lf 3260747) (lf 129753378979948) (lf 3260747) (lf 3260747))) (node (node (lf 59926672416781) (lf 1117018061578109028) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 98417297801242) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 84670985486350) (lf 2023651) (lf 2023651)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 963877533915988008) (lf 40134926082057) (lf 40134926082057)) (node (lf 516153) (lf 9150422824656682041388) (lf 516153) (lf 516153)) (node (lf 68725987057693) (lf 6493884492663606050824) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204578824383) (lf 120959433146436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12416393353) (lf 963886881576763476) (lf 12416393353) (lf 12416393353)) (node (lf 16980123805) (lf 1135039062526099552) (lf 16980123805) (lf 16980123805)) (node (lf 125909316706469) (lf 882780302345797640) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424553) (lf 999906875724562464) (lf 3424553) (lf 3424553))) (node (node (lf 125906229469349) (lf 774711504548495400) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1112519959240359948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478765) (lf 7231916387398939181068) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473751) (lf 891820486949388356) (lf 3473751) (lf 3473751))) (node (node (lf 15906250925) (lf 1080956280014962716) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206597) (lf 5369126944) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 129753378816014) (lf 7852433461) (lf 7852433461)) (lf 107213659177000))) (node (node (node (lf 221195) (lf 878300895061114926) (lf 221195) (lf 221195)) (node (lf 1368215) (lf 9298167914032467279916) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 990866690986328072) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 122060555403356) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 18143888236557) (lf 131956428505099) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 74770213502984) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012120989734) (lf 1071931486695702536) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506485) (lf 1071978764487606304) (lf 3506485) (lf 3506485))) (node (node (lf 15503581351) (lf 900818891184865332) (lf 15503581351) (lf 15503581351)) (node (lf 1646729) (lf 10335182874) (lf 1646729) (lf 1646729)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 990900778263347270) (lf 3457381) (lf 3457381))) (node (node (lf 12819243183) (lf 9297942725255005323292) (lf 12819243183) (lf 12819243183)) (node (lf 15101255881) (lf 11006828624) (lf 15101255881) (lf 15101255881)) (node (lf 2089207) (lf 130849266335758) (lf 2089207) (lf 2089207)) (lf 136352529252472)))) (node (node (node (node (lf 1597575) (lf 878300893853155356) (lf 1597575) (lf 1597575)) (node (lf 106114751783057) (lf 7822194193255813709854) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253129368) (lf 990899676335603763) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816747) (lf 11811553312) (lf 17114816747) (lf 17114816747))) (node (node (lf 11812348040) (lf 878307492936286266) (lf 11812348040) (lf 11812348040)) (node (lf 16711688377) (lf 9371846808334429126708) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 7231817306008113594376) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8781532969282489057306) (lf 3244301) (lf 3244301))) (node (node (lf 122606218076311) (lf 1144050657881211000) (lf 122606218076311) (lf 122606218076311)) (node (lf 11806492703664705568800) (lf 76973800013836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081609) (lf 122055186694156) (lf 16712081609) (lf 16712081609)) (node (lf 3178821) (lf 1071965573972082758) (lf 3178821) (lf 3178821))) (node (node (lf 12416589993) (lf 1026937272937513044) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 974928) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194289) (lf 13288128526) (lf 16175194289) (lf 16175194289)) (lf 3473779))) (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 483379) (lf 9297996775047603634216) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 1112519963132674118) (lf 14832853147) (lf 14832853147)) (node (lf 16980549853) (lf 15973253230) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429659287) (lf 1116999922857476160) (lf 14429659287) (lf 14429659287)) (node (lf 16980123835) (lf 8412724220483030745172) (lf 16980123835) (lf 16980123835)) (node (lf 15772475619) (lf 882795696045457416) (lf 15772475619) (lf 15772475619)) (node (lf 3195163) (lf 130852890460192) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652056) (lf 131951865495580) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412634141899923931268) (lf 1112497969007476748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1062926485121400844) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 891809488611885104) (lf 3244369) (lf 3244369))) (node (node (lf 11879686285) (lf 138554572406908) (lf 11879686285) (lf 11879686285)) (node (lf 8043744303020015894674) (lf 990890334647713818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 108856349032462) (lf 2056371) (lf 2056371)) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 131954482937896) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123072213014) (lf 8265042159511796252716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 8117197971152999383048) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1148555360443547838) (lf 13154385988) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 50029859676187) (lf 131955624009812) (lf 50029859676187) (lf 50029859676187)) (node (lf 16979959965) (lf 9372063007504822370404) (lf 16979959965) (lf 16979959965)) (node (lf 16443547845) (lf 891787501600555016) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 108857020432416) (lf 3391789) (lf 3391789))) (node (node (lf 8412490009117514285188) (lf 837764098355052588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 974862) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441399517228) (lf 8707655913298387664908) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3178845) (lf 8707854102468317904964) (lf 3178845) (lf 3178845))) (node (node (lf 130303739076749) (lf 6420241642551826022428) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 130849870561312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 990888681219162126) (lf 16712114357) (lf 16712114357)) (lf 107214867136570))) (node (node (node (lf 1206988891270258698) (lf 1008913530592428078) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362543157) (lf 1117024660526923820) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 74775380738056) (lf 69825364451359) (lf 69825364451359)) (node (lf 14167680481138641207360) (lf 129757271130206) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1279072873855819802) (lf 1135030264486920288) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8523341855) (lf 882803942382665736) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 792710503452491788) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 130850474541088) (lf 3424567) (lf 3424567))) (node (node (lf 31339370061833) (lf 131953878761530) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679555) (lf 1466400) (lf 1679555) (lf 1679555)) (node (lf 1648378493627318318) (lf 1071933684510752780) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3457383) (lf 1062958372301406278) (lf 3457383) (lf 3457383))) (node (node (lf 16040452263) (lf 9297996768450533867548) (lf 16040452263) (lf 16040452263)) (node (lf 14430052505) (lf 135804451323996) (lf 14430052505) (lf 14430052505)) (node (lf 1693423836756623476) (lf 1071977664975962126) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878294296514854936))))))
set_option maxRecDepth 524288 in
private def p30741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a040084fb380ea3eca877c035067d414619490509fcf17dc7f3449b8652126a1abc32b06ad0d3e195834e8cb717dc32d49c585162712331c5f70cc519762fb865c877f0cb41df433d86520cf2330c5f70cc102be12580ae9f3b17e47ce45058bf214127cdc5d51f350d56195835486a30cac1a844c1865e130219dc32906750d0e194834286830ca41a0433f86520cfa7dac3a31f690fbe2fd83ee9fc7071c7f14acd8bda2b327cfc3291f3d1e461e0846c8ed71e443b550ed83763f82875c7210d2943a60dd815ea1cf065c0af50e587460e42850c43d214141be019906ea1170e4c84550e38742407a3c9c76d0f25438626884df0b81437e3248580a1b7012486d50dd837e022286ac07321a9436e025827aa1b314d42c050d7a0da016414686f89fd73fac0c150d386b600bc86983aaa1ab00ac86a46998e261a6286ac07121a71cf434e807a80e30d7c1d5406f80de004c03850d186520e4c1e8803b0679433e2a581f903594336020906c9f77097c2d68fbb0df905960cd827a82bb059400b815ca14310ec2e041a3834609ea382c25f0e3a1c1235fc7b70d7d40362a690a08ec340343b0503386520e4c1ba80352065432e34a869d8f6e1a72864c32900760cfa863c8b7118619ac45f46218c42197a4c6ca4d149219ac527498b931a261c335898aa18b12c422f50c38a9e1702860c1c51fa942fe0e290bd829606c285dc54b035d1bb638986eca1730ee42e050698a9641a23cdc79b0b5942de00e815ea15b42b42e050b588ba42ce843873c8f0f1e1c3db873ca1630ca41c99084a15f1b340a247558f5a1d52856c32f0a9a0e42855c54f0a9a1702367c7130d9d42a61c890a78a92151c2e050a5865200d41b9833ea147008c1c850a182a206ca84fc6590931422601b9088a13b0cbc2e0509b8a96425a84cc54b1e3a425e0e28fe0a12b052c0d550938296056a848c01501e1423e1c781b2a10700dc0a59082a11b111407946a58e261a92845c3d108d942260e2808a8d9b1e4436650878f6e1d82842c54b0721420e0e2815aa10310e424c507f8a963f8283dc329072e00e483d507d816e3ee283dc4e3067d41e62a581b2a0ef11140765075805601f2839c5fb0bee1272838c5fb0bee124a837c14b004d41b6015805aa0d70abc07746c18f221b02834c14b0365419e01a806ca0cb01341b48352a0c7070c830c14b02bd417e1258249004d417627e836706a5416e7b484ad1eb91bae3b686eaa0b30e740454fcd87323f327ccc16b1f31415e25783ae8f131db43c45055872e022a24dc03b0681125e24d8387092d414e1c4838f0929400e2fb830d2005197e2fb865ea0a300d41b98340a09f0164353c6a70f6a1a4a826cd3701f63b2239cc73906f5412e390873ca09300bc03e83a9208f1a9438987448d2f1e9434b50458d52410e3db8786a083148420f503f81fa3a4a153c23f01ba0a9a81ec23f054d1f1e133826302411f163e387c4a07710c408d80e2a07309cc1915037a05e01f281ac6a90e431edc390503387a20cf2818c6bd0d3540be35287130e4909de13b8120a05b1d9c3da873aa05717c47cc471b8e361c743e146f38f5a1bca383c7c70e0d40a607d8e0c993303ec64c46b78d6e067a378ce211a2e03dc706468b8d161bc40cf5027899e1702812c0b707620f82811d00f033d40862fb848b0cbe09cc1f747998f32067a80fc3e9092940761e585c0a03717842b28642849f17b4142824ea02f0c442c94fb98bda17247d186030ea3405c3a846f98306097c7dc86d28d1f1a3c37c50198bee186432d47478f7a1d1a37dc25f0c061bec80bc7c70f4d405614785ed20291b663cb86d88f571eb43d550158312180c809c6d90f2e1eba808c28f0bda08f42e5824f8c06093c807d0050f51049e18981208247048c1398126a01b1edc365500b860e0c8a804c7570eff1e5c3bf47998d6e033a348c6910f3216b2803cfe90d691ade35b90058f7a1bc2801c6230cbd400634886fb04bd1b5e3d686d68ef71f1c3bd4fff819e3ff612f8fb90d693ef67de8fa29ff703f47034ff98bd2095238ac71506393fde1ad8b029feb056c27546b981f603dc713468d8d1a1ae27f9c2470bee188c2e04255848a09527f8c2f71fdf18441524fed86ee01aa7f5c77b0f8e1b4a7f4c7c70ea13f9e30c865c9fcb317462c835b18b53f8e2a28fe1829606b27efc14902f13f7621f80ec9fb700e40424fd987d20d427ebc1df073a00dc04347238f4a1c8a1f1c5f307c53e7e01c8f9e86a70cac1a94fd580720e5c0434fd383a2021a371c7970dc53f461c784928dd3083c34e87b70dd13f3e0fc85928d0f01f434f86870e460ce23b1c7910ec50eee1dd85c09f9b15141c84fcb839a15ba7e4c4410b813f1e0f580909f8b11141c8407d80e601f2048c07501213f0e00e8017034201aa7e0c29d06453efe1ef8fbd8b5a1d4c7ddc7bd0f351c9e3da87269f731f1c37d4fb7832a01aa7dac025003a13f41a94fb3808e02427d8c19d00d53ebe18986191f413eb634d8fab8f6a1a9a35ec7b50d793ea635f87b70d513e9e3c4876d0d453e9617782a5847e0a927d1c3b107bd3e862fb848f0cbd3e7e1cb833e8b1b17dc2c68f9d82ee14127cdc27f033f08f41274191833e064413d4acd8be217cc5664a8d85de0bc45464f99897213ca2ffc5ed0bfd271613f82891389) (ReplayFast.packedGroup 6 0x1cac39f5203a08e01ea900c743075547fe823807ca3fb10ac37f46e79f561b9a854c32b215147ee00d806ca3f311140945121812e44828fbc6b10e7140d6016835d20ba40d419c515ba2b612128fac4db06e23e7a89fc39d227d47ce0bd8236a39b110c8e644d58886110426a51f188860e428f7c047011d47ae1f58350884f10a4213802d06ba0d2c02c80b523d547b638382a4a3d70cdc19c834b069a0f1425c8fbea3d30ddc037513d86ea44f28f3c48507b60d42854c3a3215147960f58092a3c70134195836d0ee146fe01891bea3c30e6c0828084a3bf18bc2588460a3bb0a1430051db812a078c0d744bf897e0d5a8ecc01323a9186e238846d0bc6186c2e051d786d61ed28eac32b06d61dc28e9c46d07820cda186c623061a19728cec0f3233a12724d6c993134a0d1c4d651d1812e13960ec808689ab135427285c0a39f44bc8c886b10ec947362a78390a39715fc8e4c7930d5d471e088905ca38b0f441b2833ca387138c0b051c180720e5c8dfc097037e021a8dec039072e0f441b8833ca37712d423551b9873215ba8dbc5350ab9068e0c981a2a36b035c06a827a9f9b10e47e651b3866622e2897c4a5225d46c6086849c87db0fb41df51af819204fa8d6c153004d46ae271849aa3530c5411a4435856a03ca219c433086a0f24399c74d0e651d2e1d884b90792132c3bb874aa34f05ac7f5878ca34b0ec41ef83c90e8e1d4a8d1c42b0222446407151a1803a05828cfd0010da606228cec2b5056e19723adc0cd0e0a1d6a8a8c32b22a1466e086808ea333464409f86cd0d59465e26d833aa32b00cc034806d032a02728c9c05104f5464608c808ea31f0f941df518d808e044407b918b811e3eb403d50e9829643a28c4c03f00b140be817807aa30f152c7e251858612080a8c1c4a308b545e61ce9178a303136c7cf517f835a005c045517d89fa14aa8bdc39d03be00dc0455179839a022a8bbc1cd011145d62808354a2e70544260517187b60f0420e40678066019a8b7c1f5035945b608d8092a2d701f4817d02f067145a635491678d3a01f28b2c5430a8217028b1c34d03c613b42c951618a861504898515fa14217042a18390a2bb130c19c515b8dfe1da28acc329072a0e428abc17b00b545560e0856e89cf0e54273509f8a7e0e8c2cd909ea2a7053427d84c0a2a314fc8725127a24e0242273c4e72191453e7d5914da24e3eca8a5c545038206b28a4c1b500f9451e22385c0a28b12e40b584f30ba6450e3be876709951b0629f81d30d81450608d808ea27f073404347b587461ed2896c1c702960674896513d872a136c877513b8a8a0704892511f806a447a89cc03b09ce0d0a331c30d0c46198a813c4d9204d1c0e26587770e0544de1be83890add44d63bf86d08d8316742b7437b8d820dea899c53f0b3615ba898c3cd07aa1702073c42b01cd44be212845ca25b00cc895c4dd02bd44a62d084dd0add449e0f18fe2a24b0e542d084db0add448e1ac8352a24300dc0e8808280cf0674033511f86d20134034511d84f603040628026a2373eac04751198d821ab404751178c5e158288ac1bf219d444e8018598a22313f41a7510f867e0cf4886c3cd0bce13442e04fc5874a3f12885c1e3012144260268026a20f18bc2af510587ea0d42881c3e9069d43ae8758338a20300dc0e280829fb70e5c7ed50ff807e3f1a812c14d204943f63ba877ca1f7109439c50f983c643b23e6c42b01c91c4638887cc89d3135c27485c0823b047438250f78d7a10ac071800f0df91cb62bf87930e5943d627686450af943ce015807aa1e3152c86bc3a3213f13f42c9506f83ea09ea82ec03f011d40ee0db9074a04b134c27c84c0a03f00fc0484fd98e3618ca27fc4ff02f13e8e03e800101213e660ce806c8f9f07ac7d947bd82361e5c3ddc00b011d1ede29a81eb0b011ed627e83528f5b00fc34d87a59f5602423d0c3a10f411e8e026832b20dd1e8621c901e8f3f00ac86b4687805e1a1a127c5cb049d1e761d2909e8f3717cc812479780ee40ea3c6c5f11f311dc61d08fd889eb17c427a44f78be213da279c5f109e50cde1928336866b0c9419a4339864a0ce21efc5f307bd1d262f98fa28c0b17b430246018bda1802301c5ed0c050f862f983e08ca717bc32946518bde1942154c23f055103a603b80e881cf01dc07340e580ee03921a4c32706910d36193834c81c701dc071409380ea024a126c23d0499025603a8094811f01d4047434b864e0d2a03dc07300f501fe039807e8e3b0e8c82e47118e3a1c42372c71d0dc91b7638e86dc8d8f1c7436346bb8e3a1aea398c7ad0e611ace3d686b28e271eb43a446898e261a22361c7130d851ac638986b08dff1edc37f40118f6e00423acc7710eb11d363b8874c8e5f1dc439746c58ee21b123bbc7970eed1dd63de879a886f1ef421b41478f7a051a053c7bd014d1db63de87ba8ecf1ef43ba47098f7a1c2236fc7bd0dbd1d763b687ce8d0b1e94342472b8f4a1caa37ec7b50df91a063da86808e6f1ed43c647358f6a1d9a2d6c7a30b591cce3d085ac8e631e742d647038f3e16b221bc75d086d0dee39b837a8e031cd41bd46ff8e660dea37ec73106f5097e381825e8da31c0412f46b38dfe097a341c6fd04bd051e3688146814f1acc05340118d060042344c68900211a1634280108d03)) (q (ReplayFast.packedGroup 6 0x1c4432845918b2e0e242c8500fa70a403c8ee53998cc2400c18382e6a4a307e4928471b8c1a1c6c18f46338c2218ca9cbc5d5033d4e3e2e6938ea72b115496a46318ab218c29c9c5c727230a3c300538f8ab21844318538d851e18129c5c7070ddd4e2623382e08313015c0c453878ba2067a38dc71b0c614e162e5819ea7070c44330511ba23643ca9c0c6010c664dfe3b687a8a6fb0eb439e873b0dfe3eac006808ea6f7483c8b642958c2a194a0abc2950bd2055c12a53798086011435953778c8215c29bac7ed004d4dce0bb8202a6e31ac43b746e781261b9c108536f81fa01fa128c03304a206640ad536d893e12629b5c20f050e08429b4c1c925714d9e0849088a6cb04140455363831e14047ef5361887e49729afc63f0b8141ae21f810720d54b3696684c8a6bb1ea4301535b82c614640ad535984a2066c0ad535783c6426a889d11320f14d56373820ea6a7072404453518392022a9a7c4af07594d361c68598a697162c2d1532d80820d7c9968070a6930e848815337a66e02429a3c3e925c546761f48445003646729a2c04d00d54d0e15a81aaa6830f6c1ab533f870606c2859d0b308bd4cf61c68026a41b48341d3533b80860454047521ba436016299cc649133542de00990b6a66f1abc3c985808e5b1cb497d5335806643a2999c1ab26630084078532f807e0eac996d20700b54cae1af8071240e4332994c42b02220392993c0f3004206aa992c11102821b247d58092a647002c071532183863f8298fc1dd0a8a4bf298ec2c502b94c6e25083aca4530e049145319806a0d0298bc285033d4c5611f82f90e094c4e0b59311897213d2851c2af035d0ace22482b321454c3e0e390bc8e0714d429e8702a61b14fc1cc923b0c420e423e5c7cb0ca54c2e26e839d03be44ca8b1c0471f561c9c8b18090a2ef0e748bb5309885603e407153078f0e1572982c02d06c20cda981c02f066d4c061b883d12585479e21287351f5612948c88119007a479a97fc7271f56011c93c808f07b6125297ec14b055e06c22b1c399071e158c23952fb80820d3297cc6290ab54bde0db807ca5eb4284235479181ea1e42979c4dd0ad94bc619583650ee143261b390c8a5df478c73052ed816e1d2296fc02b25bd45d60289174a327013c8c952eb872e0cf2974c31301e50a8603082a101b14b9e3de869aa5cb1ecc30152e388720e8424952e186c200fc34d869f1f561a5c048808f00b64ac405982fd02d20a347ff434380720d0a96fc03f243f487c02c52dda41e0eb296dc04106ba016296cc19702b94b5e0c190130c054b561d883c8a2931a748a450e586564392969c17d0df51a9e01f905d0d4e4ac27ddc4b91f7546c632291b0a5a303dc92f52cf816e4692888c3a322214b3630187670f51428e85180f0a5970d9419d52c986c20ea28d0c01323414b1e08d905ca58b00dc0e28086a5870e4c19d4937926e24e4199893ca583264c4ce833313554afe2e48600a57b123c95dc3130cc14ae61cd810901154ade2f6829101661aca95ac03f2436016a959c1c905d51b963728782817b02f405c8026a5630d840168058a55f00bc03e504f807e413c04852ad807e01045b452ab8e760eaa954c73b07591ef635e8fab0f794a9e34e92a58e7a0eaa951c61105f247b43d3502f805e40ba950c5eb04a94a7e187830b20f11f263b687c8a53b412c1d551dd8b96477294dc7070f7140de0179037066d4a662fc85f70b1d4a5e01f805aa52b0e3c1c0808b2527005c0d85291809e0d4a343c3250d0d4a3e7d58fb28f2f45b47d48796a51b436c036528b8a6a1bf288dc03f22361a6a944c1b70abd12560868494a50f0a3406752858f76038a941c4250dfd4a06023834c88eb49c483a446f88de0e0423a527f81ee06dc03f526d8d3a3eac936807a818b031405d8068a4fb00bc91051d18062474293dc649090d437608490dca4f3011c1a55277839a49d62a281b0a4e7411c1d65271805600fc80f808f20da016417e80b3040e05a43cf526f86b6415a936c001011d49ae1c18381055e49a60789267804206c2932c0410695498e8258336a4c303ec92fc02f00f506a6009801b087e04141c880f10352022a92ec2af01e147461ce91d0a4b70db4036840106a115d62e385fe8adb15b41c18574a4b3015c80a5257804e417c0b9827aa4ab0dbc02687b4a4a70d6c1d452518a9643b2927c6190c8549362e58602a497185481e52498b9e116431952478b9e0a240cf5245809a0d441fd80689fcf0c442c58fe6863f19a417a831ea487161433052418166033a91fc3ab241e024291ec6190cbd47de283801306a51ca603a811b086247dc04746df8d3e1a743918729067106e60c181b90dbe1b5291dc439074a0e42873c03b0296138c873523989420e9a91bd20500e148d607e920320ad48ce25683a6a46314cc31485709fa700dc7e9522f871248b6829849306261972394c0410d2a1ca402c805b069a469e14691a6884f01042128426a4571b6437a52278306489c2655229871e15ba913c7670da94896911904720ad488e015922181fa01ea90fd2070751487621f80f0a437446c3495219832e074c11c52178d0a1a7a90ac4db2265484e88d873aa42312bc088920b0751483e3588744a41b1bf439d520b8e763eac82e52098222023a903c6990e89029e0538682a40b) (ReplayFast.packedGroup 6 0xecc2d65427a1223a2233fc31b0c5e19fa804c74920121e32a12c383212d508e0be84f2a81701dca05473387621ccc96a542187d20d5aa0fc5350abd50768488c80a837130ca0b541982f6505e01b81c520c150562999096a287130c19a44f38972450c2795393a7261dfc3d754138eea1df43c654118ef61e9c301540f8c8a1662a06c2d902c13e6601983771f31502e215928a815302a40134601a0261802a04c4af1e8d06662d18994831b06640c6827aa80f14d49f25405a0021b4c0c35403817609ea9e1c377278550062159400a2ff0e6c08481c922fd500607c845ca6cb0e6c9b244ff829e13fa9ffc31b0956050294ac14b25294ff603b842b269e063e945873a82cb063c0b253fba69e43dc39d536d8a6a1cf43c783ad0b0219149b653f9820a10fc2395295855e070c0d5509183920abc081926b252a424404546838e121a0a8adc425094a456a9f2c07727c94c1e2598cf29ff74c1c9bb4e138d723fec70951ad82b246b211cc15d05a208e29fbc03d22ae42da9faccdf094e33722b1c3990ada158c2b953f38856109465353f1894212b467951b983ae46e29f7c02f23ff47fc1d553ed997a12b465a51558a8a45529f5ceff094e3bda77cc4a1095a3be29f4c5f906ad4f9e0eb86c0a2bf0e648af512f81fa44ba342c68527094f9621886fca7c7168497953e18856109475553cf8862044c07253c588c20ccc1d453b58496091c0784f8f895212cc7c7539986b60eaa8a3c449228d4e560178700a6ef12a41d652678a8a499a280c3990a014d9e1c09329871e15ca5adc3590ee102360468b5aa62f49cc03d530f803200940ad52fd86fa0e242b952eb879611ca950c5fb018e09ea92dc7370e754936017835b0e01412e19c904b2471492e93e9245a08e4d3a38dc6690e35443e1b8910ea34703e48d150f780ee43da920d019273148662eb939483530e6c0d45217850649028c7c36d248905260e98148a01f0a14807517381f24ca28a6c5c70c0544a62d09218a1cf0c3c09450dd83a644a20a3c241028d093e11e824ea04b072c9e2429585f60a527e6c5cb262d3ea60e192fc97670e6c86e4bad8376439a5d4c28524992e8e17d924a972b11048c74b8387364d9a5bec545261d2dde01c92ea86870e5c1a1454d8a9a45ca571c2972541151e2a3902484a71704129816281d33ea407447018d0a0eaa360c39926ed1a168258338829b0cb4056802682930e640d085a1006644a426e86c102be05240a6838906ee0074295853124b6141211dc3a106563f32046c08d173502e61818202811b1c04575823b172a01340468ba301720e645c1803300f21a141ac8ae3033a02740354ae389ba0134019819503a6168489485310712496a342cb7d011a2e8c3808aeb04762e5405c86850e7a4e148f18ba88d0b0e64017869d0e42497c19b80f707822ddc32093ca8a0315143208572847700bc19280750486090402386850d5602e48a68b8281731c045758b83006600bc1928075048609045d68bb3036a06dc5c48195029609449e3815f098602e45ca80470d021c7c19c835b173502e6571823b0f46436c0ca803306de01b405c827b0a0207d47ef4bb38e022bac5c18033005e0c9403c80750486090403e86a30d361e24340803d008e2e540a5819d24aa0dbc0358bb30a6a1574261815f03760272380c7011705449e1cc86410a8a15c2380d3b517120c9401780750486090401f86850d56485c0468ba3224e2eb49288bb30a6a023c380810d01be41ac5bb5127807e449a9dac325005e01d41218241007e1a0434d9075036a1a1435593e7279e2ecc5d68b830a7e4ed47f053df833a01ba9bec42509094a0e29a857e811b4f849f191e317364f945d9802f064a01d49ef8ba916ee12849f4808d250614cc98d873d0e761a747d5807d24be024c0da80f5021a499e157926701d54a0e250832525061cf41d6408d884a128403a808d26fa15e621284a10af24c6c8168486a7d301d412182410d024aa29f1cb9b27c62e529f3c0750486090401f90ff0d0a1aaa9f2cb9b27c64f8492a8b948ee30cac3b853e3805e0c9403a82430482011c1ad8681242e1c7c39d833708aa0ea29f0cb9b15d600bc19280750486090401f8681242e1c7c39d930508aa4b229efc0fb24c240c49ed53dd83f2428a9edc243047e039a90bc243048200bc90b925ea02f405c2c753d983c6428a9ebc4ad07594f5631485608f234c0c3c8925e8d130c9403a8243048200fc1b0802d07561a243a25055807241529e9c36921dd4f4601d91c4a79f090c120921725ed4ac602092b0a79b0d7c97d51bb887246ea9e5c43f020e11ca9e4d04b074d4f1e0de82ab03ee06aa9e2c545055606ba7dbc0331f6d4f0e8da806ca78306dc9dfd34f208e4dba9dec7ab0e154eee01281aca7730e841c853b78b2e121a9dac1e3203d4ece1cc846ca37315148dc53b187d20dac88853af807e46429d6c42508bd4276196909ca7570dc483d53a9a10e410c22e83790ab9440e9ab8fb28d27458c34950f587420fa488190f5092d47ce0f191f29f9f152c2cf8fcea74f0fc41a753a5864e1c429d1c4db26014e861ca8365232d4e7e2a281aca2730e5489c539d806a0da419e51c587264712905d20b20ad4e6e0da81aca70b12a41d4519986ba49e2388c4250df9194606481192331165e17d8615054a))) (q (q (ReplayFast.packedGroup 6 0x4a541d38ca3231a336234cc555025a01e404c8205005e0c946d0803f0d32432c83a8687206e1a6c2638fab0db61cb43cf80cb23221b7c34d87272196081403985770a6a30b493286fd234a113c618479fa0ea08140178bd717b23b7ca2a944c8e5b155403c8099025a368434c86db0e330daca2b46db805e00fc83a869f0d2e016c0bd8687098608145f98bf71e4e5154a2f4699836a38dc0cb82370466167c19090ed0296153c0d5865d05720afc0ae85170a2a26644cd8977132e1994807468d8e4245722aac12d00f20264017855523fe081401781b5190a065c11b823307561cf439083390986131c2ac815d05a225d44cc895d0a3e05a480a89c28aab00bc8ff868d025a01e404c802f036a1a640cb82370b3e0eac344873d0e861cec39f86c70e421e4c7d58697067249c42aa90c317bd1a6601786990daf0eac363c73d0e761cfc34e8fab0d2e43cc82e812b23111a665e38bc928cd1a36096807901324fbc0da868d1b32065c119814b03561a6426182b902b91a669268d9e8d1b06d46cc8197046e08cc1d3c19721da052c1c481ab057205740ad851723ed04b609683a7191a078c102802f1b421a3486590750d363eac7d981f918591a366d081e31c6e1b1c01f8205005e494473a8e611ce62e7c5cd901f209e14d4a2886ab0196192c396869709e21e7a1d3c12d03c60e9c634923f008e322a1d3c02f23fe078c7b6812d040a06d46cc83a70d1a07e434c8dee8d1b065c7b68205005e0c94a3483ab244a1cf439d873f0e421c9c34b8339066e131c1d986db0d1a39aa1d3cf6d1b32065c0da82051b9236fc3468698825b04b4646812d06d601e404c83a7132a078c0178221130a407c82786a90d3a01ec09b8e24874f37444a481971bf206d4928814b03ee37dca388661267237d2096c36b03c601e404c802f124a0e9c36b819712b2078c102812d13291b5e656923f28ba00f408c91d5198d0e9e0f18c6d18de31fc0cb84b3132a0ebc2cf82170e8631f44b08793074e4a0c63c84ed269104b611083ab247e51744c2873d008a0bcc143869d030a01ec36b812d0e320c72492c36b00f20264492894992c2085c4ca4925932a512c0cb81b503c608844c2947f254a00bc34e872121e60ce4096813709862524492815d052e520605d80d8a8ff167c0cb8f6d040a37243468dc6a897078c7b68ddb1b7212cc4ca944b132608741d392251baa12d46e9498b8c8a262c336866f136151eea3d8f6f06ba339aa3dc35b06c2337a96bc247049206ca33dc28f25ad0e9e3248535036a00bc25383a70e7a1d0c39087930eba0ce486f855903c619ec18a8232a4034a0c3c99200874f129c1d3517d8c5e507a853c4fd23ae0e8c888917d0a5e0f9c2708609214e51eaa3ec1cf046951ee80b9192a8f306f4867547789d614b2a3ac01d002e01a2a37d46f266d51ce0268354a8e347549a48013009e01442fc815b26b2091413d546f83c64a52a36c4d30a9b13ec2a65335832a4cd2a35c5350ab5116e212845aa89708146ec8699289551a6039818f831e0eaaa33d46507551b1e0178073064a407c354869d0e4201ec19c8337098e13142aa86ff17362e7c1d9845108660f2407f86c70e9d519639d873f28c73eac34b9270a8c31a543549270a8bf167c8be944d1e2d486e01f921aa8bb0eac9078092a8b70de422d46df805e398464686df20e951661b589948d1b14d40178073064a0eac346873d0e761cfc324869d0e421bfc393869721e60ce419b84510986131c1d990b70db636948ea8d9ea2fb0dac8be544f898643a2793c02f20ea2fcc5fb944f1e4d515e0e78960a19741d48659188986341d4351869b0f123eac618855ea8ab513c83a516b898645aaa27c03f0d361a7c7d58697011e0244a27805899cb14d49288ce4a28f451c07950fd8c2643f2a29c3c124c7498c1d5534586de4d12a28c03f0a6a4cda7b6c03f247d1a3634683aa986314cc87c901e985b00fc34f86970d363eac6168c311eda023c80f944f81660bf40f6879ea89b00bc36f544b9b9e3f3e1d184fd1f9d1e4634e87210f2140761e9901ca89303f4862c62f2189430e2f785f10af940360d9900d2185511e0ce9062a75b12949d64433885610caa22c3771f6143361ae90cc828b0c6c0a253a589560c6c0a1442f8a7a10bc37e52b1887e03ca8d3c69d0e7a4dda804c5e109d51ba637492f68e4b478c7ca469980e60c94020924d0756402426386990aaa1cf439d873f274a4c0c37f87270d2e0ecc36d46998e3e1c943938699279a43348d392b08db74cac9e692b1051a05ac0c183c90e9a1b6aa21c4b31eed51062a781aca87f0a4c13d543d89861a1aa19d2a725ed4526017924d0756130c39e914902bd496e123824920f13ec60198fb0a01300b4038873d0e761cfc39087270d2e4c148048338a1b317ec2fb84968f0350cc1d6468da4b64362067c78d0f021a3406746bb8d76033aa1dc041201150e63bb84caa86f429c80b5009805a4cb4932834d256202d480447038a761c0aa1ac54b222550ce2538c66a86317d420f542fa8360ce2213c3250e4e109c37e542d8a6a1bfa7dfc3c507863efa97dc3070cc106661b581988cff12c433f4feb8f1a05ac0668feaa28b0104016873d0e761cfc39087270d2e4c1419c92fb228a016aa0cc4c3283150ae8488e8c9d17424474554298e0a) (ReplayFast.packedGroup 6 0x3eac95484b316b11606135826f01b604840888249048e06f486781ab03622d540f183890a660e3c04986af1f561e4c39d8581075a4ddc322849f09322d3aa50d4a117154ed67d586bd0f752ca6086824704962c74594811901e611145a751f984d609bc123824b01d647e49da54a5a3220434a515495a322023ca4a8b12a947091c1258bbf211a3112a50c249048e070493a549f83764f12a4ec1e320f1470e124824523854f160ca93c4a937127c9294ff7a9123fdc096549986e22ddaa4bc4b708314426124824b06564422a47c105291d5256086908ca9270134a1e54918ba218ca12bc2570549523e21f93b4a91b13648af548b975a3c627d3cfa7236d4fee07c93fa80130024006928aa9130d84096413f8d9204faa43d245244545861c983d122c246eaa42d37719e545868b092c2a90711c41f884729f1317a42e04f879f1212947c3547f8c923622a3bc1bd26650f2e1f383caa8a300aca285471805647faa35d40b0e7551a61ad812ca8cf0e1c2395465889e507a5efc19717bd0dee218837b279d0f2e05683caa8c30d64868522d871212d41f2922ca8bf129c33c545d89c64c02a2bc04106b61cf439d873f0e421c9c34b8339279a016c26184ed02f614a297cc35b27dd458626192f8a24b465c8b09124a8ab0dc4295545186be47fa8cbc39506e2465a272c39d09c9513621580f92189512e317946aa87f06f48515333887e041c999543d865200d482f51a781ee469c03d53e789660eb2034c03506e646d403453c98f0e46da5d8c3810c8a124a5d7cbb1175e09ea9e2c03317bd4e561bc8486a6bf12bc2508d3c8ac700bc34e872100f60ce419b80f50ac54d0e7fc82e292eb25d493752ef81fa39da930c63926bd16de2fa85f90b5e16dca3b4f8f895e3e3a7c1c4b11f05455671180f71c1d451607e8e6ca05f06f40d64f6da4e601f264ccc9901fa03dc6524bd7a3f203c21e5c3cb077d297e0fb93428f7704443dd93088d0f0ce419b856389860f042b141b983722f5c7b69145005e1a1c03e869f0e460ce4261869b0e4e06842d093ef1cda38941bb852b1cea13b425892811cc2070452f4687836a06842d086871cda389407e927d205e1a6c35084c30e4e1d8c2b683770c5214ac9d684ed1cde4a049774687a25a00bc34384c306721c8c39f83a922aa25dc2598e7ca2ab096c7134687836a16840178e1d12ee39f425983a922aa1cf434e868700f508e60e982389edb2f5c2d091451b42365c6d18f6d095e06d48244f6d9b42365c6d184af01fa49f47b6902ea28b32cc5eb4ce5a4ae05d413d41b9a28a323493081b917ae01e404c8ce4a4c336848a2c1b927dd432e1f290528d0f03d49358e12847316840cb84dd04724f8a0dcd14503722f5a12dc4ad1c5d06e665981b9191a39b401f8b9f036a1684046825b005e432a12dc02f01ea03ec708926724d604348aa8687011d06e62d081b9191e096c39e83a904bb12b464b425b836a00bc19280730d3a1c8403d926106720cdc07a84511902130c37f853324d615ba0dcc08d025a08141d5802f0e7e519434b825b04ba06e494b514598d245146d05339a762367a8a2cbd71966368c0da85a1005e4514964873d0d3a1c8403d9261067203d46ca84c324d64552213c427259145162568daa884f00bc039873d0e761cfc3908697228a0ce419b842722cf174c1e1870297af4ce4096802f1c5639c44bb8e79272a1cf45eb9166a72b0ea42598e8697af06d4096802f0e7a1cec34e8fab00f603d407b8e17087e41ac5eb9333855e4cca9b0cfab25554ce60968da694bf478c1b684b714bd4cc62d091f299cb070401790750d3e1a5c34d8fab0b4233927ffc28d007e407c04781691ffd4a969f88ce924f7129c677521b838215c28fbc38f08e53ffe05982fd1ffd26461b583e9132147ce2619154a37304449844f9389663e4a8d2c36f06a145769e48338a19701ec34e9460a09f12cc6775047825e04e490d4f6d89861a8434e856d0ec61cf431493c49e4f48a422390269bef16848dc4df58c820e642b94ce5a52e47cc80f4cb38b4215149f34c99993232d2651c5a1226d31d60f1817b046930c67d5901e97e710c408d927a961319042b14b05823247ba0fdc1fb161104b65f9812d160a50f499a4c2d8bf217d42974bf39c6e2c149f74bdf848a09240ad4bd983ee0c841194b05960a2f645ef8bf297ef0f041df4bdf825a00bc99a84c3067240bc38f80f701fa3eac9ca8e1117be39b25f9c12d005e4cd426183390e461cfc1d58da097b32c145ec8e2497bf4a545eb906a97b300bc096933509861c025ebc10d03c6024a584c1fd04f52c1670e8d9916121a645828e36961338dc0da8b0501ea03dc704843f20d60abc08680f1004206ac0f1945c960b00bc953807a9337167c0fc823692ef415c4bad04724f9252692a8dce924b041c9b0479f99061cb607e8c8e8e333ea464046df815a170236dc2af214606ac1c793308d3303f471c468d848a50fa343c68d0d5115567e78e34874f01f434e873d0d363eac865905d02660ea2096c02f00f201cc1928099025a155434c8c7519662c245828cc319ca0e9c343903700fa131c26286a30d361e247d587270db6336402391ef24f21bf48c883b125da1d4c3ba860f0abd1b6e2aa869918ea00bc03c8099025a330c38c83a7832e32cc0da82370466)) (q (ReplayFast.packedGroup 6 0x447c03583f50a1651caa59d385241e4642a58d191241e4dda933c03506d201340364bd9837a2f6227fc1ff09fd470e0e592669df312bc77c41a9803e06a2223c03b23850ef617d83bc8797111c1e554af805e38ca958c54b25614f8e0e993e2a1cf02ec87352d38bda4b4a30dc38f0c3552b630f8390952f2a5c9c18ad8a957004c97854a5a94e1f3aa51c3fb093952860889495807e484c96450f183c643c2a49c0751f561bf40069190a1ef03ec08890f70d36488400080052345523e1b984e6a91b0da4026819d09c6419c882d3d326320df48825487809a3ec2a2bc37727bd50f61ba907aa11b1cf4846873aa7534d3c9d4873ca827133ca46540d80722ca2903c36509cd46261d5920723114f762a4910ea773078c84b43a780560e9a9aac71d00262ca290fc35f243d077e0ef856ea08b46dc82287cea6a7163c80b8620a5cb03d423052898a6a4a2226bc4d722614b5e1e6833ca56306f49ee4f1d836e3c7285ec1c3217949fe15e81b0a4ef50340af52758b160c4432e526d802a006c035525b803a005c0355245836e3caa8e7d1cf1cb548de18481b0a3f3358c0238d00a39f06dc780512fa6aa0242885c05b1ffe46223b2d12f01fa473c3b280010d4a48823b1c1c920a91d06250842508ba1d8c3a0931aa213191497150cf97f614cc8b050c1888a0cac9dc508f83c24ae2846c6bf1f561eea7fbc04d06a6142c0354c4b82124d4a623d2f10026471261ec103211130ee08891ee986b02cc98a92e4985719cc8074c27833e48ac0c34c198506067a604c5f10972504a602c541098130067d5910a97f70ca41c9923a97df3f1c90783ae877b1854152414581f601ea061c4b1028902be1de80c3015d2f7691b93cc978b00ec0cb91c2976f074c0cb84dd02b914be1b584fd0a5d2ebe1b083ab241e43fa594c39516512dfe1b884e69653136c1b3833e962f09b4135826104de2efc5d74b1583c6496a071cbb701c609241238b2903c62c5458e81eb20f22d5258ac0e3040a2e2c58a81c316c92c5659481e3177e038c124824703d62dfc0db907925ae2f742998383071e2c5c03e927f00022c545e24b1780e6092c351869d0f121cf42af83ab269e0eb43148c47093e11c423580f507a230ac8698361187a2c5c3d18c0896ff0924123907918952ca65948b7e96bb1cf439d869d1f563e8a596d23f000247fa594c0e3040a2e2c0da8b2916ba2cb47d180930d461a74375873d042204d41d64b2d8d521abc7d5869d0dd61cec03f821102760eb2594cbb7165a2c7459490cf01252ca658e811116512fa62c6852e97bf00b4a2b4bc3872a136c2b54bbf83962eee124824724e92ee60e48b8a976f0724071820517152e960e28b8a972f021c1c190be971709b41358249048e06ac0d8854b04052bee124824724ed2bce04f90c081c72e2c5bf94a101c62d722c0c1d1006e2f7a071c58115e6044407b911b01c62bec57681b50492091c9e28bef009a06aca1e81e317d2024c586cfad24bd2bee2c08af30222038c0da826b04de036c0908079068a011c8c68b79000a00a48d18afb278a2fa48198bfa95f709b4137809900a62c3241dc73d24da1cea071c26b04de2bcc06d81210b0203dc088807f0d361a747d586bd0f7a1cf404791ef0f76002c071842315f620ec1d481b9093e2e5c60c90e3184d2e5ea499033186920ee2c08af301ee01fc57d81110d363eac047803d23de1ef4135826f01b6048441d803306b22fbc3b88c0090770924125883b161a08a44228026961b1f5482f483b9076417a57dcaf30222160407b869b1f56023c01e91ef0f7a446c58191d516252bce2c08b0d008e2bec5cb8af300560d7c1d34af3962a2bca5cbc581161a2bec0238b15172d2de61ad81b8962b47e407a807f0d361a747d5873d1876023a57dcb0d068a16040da86d715f62c549e28c0495f706d457d93c517092bee136826b04c209242dc826f048e092c0298ff715f62bfc0d5803b0652495a36bc02b06be1b5a586c58116f22c345e18af3177652245dc8365176e4344a438bbe961b2de42c0826b04de47e407a8ba50d361a747d5873d211e2c0c884803d161a47540944b0da11a4d3c5865109848e092ca4a508f807e446c61dd191021a42349a794a2974b03d48798aec96f316045bc869b172e47e407a807b00fe00a40da9109278a2fba5cbd49f176d2de65d28b9718762de4846c24704964ac261dc26b04de478c0944ba59f56091c1258ba5011e4644086908d18752e967d58581174a4236135824904de091c1258b7923c604a4079838f037a06c25d2c001211e2d4607e924500f52c8e39e934e8b0316045918b51174a00c488494a5291e011c5f74c3b9776423461d548f9f56023c08694a5291e2edaa52c1d12789523e123824b01e60e048df508f986a011ca5291ee974b2d445d2908f007e2bb2847cfab0492091c125808f012204340f1908f01e52e962c08b2316a23eac124824715e600fc04881e303aa06aa5a8cb5117494ed6136826b04c209bc5d74b5196461604a478b7896970e6c8df45818b0252ac5a88b4b01f210ac9da875f218a2d62a55c26b04de036c09081110492092ca55809700621f54013803d011e3eac5d2c73b269e2e92a55cba515da52a6088905d294f3eac5d9c73b269d16062c08249048e09145d9810903aa0b8410f81aaa19f) (ReplayFast.packedGroup 6 0x1164308828f0cca4e0212bd4f114ee095c150853104620aa235cce5701fa3882154c0790139095e14b80d905a20b3c16682a90d72095c24f94f101de0c54064931929f61c4a49bc0fd1c3e06dc7154713a95e1c4c07e8e1c8e27250c49e893700f6156435090af1db11ae64b7892d08b2258a154c25714ee194c16782b905a2253449e89b7133e25f44dc85c50c220fec35c89a705521c2c38992d4929b0a5c16882b9059a53c453b825712a2194c077894d132e26844e183330ab24afa4a6c5c7052e0b4415c82cd29e229dc12b895100f2194c077929b036e15644c189a3137e25342d5822d0c060a3c4ae494d929a126c79d495192da25844b4896f12c6171c1998a490cca25c44b583fb2016259411683b112ae0f1c147874726b9095e53b82cd059e0ae4168825713a225b44b4896f12ce19c44a88ad284af0b3c168897b04ad25469bf8574929b274c7834257a9e2194c07792a104ae0d0454c8f0f266a538212bc2b90ca64a8412b8a77059e0b4414b801501d6539c74d8951129a3d8a95fcf5f06820cec00b933e84af4a8453b865301de0ae41688297060a095ca738f5e84af095c2ac89c3134626fc2e385ab229a0a3c191822d12b916ae3d787a90eee1d1c26685ab078d095e4d589b7133e25f412b89b8a54329dca7882b905a24b044c1929b0ab226dc4cf897d04af19c42e286110c661efc3dc87ab0e0e095c95f529b8ca603bc73c52458c220a9c94d863295333d7c0db8f3a94ef53842ef94f1052e09540198a7700c2418a53bc5df059a29a614b94fb04a929264b7896d15a617343df87ab0bfd291654c84551525279602a80d893a327944e892a114ed274622c845714d1269652289a508ae114c4e84a45948a292422a89da93a749146a649a5934a274a950c45514dd2b4e4b7895f12da171431949998716009a4c1c9a313720ccc4cc47c9944e19945124653859a194c208841305720b44167840723ee53843e489830a591f2614b81a10f9126761819256930705dc0d747c98f920c8a494c03125711f2618181ae8ca70b3c168846f15c60b3c16882b907fe11c4318c38321790ffe1c790bc81df0b3416782d126ce03bc5848399080e11c2077c2cf059a538424c80ef07fd1266018905881df0a5c16882b9059e0b344c1936701de0c1434685af16fa09521ffd4a3048a0a5c16882b9059e0b344c18ae126ce4bf424c83ff133a24a45698943126624f449689451276184417c85cd0cce18c43e48652933b0b44166856d04620a5c4ce43ff85a20b344c18ae1059e5384a5183fe89330c14950849302490ffe2b682970b4244f41918305093202741bb8e1329f62b8c4bd83fea9470b44166898315c24d9c97e94a3060a4512a7dc19d189342dc7d8494b8bea17ec4a58bc1189225344a854e1852e0362a51c29705a20b342b685a1064526764ce8322a28b528c25b499d860640924c1c2d1059a53ec2b682b9044253424c0d1451c4925ee4ce94e092a739f407d8d24929b25344a980dd127619c44a14953930619c44bd494d929a19c44a949519282260406e8950a9fb3bbc6c180f71d594ca61bf838d0ae5126697e895526521262a7dc29704e20c8a9f7c36127dd0a9e17c82a6a9f320b4013534d870a4d32a33c7ab271924e649c85c912814e3e1de87b90c65281e2e385d3140d278e4f589e313da27844f489cb0b9e19941de87a72721404e2e485cf142d3cf68098187851e05a40c3447d944611f45434ec7851e52e2501c20729dd277e4ef8a03140e283450b89f513d20ccc2ac82071e79277e2ff828f0f5e1ea436c876d030e05a44f889ef13ee4e3c4ef4d7d804206ca5cbc4a509423b1a569c93b125211f44a24abf86fa519a521ca4308aa115c5624a43957e116456949b380c214b21ffcd831b12359c6be894b094e0ffc96049a9806e2e5a4cec0f5133a26ca4d2ca4308b229224aac37d070212624a5c9a51352255423c894a935311ec23e89a8a9ef0c140924175860605d434654f59426199450a54f386fe0e2c23654f1852e0ddc06c54ef82d219ea8fbc38323ed120624092ec934b26d44d28481129953b60dd9094a9d70c14a744ae18bee0c1c34646018cd619c45704181851e18040c04177860617e40bb868ca9d32f5c09054e7a0a20362568cadf15ba199c5684bd797ae03aaa72c38d004a06caa71c45908ae23624cec45908ae2672a70c9b31276114c49c49b39286268c22a89b2a9bf0a3c7dc49e593ca27ac22989e2a3231c247f746e18e121b8209fc1110f7a04fa363c02b0d8d125603a8fab0dfa023c2118494a2d300bc8b49190a9bb405c91e5115802e4452a53c111294e023aa6dc11923c9107e064841ea0db3eac34b8fff20d953660fc90ba972f07145cb54d78c3e196a0b7c16f040553562f58162824f12d421c83e90ee2438c971804f024d534e8018313024604a431080c101e153462a281aea99f02ec2478124a99b423482b54cb80e6434aa64d1ef241e494a8acc53f074a4562a61c0f72985531e01791a6a98b4a2c95454c38f7a1a6c96843bd8e0e0ef2a60c03927ba0e5c1d291f0a7934f241d6521f8082487a1e9c3d3237552fe1c091f0a97b008407954bb80de01ac02591b4a3e30ca48f8910ea7bb0e0c9ee52e7828a03ec97354b982d2081c0c154b7860a04a215bc2b7201952d60268369006a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c74009836722220e0c2a4833d067e0ee4870432186c200b401f83ab247e4624997873b02d20a347d594b9011e1b4c0c0c2fd016640020bbc3612311056625684b11da5017602e94e081df0e0c2a7910e81d74ef4301405f9d962e5c764405d830205dc16682b90bfe0b3c16681770106017407781590c62017c15c82d1048a03ac5eb801b288903ae150846f081652ec06cc0d91649017614b817701de0564318805f059a0b3c15c82d1048a01741fa840b030201ac93694eb009603ac57084970c2a0c844a594ba8c2b0c8c2ffc3032129060614b818102ed16ae196832906fe11c41ec418185720b342ff405d852e05dc16682b90bfe01720a9c15902a617a412291ad267a26641ff405d82ee03bc0ac863100be0174122818106060ddc20b85fb29750606318805500be017416682cf05a224bc49589431272250449d892d040e05a4338818087ff189c84e4177852e3fe4077405f81de055c02f40d996f603dc5c0405f8b560a5c15c80ef1ff20ffc14b82cf059a0fec0778ff902b203640bb805f05420ae420880f124da17fe24090948b570ae4167829701de3fe420382d123ee42f214ac5a109d505de23e80972572022c1918177096d017e02f8295059e017414b848112810a56167829700be0aa44eb82d1059e0a5c02f82a914260b44167805d080e0a5c181832305520ae414a81f515c10a562d594f5272227ec3d48a1505f6464202fc2cf00be273416882cf13ee0ae44f7861100ba27d42e282970e261e9c3838295040a0c8c17682a4852b0b3c02e89f505a227dc2e282970ca60b4416789f702ce05ac57089f313f217e4332868d0642394202fc295080e017416682cf05720b4414b805e8b57404c2e28a0880bf017c495894312722504319893280bf16ac19182ed060e017c10389d913b6273c4ee876d0bfd017e30a8e510eda285c4fe89d91fe205a438686e303e615dc04f809d0b46017c82c476d8eda276c33289dc8edb1db44ff8a091432404c4a687128edb17143328a010c671c4c9de8ff08c2b28444eb94f5040e39422d5c2310b5518063d387128b57284450989d70c021c4c3d387071fe227ea14ac05d059a0b3c15c82d1052e0a5449685ab0462279a2d5c9cb13c227ac4f48323060e27b433283bd0b551206181821f06450aa6181822106450a56203805d059a0ae41688297052a2a0451b8a8514de29644b785c904620c8c80583051512289430a87aa852b01741668633052a29fc15483fb14e50aa602e82cd052e0ae452b86110eda120418282a9064512065438a23054e1c2c3aa84808edb402c154c23112d90a5631982cd05720a5c14a8a55145e0aa452d900b0462257a154c6650c1a1f2214ac6330b9e116416682b9052e18441548a3512a228e4332876d24921ee438387c505292546805823112ad0aa630885cf05521eae153870b0f561c4e147860285530b3414b871305522542389c2cd052e0c1c3898323144208c44a349519506289c1828323046225c23e4c7c9249118ce203805d059a0ae45188a6d14a20a3c308895114e21994319895d174603e4717495da8ce1c2a4a8c40705720b34528823f00ba29b42f68ae107f61c4c0b38a67143e0be415380b70d0518ce20382b9059a294402e8a6d0b8a18cc3e4d4670f7d1db6517924514351c4e24794b68ca7279480a463182ae03ba300c5c90b8a2b1a2ffc3bd0f4e17142ff45af85ee0a922d5c7a727190a565d1829501b611dca7b405d81de0b3416782b9052e3fe40ac805d0c62022a0bac7cf1c59017607782971ff2055c20a80d902ea017404e85f50642087c34685091fbd161e35c8d168543384c2c38d1c82eb05640ab85f5059a0ae40358175212903be14b80d9059a03bc15085eb081629a2041c03701050a860778ae3052e0a8406c805f20c5095e71080f91c1905de1c0837d060a0c1c24e40ef859e0b340bb829701b211f432982571a3a53c414b817701b20b3c166847d29ce03bc12b82d10b56260c68b45ab8c5e34922c3cd1101f2343a077c17704ae03bc16682cf052e0364690847d8062020a0bbc177052e036402e805f0542095c0778d21059a0b3c045838306fe0ae483181af0362095401085af133905de14b80d900be0a840bb85df20c609520bbc29701b2017c02a94e70542095ca78865301de0b3416782b905a214b429881770462402c2c3847d0f9216ac52189a50ab218042e38a031489180656d8455159116ae2d589510c022b445618aa715be173c9c746018b8a1c4c5238a3d0c0217fc9bf86328e27171414786030f521db43898a95151618043194951958a2b745258a9b0b921c4a2d5c5590b562aec5268a9d1592081c1998f3a8b57171c2d5898d147e293c2ff894d877a1e9a2d5c5c7051e280c3018a93151e0ccc2d547c98f92281c2ac8a0b142e28644ed866b13bd1f264ea8a0d141e27c42e2871382d2081c80a447d859a0b3c15c82d113a23474191830513a2402c045895513c61c4c3e48a6114da29d423e83331eb91f262e387c90bfe180c147898d0cca28e22c3c2312016017c19185a3060a161c04e91450702022a3e4c7a90eda171c3e48a6f14a229c433286328f93171c3e48a630666395a3e4c7a90eda1e9c383894d0cca18ac1918a5b060a0a9c3e4494d8c6649243068a5a8e2729ec5358a5314f228cc53e82a98b9e) (ReplayFast.packedGroup 6 0x17c43c681e91f561c9c34b943b0f06047482e4a33a7723eca518c1810da6060a517d26108e527361c6837f03ae2732133c267207127de02691a487af0e4c1e892ca879f10e419483d7079e27da515c545055e072ca5e81b0944f00940d84a25804603b416380f294470abc0e59268943f4d843e74a1b93321cf250cd0291cad0efe009801507ce0efc1c38350942f40745ca44178bea105a502c4d5072a0cfa374cd7d01e118c60db863103d6000437449c786ce44423ccd043210e12b4317945b220d125e14d822d201509460a581c304a102a64448673110d012602480a888f702cc1799000849b0a348a640bf853e093405f8a910606085419140bf849a02fc4e3829f142e29041468ab90a2a14341138ab5156e0c8c15d82cd060a2a8c54f8a2b047e4e5c4fc86ee849b285c126421986060864191424d853e299405f89c714820a3455c85150552143455a8a91156e52e412684b90daa2af43b385cd0ab2132a237c5d108de067a126c28d05a22a7c126846fa45652e2097c2830ba21e6205fc4131566286454f82cf00ba281405d80bf1456125c557847b025e103455682d108aa11bc7774a19942e29041408413156610342008aad155e175c0cf86f70e9a486496a8a0508a60b5c55e4a178a422ae250ac2ef1fdd284e802935c942310e42384a0fa54e01fa506c5f304be1d641f14a0b85224532504c283270d281e9c5819e94030724118809c93ff008483c49fd8396168a4fcc5f113f127ee02b893a93f305b40c049f7a39a42b24fac2f102d20a1c8cf49f3895a277a4f8c53f0b36163a4f7c0c9274927b687f81eb239513fe27f93c293d705547f049e98bf650c230ac4ad0c2a445a4f3d37b2635279601792f693c72b5456b86731551278625389dfa4e64bda4eecfab0a6a1bf40068fc693b7078c4ecc1c320fd275e2a281cb0d8113062fd85f9069d10f6870930086770e4c21d843d21c20cec1eb8387071e428427d84c1003a0d4a4eac73d036a158a4e9c26704c604a226ac4d522b1274693f808a939f0c0c0d949cd937215c24e5c2c30361270e1ec84e129a926e631b863d213926de212862f2305269e1af9056934b040c0ea9054934712ac5f949a1805e1904360856b036a45aa4cfc1690416060a2c1c64921be160c1bc84ed09060f6ca39499d811e483c82b499b824e47541d081a89333421c37f923108bd26360d081bf1335260e0db91b70f0a1e2c7d586a51f8e000497b497d890e078c3228594928b01341b7806c928747fc99581b502f641824a0c361253924f62a2839d072103a608d92c7086203a2129c03b09d2094a49ac4e306e2126a498d0b5075924ae39f949a8e3706b40d78151056244c2125c1b7049638aa280c54f056242f2125c24b09ba3872125ce1d036a14042a28079040a3f840a58b7d263e384c085871b02ba058c019892b057e092c03c8205014224fa125c0791fce14840508931128a24d41258940925715b4175829b05511c6e03c81b5036e140498f810b16fa0ac42a28fe10612384c10282c5057215b489680a1127a250c49a85cd041a24ac2cd85210cba25044a2828b0e3525ee2a28b7d073a45ec26e82cb0ae505ce0b9820289af3e7c26b8b7692e300b487592968a070144281835292df078c4b6c1cd273d1136226928892d30ce426181cd2265259e1ba90d092cb065ca0b469380821a4c02d4963a4a23bea4b0c6370b81257e03a86fc8d6f00dc042431f8516172409886b7242d04ee09d84571fb20c7a4aec5c907621dd24abc30f22392546187940281a702d4069494d8bbe0a6412a494b816a0ec41f0900701a124ee2ea8c269273535c80c8570926706849a2492d821245da3e5c01501d91f261ae81b88e7314d439c476d81c62e722c0d1c50026475a124c371132906ae12481ab036a2e2a124c24901c62fd2124c1ab036a092412293c50b4216045e28197276a056c0ae80130a2e141c3b680e3160d1db607181b50492091c5a18c1d025a0d740d8876d185d092e336900e8357038c0d5824b293e2fd20d5c0e304961f245b68b07168606f412482470356078c3d6c7ad20e91f26071824b0b022fd23e2c4a526f91ee67d390748f5705ac61347378ace199446046ed86c24cba004c5350f0a1cdc861878b0dda3eac0f587b71f8e024c108936b05ea002423f93790c261f2a3b6c38906a51a3625c86538efa1d9c266424b84962c5c2a885a28c670204050463183d644ba2ffc7fb0b7319b43fb424b8b3e166c3188bb90495111e25383ad205a1212125d3b504962d0c5838b6d20ea00fc34d8fab088d092e1258b59163a2b9401f84471f561cec1d684a7169e01c49d88b3a888f092412385b88497092c7288afd0c6641d401593ef23fe1a7460783590e7a1c7488883ad00260fa425684a7238a3112125c249048e111c1259075255a1a6c34e8fab0e7a01c45b485b9a93a0242125c26d04de014c1358261049216e4123824b16064be457f854b20f20ca40f192570bfe00a497b44478492091c83c81e3088e2ba458c8b2d16ba0eb41ac84a722220fa45894447a0ea4fbc351869b0dd63eac107817b203e2d9c2238b648c673044a288afc8c632e14019819d049209140e1815a8c2b1e1c1d645ff8d361a747d5873d1f660eb45ba8b67095a129c5b78bfb16e112462488313018e197c2de83ee8a93)) (q (ReplayFast.packedGroup 6 0x207416982bb01e22804548481d95360aa4134825914f229fc0d58061150a21c440e88730cca4d2c43a481d865e0ca419682d724c2161c40e4a9d857606ca54dca7f0716008c54c82d3057603c404e8a9094f30e34012829f055229e411381ac94f30a7c154838d004a29e41914a8586520e340128019150a42f415c935a95330e349dd4a958b1606ca549c835106619c44154a9186521bc43e94a8f891e400a545c3290de12a168e78d4694ff089c1c68025044206b253dc481035929de030838d004a06b40d884810b160afc14f8a5094e3286468b4a5194a229c4480866511fd29c633586711241294648e891f0cce23f22c4c6f110610a462f183d884b3072c194829102f638cc01280192255062e197832b0b123e720c2c18b04b2061242bc8b110ae146c52b4a4590ae295c28d88ce90af145c28a8a62907312cc7b6481b948a234a3e0c7c1124219bc47f47c18cea19a4480473794fe247433b88fe8ad717d4264c551162e26e2148c56b052217d41948b8f13710a46148856b14f60184197832b09921cdc7f3858d0622149c91e8477122a0a2c33b88fb1f5e122c42288eb016e3ee420188de8e6f1324148856b14f61544030832f06561cdc0d5859b1f3a1f04430890f0a4623444dc8329065617ec60d834711d91f06145866d1216244c2e384b925991cde1c6837f0ade2a2c48a44c9852215ac030856514a215ac2b484d9071a0cbc012832d1fe606c2148c56b14f61f04030838d06fe0cb4428873710360a442fb8fe70c3215bc5dd9026852322fc2a888c3117a19ac2b285230a2222dc45c88b11176171c25c84c90ee61d9c3bd87a90b8e180c12c82912622201c1a383fb11691cde3e0856b0ace22f22b5ca7b0f8215440308839150a15ac52b859b0a32148c2888a6314ca215c45f87371172230454393830b9a12e4338883d08ee132445b877309163fa445a8347016e0f8a42bc061107215ac54288571516217648f86691239215e41c80610f8215ac52b8519035617dc538483994f61f042a88061065e0cac428886314d629dc33a858d10be216442e859b0a3e145495e938310a6216c41c84770916173425c885709920d1c05b87731fd20f8a39bc8bf11861cdc45e4a8b8ce619b4490856712352a260308a7f0ce619a495e891e950f018446088bf0cca19c446192bd116d15ae1c6837f0a4214742b547c18f822a0c0e58a85871a0dfc2b8851926512a0e1c68025149f0afc427c2d50361206e1c6837f0a4214742b747c18652009400c87c110be06ac2b3856502be2fb44dc47c1949e0184431885f0b361f0443086650ce2219442c83070cba4af43118839109e402c149884d25462ea23e0c85f10c615441c6837f0a1a145442e857310b612e42e684c90eee1f0416982bb1036213c308863508ae116442c840510a92a0642f829b117929fe339867511f929f64098673100d29ee1c68025039606b253cc301036529de431866910c929d62fb8619213929ce13f938694e30e341bf89b9039615ca537c38d070a29b624b829b0552166243cc8d111a6199446a40a9815221e2535ca6710c529a628e815a94cb29944884a6790a219cc4304a65921e19cc45d4a639162234433988d2949f01842d08a4f177e2732527c38d06fe075c2b885f50bee293c530c91b122a19b445e4a4f857e293a52dc2250fe905660ac8f5909663b5252cc38b06fe1034209846a94af245c48a8673117929561948a5519a1294e52988fa94ab0ca41958f5906be3d3a529c9170ce22452528c91b0cda2452527c38d004a07040d84a4b923619a448b4a4580ae2052517c119231501861958e6b1c5e018469283291cbe39d44ba835b005e01cc071838b06fe0cbc196926321a60f0407a8e7d176a28ba3dfc29b04311bce13f94910f7e1bcc0cf4a2587162892417c82f068e20a20b8c1710a0901860308e7494870b2c0d84a3d9396056a4b7d1b3116501860308e5106fe39047e9809712de0ca41958b83187a28f4a3d8e7d1c3653346d54a3d99ae37ac7b194a91d41289e1c68a2692df37241958ee7008e28f40308e51071a00940df81ad00c7078c91f40618656081403180611dce28f44b785a31b2e011c91f93571d8125be19480611dba0cac773802527321cec7d58dc9008e25bc04840618652397c19580611be20dfc52190891e4101860318a45040a168c2bb835b071a0dfc012801900c2292c4e88a01149b0dfc00c808705a60212030c06306b60dfc00c8061010e02143f282df05b2147c3fc87dd18561fda030c20506b6027c5268a4f10a606740308809026204f4a648dda949f4e6439d8fab06b6082c1068fb310d2076c6ed4a4d840a0ddc04f4a4b9162145c291850f0a3e22e442888bb117e4e4c3c64a4580320cac8479179020639ac9cc8e7d1c3642346d54063871a0cac52280631dce365c023923f27723b02031ca45119e08141c680250fea027c032806310be2044524808110de083493f88bc94930dfc00c8023011620c40958137108a22f415d826729d529161948a3d148a37ac523810902063d8c51f8ea0948f0dfc00c9350948b28f41bf801906560d6c6f89351148704240818f771d5228fe846934e947b0ca41958ee706b63b7251cd1630e7528de0f19320946b00b4997811d82fa05fc0168941066e0ce402380710d122f7491f873b0e7e) (ReplayFast.packedGroup 6 0x28f47314a9181ea096403086750032007c54888cf1192148454ac41300d92a4603086750032007c539806d08262a2e0aa806110ba236428a8a7d866623ca539c1550a3a1484538c9050666237a175ca5901ea096419582eb29c6116407d88df11ca143428f874f07f223744628e0f068e235a175c0f511fa0c540aa832b1cc60bac0da92f91cd9296607a88fd0bea0e341bf8385048a177c414909d14ab0acc1504a3d86ba323a410c329065a17562f583d88b1303d403087370c661d3c1c5837f065e0cb423985eb1fe622ac25a8407102604dc70380dd0246211a1e3c40714f9096620285aa82ab09641e3815501ea23f4410858905ca0abc2ea49eb8f82230c4608667116d272e4f588bc904309642fa82450bbe42740aa80f5071a0dfc1c282b3104123f61c5837f08e21014239485d922e19d447d4829a1122532410c25902aa03d41bf894d21122a2a3d5ca3d218d09660aa80f50b1201841c68025078e295c3d588bf1182199433888c3116e1d3c12c862324ea06b40e48a8a84b3055407a85890f5601841e388c1117e19c445b866511861d3c12c832914ae396c317862b071a0094410883d152a2a1a410c89f01ea0e2c1bf832901ba0a9c74d870f08e61b1407f812b103b101c40347ab82aa03d41bf801926a2055407a8061078e1cdc319874f15151d9e1c6802515291d3e1c5802301e22a3c076463390ba19cc3368920899b17dc30c81ab21390f1e1e3815501ea0dfc1948019099a055407a838b004649722eac32901ea0dfc00c84cda6a229c21e3c32f06520cb45c9881c877b0e3401282db036105562c48061065e0cb41de882102aa2a7c1e389cb099a119c51e85f70baa23f45488a548bab01842c483bd1042055454f83c7139613342338a3d0bee0cbc1968677152223ea266c0250032295c39b8465099a29ac0b0930f050e141c532816b0baa19cc127889a8bab295c44c88e1123a173c61380550fee08a431944cd94ae14642888a65099a1de43b3868f0f52175444c8a73123917563398ba9113513362ea867311c6242425c85c909991756483891d0b9a20a21e3c3c702aa01841de874f153e272c5348a9b10421624012801924ee142452c8ab3148a204444b885f121a015c14485d10f550f1e54f83bd156614740aa8061077a1d3c54f89cb14d22a6c33a88210896225c47d89050baa0f1a534c025003229a40b149cb877a0e3401289ca954f088c0d64a6791f6295633b8914947b28f4480866d11f928f633b866f123d27ae48d866f11f51d3e2fa8821065e0ca4196881c878f0fe423288eb11be0ec41e3874f0d1e491c209881090cf21c441a87f68eef404444d4155953e28f41de81550b1222e412c83291cb6219c44685d50eee2acc45f486785ba0b64460855910cd1dde45c8025003222340b08fcd0a221bd445d8777105105561de858913d60b7c16c81551182223442885d10502067c80287a9147a2acc38988be93d70ef42c4838d14aa27ac16190bc93d72304030838d004a00640ad851d117e295c33288c3155a27aa52ac38d059642f2410c3bd10420e342c48a55154e230252ac32900c20964557806104b22adc19486290b120cbc0128019065a0cac55c88bf14ae17b433285c50ce2396c46188b70c5e295493b8a6710ae1384283828f1fe622ec44f816b068e22d424883fb107a30d44034a558a46067452a88b0957328f4559c025003214542909276947b162445e49cb85b2272a410c3bd104228f40e18ab2956f0ca41958f530c5e3d3a55ac34707f223a251eca3d156709640308329155f396c3178f0e947b0e340128019147a0e340128019155e14744e58162955f018433986290b120e340128a57155e2172410c38d10420ef4553c2df14870094521482190420ef4030891d0cda24842c48a57071a00945538aaf835a2ab61c6802524ea188c0d84aa780c2162452b87f9106b0204114809c90430ef4410883515362a7a551c5dd07b12a7e1948e32950b0cbc1948a849537273c012801905b22a6c0b048359042009400c8835139e057c54dc521122d273e28a8916906b0ef412c832f0652273c41a8a858bb613aa4e7c38d004a272a41ac82112120e34012889b0baa3e6c37a8777122e06b40c58911105312e42664821877a09641c680250bb2190c30e82df03612066197832909d6147498743bd877a207c40c88330bea09142ef909d0a0225321dec81910662a142c4882304b20ca4196827f105220d42ec83d90c86493c413861d106e175c0cf8821077a1bba414ca8504b2018419489ce90332a142c4882304b2018414586730cee19b441a882b106e493c7d785e31032209c25b8477091641f44144a858b12208c030832f065a2a1454d88330cda20dc41885f715212a6e2c48823150a0cbc19685f510622a460d59260950b01841c5837f08e220d42398673080a20ca53cc9151236199448b4a5b8cd624522d5c38b0bba16aa40ecb8f24c116261c6802514b606b440e8589043e1fd252dc589103a296a524c197261d27461128a7a939f395c3178e5a810b0dfc00c8085044a022a2c4c81d07160ca4011858905a60aec07889cf06460a7441886f1065220445248e20939f0e3401289ce8b130064012881d071a0dfc4e8838d065200940d882bd055e162240ec38d06fe009400c881d13a2072440ec38b0046))) (q (q (ReplayFast.packedGroup 6 0xcac0bd805702c201b466083470a1a2372282c8c9080a2312143c0610cce06ac13f864502aa0ccc464850d0a42233442983c7111e0a1c1fc88c6850f0a040aa83330b9a18341d882870d1e067a1e3c5f5071a0e2c2ef831da13a0ae43134287897217bc2d6823d047e223c15c88a084ff1914069815500c227ac20288bd116609c628a840f1172082619988b081a70554030831501a6191433489eb0c66292c20784050a2a04f6469810191c60ccc48440d38202248403080d3062a2474145813d1212171c104941103e10826080892100c2034c39b8315123a0a2c09e890904e2298c1fb88ef0b8e17b495e830d109222b4179823f016e1bec0308a570412148c5354271923a0554030833311c645343d387b30ef63fa40f892bd10920c34456827107e223ba138c5ed016e4c540b3c061065e0cac0b3850514ca05b41a380a907c611dc9c141f194ae15dc2c58585015229940b6902a827b09c4030831501a604044908a570a0e299439b891d051604f40f88a6b0412298c188858b24ea198495e862308ee122c42488ad11de0bcc11f8347016e2832138c061062a034c0808921123a07c453580a90516267c14586d30dba1c1c3d98603065e0cb42d285c31f4a3fcc456420994ae05ac0b48a65031602a20f8c0610a32295a09ec0d300c20c5428b8a5681a704044e7810102aa018448480d3027a2172069c1011212055406988ff027b103c4698333080a238a069c10112421434488890902aa0cbc19685210a3e218c469833311c610342ee88151fe604f4456816b0be20bbc11f840d102a0a2402b83f311de02d47fe80d283131774138410180c20cbc1958675020207c40c4820910561f0442e858d24ea145447a85b111e6148442c828702d6147c4648a8b081a203402b893b112609c614c8ab304a908260c4810103e20554202820904fe103c0c582f107f20c442c59275257a1984305862308ee104c290831d04e20bcc2ac885511ba202c46b83c711451566199885b1206203c47488a7078f0a1c0b580b5068e08fc506431d90a623144658809118e2284466828702d6173c05a85f3076208fc1778fba84ff08240aa8a71063908260308315065e0cb428e85db0a12104c28a8a4b11be217c408890d07f23fcc14385f102d623ac45483b1016a08fc177825f0eb20f841a38a44831304040f8806102aa08240c48405078e09fc525840f0a2a0bc213fc155071a0e141fc8a8f257a04bc3058413081e09fc28485150b2509fe2bb827f119e214c46288cb118e22842c285cf076208fc23dcc09119909fe538858507ba0ccc440885b1206203c474827f114d0f7643e885511ba202c46b88a304ff082c2f88057016a09fa1e3c40f0a4229cc46742f191aa242c19988e48313018433a832b0f82217443f849111ce1484030885d10b20a1c0b4820b0a1a145428f88f511e623245458347081a4c4440687830dba0622104c10103e2018433a820910ba21fc420852110b2082c030885d0f820cbc196850d0a3e23d446485f1151610342ee880d1fe602cc02b88a504ff08fc4fa4209820207c41788521020207c420282f104fe145420781550a1a0f1c46d88811086232c42d890307f20824143816911d202dc1d8834707c2104c3ab880f0db206221e3c5cd0ab20f1c19983dc878f214c43d83c711990f7643e885511ba0f1e104828702d212e491342f183e20184197832d14962214422840507f20bc446f88eb0be60f1c482851d0bb6217c2098ff3050e05a41058811115204c411f847b0e290f1e0aa8333063b103c467427f820207c40aa80250032007c011840f04fe209428a94f906661014413427f820207c4207831d0a4209fa18ec869106a1f9213fc40502aa09fc3f383330a2a1fba13fc40f02aa09fc11482eb8a2a1014436833310d509fe00c801f152a027a138c843066620fa0f8c0610ce60c544198a570c6607c4455862324ea219c1c68025273507c617580610ce60e3401282a30c2207c413f8899042f0b640d841f180c20f1c39b82a3062a18cc1388a5703e20c74438821713f90c761c68025036a06c20f8c3c7047e211c179831514ae0cbc19580a90fee20d443882090b5e1c2c38687090dc61c5c18e81f102ce05b42828a6483e31acc08a81f0878f211c1798633062a295c2bb85850b162994054816d0fee20d443882090b5e1b840f9421d843a16142c58a6502da02a210ec16700c2295c197832b0a0a29940b6816b015229ac188821d040509c60308a57065e0cac2f885f314ca23b42c28505091609c433042eb80c218cc39b831514ae19cc195831315122a3c24784912486162c45588ed14ca2b340548a8d047e05b417580610e6e18cc2478313017604a2175c813051202d4359870b1fe1096618994ce825f0c4c7d0410184b20bac03087370ce618b40808589113104060308737062a0f1c13f93870dee1b1403086730e6e18b422580f50c661d3c09b8101065612d41f8812f22aa38a41ee88ec8c5b20841f88899080e23b44098137016a04ba175c0f500c21cdc319874f07160dfc2398a470541096607a8025003223f412c8a5905d618b428d851f0a4a058446f84591c7118b652c80f511fa0964030831502aa2a4451e850d0a2a2a6c317862d08b2224446e88db04fe4e1c25c94390de92a6e9598d1c947b0cac46f88cf08b2) (ReplayFast.packedGroup 6 0x34c05480eb07160dfc458840908d60582075c0a901a622f420288b304e20552054c0d301fe22342e8823d024a230c030832d0656295c45f8671050a22dc09780eb116a12441f783fb107a09cc40386612486067c2c58a650dde27e405440eb80c2034c09288c301fe22342e88a57117e0a1433888b7025e400c44f861102ce04e454382590b16036c05482f701d640f209cc16701a622fc03080ff111a174452b82850ce222dc097813914c6055441e840711660ccc45c850714ca0d1c3cd87510c05059e03080d3024a230c07f888d0ba222fc1428671116e04bc801813922e222cc0b384b68313046c703416788ca0b9209cc3f7096e22d422584031166067c96a874d0ded04be0698061117e19c445b80ff111a174409288c308ee122c24788b5107a02dc09788070272298c0c4874902cd062606988bf050a1a2c3a94167880622ca09cc0d3117e08f41428139113e059c3ac87b11751059e06988bf016e17b40308a57024a230c1f18347117630d42c28166827302dc06988bf0bda018452b812511860cbc19686231fe60c3493a85770b0a02a453282fd02da1b4412f877f0eb240ac3a488b90bce22ca097c0d3024a230c03088bf0ce222dc24588b5091e20f405b847701fe223414284071f7222ca07fc12501a6230c2fb8061065e0cb41228139117e171433888b70312208c097909d1fe6182c44f81f1116a082423b848f107a03fc15380b702561c2c4038755080e1d24459420981a604944618139117e17140308671116e06243a78209024620f2104c32d065e049406988c3025e3fcc09c88bf0b8a018433888b70312208c1c5837f021a03fc0958807080e11cc25b41f1865a0cbc09280d3118604bc7f98139117e17140308671116e0624411832b09220fec41e80ff0256201a097c0d3027222fc2e280610ce222dc0c48823024a230c0aa838b06fe16c42f585e9025e22cc23988b9107a11641998a6307ee12dc45a8477259d06260698061024a230c10488b30312298c1fb88b5042e16c42f4812f117220f405b80d3117e018452b81251186148c535828f0c063ee43d384770ef607c432d4217917e298c1fb88b50bda295c12285f7065e0cb484e8ff30c16227c11f88570a46143c45c8a6b14ca12e4147895d26b906260698209031222ca104c329065a11942ea418981a604944618155071a0cbc012832d066622e42f48ff3042d04e60698139117a055428a851f0312082445c413981a622f428f8139116108761c5837f080a11cc41482a082730d64069882302aa0e2c1bf8019003e14540d985211172201c428806d0666015c4598405116e11c422b81391969082610488b28367145445c8155081a22cc19984151161058645e8515117205540b088b30666147c458416186520cb455140ff81a620f444f861100c219c445b8823054e0374385870f0d8a03fc22c88b3103a0be411f812501a6230c0308a57043a4ada0a9c38d004a188c15d92750359049606980610c8a05845288a7902a6199445f829500c219940ab860d024a0c0444c85d106fe009400c832305760af414d8871011620cc0ad84f70d1e38c470e8d130f8603f40db8634824b018433288990c1a17bc1c6838b004a008c45582fb02ae289c169883301e20494430829b055206ca092c2670ba20a04181888702d204941918305108e123650382a6824b08f4131829d10264e1c3778181024a4002181c281047a0c0c0c582a9121e0a740b58813270e1bbc3839001054e049605a884711da123409244f784fa067a14ac16101a601840a98665117e191453c827f871a009414982a9057206ca0abc2310fed054e06988c104fe0b3c0ab806102c2191406988c104fe29440a984f707160dfc1c2802308e612dc1fb849d060a0ae4a74415780c205843228a7901a623042c4826682a713dc47180d3118209fc149806102c2191453c81ab02aa0cbc194801f004621e419989090bd20ffc0ab805d064609e414a82b902a5055e1498019003e008c0ab8ff90572218c036815310362bba27bc16101a62304030864514f213dc2c4c2310ff113de322806102c229e40d580d3118209fc2f583ff05260c8a1ffc38d071609d418083fe84ff058448e80610c8a29e444d82850b9609fc28c83c7121109fe4318161113609fc484891d0b960a141e3d023229909fe13f88e302c2247444d85cb050a08f4030864514f229442838517122221e40b585ef080e0fc4301881511de1e9c05a83470ef6400432584f684ff226c1e3827f10c50f1e03081610c8a29e40aa85190a462424199887884ff0584808891c82c3191413f8161050f09141e3416180c20584143840511be055444b83f9081e104c47588cf102229c4141851d0a12217c486847980ae0d1c4a54287922e199c47d41618a3e145414389090c8a05541c58019003e0e1419588d30666238c0b0850d0a4210341f988ff1222218c036881b11de124c23c834719b90a1e28a80610cce0a1c47984130a2a103c4658019003e0cac407850d0a42240c036885b00ae2ad464542878a3e018433386450bde0e2c00c801f070a0cac143850502c2236420683f3101a148447384930a1a216403680b511ea015c146834702d64c4c5808cdd0f0619343824161835609fc32283c7082610141fc88d70a2a0584290885482c3202c0128019003e)) (q (ReplayFast.packedGroup 6 0x44fa0c3c35b084d05e61ad914882af00b4970415382fe4b4a09cc07706f504be61690a6825710ec97540dd8b7a48b205fc3830c3502ee193942c81531fe4042c0bf00c2021405d8a5314a202a41c6802501ba29dc18681b081bb018404280bb004a006400f80230fee19c49ba40bf8152018404280bb14a60e2c1bf802305a628045498471149a0aec07882a0817702ec20880bf015204940128019025e04e440b815301ba055c18082b9057a0c8c41b829b0256056c70e4157824a02a40978139102e289c06ec10d05a60aec512883701ba22ba09cc12f021a02fc054813905a6280415d8a250fa21f7c06e87d2827302a405f808502ae04e454c4157892e081411882210fee1f5c3ed85c529dd04be05f8085015204bc0ab84970e9e0b3c0bc82310fee1f5c80887dc82f31d3c09c82bd29c9055e05f80850152049448f884b02a60c141918293049e2272097c0bf01520494097884b060a054c133812082a708c43fd412f817e02a4097815302725392097c2310faa167c95e40bf817602a4092891b017e225c15c82cf115220c43a7841110220374422848f29a5037609580dd1c0d02fe05d80bf0822204205fc0bf025d03ae1c6802501fd02ee05d80eb025f021448a40ff844a06b2075c0a9024a021405d891b065e0cac2e280eb01fe217c14786030f4e1c1c0978be9110904be3fa822510de11bc7f88897057222a207fc0a9024a246c06985c5119e03ac10280ff071a009410c902e81ff0cbc195829d1502204492c816902d622142c6890c81d702a4092891b060e0c8c14e82931022225c05fc1f1175102ee04280a9024a05540d580bb053608b424b851104320c8c48f891311160c1418083ff0bda17140b6884b115e146417885eb113a0a1461a81868177021405480bf01fe02ec430812f0b8a402c13e829d05261ffc104884c817702ec468828f0fca08c4500900b027221a4149887b08de223a05dc507060e17dc0d58155004a007c0ab829d07f60aa48058179040a08c413d80bb0fee171420380eb042a3fa43004215a02a0d743f487d50f361f9a0abc507042a204c1468157071a009480581390526221c44c846f153a21c210ac019003e01b42e2828f042a05a410b900b0526087430187a9200a027c50487dc843b0a4c402846f100228043e84217840a08c492c87d0842b171410a82050442200c441816b24b1085614785c520160a4c09c88770412200a09cd00b04ca162c05c40ff817e0214054812500c2247c43c88650b8a0a3c07f889d0272222c154829d102e082630181f18f5240145044139824a02fc030808510f2219407f889d123e0a3c2e280a902d204e414e81f10646089c237887483e30a3c2f683050602212c45783fb11e21c4c05b93150f6504e643281690032007c40b806d24b2081404f87fa81ff0494042891f0b8a06ac054838d07160a4c15c85e90552189c1ff888b213a0c8c0b48279040a017492c8816817f0214054812502aa018405f891f05e2242c43c886501fe0aa44458139030f101c40b41399416015c79e40ff9216247c432829d102e282c02b87af0a5a1b640c58187111502fe07f8019003e02a404280bf053a01b404f80bf05261fdc12787dc81ff29fc05440bf8552402c11382310fee1f5c3ec87db0b8a280a042c0a9024a055414f80ff080a021428a840f05e2402c1188160810b03fc20780ff080a02a40928155010a0a1c05f82f111ca227428e850907f2104c432891311e2205c1408478810b03fc20280a9053e17d40aa900b0eda27340f88209010a293404082cf090229a45428138841302a407f829f201617d40aa876d139a07c411e84050132082410a816101fe02a42ed8819059e1d3c10e87d2841317d43b689cd046e073c54281608273082410b833310d221ec4298139111d08f600c801f1529085e440885b10da04e444a420990aa21f44358139112107c620281550a3a08ac0b0c7ef0fca0ccc3f340ff81520a7c09280ff1236402c0b0822b0fe9058605481f10bba10340b0829f024a03fc48d900b0bea1db44e6832f0656082444b85ab05a621bc40c852b0b1a204442f8885050611ba104c32d065e17747f9838d004a0b340d841f181fe058446780a9053e049448d900b0bea1db44e6838b06fe11ac0f88a85039e29a42ed838b065e0cb40118ff3059e03c404282a1106107c6538815482cf29f446c4161882a02a420480ff004a00640b08897059a149428d815f1299058607f88fb0ba2237c408845314121bdc3a683fd25aa23aa07fc0a9024a01841c5837f070a03fc0b08901017e10241fe846b11ca124c2298e27095639da0b0c29f201608c428f87e481ff02a414f835901fe058428a81ab0bea02a40928155071a0e2c178889d0bba0c720b0c0a905520e34012902f201503fe1ac80a9053e0aa428a812502aa03fc1e0833305e222048058497044e216c09c886c81ff0d64054829f05521454092815501fe1034178887d2016125c113885510d604e6140846e81ff02a414f82a9024a148407f881710061ffc805828108de089c40040ff850602a414f82a90a2a0494290850d027203fc4858881201611bc113886c82732194805812f84621f5a07fc28300ae24ec075c16902d6220a054c0d301fe223405488bd0a2a14340d988b91176201c14180eb0a4221440b589fa81d7) (ReplayFast.packedGroup 6 0x9c40e780d885cb018405b827f057b272c20282f884ff02dc2ec818b06fe006416a808b05ee09fa159c0b70ad60a6605b85f501520a6409280d3043a1db411889cc85370e341bf838514a90a6611e80b7031602a4197832d010a0494069821d044a09c417481010bba3fca11ec0b701520e340128299047a049406989d1043908f605b85f5048a0cbc19685df0b8218741de41b38366059c33782f082e315cc28a857082c3040c8bc40d981520dfc04e809f2112076c0ce823c816f058405b80a9065e0ca403081250bc20364530876d02e208ac14d832304ea26e404f819d09d505c605b80d90eda05840308a61024a30b42f0832f0652009400c82d505a226e47fa40d982c202dc09285e100c20e341bf83850606146406c901b02e20af4159908905420a4215ec2df047b0b7498740d9816e049411e81610bc20c0c28380d8852320dc419866d104503660928467035601840c580a9065e0cb4011926117060274114859f14920b1425a921d175603642fd832b105e20dc3248c3e847b058405b81250bc21464181806100321eac16881c3212505c616a82d1261d058605b8161057a0c720b0c161047a02dc1c6838505ea14c40b887bf0b2909ae172891a82c3058411e82910bc60ca419683ef04d602a218ec7ab00c10a460b0823d0bc60cbc1968291065249841ec42bd82c20af411e430594c20182148c161047a178c194832d07de06ac1238305057509ae2fc89b313d108f605b812482c302dc092818b016e0bc40b0838d004a08f4527896e847b19b403041718a6205c429340b784d608f405b85310152034c148830704560c8a148c0d3053614c205bc329065a02dc148826b047a0be6538818a816f02dc18a823d05770f8c03040b78bee1864143823d078e02dc44b4287865e0cb418e40b784d608f40c580b7057629c213fc2a105f102de14285b3048e08f41c6802500c2213c05b426b847a17dc13f8619050e0f1c127c24f112d02de135861906520cb41f1865f1f5e122c23b883d116a02dc7dc88b307df118c1ec43c7847a24521bdc58d03590d1e529806084ff021448b823d815206ac11e8231010a09fc166891d068e226c149900a868f06ac1668333810a125c808886284ff08f404280a904620c1c7e08333102a24744848a0b0f52401413f8fcd11350cce054823d14020a2e1c680251fce06b211ec1ab0316034c53a82bb059a17940b0896f047a093c448423d83160a2c2e18333078e180c3d4900504790be6413833310590b362f08a74845f06ac166418b919e06ac117818b068e0be4166c2cd01a50be60c5822f1162232417c88d0868f22c446488d50cde0182117c18b045e03ac1a383071f82233c0d58a750bc617642104347845e062c464832f065a235446781ab00c219ac46885f50bb2170430e8305871a009442742fb81160272075c0eb015103fe10f80fe81d7087c07580a88317062c4674295843643b2117c08511a5062e117885305f623441478061010a234c14a88cb0b8e180c3d786d9060a062c2b385a30a5a161446a866d05aa22c20c5c8d110a621a4763887b031614b2182c0a9044608a443d94b910d10bee42980a90356127c1978019065a007c2fa84130a2a0fe42828085101201b446588c70ba6234c14680b50be60ec42ec8a750b822354305861d114208fc17d82f511620c14111887b02d21a0c7d24305810a234c2fa81ab1372021446985f503560cbc19685d90b821874450823f0c16145446585a30aee143423d42f581520dfc00c823101420b5c16a808a845f08bc29088d0845f1444054822f03560214469829511960bd4458829b14de0c8c2d1827513710bd62e3808511a601840d5828b0cda180c46a87a914ea40142f28f9b111d0a5605481ab06fe1784181806114ea235433688b104620b5c844809c82c30c1447040a98fea0bd414a81610fce1fd40d580a90bc629d41a385ff00c10a562028294860b2344199890682c30f040aa837b05ea0fbc209830502c10fbe1bd82f507de0fe41fb830507820d1c0aa80610fde0bc4199866d11a10fde17a80a9065a0cac30c9020860b0d1c03085b90fea02a42f0830487df0dec1e087f505ea0a5420e437b868e0bd4207841106f60a24145881286f702a41bd83ef0bc21fba1f7c3470fea01841f7866d0a2e241a1f7c7f5035602a453a851712150f1e2f085e511290dee3fa81ab01520f1c3fb83ef06f629d21f7c061068e19b43fd43c78fee174c1e3431d848a17942e042f98cee018217ac2f900c10bbe17a82ef115d0c0e19783290aca13aa17cc2f9063a1f8418187ec87c7299c45e431d8152176418e87ec86f717943ee434785f21f8218ec2f90fc202a433787f5060b13343fd43038cee1fda17cca8301510bde194832d07b10b9652d88fa859b176453a42bd86520cb4148c46305210ae62f182b88577178c53a42b986520cb423483d8853b3fa43a4429582aa14542078160850f0cbc19682451f1105c6197832b02e10a0e1848b7c85030ca41958f051e060d6c78040d381a602144604125810a049449040dd88760372139c38f245d09c62ed881884bf15145114259805a4b6a11ec5d7033d08de0e2897a845b134c8a942278736312a110c4e32191087614f900a843312d43d04217872a485210ac05126c508261d18502810b18a404241f1802e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9161af8ed5005a4cb438094191d71061e0c3837109ce38720c3ce23048e0a141228d371d862f345e5855104e2061a122c2471c4615441408244850b0d7c76a8d3b1d924a9c10e4281805600b469c424586be091411e8d3884ff0ea4138c4ad1ca1091e8fa824684d700b4122424784d600b4123426b848e093e71185510489093616e815c848f08dc75a424586be4e64996870124c62f7439d873f0ba612e439386970996499412c8779016a0a3435d424386be4e64380926317ba1cec39f85d309721c9c34b84cb24ca09643b980b5053909068f98700847b092c8ff423182f608bea0d870084574f5c77342298482090c3404225823603ec8c5421d84964aba0f9c5e7217106ce0e48fd4833f0f0498c418b8a6a27b20b8c047234600148c64167a41e536a0afd20327cd055621f93b2827b1b940f9412580320c44672410180321884a56865e81ff0a5487440f180e6113494540eb81d603dc81f40eba09a381a06cc02b0d25034e34e936c816f0d7c7f240a9a5fe4aaa045d0911c0d021607e8a2e810317ec20b40198032055200fc0472961006600c801f01a501969299205069901865ef83a8804b00b40bb40238e764e6200fc08500460064012891d0812007a012c019004617f405b80650a46102c4318815004a145c484824d0f524014410801910c624242e3828f033e226a012c5fd00320e2c012837f08e20b3c44d806500c20ccc52840658bfa0204012c023080a100c05b4023862a0064011830700ca00940758323010a0a4c54087771239020600c8346804b008c054838d004a03fc10e4065804600640548a010462021403285150a3e04f2032c08500320e341bf80b7123a148c28b85730b46162c032406da122048a032c86311c6222443985c91405008e0928019803e0194011801900da018200cc2d70102008c032801f07160dfc00c806104d6272c2fa85d905aa1db484e8409011611b414d88308103007c28f802300ca02a41bf801900c21eac16a823105f501b64e5851f0f55008e036801f081e0b6c00f806500da020401182d10609008e011801905a20dfc04585e5048a0e2c1978025065a103c28b80610522148c0af8255058a09a407892610541020616e806d80da0b7c1c68a4280db007c2088065010201b42018827103e1ff42eb8c19200a1ea4207883305224772036c06102e2007c201806d0c3a182c040849f00ca0cac0c580d9081e059c08081b31c8a53246cd41b3815208a4170418b8152391c170822901b105c600f8403010201940c58061081e059c0b8831b1c49062e00f840300da18743058081093e0194195840f00c2059c08081710636388ca648d9682e322fc44688070b920a145098c188203040445f888d113e201c2e482a727163062080c9c5020219b444e831f102d040644c88ab0bae123206cc40f14c101b63b681010102019405480d900c2298403682e10452291c04d416791ca238433688b28203018412380d901020194054838d004a29840808229154d0406032824701b20204530801f02020dfc00c808b003e062c0544101834e159c2d1850f269903662fa85d9213902061c5802301020afc078408185aa02a424f801f06b20dfc00c808b013a08ac98780a9013a0cac06c4065803e0d64054837f004a006419585f70c320a1c0808065093e020416b876d01161d3c166809d02c603660dc8d4b1a9233f46938d3502225322040c0650102059c080837f003206cc31f80d9011620c43a782a081b301947d7838b00460b2c07980d902e106ce2fb8619050e0cbc1968ff32712493a0b8c467021503660328167020202042fb8619050e0dfc00c808b08ce493c30380d880cb007c0b88525015201940b381b304560aea0d9c09f015105c60b885d90eda29d20c5c377013505c608085f70c320a1c040930f02e2059c1c6832f004a0cac1bd852882e30cbc194900882cf0a2c080c0810152040411485a305921d9a080c0810c32007c08085d90c860b7c204840f29e504062fb8619050e03661278914810317dc264406d86ee007e05b80a9010a007c09280d3043a08c448b401f803e02dc054838d004a0b7c036829f14f501b600f82df016e17641c6837f01b201b430c822f0ade08f4234864280db02dc03080d901021484286806c81030af405b406d81b2009400f82df0032057c0c580b70bb202042fa80a9065e0cb429581ab0b821874080896f00da0bbc17583f908ce12dc23b855910aa0f7410682230501040615c801e81b3007c16f80b70bea0b7406c8bbb1371020605b818b081a020408081670ad2159c5384167815204940698225043904060808081016e007c1c6837f05ae05c2080c081016e1034030801f01a617642098bbb14ea01b428a89ca810302dc206801f03660204080823d02cd040605b840d010a17d40c5832f065a1db416785c104e21764080423d816e17d40c580d3045e0a1c1388a70810317d4054832f065a020404e82250eda034c2ec85c0836702dc2068085003e062c05485bf0b62059c53a80d302020874167822504e1059e05b8413081a007c09282dd01b201b6092806103160bc40b3866f05ae25ba00fc76d0566018405b82990bb208f42fa818b01520e2c1978019065a007c01185c114ea1874078863901b209fc17282e10a4208a404f806d081a104c0d940d9950a) (ReplayFast.packedGroup 6 0xb4030431f873a0d6c39e872112d10186937873d0e7612bc03043118622392218ec4b713250c461408da2860f38fc71882811b310c1679682319e0e0a046e9418d80ee47f2030c35b0e420cdc1e183c507820ce426187270aa20c9c020811d265a2f7490f926502f605f412184ed0be203241ed80cf08ee10940c680610a56103c47b82290e061bfa0c6c4b7046103160a580c5253e0634a5d428b874a0b6a008c0111c4508f68a2879c816349446e3408b856206c2008c011016208f2024c4ad262d0046045828b047a00440248e1c86070e941754049813a038c2718c8306ea0b040ce85f90bea14b200cc01900910bee00c895685f3006449e40bd803202f217bc01928250bd600c91ac85e300648af42ef80324c32175c01921090b9600c918685c3006482f42dd803248ea16dc01923990b5600c8fc4859f00641c840278032009a145c28b002208f46418eb3059b00d416a428b802208f414582cd190600d416782d589c6511a167cebf2066092c75c82bb1d810b3611e801119060b341b984e71c550b3689e8ebc85830dd42718547033a0b249ef90a5263231248d0838107060b0414b82db21b644c432b862685930dd47d842bd8e764c6a15dd17d0f0e4f5a11ec23d05160aeca348e20857708f41458e2125f206dc70f423d847a3882153c641054d08f6145835b037208f214ccef91de908f6715828b053208f202cc69d00b108f611e86411c420a9e15381b525f10a9e2b1873d273108f611e82a71d850ae60ee92f2854f092c35c8a0e847b00bc11e8e1e8517022c6884271834247a20bac1d508fa06544d482c32105022e045839b02ea09c40188087038a3872045c17503660a2c0ba8271131a022a145c17504e2022c6cb8e230062139403a82a703aa11f40818e0708560ae414580598e7a016215cce07064e0d6c7158e2d056751ac1d542a7808e3b541ad923f1d72078c0acd425237d022e711815904e2022c70f429f89862592147d3d7197905d60ba809704e105d60ba809f050b00c49b4425b83d648fa117d399229e1cea115c723125505d670f809f011605d471390911c0e10ac0e4905501ea0dd45bb83c104b624c20bac15917aa00c40718eb7213609440ce820121b613fa0accd97008e387484d81e3053248fa045c15902ea08ac117807501163b947718285053e2772142cbd501c61cec1d583591f3e2ddc1e68eb70a0213a2045c08b02ea08bc2158075051e38b2117d43d1b7108ae0ac8175045e0a1477190911dca3b441928e0728161cec1154285850a0a7e215808a850b01d414286a91f561cec9cc828b9db202ec76d428580ea1f3c145422f9b7e371c6de8dc5064e4e64117873a82eb0a14a1e8eb882b344f401891790206381c07a81e1073a05d47138e23085601dc1938d97053e0d6c76e81590b36286c1d6429f87561cec3de853f1c520a761d2859b22c505d67118d97053205d214dc73b1f56440a14cc35b1c4105d69b08174850b0a14770405980b20eb214ac441204d0a464cc86a8851f1f3c35480bb1c550a2e1938dc71db6011c1ad9399247e0a2c39e81e3282a1bfa145ca1f1d7d09de187827704050a1e88c87cc82e706c41878172850b3b546e08ef305031f3c907939884e30044641424fa9ba27c2126c1d5222a4ae2123d10f05625362117c2711b8105de9af8d3a828f370c2538dc880b312b476e401180220164058cbad1c39029e5ee816d06be4cb48c4828d1461004600881471a722f445e982811c460d7c1d591ff0e761cfc7d5869724e236f2008c147050201641028e2300820d7c123822f037233ec69f8b2f165601d41d58bdd0e02498c996923f02ee004439e84f109de131c0f7828d076a02c405d8433014d08be0a3822f048e0164711896328d249446a04247828e0a04127422f828e0164711835f037234d20a3c22f1c410046020835f064e01c45ee932d23121cf40b5828d0022060c25d81470da908be02c8247032e08bc7114247848e01647118ebd1d6a00b45e48bc7040a0d7c0388bdd0e02498c99687430e761cfc0b584c7098a1d7439386970cf6499412c8ec107620a3405a81830da61dec7f486910f1a1d24323862b28bd08be1af802d045d091e02c8551040a388c1428e21023b0d7c380926327322f7499684b90ba61cfc0b58697244e0a3412c4063a2f607640cb93e309ba093202cce1f1c46091c02c8063023a517469a424786be00ac11e411d9c4601648de806380c60d7c140823d1a7201c4996873b19f63eac3e7811c80c7018c5c18eb480c7018c2bb835f005a1c049cc932d09861cec0bd8fab282e091a031c28b050e01041af8062850f0d7c0168701265a130c0bd9417050d0a2e1af8edb005a4cb408e8dc6848b10bc39942318832147c20d41879dae129c76e40cf8e02498c2e984f280b3388c0c38059019e34dc764802b06be47fc49b90d4819f38ac038873d0d3a40ec68840599c46061c02c805515e6387202cc0591d8600b4759835f04624cb202cc24500820d7c02c802d00c7018c75a40598aee01041af932d00e22f740bf873b0e7e1c9c34b926500b202d414380cf00c7426c0318dbc819f033c380428786be3ad408e8db8848b0914142c02d1c410916122835f064e4cb4038817b0e7a1cec3908fab048e505c26183391db23b6c138d40b0115091e75f87cf1b71)) (q (ReplayFast.packedGroup 6 0x361c27182d106be511c62f42d1808e48fc0f58bad1ab5019667c82d11a460cd425783ad0e763eac8f7810d1f66078c99d85350e861e4c86180750e7a02ec21484230e4e1c8402394b1294e0c4412380471a562c9c1ad8065266a49e4277844c866b12bc1d6873b1f563ecc0f18047294a529c94a8d2886233144182c3c71a2d0b460238075169a361c6b3835b05020f1c9cc923f1ab6317c39e873b03c61c8405d8fab0e4e06ec0a59335084630ec93c9441098613842698d2f07b60cd418285c082b300449d582d1008e0c44a53841d083212bc1d6873b1f563ecc0f1933b0a6a1d0c3c990c300ea1cf405d84290e4e1c8402394b1294a0d6c1e3806524f213bc21d819d02b22e24219444d9f7e450a21dc35b190e2bac21d44339f7e10ca21dcfbf032e10ce8a19416883b0b440238311294e1074213d0911d3d1076937873b1f56011ca538e191f66078c0ed81030db50c4616880e31cf6107418884271e7605d604b8174884f1f3c7d5873b27ce3d8a188c41d008e0d6c91f81e302b20c4220ece57008e01d41ad8281078e4e6491f8ccb161e1cf439d81e303a2065c39080bb1f561c9ca0b8fe1084630ec93c84c309c242ac65283db066a0c160568bf685a3368c6d4832704734ff4031d0911b2901860819100803f008c00f806100222dfc6c88d851a1252945d68d5e80c3008c00f8d210046007c008806300c244b4023809905a25294a58823918ae090c6ab42d1808e35b4632835b2966090a030cd0100c244b462740639b0e34146b382811ab644b45db93e301320b44894401fa756018c0088237060a3d9400f8de6860b0d6c6d38047296639fa031c063060a004411b8e851926396c937873b1f56107404b8fd3070628cc6d3441d9b4e5294726430580c6004411b8f911bfa3d7c67582811e92025c1828fd30e760e0c7d58a3280c711dc02a82431cb63f5c031809e8837090c6b44419a122383220bc02d0d091056016835f265a05ac067441184f209d40909072881f35a48fc94b11a010f6621f83d88047008c68943ff896612a46c743ef8a8a072c6fa43d9820e097a115c39907a60fba011c02304560f6400883ff05ba46f40088047081752c472c43d980220f641ffc35b1b32011ca598e3b05bb0e6c2a582dc848700b412143c7850214d41ad83ab0e861e4c861802d0d12029a115c02304560f1a1ecd1bd1b390f1e8de8e32845708ac011839b089600441ad8d9900ea011ca598e3f0a6a0a041d5873d0e861cec82180bb0f263eac39390c318764cec93c83b707be1d4c21b85a90c1e157c1908e31237e3212115ce3d00460f1c1ec822a87fb0734494809f125908ae00891bd045632fc1fdc031211d08ae11591d1190908ae1ad804729660fec140822b1e110fee1158f3287b30f1c1ec801087c715140ec85a10d810f668de8e3308960f6401684b31e720a0408e43c787f6369a115c35b078e08ac1f143fb87fa00441ff83fb081312cc2548e0287f70d6c1fd4403896631fa1ffc4b5078d0ff68fa8d9c87f7494c39e872107c50fde25984a91f290f4e31d83d287df03748b243e38c820784847810900521a1a1eec4b309523cd21ecc04106be00b492980650e7a1cec3908727260a0ce41a585d30e950f1e1cd8641021228421dec445095e0eb439d82af1f560ef2123c1bd055e4c9a011c023048e344a1ded1ef1f6604340f189ff01e50e2e85d81b1040207fc1de432f81ea1d8a123ce3d0022091c1c5832f00210ef68da9474865f011ca53832e86ff025c1bf438b895e0e2c1d643bb864e12bc1d6873d084a1d14367873b0e6a1afc07c940b02264f3c9ff93b687170e2c1c6d0911b590e2e39e908701f210ac8628dda86ff0754081847c848f091c0088da306fe0e5c85284df09a20dd45bb838b23823c1a1c5cbff072e011c07194b11e520e2c1d282eb05b60eea1c5cf2d0f9e3eac39d93e71e5d0dfe78793990e763eac61d8e8a860b0d6c7c983a8848f00441828e3906fe0e2c1c68247076b2694081809f1fb5091e02394a7095e038c1238ca9294a0eb439d8fab1f66078c64e81bf15ea0e4601c839706e2443c5bb854f0e35091e02394a715ea00e41cb80e303923f54123809e871b004402394a72122327a1c5c35f242238cc1c594a51c122694718438b808e0d7ca5980e31c7e2e1ca608e3a86ff004471c830506fe31a21c2d09118d506ce04f81b2869317c42f9834886ff269c39e90871c6612bc1b8832f16ee0f04a00432fa1223822182c01106b60cbc182437b86b60104016921f279a016c7f58338860b00441828dd306b608146628bf917fa00b4053c04707561cec91f8fab014e47ba182c35b060a0cbe257926f0e7a1cec3908fab0e4e366403a8047296626747d9933b250249e408b816d0be23214194c327005a487c98282290eb64bb2182c3050aee0d6c6628f07146a374a011c023065e0ca21a3c01523f50cbe8e88d1286530cbc689801123ea0ca4719432f80460cbc8e88d4c865f008c68e832f23ea395a199c3c117290cbe1028551198a00b408e432d8672130c195c39d0a8a3f2a18fc4f918090c1e1d292991f920b3a011c0231a2647d4719402380220c1c689859b004649bc39d859b0a7e0d6c18f80011b3252cc8b183a51c750c7e18f926e804714fc1ad8dd3008e52cc79483a522c6008a194cc8500c3) (ReplayFast.packedGroup 6 0x8c04e9445033a006c054835b166e35a4831850109c2134c50b85c0815304ec011804704fe0e9a00fc0cf0276011c002823d0046007c0a48d6b06b60e5425a800508720d6c09d80cf273202a439d83891f5643e47d9401f86f6033c011912d003d0c061808004874f008c691837b800a0c0411e8023068a0dec1d3835b081d0e9e09d8047019e276c91f437b800a038c067802308720dec1ac835b016e12d4928819d00662cdc04e82d124b64a7c3ce437b82760e941bd4395a966362a1bdc005087212d4054437983ba37d2196c4a108b502de1a280b68603517406742d5a25a033a162c0cf27c62edc153c2c516f909fe12d8d1480cb150c03242498a8a0922080d0170202163a124c1cb2145033e0118d13019e2de411e82490dae3662124c23d1c6608d41248e39190a03f472093e70c5e1cf484390432892477c1bc83c10ab6130c828423584fe32120fcc1a10b4207040fc914b29b208d400e8017060213fa118cfab1ffd033e0678e3083cb0d6c15340cf819e0b5209dc02319f1033e118813b068a0794067801112ea374a067c35b005e50cc06741e5846204ec1ad82a706b600bca198dd7019f0d6c9cc873b1f561c9c7d9928103ca033a118c13b06b600bc9cc87430eba498c92694cb00e6023419685d302760d6c19382310786115422c8451241a1c0c2f785ed0cf2302a196c28106b600bca1991ff1bae498c1e0924d0986532c07a81b5161104ee09d8e30863f2d44724430780e60aee38882bc833f4f5c64b413b9c660b540cf8e3f02760aec9d18e3c85770aec642913d1bae3cac3e78fab0e764f5c79b42bb80e2366209dc34d027609268198c84827702ec0db8dd30576376a05dc535036e01cc02387cf03d6411435486af266e2d7434e904301761bac1d6807f283e184c108936b0cce173409d419f833e09246ce4217875a12cc72f419f865a09240cf8d9b06e20e4c1e8833d00524c0426884df098640cc9d18dd725ee277c0db834d0d46127c3c480810ac218a42358ae92141067e124832d042e067c13f421784920cb40cf8dd3074e2c5c1b88217095a3cd479b8c0d22b21354502853f0b36465c1ca8443002e0f5418f8306842f0dec10b83ac874f0924196819f1ba60dec98d82178e7a1a7403e81b5042e38f21bdc02b1909067e6e5837b036e0dc46e9819f1bb50dee642834d86be00aca19432d8492008c67e4311a9620042124c249065a0c4219ac4a71add0cb68198e328623092416a8e31062201c4644431187260f449d1930106e2130c26f84d1067a00a471e8047036e277c97b849f0d461a6c04087891f5615840488629162a4bd2124ce391c62092416a8e33062209fa194c4ad1ed90c461a281b7277e004213fd13d1c79067e25683ad0e7a18543cc84c3033d0926642824906be0c441a2827f00e23d2479d8217036a0ca213fc35f00e209fc015835f008e01d4193873d0e761cfc34e8fab04521a5c5f2847480e300ac1af932b00e247fc39d8207251d0926188802301360d7c0118d511a8e166c1244329874e0042188cc8506be0b5401594331c610b560118d12853b025c7e9429b884a1284859931a847b0d140084023847a2e0c011423d80f200161a2800482b30a8ca684117895e004208ace7923a2323a011c34500f2008a087c721065901be9ed8b6080cb110c167405ba84a422200fcd911ad6357c1408d08800b008c02d82cd00b600440878023003e00149a7925119f21cec7d591ef021a2c14846819d0066038c04e806506b20d6c0378b371a5635a41688445074a196411e406599f2027439d8fab26762c14393819d095e49e41bb806f132625642098407132e537c4c7405b8046007c002829b0022043c02d934f008e529c629873b1f562c141de8c6080b7008c008801f000a043c14d805b09c6269c39d8727279a13b4032859f032e5152032c35f0022043c4d3873b0e4e49941ed829b279a008c00f800500b6138c01d8099095e0dc419f837d070605648b1405b808e016c2a894a7073e01947f28c5329660b946304065808e01d4257835f134e482ca59873d0e76045408b87211f561c9c7d99265279a05b42f983291a560b946b4405b808e016c62c8fe518c65334a59853f0b36314c630806505a9016e023857706be269c02d94b30e7635ac20d853f05390a6e011801f000a33e20acc4ed09c600ec19885470aee038c0ac84b706e224d419f8d15164a3494898840507060c6c32a852d130a1efc2cc415989da26b44d5851f0a4612e44d8895b0b8e194c3c6410f8046007c0028d1c80cb0e0c1be835b147249ba002c15900220014257829b075900169288005287a2bca002c00506b63672002c159002201940028d9c80c7152c7d440059b36018c82b873b0e4e1cf439086bf210e12bc19380f927b610ac0c694010776117c29b85390aa60ce40008005069a0d2c98485f1021e3efa0accda32756038c0ac835906b60d7c668819d184600dc84d81ff040246d4128928c85a30ddca5d4159808e4d5c91f4065802201940ac831120f60d641684311a6160044032815905a20d6c72d42d18536415a0acd30b1cf101969858da680b749bc39f86970e761c9c39e872106b612bc020837b005a4c149e6833900b60f14a11401f80460044071801f02b2019467c82d11a4652945d68d1485a333e407180650076))) (q (q (ReplayFast.packedGroup 6 0x3c607880a70a7e0b2c1668d491982166c16a93a31e150b561cc836113410b3616583a30a7e166c27e89f1202e0bba165c0f1190a029c1658f191ba6427c9aa81e31e1e407c1b0936085970b2c6894231807e00ac04284a106c24b2496f873b04624cba165c2cb014e38d2165c2cd05aa109425083a3213e4d5427e81e31b9a27c4165901e85ab4d549d88f10859b0d8416692390e763eac84f81e3203e3662166d3b106c225dc75d4191a3ae013c0c842cb8c8a1ab47d5876b0e76120c91c83db06b244420c8d1930322182429742c59f561cd44be809285174f5c7ab4229807e0212078d25501e1068e36586c90d7e3eac94240f18452029c6cf80f10062423c0788551162e0a2c2cd8011014e04740d1428b873a166c29f83a525320b3c22081e10311068e25b8f8f02460a2c51640f1814e367c05380110aa22c5c89e859b0a7e2fc46a48f0b06ee068c04e81cb0d8203c41c58f191d120a8c93e903122e50a2e08881191d490a0641c8f7684d712cc2548f7a848b30e451f8bbc84873d0451f8e90847b078c8b6415983c60562117c11b088d08a60538e6083ff1cf4843832c8117072c04541f983c616620f2c4491e4d068e2ce81a106ee30b40fc4071808e01c20c4c28b204e44ca0c2c1e10d8105e60e6912681e704640c440d983464f0a053c0a7000a39545bf8e36819f111483b80f305960b1c2b640a7814e033c2cd853f000a05e4646835d1c6e13740e38b7d25e644dc06c817b263905e6002912d1c6d029e053930b000a38da09ec31b0962050208ec03102c103c629f81cb055e0e2a067c0051b4102a60a292211c0d029e0028d1a80e304441434041813e44fa011d00316f90016067804109c60014011802b06be00ec4a140238082029c01180cf28c2323c02080cf175a01040538359019e00ec07884e3067e0e0c0028023015201c2078c041014e0d6406784e30936151c0118aed15de02de280913081530c9c05486a30d361a743c4873d192a321c07883ac8153321c0db807f01f61c62053c0a7015209ac0238023192a096c64340a9875609ac39d8fab1f66078c4ec80ce814f033c5d6804080e3010401180cf16fe324a020c0a906be029c0208070814f029c054407180e23672053c35f254d01061d5800520ea00ac020835f00e60c9c39d873f1f561c9c1148697069249c2038c0a900e2029c1e3813c814f01c4054800528d20d346cd40718152029c002802b00e20472053c005014e0794054844b16e608f2056c4dd07dd02a605480ad016e001497c81b516f2532c07a804706b6008c0398327273204f439d825b1f5633347d991ef031e078c06f86db190104f6002802f06b64e64931924d0e76174c7d587271f6647bc94082fd02da13cc8159433027902de056822f019d02b6002835b004602b45bc802f02f231ea056c0a703ca0012053c005015a06141af802b016e07fc60f8c2104863d7c1a680a684870b140568185016e07fc00280711e7507fe0ff800516f2305c60a832125f107fe0388004816f07fc1028005015a061405b802b06be2e445c680a683ff00140568185048a02dc01181ff048502de1af80050056011c0398327299602dc140872704520d241904185830a008c6448005068a25d4008428186b6001438f873b2606115492940ad815a367213fc42509425312056c0ad06b606e4002426b804631a2122d0d5000905e6a198c70815b008c00280ad02f207fe644834d1c8505e60ff80ad815a05e4121c0051432033c98f8e5a82f302b40028179011a061411ec041000a00bc1ad8073064e0eac931924d17ba1cec2e985f1082a12e43938243048a0d2a0c2c023191d05e6067800512ea008c07d826b19264c7c64040b7a06e115482440ad830a001486a80a99912008e06780ad0046259c27190a5070602da011c0ad01521db4002817928d2033c01185870de22e4c10bd3350a02249426984e10dbd02b61a280ad002102ee1ba84e3189102b606780a9175a02ec06780a9000a05e4a34933509c2134c0e781950066424c128850102964f1c3b68b9321b6170417a80ad1c1a044441d82168177033c0548bad015200140bc94691b3902de00280cf1f52384a054c0b70152390c054823d02f2001405d80cf171e2e4c00f8e5c847b36740bc81ff800a0d6c01794331b350616a65800482f3033c16682d51cb602a6067819d0151052607e8e78827703f473d40b7859a033a054c0cf006600140a58178803f152c0ce803304a242f499082ab21b607fc9e1400586020e9c09d8047000a08f40678023003e02dc0548149075652cc91f873b03c63eac39391ef24f204341ed830518c243b425a9052829302a4011801f016e05241628d6a829304ec023837b000a08f407180cf004652cc1218ae718c631841cc822b21b902a6011801f016e04ec1d38047047a02a41408d148153355c6b784b317dd007e1d3823d019e008c02a801f015206541bb814906b606147d5873b27ce35ba0c2c005047a04ec023801f074e52c401180550152033c0ca837702920d6c6b484b5166e038c7d991ef03c6043499a90ed09c2432c8554149840a08f409d8047296201d41bd800508960c9c1d5818f247e1cec7d5872718764cec93c9281076e15ec1ef87570ea61b6421b81850c2e29041868a3a815308f409d80472962033c019800501c6) (ReplayFast.packedGroup 6 0xc3601589df09423cba01dce751d060f1c0028d7b007647146c4893504420f041c187411f520c321e3ce751d0600141e38cdf005650cc4ef8359094243447bb43c7992e00ec8e2802b13be128473e438b880e463c1be939c86b72e2c05b4341a73a0df401a83691fee0d021a1cfab067643fc6f9433b8a6a1fcc38840d987d6036213ecad50aea18145d48acf04fa3fe45504323836e352a18cd41b04a908c61b584fd046214ba130c36f290d08c6293817b098608c2104d0f1247d06961e6822106ce13f41d189c7041213041f9852f034a09848548549056d0bfe7b4836119e50bb6318817b03d606dc4c184c30a5613b4941878f0f2a1a743588fa2820313f41d1854b02010b5e25b89ae85ab07ac94142bf809a0fc420383550a162512134ca3f21223a92133c38b1eb907fe7888361198d05ae0db853503d6260c3188fc70f6e1f3c8f2936b0afe05ac989804305fe44d20bcc1b702f107868f281df8d62029a0bcc1c312d504c608581310046077c80c810b02f24e8c00284a715b2192426d862900460784a06918106863dd41ac81fe83c3129c4d7913d0135077e0858545178505e689d810a82634e8c25b410b821639bc0c28179026206140ef810b096e12cc1ce81e11c960c6c55485450ae20b5c15f929322f106160858e6f13ae061212ac02d05a9077e4eb810b052612dc0ef91d104aa39bc133839d187a38ea133c1d923a20e7413488f705da099c07c8e1485db3ab467494a11bf5099e192826708563852134cf5d1d3a095c03b842b11f2099e4cc873d27cd095625b829302163bac76b8cb700220d841b58ab083bf042c73781858216347c08581311cb200bc977815e826338a4085c9d7021504ae1ed84ed06a9042e085812b096e008c19d864909560f1c56c412b9c4a042e01180e30216081412a81df0636099c3248131096e061409594d704d209d41918aaa84cf042c0ef831b04aa08142538319004626bc554809f04ce0474a5b8a2d022604646da41df85da192412a810b040a129c01181df06330ff425b42f7875a1d0c39d87930e6a160a0efc39d03bd0bb60118e2c84ab275c12a42ada4e6087212ac10b040a129c25b83d48263129c098410b93ae042a095c399030a190408481e1071204ac17b856c82170ab401184b70215077e56c81e1127104c656c835b0cc2198c97d865b20320c641898aa50c16278c0988a2c8217129c08581df0c922b641ad86610cc64bec32d901905da0c4c552860b13c628b4098801106d62ac41b082551a6e36ec657811d01e504c60898131207a00144e4870b080210343aa8acb0f362b020efce4f094e23e447b81df094e0f4c8e883cf19290f4e25383ad0e763eac47c88f71b0e342c51f82bb0232024c0eb8d330a664f620efcd411de6474465d802d06c20aec3808ebf0a66130c0ef410b894e038c72e864915b217dc33086630cb64e0c18985b10b7628b41af91470042042a1e7d2c90e763eac9d78da8855b275c2538023096e0f3c3248ad90cc24bec32d9019094e01e41ea8255a7c616c413181d704aa0ab21e7c4b700f2129c01183d3079e0f5604e89ae879f01e4253802303ae26bc1e7809887a73b6c6f48f612636046407e883a879f0684716813b24be1a6c3508fab0d9a36a408c80930282078c8d443c78cc24e0c812438b86c233a21bdd2dd21fd043e087873c86f3008c6d4435b95b24bec5544357804638fa120c36104810cee0118e7284bf4b1c9b88bf283cb079412f42ef8576498c8b3870085cf3d9c6f48cd5258e3a7a15cc3e7069d0a0e015802f199d05be25684a71eb903c67f1828302dd008e078802306ae0dea15bc38726a501c607c8070854f0d8420b40eb80f203aa14cc36b1335042e2de810a849f0fdc9f540bb833a02ea0f9c5fb03e508c61b0897083bb11041f6408b8a9e022a0aec39907a5054e03a89dc825f171c0a9411f87260f3a085c5b5056d033e1b5812e81570d9c19d40a780ea1ce2011c0f116fe03c4896859b01e207742a384dd0aa22c5c89b835b0a7e4a64914837926160a6404d802307ca0b9c05381650156033c08582a1127d033e08f80ce814f166c0ae40238b3603c426e80a7071614fc1bc930b0532026c127823100460bba118cf6f188631047bb8d7b1be23d5c66f82311ef5093e2cd80f1057213740ee9137049e144c153424f8b3614fc12742a78b3603c40aec4dd03ba0ae4153815c83bf0e740ef43bda0060c242c843bb9ae212b46b943b780223b7a1d3cf3f1bba090c7624395896e0a4c4c9438b86f64ec42cd83a30a7e13f4127437b8b360ae40784349a682120a149c293065a0d247c18eea86bf0b8c6f28ed702223a72171c0f31b7a044c6d742ad8c6e0ab4171435b8a7e4a642b6863d12c10b9e173865909390d5e15f8b7c869b00b40178c5086970e8c10484c106090a4e1498f871dd90d2625584a31dd10cb62598ef9094e3bba186c9531c35017e02f84a928110c168c991eb04f50bbe4c489bd0cda2702174c5fb27d10b9e189830f0b290a6692880f085273e3c14c418985d20b9c1498ff881e3029c71a80f103c2154458b839d22a20624177430187820d945bb4189873a14fc1d282cf0882166c94c818885eb424474c42ef874614fc2cd84fd26a507fe1e081ff24710b561b08700859b00fca5940f181e238da165c03d06ad)) (q (ReplayFast.packedGroup 6 0x10940a9873a85ef129c17b416b9ee64bdc34d8fab0d461e4c3758c3302d63dca1e6c1b7007601f21b1cfad23c900ee351803b0d350d4631b8570869700146a44349803e3dd21a1c0051c690d0621f906b021a0abc1a0809281bb152c06e90aa8683078c374433b807a3f1a0b5cc3702d50cbe8f18d7a82d705ac7ba41638586058a191c0051af10c360028e4485db10c4a62429b8952377c14d8cca800f001c72842cd86c20b3467f429b82325252001c0fd09524efc98b829b0aae000a170c0051ab10b7e88f804d06d20d02162c5f906a9089e92a8f4a80771bac3c98fab02d5001e003803b1cbd07860db8d46820310c408d81e0800f089c7028e75044e0b14002800705be0e6c67a8f7f175e04047cb42df9cea089c1628005013633d47bf8baf1f2e13f44a08361005a0ce498285d3175e0b4ca1189ba85a700b437642c5844e38141138e751d06001477e8f7f0952033c92a8f9684df12a4067424f98da044c635422784de001c113824e856f4b1c74742779936501c664426f849e00c49b48006849f39d4741824f04de34347418e75049e09bc6338d43007e52c2137c1b7005e277c9f784a91979093e73a80051d06093c6a18d7b1a1a12a406782b6849f06dc017807d13be1a8c34d84a9028e1bac3c98fab00222f845f1816b24aa093a136c261002108e60028d02844f027c1134167833a2512029c26f04da014c17040cf82ce0eb205ec0051ccd001e743803b017a3d8c05e8e750076001c74180cf0472027c13b4239800a08e4008827d9bc228fc17a4239a6361cf435f87a3014608e46de909106be4c246d74239a6361cec21284a10472152c1d182c50232388213bc7f305a508e60a98edb147e109a067c0bd0076033c6e6420d9bc249546f440cf9cea001405e803b1eae3a0c98d873b084a054c39a8fab00763dac21284a10a96435c27e83a303c6163c0488645007a0d2205ece751d06001c13e8239000a02f404f80cf18ee37b41b09458819f038c01b81c505be0b5c04380cf196a0e0c08c9097129e424413b40bd864a001405e8dc11bda4ddc92a873b1bfe14d49f290911b6502f60ce8037038a052c84182df128a02f402e9091024603cc5108a1d041a28a216fc0051dc24ddc08c873b1f56536c04993571ee90b5e016825506c250649974239847239d4741827d064a001c04f82d38fe20aec0e2910112d603d42ab829a847339d4741800704fa0b4c1b79255064a4c6c39e86bf0e760b5c16f82391b510b5e1928d97084a0b5a16fcfab084a054c8f387bb06fa0e8c61e8e1885af4c6c39d895f0a66424484b8e0703c6279a169c425064a4c6c39d8011000a367c7d5895f023214cc9dc809284fb39d413e82d305ad0b6601e87b485af001478c8cc51ba60d8401f8baf247e43c479642d384fa39d474180051e32374c75c93770e763eaca6d92551e5909f673a8e83094209f404f82d684fb39d4741800704fa4954212832526361cec84882d31b7236b49fe8dd885a7054c75f82bf947e3a3a13ec011000a42446e78005147e3a22067c36b019e066c10041df864a077c87f4201a13608041a540738d52024a003ce75000e00ec0398178841300146b14179800a394a039ce751d06001c1e6802f000a0c344ef4007800e01cc6a68073000e05e413e8e83084a4c6c39d8209056f49546c9420982a633f2039c2c702f1001e003817904fa3a0c0db802f13be47fc250835900e649541764073809a0afa003c17904fa3a0c01d80071ace109498d873b1a02054c92a8d6c800f09f4741803b1e2a3d8c0db80730942109498d89df000e531472e8d9d13b62d720bcc27d1d0600ec1cf81790412026c16982b71a9908260bc827d00763a0c6b7820909423d8a104c9df005632fa0bcc27d00760e7c741817901360b4c15b8c5f1a0a0d845d7803f0412361a15bc7f1064a0aec29984a1084a53146c984fd056e4392169c1b7005e4fbc95289de82f300ec6b7809b02f109f613e803b1d060b4c78692551a960c8c957869b1e4610946e881531ce50b4e13e82c7809a0dbc15fc09d1f610a0e169815284fb00ec741809b1b023d6c14192f70d3609f4673842500e60cec7d583251bf2407c4af81e30a66435c7c5427d9f5601cc6708df30686407c8788f8481b3013406c4229805608a201dce87058e40cc16c803b0072471401d8397058e00e473a8e83287a0b7c9ce93d306d20d1402a8331057e2ac41b1872f0f6209f4206851d24cd0b7e25084a91d710b1e01d91bd058e0b6601d8e751d060014731949907820cbc3a040038006001c15d42d38f6e11fc8f242c7807639d4741809f1fb603d41b28b7707821d047ea8fdb05be0b6416982c7137e25e44c4897f0ba21bca01dce7506a200ec1c5c0051a3100ee01d8035238a0e2c1a88d8887170d4401d8e751d06112c04e911f013a00d40bb838b07a90d4673a8005079e0f4c71a4341868252d41a843d3807600d48e28e75079e38e40db93bf1c390f3e73a8005036e00ec1e78011277e40cc731435187ea0d449e943cfa91a00ea1e6c0051af50d461be835085db374c1768f2c878f0014735430d89423dda0bbc4a902ed02ae250927a807700ec6aa8e75000a39ac01d8e751d06325c1b281b7207600ac35189df0f12127c1868393238a0f441eb80130102130c8eb91b70ac2313431480ab08d5) (ReplayFast.packedGroup 6 0x518a0a7cd671a0235b40028d630542053c6b542a19a7200146b1803f0a6a52c46b4836b096a0fa410c934925c604342768645011e47242be414f8b4208ec0a741dd800a35da069c6991d71031e02c876d018e034c09081dd000a10320eec1dd054200ac01f8439096a422c07a90f323161a6c0868fab21b2407c0f183d1072646ec16dd30106e20b6a150c005081d077600281dd05422eb478f42db89be0cf400a8017172a403430e843c854314d421c84b506e2422c8b080f50f161a9487941dd800a35e429a8005167e00fc1c9930106e20f4426184df23760cf400a8017172a0c2c21e4121800a398a069c0c700b2034c0908c47227637f2090c059018e311c069812103b9052636383aa824344ec77881492236043408882031d5d034e0698c470852374a069cc4701a503be00d892481a72eb40ee876d1e5a0e8416d835909824bc4009801d009e03bc8f8838108324f1c81782a10242078c06990f285b70eac3638eb883bb311c68e411f87420d9c260836707260e8408f82db067a4b0c00a81dd21c104a611d8d08818f01640638129000a1164a2e8dce88b3114ca2e8457800a3c6a229c03f0621111e01f8005077f0c446ba4129800a522a063c0590eda04a41c9844707a247141b283d721a2005400983bf08a200ac6dc80c71b5a469c6ea445186ca434471d803f29623872060d06b124a07dc06044478eda04a467c82c51a3d0c2e314861d0ab640346008784858b0d941e891c5077e004c00a83d70726031c2208fab0e760c3c1d641299b4600fc094802b01320a4c25b83ad1eda4c5c39d81b501ea0b147d59241203e26d40f1830b29fa4a54794430ba962192477942c5975a3cba13ccf2929623ae2094cd051b0600fca588d3a81db17ec16240c7887e041c9e580ed243a0c2c0948279018e498425e835485d311cc55f82e9214103060608128888303cc82e43dd87ba3b042538eba861f0ffc69e84a71a85016602c8c8700b20c3c186443b8c92394215ec54b057910ce8ec8040861f0c3c02c8e4280af264c493805712b50c3e02c81b3061d104e51f8e96861f0c3c209802b088200ac5a8803f07461db45e789c709fa15241ed82bd27623b2a15ec4a1084a10cc15e441399fe34dc01f94b127623572187c30f0876345401580a90d3a1cf4209844708a24d3c6dd4451805602a434e873d0d461e4c22580eb007e462c0868b511d9a3b3c29a83ad06ca127c87a4413965252ac725430f882600ac220802b061e111c70f80fd07e2446a226c203089304348c5444796a23b2a187c02b09420c3c98d444196a236ea209ccff1a6e00fc25783ad29621cec2098d5c8877128468a802b262e03ec705443787b610ce7d587350122120c0f1940e861f4c5c39e873b01ea1a747d59075036a49ac36d822103c6407c6e54059861e016418043919f560e42180c00519150166187830100b11076225879e86031db4180840119290c0620e81d5076a415407a8300884f00f4978430186021db41d0839706ca4d247cf8b77098212f416d913086034fcc9f883ad0e7a421c180845c872304641c883bc883b10742138c850853073c2718197216e4bc2213d13b1922320c0018c92849f03cc127441d989e10746298a3f18a91076627913b18c614d420e8c610aee31549a7873b1f564bc4101803d233510660de82af0831107603a82bb001a52c462a44158a8a486a1c8c57901250c3e02c830f080a1db420a839103aa0ed482a80f5083a109c257934f0e7a421c82183651f3e2ddc26183c1289650046db442780720e5c5b1836516ee0f043a082911b851076a068da687231054202876d076a0d9c5bb83c1072e00e420d81d520aa03d43a0803f083a52a49a78bc10e7630041c8441d83aa415407a87411c51106e1d082db0982443a20bc38306ca4b5a20ac415082d106607781b0882f2eb4689441580562eb45a88e1c88273eac8cd8202881f44ec6bb440d975a373a202cbad06850fde00283f6861f0c3c02c43fda0a652fa187c30f07fa101471680051cd252a401f8d23005608a407e918b0092043475882031d0110161878005080a00441c5802b01fa012473544058eda10061d183650982167c27e8549202e06421fecda9000a3f3c6cf430f861e1db420094a91c5a52a41fe8010880336a40028d9f0eda0ff61d1803906ce167c27e84c103224f7480b43f78046399a187c9a5000a383c7e78e18852303bc1d091f084af4ec418740599912388402c909103aa0fdc25782571b3a01d401f8e5b1c1a0e748e3842b2346168414843f787ee52a470643f7895e0eb439e90871b5e51346f543f1821a080e1d0820285b35334a53835905b10ef62129492861f0e8c0fe836b098107f62cf84fd0746475c0c8801b03fa0ef480b8591071e4ba2148c00f052109d69288263800a3c2a101d19d23a9016668b844b00b2161c644802b02be397a02ccd170896161c02c414f821635ba02cccb100b243ca0a0c113094a01dc19283c1078a0f0ca4b83db22b61f1429d853d0ed21dbc39890870d7e1b3c38593ad279e28540a04021977e072c2a28249055e06c4010814f02a2080c05c827504c60c3c5159147070218f49a1857287db00147a0416b82d637b21f5c0051ae50f9e1d082da87cb144428c906506fa4f4a1efc0051b3d0f4e0028f4e879f001478c4153a636)))) (q (q (q (ReplayFast.packedGroup 6 0x3d04764802d06c2377c01f86c701d60ea41019047089102fe1b080bf244a2f2a05fc361017e48949648bcd1b761cec39f803f20da4b7a05fc361005a12bc5e68dbb02ae497c22a9262816302fc02c812902820334058810f0736055499882a682ab0cc42d0810b1c05043e19885a102163722058c059017e04a40a080cd016236646d2829f054d02c60df8361064a37146e18db9006e4d9470380770862063c05840cd828201641b0803f019a0a54a5983310b42042c74140cd828201640aa803f06c252cc002876d1cfe3994066810f1d01055602c80111c5603347e78e2c8283050405f812905320f7a0a0c059017e04a40a084b5053200440ec839b005a0d840c8810526ca05540448017078225b4982821f04461c8413a4191800a383c73584b32941050602c80bf025205040b6c43907360c0c00282991cd1050606680050532399a094c05906c206e409480bf00b20504683809919f60a9c261816d1bee34220b6cd0719f60a9c1b0802d270a1cf439083370ba61d0c3c9873b000a340c58f8b1b064a13141b587e31a1a26542cf8d0b0a6a063c217864921be10b43ba857d02da1df427a41418252016401f8361032205042d08331030a00fc1b08d8f2966350a0c8c03f06c21db40668191296635040878010832300146ba810f1b1905066c594b31a7d04a602c83610372050405f8191025208e20c8c141017e01643b68191047607720f6c399074210e41b5822b2182049a0eecb5303d906460ee85a1073200b4120414180b2522400281911a0605047e78d0a832301640028141291202fc3b6819124a207be5ab8d7903db0a8425a821923aa0fa41b58313021a464c3538609083d064600294891aa63f3c6a4414180b252241b083ab0e7e1a5c0668cfd000a340c12a84c3005a0d840dd93f723a9033629a836107561d0c3c990c30e763eac01f82d3004a1a2491f905d01660a340f781ed0df102fe05f92510199043e27e83a30b3e0dac11884c10572181ca1b8190819b00142aa40cba762004205fc0cb017e0164066810f005a0d846cc8da5032e506c825411381f2044c8d78140821f0d8401680050756095439f84c31b3e366434b91d503a24fda066c0cb017e0164066810f1c5a00fc1b094b31d01043e02c802d06c209e42d08295021e415a14ac3310b42042c717427981fe0b5c13c406587420192066c059017e032c14a82f9006e0bbc7eb84dd01990bbe002836105de38aa17ed1d500210be602c80bf01960a541b0929d005a0d843b68339098638f45c381d90b42328c03242ef9cce533490583f11c2d0a5614a80ff06c20bbc391873f20ae48cc77f42ef832e00b41b0942e852b03fc71f427980ea00b41b0832518063cc460382ee81ff01d40168361064a14d41d5818f24c61a2439e8743089e410c3c9941f21860c82065c0cb017e016407f8dfb1b820a9c26189651ba503fe02c80cb017e00fc16b82788197016406580be819b151407f4065873a0194195829505f1032e06581970631032e6e9800508ee0d8401f8eb905fa3cb45fe8bf9247e00941b583e903de07b419080cd019628340df8a5c85fb00146f682d71e3102fe02c8361037202fa148c2e51a5902fe00280bf1f9e346213dc1851b2502fe02c8361017e06e41c540bf80b20d840dc80bf00b20d8404c827b05fa342213dc0591a3a02641b0827b00b202fc68e809906c20a4417ec36b0b422652148c3611a7e533490583f11a61074e0e9819723aa137485b4275807e1a54354929718ea024205fc059017e52241f581a9805a0d8419280051af22ce459e8d03075601d4931873d031e0c848219464817f0164a448d2300b2522405f83610a6a0eac39d873f0d2e06a41b0802d0e02130c0dd93f704e909ee1b5935f063909d619291d51a3e10944af8cf8835314d41b083ab0e861e4c861873b1f561cf4821802d0e0213142639263064a2d246828075007e0b4c012832120ba02440c7828d0abe0bf405981ed0c1e50a205fc0592912354c0168361064a14d41d58d4d19fa2cc459a92630e7a01d419090430dfe113c2af4059817e321c05f8e4300b202fc00281a91bba4f446e541a98352016405f803f000a11441888f42835302fc02c945d000a1db408f8f0280b302fc02c8e4881d73a4c0758ec90222446a05fc1a9017e32220d4c0bf060202fc02c8c8f27a232120c3cc4719e1031e7d58c9b04ee00348a040bf818e016405f8179029f46f409040bf818e01643b6814f1cae367401f8187017e102c71040bf820a10fc1e5839b07420fa425a90c1035241c425f80be830f0a641af905d1f561cec1d683ab007e061ca5893e705fd099e29a86af1f561e4c39d857d0afe0eb432281e3093e3f440d6414f807247146d1803f00720e5c0a794b1238a2e9c1488e76829f00e48e28e26818f031c0a78fcf04e9053e06381498eda100400292511c69031e06380590eda39746ce8099029e00ac0a485a104ce275c13d422b896a41c4115427b9ec6161c0af42678b42275c76a414982920c2c1338359007e52c472c80051ca603be8ea80ef024d099e01f800518463d3ca588267037a4754009801d00a2013c7879359278e09ea185c03f1daa004476c85351d6a065c2808bd91dba19741508ed7094e097c324946f1c0d0a8625a9346829300ac8ff83ab02921cec39f8bd317a2) (ReplayFast.packedGroup 6 0x26a40a5816280cb0d845d7806481432ebc6d34065864a0acc6ca4041808200a400280650142316c6318c4f18aa02a407e91e50d5e3eac3c9873b0f6e4ddc32282a118c103f608681190432318207bc1eb00ea001419283ab04b6063c9008743000201143c9870124c61edc26384c526220ecc87e40a9808202840148065189e318c62a800518b6317c9a781530e861cec63087931f560e8416a8fc709da00f489181dc81430194020802f014206dc29a92f713be1a8c34d86eb0f263eac86180a903d600ec8f28211026a2bda054c40318d902860148041192501de968811106c5019600280410092322a020c57700520d840588baf040a001405080410332340a020c02d06c250cc6d3402980ee001464580a90082423c0148013021219041ce83ef13ae130c283870106b20d4c1aa83872905010603b8c8f015203dc03282050082005c03b909112da078c07e8c6913ce320207ec077192103de0328205086602a2067d1d5015707340284065815201dc19880bf00ca060c055909101ed02ae03b83310b42042c65e4065815202fc1a280770aa22c5c06783590ee2004c05580fd0b42019207ec16101ef01dc6348c81211a067a067c0a9017e01dc2a880ab019e0ea439e873b0d7e3eac08a807718d21eeca0e40cf80ee06f2055c077190502a603b80230152319465d80ab019e33c463e94c307b232a2067c0230156154458b81ec8157008c03b80a918ca32ec0248ced24fa03f435086cd015604f467b40ab804601dc0548c65197633b493e869b0d7a3eac0868c7d0f760464654820319e102a60248077015231540558c610952033a054c0a90092154458b864102d20d64093802f00ee0f640ae8181262e03dc640418189524c1a0aec1810559049e0ae8126830301dc65b8123894e32f2055c23b015302ac03b80a918aa012462f84af18c2033e0678c4e815701dc0548c550092317c9a7873b1f5602ac1ac87710676313a055c0770152077462f40a9809201dc01780a9030202ac156931716a2076464c40a98092081405483590245074e0e58050815300bc03b83ab23fe1cf4125869d16a202a466241bfa6e650820ded3ed04ba413a0c0cce916a232da0b4c02f075627548ff4021a63e0082091c02303961dc4028c545003a01440d89185273d02a62a28fa9037e320203bc0770162081409180a9008200dc1ab412381622ebc1028123008200dc6cc412381622ebc03b8cf881ff0d846a08d0b2416533408681191a66080c6c640a98046348a04cc09927dd01de03b802d06c20eac8ff873d036a19042b140778162008c03b93ef1b5202661b083ab05a61cec1038c3080ef0d841d58baf0e7a1a746d192230439012605f80b100b20c943b68049015232cc04c8c4f1f9e31546308119095201dc1d6873b1f56024c075c1e328ed0266659809903720d6464180eb01fe0e8c26081fd0b3e048c127894e81ff0d641d184c118f207f42cf8ca7024604444a740eb99223254254802f298e324c29a83ad0e7a1d0c640869d0f2601f40da8c9721be078c99940a9809202fc0588059064a1db405480eb18aa317c63093f1084a313c03a80ff18a60b6403b40eb8eda016405880bf009202a4192802f01d6492c67480ab0e5a4c5a075caf9196a31b465b93f1084a05540fe91d71932093c01e918a8153008c0548c5518be31940b48c6081530cc40758331249616840c28cbc809302fc05880590eda01249d880a90542191425a83e9064a06f462a8c6318ca313c29a818127ce319a0c0c3a10e861cec3c98495030215f20dec1b906b203ba054c4b5087205741cc8641024e11ac1a6835928a501261d080bf016201643b6821f06b21dc42608013003a014402480a9198a073c9e39359060902a61ac8771003a51e41ac934909da1dc401e801d07d20e84054834d040604340e98c6318ca313c04781bd04cd074e20e925f23161a745918c6c815302a462a8c4f294e314a054c325005e02a434d8b5102bf32ec703940b1971012610f8359074213040eb8049196a317c01785a119de12cc98b80f503ca3262024c023043e0d643b8803d0092057c627820318ce043490993d682bf00bc0af80fd24421a7439e93d700460d643b8803d089a31fa0afc1d3195901260248c5518a628fc6274049805e3264054869b0d3a3eac35e873d051e057c02487bb1955087e64781dd869a314491a8c8283b34c7c662404998d631fc07d8048837f0514647415d873243042a083a105420f2c0ae85f705e101de6298c5518ca31846318077086212a4a6241838b42042c677418189da0b2a0b4cc4f07222eca0abcc6b18f64ff463e415598da32e465d80752989050608883a107d21dc49a4801d007a13b4133808e80cb2c3c0328cda82534ec4645410f864a0acc64040ff98c60c9400294c518b6095c63240eb8b42061467740cd807a10da05fcc87016302fc22580b100b200b41b0825524c60eac2e9873b1f56366c01f868905a6009482e923f02d20a340c186d30daa06043a385a7079102fe05f80b100b2366c16b8e30817f02c402c80cd017e35741668d36817f02c40668059017e3b2414d8f46819b02c40028059019a356c69b8d5901d6357c67f80ff27623582075c0b100b20d840028d59004633fca66920b07e234a2066c331017e0334011839f1bbe0b9407540cd800a)) (q (ReplayFast.packedGroup 6 0xac41aa81f305d100a66e68f111e263c54253837a804b0054a0680252122395c00a8059004601041d6873b1f560b9c87f80288083128482d4025802a01641028023019d005e00a80590082005c72d8d21004a02642c08e8527a208140f5837b093e3cc40878f368133028473c402586ce2c5c1d0811f004a13040da809901423cac7c8946d0a02052c271849b138e0ee412940a180562d447154099804a06d41b383a109822c5c08f802b007e08147e386a90d3a0264795946d09c60d6c24d4099a44238aa012c02b20ea1a6c7d590ff162e047c9d88f9116a23bea00bcb17002e008c01f8025013235b46b48fc70d5a3eac3b5873b2636359c1ec8d2b1ade268c69c4099804608140e9809907de275c1ec84dd0a2e141c1aa83db01623d9c74f80a11ed502c61ee837a813300ac0118205007e008404c8f671ec2089474f4099805600fc7e386a90d3a286403d402580460814012408b9ad20cd41bd4041962e01046d34049802a396a020c029002f0d9c59484db2742004c00b854d01da022c8984029802a3672012c1d323a9005604c80050082009400a80290162012466e93f5075a1cec7d5854b212245fc11e8ca0814310c41174049802a475c009804126d200a60248029000a009406380a118b64fd401789de814300a40638015014202fc04c40c7802a00a40248005004a4ec40658c5b005e06dc41c8cde817f0dac05940a1809200943548fab0d3a1cec4f283ad18ce129c6304049817e010400a824d0091010602080b1002a031c04c80a1075a1cec7d5835901670e8c2a591d709fa3ed401e80b30121031e04c80b1002a00140128c8b0746152c8eb84fd003a00f491f80b383c6444a058c015000a00940944015804a005464a40a1804a4a92014c029004a324a04cc02518d1012602480418602009600a836101620814020803f013e031c04c816d004a0eac39d8fab20ba0434059844101be036c09980a10321036e16b8eba8167041421f87cb23c1026604c803f000a02cc06d830f077e02861d184fd06d602841a740db9a8252c46c640b3813200b41b08941067200fc002923f0d120b4c01283ab03d2082c3a1873b0eba3eac82e810d0166036c1d284b5043204bc84080111af61914099867c81b7038c00281ee818f02c41028029013e00b41b0804112820ce401f801501fa031c34482d3004a0eac39d8fab012241740f480b3025e12dc1498395135e147c4d840c7805a0d844a08339007e001423b868905a600941d5817d02fe1d0c39d875d1f56024482e81e303d202cc506812f01fe264400880c701b619fc84d8f2081ff0d841d5873b1f5600fc04881e3000a3a149d8909881fb02c4102809f008200b41b08941067200fc07e868905a6009491f81e9096e0a4c1ca949507aa147c059812f136103f600a80b10052010404c80fd06620e7c0028361276200441f594cd052103f60028d7901fe361a06fc36107561cec7d582d7056e3cca06dd09b1e31031e1b0802d2866001478f8f7505ae06a2020c02901620814002809f0082367c1b0836b132a168c8eb84fd222200f40508409028d02860168361075e45744c9873f09860fe434b91570a59019625784a91bf501861cd82ea8083005400293391b5100560208061018e0814032809f022a07ac050839b01b604148f086b7011200540da8fdd243a04344e981a70dce52044978cad026e248a06dc04101420e6c0638115040a027c96280da8143045403a80c700ca02840308041064a4a941d694c50e861cec3c98fab0f6e479423f8ce921224fca06dc0db018e0194050806106620c940ff81011935036e06381eb00ea01940508061064a0eac0c792010e861cec2f887931f5603dc3db91e508fe2c42032c065000a0184020829917063302032c0412122036c06380050142018419280df06b2039c008806519b5036e030804101fa036c1c240e78ee24d2401e84ed1f8e472416a40df818e07ac03a80a100c20c941d5825b031e480439e873b001617c435f8fab01ee479411f8b0b15e2037c073410f8aee129c32485a3152d031e02090910082043c5c180a100c215dc08a812702461cec06380611921048e091812700c24f9ca424123824e01842bb8029064a381c65b843102460552093c041021e2e0c0028061198201040878127017e075495c801316b5049e020810f1706028400280610aee0c941d5873b04ee330414c8cc6822b0184634410f808242440508041017e0754030832501fa01d40878359022a32d46528127254a0bb46744127800a050466d411580c2043c1ac80fd00ea028429a8005064a0aec08a93fd095e4d3c6508ca7298a1d0c39d877107424d241f484230f263eac01e84ed011e46c42be411580c20c94014857702be1cec0cf410f81fa010405f81d500c20eac39d8fab021e32d46628ca502224824049800103c61c0402d94ed09860b0c96c410f8142018408740fd80c215dc014832518da055c63b40a1805201846494065a7fa3282030c04100520d8401680b10756081439e926320860f0404f80a100c20e6c032810527f2022431480a9836a507a032c04101620814014809f014201841cd92c5008202c41028029013e0284030853506c20eac39d8005175e0c946e78dad05324f946ea4061975e01940308d9880cb09542618baf00ca374c01b9101038a) (ReplayFast.packedGroup 6 0xb1467e4029802600940048d4f005235340048013002a016400b815319f100a60098d530013009400a8005001200a47a88de11eae129c1d6873b1f564b1c17a40298012005402c820506d600a401b803909fa0e8c7da82b9170607145d282010c12066c84182971b3a270c05584211f56127c9544039805200dc00a8059040a071404c801500b200a40128009007200fc00b80412962014c1bd81530091014e00a8eda8083005402c8029004a002401c8f671eba01041bd4039806e005402c8205038a00e404c8de2807300546f48de5002e0164102855126361cec28090911b5e502c6f48de50b4637ac32d8649123100a61b58009004a00540148053007202ac7d5873b075a129c72f4029804a002400a802900b1014e00a8dcc807300547884009804a00248de837127562ddc1e0845708a600146f68039002100268de801500b20d9c00484fd0746271c1cb8b77040a3e7c26f8025034a4e9c1fa8519013e0a4c02b400986ce00940298b7707823e7c261801500b2005c102809f1faa3f6c0da80f50e8239ec29a93c9236e3fec1968dc117b60022029cb7707823e7c261801500b2081400b809f1faa3f6c0da80f500a646dc9e487851f5643fc0328dc280a7005c7c68ef7095e4ea201cc01726ee1cf48438005136e39aa012c013002a016400b8025074200e4028836709824ec49a484fb00a646ac04080e701172c7405b408196aa02da029c013007200940288367002a016400b805301ce33f2029c013007200949d88d52807300949d880250072005402c820506d64d2404f81c5006e26a40438383212e0c249b94039804a4ec4012801500b2005c01c836b00a600e400a8e5c80a7039c6e64039807200941b38397067e13441d084c1067a038c1f39130804b004c00a8059000a005c029802500a2340c6bc803f21fe0dec29a825b0d520d648219161077635ea012c015000a00940408b831e1502068de802580a6005402c8005010237847a780251ea90206029801500b2001400b8205076e027c7ea81b5010214d41b88f9f09864f242ae8117096630cc0048dec810300141db8def1eea00fca5383b51d4d014e0298439074a0204858805081030b74029c0130716005400280531bc23d3c01f808103c6426c1314081802a00140488fab0e760a2a029c00500724eac0298bf12981013e49a85472261004e00a8059002e01e40db802b00fa004c02886a30d3a1e2439e808b075a127c0278371002e0e4c98083d10986134426f80810ac218a423580e32141022e00a8059002e06dc015807d0d461e2403c8051011602841c9930107a2130c9ea91ba814301e400a8059002e06dc015807d0d363eac00980050aa205ac4f98f8121fe37c2045c01500b2005c0db802b00fa1a8c3c4807900a20dc486780790056004c00283b7002a016400b81b70502005402c8017036e12bc7b6404f802a016400b81b700fa1a7439e8005009e005402c801713e627847b8404f800a3ddc98d8f7a8027005c00a805920761a8c37581b700a20d9c05680a100264f44271822123560df41c184c1045a022c38e84fd138e013c1f985270a5a06ac0bd81652262083c32b81f8811740ec34e873d0d363eac0588a37203d004e81d869d0e7a06dc015808b0e3a004c8e280b31e52278479740b386524c6c79a408b8056022a058cdff26363802050c0ad002a0164102801720761a7439e86a30f261e240db80050aa215dc29a87b925120eb42e680bf03ce02cc05040ad802a016400b8051015a0d9c1d084c120761a6c7d581b70056311c97893b107d2004c07180b11eda417424f810d07fa438a058cdff16a2371a056c367002e005402c903b0d3a1cf43518793036e14d43dc83ad0986127c1d092f107d24d2400984ed067e2ec42be408b9e66278479c4051802a00147298051002a016400b80b11a0200fc06380cb06b202b40458d6c815b35a46b784a7075a02b439d408b9a02031c04540cb84b648fc6b681e3074613f40a59434818f00fc06383592762039c6b640c784b64ec46b640b1802a016400b903b036e1a6c34e8fab0e7a031c058947121fe0d640558e5c818f031c9d88e5c818f40ec34e873d0d363eac35187930f1206dc01580050a6a1ee494490ff075a02fc2e68dbd093e079c0598b5107d215f48848de2817f06dc3dc903b0d461e2494485cd0f261bac0029283041e05f4059c68d262102862be86670141014600a800500a23c2a058cdbd26ee3792028c051002a016400b81e11a8e3734789802b207647fc34d8359015b3eac055d3b10165014600b801500a20162050c5a3000d01466a38dcd17d62f9c01d903a809305bc7b14017802e02f40248b7f002e0d0a012c02506f5012600b801502f100962568f56802f009400b8049274600540568cbe8093005c0248051240e005402c802318e633546688cd303d6279c98f8c9e80a30e84011801500b208140e38b7d1fc6014418481be8093005c11a8015197d00966498017802e012401c91c5002e012401c839706ce0cf47cf84d120f6009458b80a101560e8c2a589c71f6a0bac0f98625039206c2055c01500b2369c74290ff1f561cec795931b1e6102861b38b17083502661cd809f010d01260248025802e2c5c11b801500b208140e6802301560e742a2802502121b0432083ef0312141c28b84d9099e))) (q (q (ReplayFast.packedGroup 6 0x85201ac01b1a3d005e00d8003000235a469c80171aae4ddc00287430e76358c3c992551ada00a46804017800634e425480011a02005c08c92551ada14d41d694b10e7600347d5839127ca024c6b380eb1a55007e001817880370004020801b01c600d419291e300b20014032805700ba2dac036801f1bdd01b6008800527fa42446d8405d8002478c0088005147e478c02e40578002478c0028d9f0002478c02b801080d328fca1340658002478c0088065000a038c6f68c3900d201b41d6873b1f560d248f2811121223a8a036c00123c60044002944280d300048f183ce80cb00048f1830c80c3001484883a680b3000400d91e300220104001839f013a0fac1708005269e340c39d80391f560b941a583230676511201ac0010006478c0088059000a00d46b1405da122383a01ac005000609f200dc04100021db401a8031012e01840ca8fd303a20df41c09457288a035406b801b003a012c1bf815b0822017411982fb024a45144aa4061806a000404b803103420ddc00185b70eda52ec7e193c680b3000c1e94041887201041d280610082001400092551a31014e00091e3002101060208049850a0002020c00900020124020800300220c8c0028d591ac62ce459e809d1a0603dc0f583591f6200f40488fab0e764f9c6bd40498002478c1a5404180022d2c01ac00123c60e2a012c09707363f4a00bc209000701040028d9f0082005c1fb8002802f01040008049002e01e404e8053000a038c0018035004a01640db93c118720dcc78c81c300c603144a381111d45016600280010092038c0018c1305823c0a00bc04100a6001400080e30716053c225837321220164122801680b3014c02bca3f000a509a029c041002101468f18e7e809305240014041800249540014039947e00146964025a0660002001c0012066000a00ac1070681000e00180150241005e28084d6802b000489e80150006004200ac0150006001400b8f451bde3df451f8ea721224f046bc4017800a000c7338003002e00940028001287a373a012c4af075a42341cb8005000250f485284c3279206d482a81031d11005e00280150006005c6ee93c11a05005e00a809d095e0eb439d8535000600941de8005095e000405d8017036a4efc6ba4025800a0d2c9df8f1d1e05005e1ba84e323564f7c16490ef07ea00f41be84070fd6125200ac0030809004e94a8e0e800f4a54128906e8007000489e8001291a38f400480150aa2000c02f83ad0e7a421c8218025013a004c00380171e963d1c6ef8ec9096e192408c8a2d25762b6200bc5510026001c000836916ee0f0400b89b71e99009616f8000802f154400083691f3e004c261944b000d000e000804901c60da402680171c7200040048025291a010475f80031e650096000804901c601341b48025002f465400b81cf06d2013407680350296140401c841709d1009600480251c3a000c71d404986d2025c7cf94b516ed010600082df012e348a012c009004a010201cc369009a03b401c4041800201341b482df0342025c8338d3d002e4c6c261873d2086512c6a1402580124d3c39e873b2086009201cd16f035a07dc03491b50436419a012c535000201341b482df0342025c83380170986512c68683bd1b1d005e0268369220900560008205004a081400b80090aa200041b48f9f16ee004c26183c1000e0cb400a943d1e52374c1378eb8802f08140008017004b027416f4017801208142a8800106d23e7c5bb84c30782004c003832d096e00546ff8f8d1de604640368a2c802b185431793d7036a1cf482a908725c9004e000836916ee3e7c02683e50a0e419c1fa94728013478c000c015000200246444001804a00042c080130012323c00a8059002e06dc00493bf190500060028009191600e41b280010026002400b801500b201041eb90d10986260c6374041802a016400b81b700124a940738c6d277e31da01cc0091976000400a8059002e004c0db8009277e12a40c38cec8003005402c8013002e06dc00483ad0e7a1cec34e8fab00fa000464a8fc718d1004e009802580120c02009c025001200e462f8581002600940048c61189e005402c801718ca1e043a1873b0f2600a201cc013004a002400a8059189e318421284a1002e054c632931b0e76152c1d189c709fa033438e40299f560a0a012c01500b208140d94013988e00240098c4f18be00a41d6873b1f5600941b28771003a00f462a8091147e078c62982af20f10096009800918be0094014c009002612bc62a4025802600246328c4f002a01641d6873b1f56109c7e34013872e0e841f380e306ce3e7c5bb84c122190026009800900a200a40128581071500960098009000a3464004805106e20094009801500b2081404d802909fa0e8c38e89c72522130401e803909c608848d58383274e0fcc293852d035605940278657061e29b44da8599075a262c0f1873b0f4a343201cc029001201440098039008235344e383db0e3a00f41d184fd05790106004801319f900e600480250026353a014c009004a004c0028029088e340a014c009002a0164009802500a20d9c01493d1044246ac1be8383098208b401c8041011605dc1bd40418012004c69140398012014401493d1004a004c00a80591a0e36346c1935f06f500a600480510052004c0128d4f1666) (ReplayFast.packedGroup 6 0x10c08c843b002d010e0008013006a00a401d805f075a1cec021803100123d1c51f81611d29010e6ad83911ab900f600283ed07223d0a01dc005001200048f18d59023a090a014c03b005200d4009800500120004718807704de010c8f183d91d1900ee004800107f6004c01e826f03d600d468f809d000a0024011800123c612d401d8d7b12e60f5418d89870552099405c403d806a004c024800105c201348f1836d1aba12a408c93770876007a01ac013000a00240118001006a0114028802f16a200f47ba91e31f1a12a409d931680a70d5c0044051808a000400491d10046000c19191e30b4209ea022c03d006a004c0028001008a00bc5a88f1923c63ca42548699262d011601e8001001247440098d4d06964d3c39d839123c6353a021c3d91d1100f6659800880770004259832f07fd00d6004802300063c4c014c013000a000c0008f0b009a478c1b68f11095204649bb801f0c923c5200fc7430e761e4c39a8017a72a015a009c0130012005c04680230002015475f8bc9003e3acc12581eb043a1a8c34d86eb1f564dac108820f23ca3f1c1798043008a501200fc011002601e40048003000216848f181851d81004e02980131c5200240118e2d000200441b68e1f03d6007c717401780063882009c053000200248e880030b4206146a140098012369c000803b002e49540098009000201441378e84802700247268029002e000401d91e3002606e41ac804d01da00bc0048b17034201448d38e17006a2d4473c403b801202f2014c02900123932014c009000200140148031012e24cc73340298012348200fc2f70001005e0048e2a8027000c72d8009802e0004004807900260f7c13080590139004e6cc8009802e01e40008009040a06dc04e8013003e00bc4f289df28661a8c34d86eb1f5600a49df8839007609842548359093e00040198079040a0274071800500b606747d8803d011e0244904810d03c609ac83490d905a20ad4754405b86b200bc000803300f2081404e80e3000a05ac7bc8c3f087206747d8926d05a200f40479209021a10d47534029800201e4102809d04d9007e00b80090002004c00f8079040a0b1a009c00100b6495400b80090026279434d8fab0d461bac01789df036e00a441c84a900761c92014c00100b6495400b80090026279434d86a30f26478c75d80291c59016e00b8009036e004c017801110720f1a01dc1eb23ca04d410840138012005c0018001295e4bdc4ef801300b612a492a91e31852309401d8f6680b7005c00194af0026002497b800117a62f4401d92551db5004e0048017036e0014001801110723d5a004c01700f200040098009058e0004004801300b301341b7806c801338c470e80010026005c00d804d025a0d64076876d001204b41ac8001034200bc5a88e3b298612a498b80d31c1200d6a3b892520d607d41a389d312a1006e0018e3280270c3400b8343003600043b6801f002200bc1928033000a494499a814b09c2134c13582510a024f1c73294c3002630fc75385c121b60532009c011000a000429a830729624c5c01e91551f32398c00990e720d5006e1a18017003e004401780010eda001499a84e1078e12cc9f38b51262e1cec7d5812122aa2e6406e8014802f000400b80e3006a01841ef8001006a067400d801700b2019402e811926ee1cec7d5809303c6071484190950586016a02ec06501c60174000406581c60004030801080bb0174030c03106de0134076819d0f464244057917513ee4f0c1c482ab217d017600282691ee100d600d8017006a016403080011b2e001403293770e760174192853527ca0e32032c01b006a3752030c0011b2e0014001820d0a6a000c6f1909106be4fec6d7405d9292376201ac035002e017402c806500c209bc00280012122019c92a80691e31019e15f8f2c80c301949bb873b2962003400080672122018492a8413044d019e29a839127ca4244749406580ea0004008925500ca3afc0a98eb880cb000c7618ecf1d920c9413f405d8036005c75d80591e5228fca1540598092005a01ac001002e05d46cc8001002e025c0188933006a448407a8059002212a4a228271007a194202cc01b002e00d4000829d0736025c0188933002200147b880591d4a5334a538359007a3eda02cc37f000100d600d80170002025c0188933034200d400894b1007a3fb201ac001012e00c44998456802f000400b809d000a00d4681826119f900d60008017000a027400d803500b20984170801126ee52c408c8745007a1b3c03389ef1af5016600d8017013a00d402e8d3504de351201ac005000235d41308d4e802f005c688803500b200040328b21008208e2032c00100ca0ddc03e804d00d901f60028b3f1af2167c08c84a900021db40d094b126ee00f43a28f990d9e032406a80d7028607ec18a947c80cb073c002811900ea12a400083250a6a0eb4a6282bb29621cec218803d1f56024c0f1837700ca01b6076804080cb0fac9998d2c80b333e4000806500b20e2a032c001002e344401a8377023201d425483250a6a0eb415d94b10e861cec01e87930e6a01941f5947f00ad019600b80351a22046425483ad0e763eac04981e3064a01d4a62843128ee349a02ec0050002346402cd2551a45015e2be812b0911010601981670eda052c9e391b503ea)) (q (ReplayFast.packedGroup 6 0x1843b6805b002a01dc80f81e30382452c00e91d5008a1f2400c4029800e0184015876d00b6015c035801500de01dc07d814522361a6c34e81111f5602e487f901f06b2014c0f181c1229600743b88045010a0066892806c802b006400a800700ee014c030802900da1f2405580448053001c030802b00ee12d43b6805b087211dc1c983d1211646ec07a807b0d363eac02181e305b50066037800703d600640db87ad00c100660038c93040a006200ac015000e018200ac015003301bc01580a0802b0194003806100fa01bc29a80590132488c87b911b0d3601440868fab002a407a003c007003500560f1809a800f0054014805b00a2052c0dd8a5f006600643b68006805300a4032805b002a01640b88041008900a601491e300d240cc036801500b2530c0588050805340cc036802f002a016405b801b00b61db410b40158036020c1b6804d006602ec03f8331002a01e40144083817601fc0178331002a019c02c8053008a020c05b80f5016502ee03f8331002a00bc050806680ff01b405d8069206601bc8f18053013201143e786a90d3a01fc00d81b7291e01f205dc05900a6013c033806d29b640cc35480650d3a1d949b783c1003606dc89c807c817300ac01f86950d52442a03bc01b00d201dc03080b900560144973806481735174034807700a201b4a61805880ef01a403b8061005601bc1ec80b1014101de032807700c1021601581450d3e1a5c34d8fab04b205c47ff90cc80df013c0334043a03e02447d9804300dd020e58687ce809f006c00a805b0eda14040274043884e010a038c0f900a1018e3e382fa80470c9487d4015804601b403e8063276201c402f801500b2018c1d2802d008a02dc1ae84450372014c97b869b25fe0bac25a839e80e3005402a805900c60b740328071013e006c02981db00ba02e4041810300a101c600a806300b24ec402282dd00ca0d742cf807125620142038d3b1008a0e9421580bd0ebe513402e406380c60054038806900ca01de114805880e315dc00a832500be01a4031806500e2109402b806b005a00fc02e84a300ee0144963811b0e521aa435586ad0a6e14e484386970ed626dc242848707860f1432686910eea1cc435a87530e160a9407480a507c20d7412c9287256901de848805e80e3109425293af02321aa435690870d7e1dac243909100a251342cb917280c70054031803f00d202ec02981b722d20162031c05f1706006a00ac06100da018c017807900ee01140238015073e019402c80b7010a0b94034401580fa00bc05d805300b2279405b869b1f56152c00a406380be02fc03b804500ca016400d854b217e0a8c038806300a102fe142805e80ef49540304049809201da013c38902964c840e18027246e436a05ec32700ea1bf429991628177494400d40b9822203e4a268761027902de022918d00a102ce2a281cb055e09240b991c28093044402440b1818251da057c1d706a1025635e9323012902b60c686a9241102ae1b580ee814301f4029805700d60f3204dd43f071e091a04acfab0d7a02540ac80e480ef03cc03b404982320122000c00127c102660008980812700045a1408f80022d02046c0011afd022e0008b448103000462e407d800239c203bc0011dd501be0008ce280db000472a406b80022e7a034c0011cdd019e0008e7280cb000473640618002323202fc0011a3501760008e7480b700045d040598002389202bc0011735014e0008e4680a30004708404980023aaa022c0011cc1010e0008cd8807b000478b403b800235c201cc0011e1900d60008f24803f0004661401b800238da00bc0011a95004e0008d64802300045a3400980023682002c02d21fe1aa439081df0846474a001c3a108720b3a000c00100260de400440018006004c0048001225a005c00d802f000a2d446e940058036001400b80030026007c01a8dc109420ab2002c0170002000c0098011000a006c0178b511bf6478c6f6401180020044026801305fa370a00bc009000244b40018013002e010c00d94c707b236b200dc009000244b400d401f88ee002400985a10262372200bc009000244b4009834304763752001c03d002e000401d91e3007200240188377002645e407a82930086000c9bb873d0e8a1afc367811d1b4601bc3a08b5f02263652001c001001200e401d91e3002e0a4c01e804d06ee004c0018de31bd64c6c324801f023a0b8a021c0131b2d00f601e8017000200ec8f18039002637ec6e184af075a1d0c3a286eb0d9e004c00091e30012370c6fd800306ee013407680310aa22c5c8bc80f5096e380c061831b021603244a2904102f6064c10980d903c6409201ec001001200e48e880131b35005e0008017007100ee00983de8073004c67c40359b76004e0048001225a004a014c09d01e201aa009c01300a5005e1fd8008802700d40098003000200a400b803923c652bc5a8831f04de3ca201cc0170052004c00280031e16492c78c40178052004c0048001002e09bc01c803b023a3e3c1d6873b1f5647940888e148077004c00b826f1a3e00e600b8013000a002400091e30072047401d83ad0e763eac8f281111c1d00ee00091e30052004c00284af288500e601480350026002401183eb004200e200bc013005200d4000803b00be0eb43a1873b0f261cd401e804d06da) (ReplayFast.packedGroup 5 0x9000201940088015001e004c0058005000600340278007011a022c047801d010214d40f593371f8e00b40ef818b0c8a184c35486ab05421c8434b872b00760d7412c919909de0cdc19c80b50762131c7de4011800a001c0018205001e013c0468015013a005ca22804b28ae035c1bb8093006600440ce94bb24da496c0f58535003a4cdc32284b50386009c49282ab2102018c84a4015801a001c0028d1e80270014003945d002d002e002800700250016002800b087212d40848b83211600e2002c00b000a2e0c14c803c800b000c037800f001612d41cd801506ba042400240158006003c037800b096a0e6c0848b8314221f3c31486a9003e410c054892880172e0c00680348007000c00680688007014c00180150032006c01b81d1004a4d948de819700da016403080510222513c81a4003808a006425a80150736013c1d083e90542000c0058272801b001c02f800d0032014c8de802100d90036027806700b2003402e40219696003c192804f00ce14d4030803f0e5200ba006d4db03d60032007c00f00290076003803f008e0072007c00f00f900660008064801f0004032839d07c604240e680890932027a006c6ad0ed61abc3c98649095604649ca90de8017110c30f82ce800300540008477212201bc02c8051001a0082000d09100de01640348051094a0004030825f00b90006848805900e20144034800100de01d401891d1012e470403e806d0a6a0c9401181390d621b0c8dc800b03aa021c1c18018801b00a4006800f005310ac29a80ad014e002c36191b8804300ac034400180b24244010802b00de014c0f58071000201248f286a90d5a1afc3b5807d00a201a43cb9173094a002c052813f264a121c14483170c9e47b435a80d100aa027c0144021804200be8488050804301bc29a805303d60164010800d001f003c8d1402b80fa0054848802b00b201c4030805123a210ac0888053034604f402e402b80b200fc02a8015212215140e68afb073a016c0388029013e014402e842b0222468c2588095050e028c3af82a3036206bc0a882230656105405786290bc2118419985c0805342442a281cd03e225b40d881e30546024435486bf22e60142010c111031a01ca00ec08123c600ea00cc2a301c2476a00ac05f000f006400a800700ca018400e8021008a1f249d1806c8043001c00c8065002a08ec03b401d800e018403b801900ca12d400a843900de014c87f86a9003a08ec022401d87324e8c036835d0f21006600a806f0aee00a40288021000e018400c86a90d3a488c02c4019800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30741 : (runProg 6 (evenMask 217) (s30741,get4 s30741 0) p30741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h39 h56 h71 h74 h80 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1189 85),Z5137,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2259 108),(R Z6382 u18 18),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3074 u52 52),(R Z7165 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z287,Z4400,Z287,Z287⟩,⟨(R u27 Z1396 27),(R Z5504 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,(R (R Z6748 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3317,(R (R Z7285 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4672,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u91 Z1580 91),Z5993,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2630 116),(R Z6891 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3577,(R Z7502 u18 18),Z3577,Z3577⟩⟩,⟨⟨(R Z1010 u18 18),(R Z4846 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1891 101),(R (R (R Z6176 u10 10) u74 74) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7015 u104 104) u128 128),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,⟨Z3791,(R Z7796 u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,(R Z5218 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2275 108),Z6547,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7192 u10 10) u74 74) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4476,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1428 91),(R Z5634 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,Z6770,Z2437,Z2437⟩,⟨Z3376,(R Z7361 u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4732,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u94 Z1634 94),(R Z6032 u71 71),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2691 116),(R (R Z6914 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3633,(R (R Z7538 u18 18) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u116 Z1034 116),(R Z4873 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1995 101),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 Z2898 116),(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4228,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5381,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6597 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3204 94),(R (R (R (R Z7214 u10 10) u18 18) u74 74) u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u91 Z550 91),Z4548,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1531 94),(R Z5798 u56 56),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2537,(R Z6797 u18 18),Z2537,Z2537⟩,⟨Z3446,(R (R (R Z7410 u18 18) u80 80) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R Z801 u8 8),(R Z4765 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1762,(R Z6069 u104 104),Z1762,Z1762⟩,⟨(R u101 Z2732 101),(R Z6944 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3692,Z7654,Z3692,Z3692⟩⟩,⟨⟨(R u85 Z1125 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2117,Z6276,Z2117,Z2117⟩,⟨(R u121 Z2945 121),(R (R Z7076 u71 71) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3877⟩⟩,⟨⟨⟨Z184,Z4304,Z184,Z184⟩,⟨(R u91 Z1378 91),Z5470,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),Z6726,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3262 u128 128),(R (R (R Z7257 u10 10) u74 74) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z630,Z4612,Z630,Z630⟩,⟨(R u94 Z1547 94),Z5862,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2582 116),(R Z6857 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3538,(R Z7455 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z933,(R Z4803 u8 8),Z933,Z933⟩,⟨Z1831,(R Z6105 u71 71),Z1831,Z1831⟩,⟨(R (R Z2779 u38 38) u56 56),Z6980,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3743,Z7757,Z3743,Z3743⟩⟩,⟨⟨(R u94 Z1141 94),Z5090,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2194 u44 44),(R (R Z6345 u80 80) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2977 121),(R Z7128 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4084,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1203,Z5163,Z1203,Z1203⟩,⟨(R u108 Z2263 108),(R Z6394 u18 18),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R (R Z7174 u10 10) u18 18) u74 74),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4416,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1400 27),Z5508,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2407 u39 39),(R (R Z6754 u10 10) u74 74),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3327,(R Z7311 u18 18),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z717 94),Z4688,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1590 91),(R Z5999 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2675 116),(R Z6898 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3591,(R Z7507 u18 18),Z3591,Z3591⟩⟩,⟨⟨(R Z1014 u52 52),(R (R Z4855 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1896 101),(R (R Z6185 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,(R Z7026 u128 128),Z2839,Z2839⟩,⟨Z3816,(R (R Z7811 u104 104) u128 128),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z35,Z4160,Z35,Z35⟩,⟨Z1243,(R Z5264 u56 56),Z1243,Z1243⟩,⟨(R u37 Z2284 37),Z6551,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,(R (R (R Z7197 u10 10) u74 74) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z443 65),(R Z4500 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5734 u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2444,Z6777,Z2444,Z2444⟩,⟨Z3384,(R Z7369 u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4751 u8 8),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6038,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2695 116),Z6920,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,(R Z7552 u18 18),Z3644,Z3644⟩⟩,⟨⟨(R u85 Z1077 85),(R Z4882 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z6213 u10 10) u74 74),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z2925 57),(R (R (R Z7051 u10 10) u71 71) u74 74),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4248,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5401,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6688 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R (R Z7232 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z565,Z4564,Z565,Z565⟩,⟨(R u94 Z1535 94),Z5814,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2562 u52 52),(R Z6804 u18 18),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3469,(R Z7428 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z859 65),(R Z4774 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1786 u39 39),Z6077,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u101 Z2740 101),(R Z6950 u18 18),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3710,Z7675,Z3710,Z3710⟩⟩,⟨⟨(R u94 (R u85 Z1129 85) 94),(R Z5038 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6295 u18 18) u80 80),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2949 57),(R (R (R Z7081 u71 71) u80 80) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3882⟩⟩,⟨⟨⟨Z189,Z4332,Z189,Z189⟩,⟨(R u91 Z1382 91),Z5474,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R (R (R Z6731 u10 10) u71 71) u74 74),Z2374,Z2374⟩,⟨Z3268,(R (R Z7263 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z644,Z4628,Z644,Z644⟩,⟨(R u94 Z1551 94),(R Z5958 u71 71),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2587,Z6869,Z2587,Z2587⟩,⟨Z3546,(R (R Z7462 u80 80) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u27 Z941 27),(R Z4807 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,(R Z6134 u71 71),Z1848,Z1848⟩,⟨Z2797,Z6996,Z2797,Z2797⟩,⟨Z3752,(R Z7762 u128 128),Z3752,Z3752⟩⟩,⟨⟨Z1156,Z5099,Z1156,Z1156⟩,⟨(R u108 Z2201 108),(R Z6362 u18 18),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2981 121),(R Z7135 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5187 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2267 108),Z6458,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4436,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u27 Z1404 27),Z5550,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,(R (R Z6759 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3341,Z7334,Z3341,Z3341⟩⟩,⟨⟨Z726,Z4704,Z726,Z726⟩,⟨(R u91 Z1597 91),Z6009,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2680 116),(R (R (R Z6902 u10 10) u74 74) u80 80),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3596,(R Z7526 u18 18),Z3596,Z3596⟩⟩,⟨⟨(R u116 Z1022 116),(R Z4860 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6195 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2854,Z7034,Z2854,Z2854⟩,⟨Z3823,Z7840,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4176 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1247,Z5318,Z1247,Z1247⟩,⟨(R u37 Z2291 37),(R Z6571 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3180 u30 30),(R (R (R Z7203 u10 10) u18 18) u74 74),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u27 Z515 27),Z4516,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5770 u56 56),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2451,(R Z6783 u80 80),Z2451,Z2451⟩,⟨Z3390,(R Z7397 u128 128),Z3390,Z3390⟩⟩,⟨⟨Z783,(R Z4755 u8 8),Z783,Z783⟩,⟨Z1712,(R Z6045 u18 18),Z1712,Z1712⟩,⟨(R u116 Z2699 116),Z6929,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3661,(R Z7558 u18 18),Z3661,Z3661⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z4886 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2067 57),(R (R Z6224 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R Z7059 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4272,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1344 94),Z5445,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2336,(R (R Z6714 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3233,(R (R (R Z7237 u10 10) u74 74) u128 128),Z3233,Z3233⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4580,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1539 94),Z5840,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2570 116),Z6842,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3479,(R Z7444 u80 80),Z3479,Z3479⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4781 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1813,Z6090,Z1813,Z1813⟩,⟨Z2753,(R Z6956 u18 18),Z2753,Z2753⟩,⟨Z3716,Z7736,Z3716,Z3716⟩⟩,⟨⟨Z1133,Z5079,Z1133,Z1133⟩,⟨(R u108 Z2154 108),(R Z6309 u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2953 57),(R (R (R Z7087 u18 18) u71 71) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z193,Z4360,Z193,Z193⟩,⟨(R u91 Z1387 91),Z5480,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,(R Z6736 u71 71),Z2379,Z2379⟩,⟨Z3276,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3276,Z3276⟩⟩,⟨⟨(R Z669 u69 69),Z4648,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1558 27),Z5965,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2613,Z6876,Z2613,Z2613⟩,⟨Z3564,(R Z7476 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u91 Z971 91),(R Z4812 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6150 u71 71),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2803,(R Z7001 u104 104),Z2803,Z2803⟩,⟨Z3763,Z7782,Z3763,Z3763⟩⟩,⟨⟨(R Z1169 u21 21),Z5109,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2250 108),(R Z6368 u18 18),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7144 u71 71) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R Z4033 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1232,Z5192,Z1232,Z1232⟩,⟨(R u108 Z2271 108),Z6534,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3132 121),(R (R Z7186 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4460,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1424 91),Z5570,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2432,(R Z6764 u80 80),Z2432,Z2432⟩,⟨Z3359,Z7353,Z3359,Z3359⟩⟩,⟨⟨Z733,(R Z4719 u56 56),Z733,Z733⟩,⟨Z1616,(R Z6026 u128 128),Z1616,Z1616⟩,⟨(R u116 Z2686 116),(R (R Z6908 u10 10) u74 74),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3616,(R Z7533 u18 18),Z3616,Z3616⟩⟩,⟨⟨Z1029,(R Z4866 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1939 101),(R (R Z6200 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,(R (R (R (R Z7039 u10 10) u18 18) u71 71) u74 74),Z2858,Z2858⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4192,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1253,Z5326,Z1253,Z1253⟩,⟨(R u101 Z2304 101),Z6580,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3194 94),(R (R (R Z7209 u10 10) u18 18) u74 74),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u91 Z541 91),Z4532,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1527 94),(R Z5785 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u57 Z2490 57),(R Z6790 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3437,(R (R Z7405 u18 18) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z790,(R Z4759 u8 8),Z790,Z790⟩,⟨(R Z1735 u38 38),Z6065,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2708 37),(R Z6936 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3670,(R (R Z7566 u18 18) u128 128),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4892 u8 8),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u121 Z2093 121),Z6254,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),(R (R (R Z7068 u18 18) u71 71) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3873⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4288,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1364 27),Z5452,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2348,Z6721,Z2348,Z2348⟩,⟨Z3257,(R (R Z7252 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4596,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u94 Z1543 94),(R Z5849 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2578 116),(R Z6848 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3512,(R Z7450 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z929,(R Z4789 u8 8),Z929,Z929⟩,⟨Z1818,(R Z6098 u128 128),Z1818,Z1818⟩,⟨Z2771,Z6973,Z2771,Z2771⟩,⟨Z3722,(R Z7742 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z1137,Z5085,Z1137,Z1137⟩,⟨(R Z2168 u74 74),(R (R Z6319 u80 80) u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2973 121),(R (R Z7093 u18 18) u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z247,Z4380,Z247,Z247⟩,⟨(R u91 Z1392 91),Z5496,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,(R Z6743 u71 71),Z2388,Z2388⟩,⟨(R Z3285 u56 56),(R (R Z7280 u10 10) u74 74),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z675,(R Z4659 u56 56),Z675,Z675⟩,⟨(R u27 Z1565 27),(R Z5972 u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2621 116),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3570,(R (R Z7482 u80 80) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z985,(R (R Z4834 u8 8) u56 56),Z985,Z985⟩,⟨(R u37 Z1885 37),(R (R Z6170 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2821,Z7007,Z2821,Z2821⟩,⟨Z3783,Z7789,Z3783,Z3783⟩⟩,⟨⟨(R u85 Z1178 85),Z5114,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2255 108),(R Z6377 u18 18),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4044 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4068,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1199 u71 71),Z5154,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2260 108),(R Z6389 u18 18),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7166 u71 71) u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z294 u69 69),Z4404,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5505 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2403 u39 39),(R (R (R Z6749 u10 10) u74 74) u80 80),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3319,(R (R (R Z7286 u10 10) u74 74) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z705 94),Z4676,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1584 91),Z5994,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R Z6892 u71 71),Z2639,Z2639⟩,⟨Z3578,(R Z7503 u18 18),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R Z4847 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 Z1892 101),(R (R (R Z6177 u10 10) u18 18) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7022,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,⟨Z3792,(R Z7803 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1237,Z5219,Z1237,Z1237⟩,⟨Z2276,Z6548,Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R (R (R Z7193 u10 10) u74 74) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z406,Z4480,Z406,Z406⟩,⟨Z1447,Z5671,Z1447,Z1447⟩,⟨Z2438,(R Z6771 u104 104),Z2438,Z2438⟩,⟨Z3378,Z7364,Z3378,Z3378⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4737 u8 8),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6034 u10 10) u74 74),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2692 116),(R (R Z6915 u10 10) u74 74),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3635,(R (R Z7540 u18 18) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u116 Z1035 116),(R Z4874 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1996 101),(R (R Z6209 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7047 u10 10) u71 71) u74 74),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4232,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5383,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),(R Z6599 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3205 u128 128),(R (R Z7228 u10 10) u74 74),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4552,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1532 94),Z5804,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2541,(R (R Z6798 u18 18) u104 104),Z2541,Z2541⟩,⟨Z3449,(R Z7424 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R Z802 u8 8),(R Z4766 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1763,(R Z6070 u104 104),Z1763,Z1763⟩,⟨(R u101 Z2734 101),(R (R Z6945 u80 80) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3694,Z7655,Z3694,Z3694⟩⟩,⟨⟨(R u94 (R u85 Z1126 85) 94),(R Z4901 u8 8),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨Z2122,Z6282,Z2122,Z2122⟩,⟨Z2946,(R (R Z7077 u71 71) u80 80),Z2946,Z2946⟩,Z3879⟩⟩,⟨⟨⟨Z185,Z4308,Z185,Z185⟩,⟨(R u91 Z1379 91),Z5471,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z6728,Z2367,Z2367⟩,⟨Z3263,(R (R Z7259 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z640,Z4616,Z640,Z640⟩,⟨(R u94 Z1548 94),(R (R Z5886 u10 10) u74 74),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2583 116),(R Z6858 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3540,(R Z7458 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z934,(R Z4804 u8 8),Z934,Z934⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6112 u71 71) u80 80),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2781,Z6992,Z2781,Z2781⟩,⟨Z3746,(R Z7758 u128 128),Z3746,Z3746⟩⟩,⟨⟨Z1148,Z5093,Z1148,Z1148⟩,⟨(R Z2195 u44 44),(R (R Z6347 u80 80) u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7131 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4009 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1206,Z5176,Z1206,Z1206⟩,⟨(R u108 Z2264 108),(R (R Z6399 u18 18) u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3105,(R (R Z7176 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z298 u69 69),Z4420,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1401 27),Z5526,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,(R (R Z6755 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3331,(R Z7314 u18 18),Z3331,Z3331⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4692,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1591 91),Z6005,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2677 116),(R Z6899 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3593,(R Z7522 u18 18),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R Z4856 u8 8),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u101 Z1898 101),(R (R Z6186 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2841,Z7028,Z2841,Z2841⟩,⟨Z3817,(R (R Z7817 u104 104) u128 128),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4164,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1244,Z5276,Z1244,Z1244⟩,⟨(R u37 Z2285 37),Z6562,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3160,(R (R (R Z7199 u10 10) u74 74) u80 80),Z3160,Z3160⟩⟩,⟨⟨(R u65 Z447 65),Z4504,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5749 u56 56),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2445,(R Z6778 u128 128),Z2445,Z2445⟩,⟨Z3385,(R Z7372 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z778,(R Z4752 u8 8),Z778,Z778⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6041 u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2696 116),Z6922,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3645,(R Z7554 u18 18),Z3645,Z3645⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z4883 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R Z6216 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2926 57),(R (R (R (R Z7052 u10 10) u71 71) u74 74) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5406,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩,⟨Z3220,(R (R Z7233 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨Z570,Z4568,Z570,Z570⟩,⟨(R u94 Z1536 94),(R Z5819 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2563 u18 18) u52 52),Z6823,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3470,(R Z7429 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4776 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1787 u39 39),Z6078,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6951 u18 18) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3712,Z7676,Z3712,Z3712⟩⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),Z5073,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u108 Z2144 108),(R Z6301 u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2950 57),(R (R Z7083 u18 18) u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3883⟩⟩,⟨⟨⟨Z190,Z4336,Z190,Z190⟩,⟨(R u91 Z1383 91),Z5475,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R Z6732 u71 71),Z2376,Z2376⟩,⟨Z3270,(R (R (R Z7264 u10 10) u74 74) u128 128),Z3270,Z3270⟩⟩,⟨⟨(R Z665 u69 69),(R Z4636 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1552 94),(R (R Z5961 u10 10) u74 74),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2592,Z6871,Z2592,Z2592⟩,⟨Z3550,(R (R Z7463 u80 80) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4809 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6136 u71 71),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2800,Z6998,Z2800,Z2800⟩,⟨Z3754,(R Z7768 u128 128),Z3754,Z3754⟩⟩,⟨⟨Z1158,Z5100,Z1158,Z1158⟩,⟨(R u108 Z2205 108),(R Z6363 u18 18),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2982 121),(R (R Z7136 u71 71) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5188 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2268 108),Z6460,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3117 57),(R (R Z7182 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4444,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1421 91),Z5557,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2429,(R (R Z6761 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩,⟨⟨Z728,Z4708,Z728,Z728⟩,⟨(R u91 Z1598 91),Z6010,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2682 116),(R (R (R Z6903 u10 10) u18 18) u74 74),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3613,(R Z7529 u18 18),Z3613,Z3613⟩⟩,⟨⟨(R u116 Z1025 116),(R Z4861 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1936 101),(R (R Z6196 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2855,(R Z7036 u128 128),Z2855,Z2855⟩,⟨Z3824,(R Z7841 u128 128),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4180,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1248,Z5321,Z1248,Z1248⟩,⟨(R u37 Z2294 37),Z6577,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3181 u30 30),(R (R (R Z7205 u10 10) u18 18) u74 74),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u27 Z518 27),Z4520,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1483 94),Z5773,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2455,(R (R Z6785 u80 80) u104 104),Z2455,Z2455⟩,⟨Z3403,(R (R Z7399 u18 18) u80 80),Z3403,Z3403⟩⟩,⟨⟨Z784,(R Z4756 u8 8),Z784,Z784⟩,⟨Z1726,(R Z6046 u18 18),Z1726,Z1726⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,⟨Z3663,(R Z7559 u18 18),Z3663,Z3663⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u57 Z2070 57),(R (R Z6225 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2934 121),(R Z7062 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3864⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4276,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u94 Z1351 94),Z5448,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2341,Z6715,Z2341,Z2341⟩,⟨Z3234,(R (R Z7248 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R Z590 u44 44),Z4584,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1540 94),Z5841,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2571 116),Z6843,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3508,(R (R Z7445 u80 80) u104 104),Z3508,Z3508⟩⟩,⟨⟨Z918,(R Z4782 u8 8),Z918,Z918⟩,⟨Z1814,Z6092,Z1814,Z1814⟩,⟨Z2758,(R Z6957 u18 18),Z2758,Z2758⟩,⟨Z3718,Z7738,Z3718,Z3718⟩⟩,⟨⟨Z1134,Z5081,Z1134,Z1134⟩,⟨(R u108 Z2155 108),(R Z6311 u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2954 57),(R (R Z7089 u18 18) u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4364,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1388 91),Z5485,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,(R Z6738 u71 71),Z2380,Z2380⟩,⟨Z3277,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3277,Z3277⟩⟩,⟨⟨(R Z670 u69 69),Z4652,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1559 27),Z5966,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2616 u52 52),(R Z6877 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3566,(R Z7477 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u91 Z973 91),(R Z4819 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1859 108),(R Z6157 u71 71),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2804,Z7003,Z2804,Z2804⟩,⟨Z3775,Z7784,Z3775,Z3775⟩⟩,⟨⟨(R Z1170 u21 21),Z5110,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2252 108),(R (R Z6369 u18 18) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7146 u71 71) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4035 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1233,Z5193,Z1233,Z1233⟩,⟨(R u108 Z2272 108),Z6536,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4464,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1425 91),Z5575,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2433,(R Z6765 u18 18),Z2433,Z2433⟩,⟨Z3372,Z7356,Z3372,Z3372⟩⟩,⟨⟨Z739,(R Z4720 u56 56),Z739,Z739⟩,⟨Z1626,(R Z6029 u71 71),Z1626,Z1626⟩,⟨(R u116 Z2687 116),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3619,(R Z7534 u18 18),Z3619,Z3619⟩⟩,⟨⟨(R u116 Z1030 116),(R Z4867 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1940 101),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u116 Z2886 116),(R (R (R Z7041 u10 10) u71 71) u74 74),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5353,Z1254,Z1254⟩,⟨(R u101 Z2307 101),Z6582,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,(R (R (R Z7210 u10 10) u18 18) u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z544 91),Z4536,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1528 94),Z5786,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u57 Z2503 57),(R Z6791 u80 80),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3439,(R (R Z7406 u18 18) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z793,(R Z4761 u8 8),Z793,Z793⟩,⟨Z1759,Z6066,Z1759,Z1759⟩,⟨(R u37 Z2712 37),(R Z6940 u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3689,Z7646,Z3689,Z3689⟩⟩,⟨⟨(R u85 Z1122 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2096 121),Z6258,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R Z7070 u71 71) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4292,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1366 27),Z5453,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2350 u38 38),Z6722,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3258 u128 128),(R (R Z7254 u10 10) u74 74),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u94 Z1544 94),Z5850,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2579 116),Z6850,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3514,(R Z7451 u80 80),Z3514,Z3514⟩⟩,⟨⟨Z930,(R Z4792 u8 8),Z930,Z930⟩,⟨Z1819,(R (R (R Z6101 u10 10) u71 71) u74 74),Z1819,Z1819⟩,⟨(R (R Z2774 u38 38) u56 56),Z6976,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3724,(R (R Z7747 u104 104) u128 128),Z3724,Z3724⟩⟩,⟨⟨(R u94 Z1138 94),Z5086,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2170,(R Z6325 u80 80),Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R (R (R Z7094 u18 18) u71 71) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4384,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z5497,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R Z6745 u71 71),Z2389,Z2389⟩,⟨(R Z3288 u56 56),(R (R Z7281 u10 10) u74 74),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z680,(R Z4660 u56 56),Z680,Z680⟩,⟨(R u27 Z1566 27),(R Z5974 u18 18),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2623 116),(R (R Z6886 u71 71) u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3572,(R Z7486 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z989,(R Z4842 u8 8),Z989,Z989⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z6172 u10 10) u74 74),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2824,(R Z7008 u128 128),Z2824,Z2824⟩,⟨Z3784,(R Z7790 u128 128),Z3784,Z3784⟩⟩,⟨⟨Z1181,(R Z5134 u56 56),Z1181,Z1181⟩,⟨(R u108 Z2256 108),(R Z6378 u18 18),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7158 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,Z5156,Z1201,Z1201⟩,⟨(R u108 Z2261 108),(R Z6390 u18 18),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7171 u71 71) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4408 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z1398 27),Z5506,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2404 u39 39),(R (R (R Z6750 u10 10) u18 18) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3321,(R (R Z7290 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z706,(R Z4680 u56 56),Z706,Z706⟩,⟨(R u91 Z1585 91),(R Z5997 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,(R Z6895 u71 71),Z2646,Z2646⟩,⟨Z3579,(R (R Z7504 u18 18) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1012 u18 18) u52 52),(R Z4849 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u101 Z1894 101),(R (R (R Z6178 u10 10) u18 18) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2837,Z7024,Z2837,Z2837⟩,⟨Z3810,(R Z7806 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1241,Z5220,Z1241,Z1241⟩,⟨(R u37 Z2278 37),Z6549,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7194 u10 10) u74 74) u80 80) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4488,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5689 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2439,Z6773,Z2439,Z2439⟩,⟨Z3380,Z7365,Z3380,Z3380⟩⟩,⟨⟨(R Z773 u80 80),(R Z4741 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6036 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2693 116),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3641,(R (R Z7541 u18 18) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1036,(R Z4876 u8 8),Z1036,Z1036⟩,⟨(R u101 Z1998 101),(R (R Z6210 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2915 57),(R (R (R Z7048 u10 10) u71 71) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4240 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5388,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),Z6654,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3211,(R (R Z7229 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z555 91),Z4556,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1533 94),Z5805,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2547,(R Z6800 u18 18),Z2547,Z2547⟩,⟨Z3456,(R Z7425 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z803 u8 8),(R Z4767 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1765,(R Z6071 u104 104),Z1765,Z1765⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6947 u18 18),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3696,Z7658,Z3696,Z3696⟩⟩,⟨⟨(R u85 Z1127 85),Z4988,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2134,Z6286,Z2134,Z2134⟩,⟨(R u57 Z2947 57),(R (R Z7079 u71 71) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩,⟨⟨⟨Z186,Z4312,Z186,Z186⟩,⟨(R u91 Z1380 91),Z5472,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z6729,Z2368,Z2368⟩,⟨Z3265,(R (R Z7260 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z642,Z4620,Z642,Z642⟩,⟨(R u94 Z1549 94),Z5954,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2584,(R Z6861 u104 104),Z2584,Z2584⟩,⟨Z3543,(R Z7459 u80 80),Z3543,Z3543⟩⟩,⟨⟨Z935,(R Z4805 u8 8),Z935,Z935⟩,⟨(R u108 Z1846 108),(R (R Z6114 u18 18) u71 71),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2790,(R Z6993 u104 104),Z2790,Z2790⟩,⟨Z3749,Z7760,Z3749,Z3749⟩⟩,⟨⟨Z1154,Z5095,Z1154,Z1154⟩,⟨(R u108 Z2197 108),(R Z6355 u18 18),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2979 121),(R Z7132 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1212,Z5180,Z1212,Z1212⟩,⟨(R u108 Z2265 108),(R (R Z6400 u18 18) u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3106 57),(R (R Z7178 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z317,Z4428,Z317,Z317⟩,⟨(R u27 Z1402 27),Z5529,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2415,Z2415⟩,⟨Z3337,(R Z7315 u18 18),Z3337,Z3337⟩⟩,⟨⟨Z724,(R Z4696 u56 56),Z724,Z724⟩,⟨(R u91 Z1592 91),Z6006,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2678 116),(R (R Z6900 u71 71) u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3594,(R (R Z7523 u18 18) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z1018,(R Z4858 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1899 101),(R (R Z6193 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,Z7029,Z2850,Z2850⟩,⟨Z3818,Z7835,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1245,(R Z5294 u56 56),Z1245,Z1245⟩,⟨(R u37 Z2287 37),(R Z6569 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3170,(R (R (R Z7200 u10 10) u74 74) u80 80),Z3170,Z3170⟩⟩,⟨⟨(R u65 Z450 65),Z4508,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1477 94),Z5760,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2449,(R (R Z6779 u18 18) u80 80),Z2449,Z2449⟩,⟨Z3386,Z7383,Z3386,Z3386⟩⟩,⟨⟨Z780,(R Z4753 u8 8),Z780,Z780⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6042 u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2697 116),Z6923,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3649,(R Z7555 u18 18),Z3649,Z3649⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z4884 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z6221 u10 10) u74 74),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2929 57),(R (R Z7054 u18 18) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4264,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u30 30),Z5415,(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,⟨Z2332,(R Z6710 u128 128),Z2332,Z2332⟩,⟨Z3221,(R (R Z7235 u10 10) u74 74),Z3221,Z3221⟩⟩,⟨⟨Z582,Z4572,Z582,Z582⟩,⟨(R u94 Z1537 94),Z5829,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R (R Z2565 u18 18) u52 52),Z6826,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3472,(R Z7431 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z866 65),(R Z4777 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1788 u39 39),Z6080,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6953 u18 18),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3713,Z7680,Z3713,Z3713⟩⟩,⟨⟨(R u85 Z1131 85),Z5074,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2145 108),(R Z6303 u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),(R (R Z7085 u18 18) u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3886⟩⟩,⟨⟨⟨Z191,Z4348,Z191,Z191⟩,⟨(R u91 Z1384 91),Z5478,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,(R (R Z6733 u71 71) u80 80),Z2377,Z2377⟩,⟨Z3271,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3271,Z3271⟩⟩,⟨⟨(R Z666 u69 69),Z4640,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1553,(R (R Z5962 u10 10) u74 74),Z1553,Z1553⟩,⟨Z2594,Z6872,Z2594,Z2594⟩,⟨Z3551,(R (R (R Z7467 u80 80) u104 104) u128 128),Z3551,Z3551⟩⟩,⟨⟨(R u27 Z954 27),(R Z4810 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1853 108),(R (R Z6138 u71 71) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2801,Z6999,Z2801,Z2801⟩,⟨Z3756,(R Z7774 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z2207,(R Z6364 u18 18),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7139 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1229,(R Z5189 u56 56),Z1229,Z1229⟩,⟨(R u108 Z2269 108),Z6469,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3118 57),(R (R Z7183 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z326 u39 39),Z4448,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u91 Z1422 91),Z5566,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,(R (R Z6762 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3352,Z7338,Z3352,Z3352⟩⟩,⟨⟨Z729,(R Z4712 u56 56),Z729,Z729⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨(R u116 Z2684 116),(R (R Z6905 u10 10) u74 74),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3614,(R (R Z7530 u18 18) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z1027,(R (R Z4864 u8 8) u56 56),Z1027,Z1027⟩,⟨(R u101 Z1937 101),(R (R Z6197 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2856,(R (R (R Z7037 u10 10) u71 71) u74 74),Z2856,Z2856⟩,⟨Z3825,(R Z7848 u128 128),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4184,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1249,(R Z5323 u56 56),Z1249,Z1249⟩,⟨(R u37 Z2296 37),Z6578,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3183 u30 30),(R (R (R Z7206 u10 10) u18 18) u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u27 Z522 27),Z4524,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1487 85),Z5778,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2462 108),(R Z6787 u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3432,(R (R Z7401 u18 18) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z787,(R Z4757 u8 8),Z787,Z787⟩,⟨(R Z1733 u38 38),(R Z6047 u18 18),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z6932 u18 18) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3665,(R (R Z7560 u18 18) u128 128),Z3665,Z3665⟩⟩,⟨⟨Z1095,(R Z4888 u8 8),Z1095,Z1095⟩,⟨(R u57 Z2074 57),(R (R (R Z6232 u10 10) u74 74) u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2935 121),(R Z7066 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4280,Z141,Z141⟩,⟨(R Z1357 u74 74),(R Z5450 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2342,(R Z6716 u80 80),Z2342,Z2342⟩,⟨Z3251,(R (R (R Z7249 u10 10) u74 74) u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u108 Z600 108),Z4588,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1541 94),(R Z5847 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2573,Z6846,Z2573,Z2573⟩,⟨Z3509,(R Z7447 u80 80),Z3509,Z3509⟩⟩,⟨⟨Z922,(R Z4783 u8 8),Z922,Z922⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨Z2760,(R (R Z6958 u18 18) u128 128),Z2760,Z2760⟩,⟨Z3719,Z7739,Z3719,Z3719⟩⟩,⟨⟨(R u94 Z1135 94),Z5082,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2157 108),(R Z6316 u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2955 57),(R (R Z7090 u18 18) u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4368,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1389 91),Z5491,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,(R (R Z6740 u71 71) u104 104),Z2381,Z2381⟩,⟨Z3280,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z3280,Z3280⟩⟩,⟨⟨Z671,Z4656,Z671,Z671⟩,⟨(R u27 Z1560 27),Z5968,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2618 u52 52),(R Z6882 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3568,(R (R Z7478 u80 80) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u91 Z979 91),(R Z4824 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1860 116),(R (R Z6166 u71 71) u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2805,Z7004,Z2805,Z2805⟩,⟨Z3776,Z7785,Z3776,Z3776⟩⟩,⟨⟨(R u85 Z1175 85),Z5112,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2253 108),(R (R Z6370 u18 18) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7147 u71 71) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1234,(R Z5204 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2273 108),(R Z6538 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7188 u10 10) u18 18) u74 74) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4468,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1426 91),Z5584,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2434,Z6767,Z2434,Z2434⟩,⟨Z3373,Z7357,Z3373,Z3373⟩⟩,⟨⟨Z742,Z4724,Z742,Z742⟩,⟨(R Z1627 u30 30),(R Z6030 u71 71),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2688 116),(R (R Z6911 u10 10) u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3620,(R Z7536 u18 18),Z3620,Z3620⟩⟩,⟨⟨(R u116 Z1031 116),(R Z4869 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1941 101),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2889,(R (R (R Z7043 u10 10) u71 71) u74 74),Z2889,Z2889⟩,Z3837⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5357,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),Z6594,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3202 94),(R (R (R Z7212 u10 10) u18 18) u74 74),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4540 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1529 94),Z5788,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u121 Z2516 121),(R (R Z6792 u80 80) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3441,(R (R Z7408 u18 18) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z796,(R Z4762 u8 8),Z796,Z796⟩,⟨Z1760,Z6067,Z1760,Z1760⟩,⟨(R u37 Z2714 37),(R Z6941 u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3690,Z7649,Z3690,Z3690⟩⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),(R (R Z4898 u8 8) u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2106 121),Z6260,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R (R Z7072 u71 71) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3875⟩⟩,⟨⟨⟨Z172,Z4296,Z172,Z172⟩,⟨(R u27 Z1375 27),Z5465,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2351 u38 38),(R Z6723 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3259 u128 128),(R (R Z7255 u10 10) u74 74),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z621,Z4604,Z621,Z621⟩,⟨(R u94 Z1545 94),Z5860,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2580 116),Z6851,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3515,(R (R Z7452 u80 80) u128 128),Z3515,Z3515⟩⟩,⟨⟨Z931,(R Z4797 u8 8),Z931,Z931⟩,⟨Z1822,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1822,Z1822⟩,⟨(R (R Z2776 u38 38) u56 56),Z6977,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3735,Z7754,Z3735,Z3735⟩⟩,⟨⟨(R u94 Z1139 94),Z5087,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2188,(R Z6342 u80 80),Z2188,Z2188⟩,⟨(R u121 Z2975 121),(R Z7109 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4388,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨Z2392,(R Z6746 u71 71),Z2392,Z2392⟩,⟨(R Z3289 u56 56),(R (R (R Z7282 u10 10) u74 74) u128 128),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z686,Z4664,Z686,Z686⟩,⟨(R u27 Z1570 27),Z5982,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2626 116),(R (R Z6887 u18 18) u71 71),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3574,(R (R Z7487 u80 80) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z995,(R Z4843 u8 8),Z995,Z995⟩,⟨(R u101 Z1889 101),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7010 u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,⟨Z3786,Z7794,Z3786,Z3786⟩⟩,⟨⟨Z1183,Z5135,Z1183,Z1183⟩,⟨(R u108 Z2257 108),(R Z6379 u18 18),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3052,(R Z7160 u71 71),Z3052,Z3052⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1202,Z5162,Z1202,Z1202⟩,⟨(R u108 Z2262 108),(R Z6391 u18 18),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7173 u10 10) u74 74) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4412,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2406 u39 39),(R (R Z6752 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3322,(R (R (R Z7291 u10 10) u74 74) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z707 94),Z4684,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1586 91),(R Z5998 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2674 116),(R Z6896 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3589,(R Z7506 u18 18),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1013 u18 18) u52 52),(R Z4852 u8 8),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 Z1895 101),(R (R (R Z6180 u10 10) u18 18) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2838,Z7025,Z2838,Z2838⟩,⟨Z3811,(R (R Z7807 u104 104) u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1242,Z5221,Z1242,Z1242⟩,⟨(R u37 Z2281 37),Z6550,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3155,(R (R (R Z7196 u10 10) u74 74) u80 80),Z3155,Z3155⟩⟩,⟨⟨(R Z429 u10 10),Z4492,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1470 u30 30),Z5695,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2443,Z6774,Z2443,Z2443⟩,⟨Z3382,Z7368,Z3382,Z3382⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4744 u8 8),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6037,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2694 116),(R Z6918 u18 18),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,(R (R Z7544 u18 18) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u85 Z1070 85),(R Z4877 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R Z6212 u10 10) u74 74),(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2921 57),(R (R (R Z7050 u10 10) u71 71) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4244,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5397,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z6666,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3213,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u91 Z557 91),Z4560,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1534 94),(R Z5812 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2558,(R Z6801 u18 18),Z2558,Z2558⟩,⟨Z3458,(R (R Z7426 u80 80) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4769 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1773,(R Z6072 u104 104),Z1773,Z1773⟩,⟨(R u101 Z2738 101),(R Z6949 u18 18),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3708,Z7673,Z3708,Z3708⟩⟩,⟨⟨(R u85 Z1128 85),Z5020,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2138 u44 44),(R (R Z6293 u18 18) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z7080 u71 71) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3881⟩⟩,⟨⟨⟨Z188,Z4328,Z188,Z188⟩,⟨(R u91 Z1381 91),Z5473,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R Z6730 u128 128),Z2371,Z2371⟩,⟨Z3267,(R (R Z7262 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨Z643,Z4624,Z643,Z643⟩,⟨(R u94 Z1550 94),Z5956,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2586,(R (R Z6862 u104 104) u128 128),Z2586,Z2586⟩,⟨Z3545,(R (R Z7460 u80 80) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z936,(R Z4806 u8 8),Z936,Z936⟩,⟨(R u116 Z1847 116),(R Z6130 u71 71),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2794,Z6995,Z2794,Z2794⟩,⟨Z3750,Z7761,Z3750,Z3750⟩⟩,⟨⟨Z1155,(R Z5098 u56 56),Z1155,Z1155⟩,⟨(R u108 Z2198 108),(R Z6361 u18 18),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2980 121),(R Z7134 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5181,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2266 108),Z6454,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3111 57),(R (R Z7179 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4432,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u27 Z1403 27),Z5549,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R (R Z6758 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3339,(R Z7318 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z725,Z4700,Z725,Z725⟩,⟨(R u91 Z1596 91),Z6008,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2679 116),(R (R Z6901 u10 10) u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3595,(R Z7525 u18 18),Z3595,Z3595⟩⟩,⟨⟨(R u116 Z1019 116),(R Z4859 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1901 101),(R (R Z6194 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2853,(R Z7030 u128 128),Z2853,Z2853⟩,⟨Z3820,(R Z7836 u128 128),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1246,Z5315,Z1246,Z1246⟩,⟨(R u37 Z2290 37),(R Z6570 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3172,(R (R (R (R Z7201 u10 10) u74 74) u80 80) u128 128),Z3172,Z3172⟩⟩,⟨⟨(R Z455 u74 74),Z4512,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5767,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2450,(R Z6781 u80 80),Z2450,Z2450⟩,⟨Z3388,Z7385,Z3388,Z3388⟩⟩,⟨⟨Z781,(R Z4754 u8 8),Z781,Z781⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6043 u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2698 116),Z6926,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3658,(R (R Z7556 u18 18) u128 128),Z3658,Z3658⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6222 u10 10) u74 74),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),(R Z7058 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4268,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1329 u18 18) u30 30),Z5417,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨Z2335,(R Z6713 u71 71),Z2335,Z2335⟩,⟨Z3225,(R (R Z7236 u10 10) u74 74),Z3225,Z3225⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4576 u56 56),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u94 Z1538 94),(R Z5839 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2568 116),(R Z6840 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3475,(R Z7432 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4780 u8 8) u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1812,Z6082,Z1812,Z1812⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6954 u18 18),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3715,Z7735,Z3715,Z3715⟩⟩,⟨⟨(R u94 Z1132 94),Z5076,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2148,(R Z6304 u80 80),Z2148,Z2148⟩,⟨(R u57 Z2952 57),(R (R Z7086 u18 18) u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3891⟩⟩,⟨⟨⟨Z192,(R Z4356 u56 56),Z192,Z192⟩,⟨(R u91 Z1385 91),Z5479,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,(R (R Z6734 u18 18) u71 71),Z2378,Z2378⟩,⟨Z3274,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R Z668 u69 69),Z4644,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1554 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2606,(R Z6873 u128 128),Z2606,Z2606⟩,⟨Z3563,(R Z7474 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u91 Z967 91),(R Z4811 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 Z1854 116),(R Z6146 u71 71),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2802,(R Z7000 u128 128),Z2802,Z2802⟩,⟨Z3757,(R (R Z7775 u104 104) u128 128),Z3757,Z3757⟩⟩,⟨⟨Z1168,Z5103,Z1168,Z1168⟩,⟨Z2222,(R Z6366 u18 18),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7143 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1231,Z5190,Z1231,Z1231⟩,⟨(R u108 Z2270 108),Z6471,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3124 57),(R (R Z7185 u10 10) u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z391,(R Z4456 u56 56),Z391,Z391⟩,⟨(R u91 Z1423 91),(R Z5568 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2431,(R (R (R Z6763 u10 10) u74 74) u128 128),Z2431,Z2431⟩,⟨Z3353,Z7341,Z3353,Z3353⟩⟩,⟨⟨Z732,(R Z4716 u56 56),Z732,Z732⟩,⟨Z1614,Z6022,Z1614,Z1614⟩,⟨(R u116 Z2685 116),(R (R Z6907 u10 10) u74 74),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3615,(R (R Z7531 u18 18) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u116 Z1028 116),(R Z4865 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1938 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2857,(R (R (R (R Z7038 u10 10) u71 71) u74 74) u80 80),Z2857,Z2857⟩,⟨Z3830,(R Z7852 u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4188,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1250,Z5325,Z1250,Z1250⟩,⟨Z2299,Z6579,Z2299,Z2299⟩,⟨(R u94 Z3193 94),(R (R (R (R Z7207 u10 10) u18 18) u74 74) u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u27 Z531 27),Z4528,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1493 85),Z5782,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6788 u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3433,(R (R Z7402 u18 18) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z789,(R Z4758 u8 8),Z789,Z789⟩,⟨(R Z1734 u38 38),Z6064,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2706 37),(R Z6934 u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3666,(R (R Z7565 u18 18) u128 128),Z3666,Z3666⟩⟩,⟨⟨Z1111,(R Z4891 u8 8),Z1111,Z1111⟩,⟨(R u57 Z2076 57),(R Z6238 u18 18),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2936 121),(R (R Z7067 u71 71) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3868⟩⟩,⟨⟨⟨Z161,Z4284,Z161,Z161⟩,⟨(R u27 Z1363 27),Z5451,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨Z3252,(R (R Z7251 u10 10) u74 74),Z3252,Z3252⟩⟩,⟨⟨(R u108 Z611 108),Z4592,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1542 94),(R Z5848 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2577,(R Z6847 u128 128),Z2577,Z2577⟩,⟨Z3510,(R Z7448 u80 80),Z3510,Z3510⟩⟩,⟨⟨Z924,(R Z4784 u8 8),Z924,Z924⟩,⟨Z1817,Z6096,Z1817,Z1817⟩,⟨Z2762,Z6972,Z2762,Z2762⟩,⟨Z3721,(R Z7740 u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u94 Z1136 94),(R Z5084 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2160,(R (R Z6317 u80 80) u104 104),Z2160,Z2160⟩,⟨(R u57 Z2956 57),(R (R Z7092 u18 18) u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4372,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1390 91),Z5492,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R Z6742 u71 71),Z2382,Z2382⟩,⟨Z3283,(R (R Z7278 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨Z673,(R Z4657 u56 56),Z673,Z673⟩,⟨(R u27 Z1564 27),(R Z5969 u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2619 u52 52),(R Z6883 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3569,(R Z7481 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u91 Z980 91),(R Z4828 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6169 u10 10) u74 74),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩,⟨Z3780,(R Z7786 u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u85 Z1176 85),Z5113,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2254 108),(R (R Z6371 u18 18) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7150 u71 71) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,Z5213,Z1235,Z1235⟩,⟨(R u108 Z2274 108),Z6545,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7190 u10 10) u74 74) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4472,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1427 91),Z5616,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,Z6769,Z2435,Z2435⟩,⟨Z3375,Z7360,Z3375,Z3375⟩⟩,⟨⟨Z763,Z4728,Z763,Z763⟩,⟨(R Z1629 u30 30),(R Z6031 u71 71),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2690 116),(R (R Z6912 u10 10) u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3632,(R Z7537 u18 18),Z3632,Z3632⟩⟩,⟨⟨(R u116 Z1033 116),(R Z4870 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1957 u104 104),(R (R (R Z6203 u10 10) u74 74) u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u116 Z2892 116),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5361,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),Z6596,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u94 Z3203 94),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u91 Z548 91),Z4544,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1530 94),Z5796,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u121 Z2525 121),(R Z6796 u18 18),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3443,(R (R Z7409 u18 18) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4764 u8 8) u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1761,Z6068,Z1761,Z1761⟩,⟨(R u101 Z2729 101),(R Z6943 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3691,(R Z7652 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u85 Z1124 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2112,Z6270,Z2112,Z2112⟩,⟨(R u121 Z2941 121),(R (R Z7073 u71 71) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3876⟩⟩,⟨⟨⟨Z178,(R Z4300 u56 56),Z178,Z178⟩,⟨(R u27 Z1377 27),Z5466,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6725,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3260 u128 128),(R (R (R Z7256 u10 10) u74 74) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z622,(R Z4608 u56 56),Z622,Z622⟩,⟨(R u94 Z1546 94),Z5861,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2581 116),(R Z6855 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3528,(R (R Z7453 u80 80) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z932,(R Z4801 u8 8),Z932,Z932⟩,⟨Z1825,(R (R (R Z6103 u10 10) u71 71) u74 74),Z1825,Z1825⟩,⟨(R (R Z2777 u38 38) u56 56),Z6979,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3742,Z7756,Z3742,Z3742⟩⟩,⟨⟨Z1140,Z5088,Z1140,Z1140⟩,⟨(R Z2193 u44 44),(R Z6343 u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),(R Z7112 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4396,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1395 27),(R Z5503 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,(R (R Z6747 u71 71) u128 128),Z2398,Z2398⟩,⟨(R Z3290 u56 56),(R (R Z7284 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4668,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u27 Z1572 27),Z5990,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2627 116),(R Z6889 u71 71),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3575,(R (R Z7488 u80 80) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z1006,(R (R Z4845 u8 8) u56 56),Z1006,Z1006⟩,⟨(R u101 Z1890 101),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z7014 u104 104),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,⟨Z3789,(R Z7795 u128 128),Z3789,Z3789⟩⟩,⟨⟨(R u85 Z1187 85),Z5136,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2258 108),(R Z6380 u18 18),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7161 u71 71),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30741 ok30741)
