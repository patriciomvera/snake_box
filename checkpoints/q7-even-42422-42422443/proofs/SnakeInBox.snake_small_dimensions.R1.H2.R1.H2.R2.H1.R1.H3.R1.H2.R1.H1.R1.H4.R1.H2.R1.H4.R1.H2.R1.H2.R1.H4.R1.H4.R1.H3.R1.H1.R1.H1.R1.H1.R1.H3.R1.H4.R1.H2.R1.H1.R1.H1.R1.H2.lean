import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651064135806) (lf 57349) (lf 57349)) (node (lf 1342130966965370914) (lf 9371909845535072895004) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120967255) (lf 990866690986508296) (lf 8120967255) (lf 8120967255)) (node (lf 16443547829) (lf 8191345257408394657840) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 837764098019508268) (lf 1155085) (lf 1155085)) (node (lf 1515701) (lf 1135017069743407162) (lf 1515701) (lf 1515701)) (node (lf 70925010329693) (lf 1152998479011020812) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 6862900449933387776138) (lf 1026937276360065108) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864793395117523100) (lf 98415686483980) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 131407143297191) (lf 11811815472) (lf 131407143297191) (lf 131407143297191)) (lf 3195173)) (node (node (lf 123708011454621) (lf 1116994971833925690) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489704943750) (lf 1112518862144634928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144045712696983726) (lf 87965493919776) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244397))) (node (node (node (lf 1335435) (lf 1144021517937393688) (lf 1335435) (lf 1335435)) (node (lf 129754184654988) (lf 9298194927933650157598) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832853147) (lf 1152996279988125704) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 127550328799300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87970662154376) (lf 1035935128356700206) (lf 87970662154376) (lf 87970662154376)) (node (lf 2023615) (lf 1135030264822464608) (lf 2023615) (lf 2023615)) (node (lf 8657838113) (lf 8117459182130410602508) (lf 8657838113) (lf 8657838113)) (lf 70927023808609)) (node (node (lf 14832345243) (lf 1135030260728823904) (lf 14832345243) (lf 14832345243)) (node (lf 12953575583) (lf 16577331248) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659657) (lf 120959567364166) (lf 128108608659657) (lf 128108608659657)) (lf 3424565)) (node (node (lf 55528894308389) (lf 1135043455203901560) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794255) (lf 1153057307581481030) (lf 1794255) (lf 1794255)) (node (lf 7315726385) (lf 1071944679626932256) (lf 7315726385) (lf 7315726385)) (lf 3539321))) (node (node (node (lf 1105927) (lf 878294296917508126) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 1135017068535447592) (lf 3288719401) (lf 3288719401)) (node (lf 123709890928797) (lf 96766418878476) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 1153052355081388100) (lf 2072701) (lf 2072701))) (node (node (lf 14295670941) (lf 1008913531397734458) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 10335059994) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 88521357615255) (lf 756688309945958424) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559295) (lf 15972810803) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 140752253354076) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 15503581351) (lf 8264898035527627112476) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 1062971569863491678) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 999895880608120868) (lf 2056437) (lf 2056437)) (lf 107212585435160))) (node (node (node (lf 110511187370119) (lf 878297596123529256) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751733905) (lf 1135017068803883052) (lf 106114751733905) (lf 106114751733905)) (node (lf 105785658228184424664121374) (lf 720652908609404940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 1062977062656868432) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31338296188937) (lf 1135014321366990912) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953542813) (lf 990890333439754248) (lf 12953542813) (lf 12953542813)) (node (lf 1099008067021611234) (lf 127554087092256) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3318163)) (node (node (lf 53328528793625) (lf 1008898685172187176) (lf 53328528793625) (lf 53328528793625)) (node (lf 581699) (lf 108863664209956) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 1062934181702828058) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342673)) (node (node (lf 128104447402121) (lf 9150368772665060474908) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443482325) (lf 84671522357256) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 1071978764487606308) (lf 8121131093) (lf 8121131093)) (lf 13422952587)))) (node (node (node (node (lf 548883) (lf 878300893584719896) (lf 548883) (lf 548883)) (node (lf 7315267629) (lf 9298185919634883772444) (lf 7315267629) (lf 7315267629)) (node (lf 6510256153) (lf 792708306576998408) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 8560289146082511536176) (lf 974951) (lf 974951))) (node (node (lf 1206988891270258692) (lf 1008900883859898412) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 516135) (lf 9298194943326812946490) (lf 516135) (lf 516135)) (node (lf 6510338081) (lf 8117360102938608271372) (lf 6510338081) (lf 6510338081)) (lf 140203773386943)) (node (node (lf 1286173) (lf 1135023663659057236) (lf 1286173) (lf 1286173)) (node (lf 1135012671294636188) (lf 135799081926668) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9076870067985174806694) (lf 129754184122416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408169)) (node (node (lf 123708011454609) (lf 138551888052348) (lf 123708011454609) (lf 123708011454609)) (node (lf 127556839325832) (lf 12013142084) (lf 127556839325832) (lf 127556839325832)) (node (lf 9372022478413690945710) (lf 792721499911225376) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3441009))) (node (node (node (lf 1597603) (lf 109961632899100) (lf 1597603) (lf 1597603)) (node (lf 131403519221927) (lf 7822203205952626606120) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569883) (lf 8781641045777941495816) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 1044956066809086020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 792721505079361672) (lf 878307492533633076) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515577) (lf 1144039663100477540) (lf 1515577) (lf 1515577)) (node (lf 141302345490593) (lf 1071933684510752780) (lf 141302345490593) (lf 141302345490593)) (lf 70927023611969)) (node (node (lf 10805813389) (lf 1035953271707844708) (lf 10805813389) (lf 10805813389)) (node (lf 17114325179) (lf 16577511494) (lf 17114325179) (lf 17114325179)) (node (lf 128108608430249) (lf 130855172161606) (lf 128108608430249) (lf 128108608430249)) (lf 3408183)) (node (node (lf 88255274414894044026257412) (lf 8265105198911463276568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925315) (lf 135805658841168) (lf 1925315) (lf 1925315)) (node (lf 8657903697) (lf 8191345248612301635616) (lf 8657903697) (lf 8657903697)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 109964250300446) (lf 10134560903) (lf 10134560903)) (node (lf 4362477613) (lf 9298113868637915480104) (lf 4362477613) (lf 4362477613)) (node (lf 8265136760400524181660) (lf 120955675049996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 14020102025499227619420) (lf 8781650087062056714310) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 954862087250788484) (lf 1135014320964337722) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526425) (lf 9372063005305799114848) (lf 12953526425) (lf 12953526425)) (node (lf 57731139018789) (lf 10335420442) (lf 57731139018789) (lf 57731139018789)) (lf 141304358772929)) (node (node (lf 122608365609119) (lf 774704907478728732) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526449) (lf 1112485875318915098) (lf 12953526449) (lf 12953526449)) (node (lf 16040960235) (lf 129757942218856) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 26940786663433) (lf 9371702679952213475356) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 1153052358504087662) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 120952453627940) (lf 2023651) (lf 2023651)) (lf 107212988088350))) (node (node (node (lf 92919001391241) (lf 109964250382376) (lf 92919001391241) (lf 92919001391241)) (node (lf 864788446912512144) (lf 9150539918246993887276) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 140202833862815) (lf 8117288045344570212364) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980549869) (lf 8560289170271767347292) (lf 16980549869) (lf 16980549869))) (node (node (lf 88520954929289) (lf 117661167542358) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550774941) (lf 1112516660436992008) (lf 12550774941) (lf 12550774941)) (node (lf 134156258181349) (lf 11811553316) (lf 134156258181349) (lf 134156258181349)) (lf 3211529)) (node (node (lf 53330676293657) (lf 837764098355052588) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459221260487139394) (lf 129754385448996) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1135037413930598572) (lf 990876586591420442) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277149)) (node (node (lf 128105521160329) (lf 9150422815860589019164) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376054855) (lf 9127362568) (lf 6376054855) (lf 6376054855)) (node (lf 8389566517) (lf 1153052355081388068) (lf 8389566517) (lf 8389566517)) (lf 117657408987222)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 9298275991627431346204) (lf 26941055082509) (lf 26941055082509)) (node (lf 1549291054145634328) (lf 74772159954952) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023655) (lf 8781695110963702595632) (lf 2023655) (lf 2023655))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515687) (lf 9371954901322555981888) (lf 1515687) (lf 1515687)) (node (lf 6510321745) (lf 8781442889593360089100) (lf 6510321745) (lf 6510321745)) (lf 9445881518900173848766)) (node (node (lf 51129505521677) (lf 1026938375871692886) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592287) (lf 12013748250) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 655428) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 8265006124671490523280) (lf 1135023663994601556) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 876623) (lf 129754385449028) (lf 876623) (lf 876623)) (node (lf 7449976881) (lf 8560081971703559094304) (lf 7449976881) (lf 7449976881)) (lf 3424627))) (node (node (node (lf 2483101701) (lf 963877533110681628) (lf 2483101701) (lf 2483101701)) (node (lf 130853696299174) (lf 7822257249148155150376) (lf 130853696299174) (lf 130853696299174)) (node (lf 53332555767837) (lf 9445732839631948070920) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 1044957166320730180) (lf 8389615675) (lf 8389615675))) (node (node (lf 1728659) (lf 1026927929504596020) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 8412724220483030745172) (lf 8120639541) (lf 8120639541)) (node (lf 140752589668512) (lf 8781641047976964751372) (lf 140752589668512) (lf 140752589668512)) (lf 8658067553)) (node (node (lf 14832345229) (lf 1117019164512288870) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 16577691740) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 15570108496) (lf 136904835670185) (lf 136904835670185)) (lf 3350935)) (node (node (lf 6912598055) (lf 8264852999531353325596) (lf 6912598055) (lf 6912598055)) (node (lf 8634058124478226382986) (lf 1112516666074136668) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13577380159482921549904) (lf 8781650066171335786528) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 1116979578335592478) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 9150611973642008690728) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976408625308) (lf 130851279847436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768221) (lf 999920069864292432) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 5838725143) (lf 963877535526600768) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 9372081032898448162936) (lf 16711622809) (lf 16711622809)) (node (lf 64328208785445) (lf 130852219371546) (lf 64328208785445) (lf 64328208785445)) (lf 141303956119745)) (node (node (lf 8191210140627843104918) (lf 1008892088102420508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248559281) (lf 98417028661280) (lf 17248559281) (lf 17248559281)) (node (lf 16846282987) (lf 140753327095916) (lf 16846282987) (lf 16846282987)) (lf 3162443)) (node (node (lf 57727649128457) (lf 7822194192156302082076) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 140746078847012) (lf 2056371) (lf 2056371)) (lf 107213927612460))) (node (node (node (lf 6198790635083801870468) (lf 1026927928699289640) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 417827) (lf 9372062976718496792620) (lf 417827) (lf 417827)) (node (lf 8265145767599913156766) (lf 9445453618654073847820) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 9445777921807710224476) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349897) (lf 126457260564582) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980123829) (lf 1153019920025387016) (lf 16980123829) (lf 16980123829)) (node (lf 108203214782563847118569510) (lf 14764703780) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195149)) (node (node (lf 88521357598865) (lf 1008900884195442732) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 98418102403120) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 9445624763136495632410) (lf 1957999) (lf 1957999)) (lf 3375461)) (node (node (lf 8560118009301034123400) (lf 1008916278163537948) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1108007568553951430) (lf 122054918258696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 999895880608284720) (lf 16980582645) (lf 16980582645)) (lf 125357412974692)))) (node (node (node (node (lf 1204359) (lf 1035935126880305176) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 9150341752166807830558) (lf 11879686285) (lf 11879686285)) (node (lf 6376087579) (lf 1071931485487398920) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 1071965570347876420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 97316510998665) (lf 878300895061114926) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466535) (lf 1008922878186094676) (lf 1466535) (lf 1466535)) (node (lf 53332555735073) (lf 1044912086343778316) (lf 53332555735073) (lf 53332555735073)) (lf 8658083965)) (node (node (lf 1286299) (lf 1144031966183538774) (lf 1286299) (lf 1286299)) (node (lf 8523341883) (lf 1466404) (lf 8523341883) (lf 8523341883)) (node (lf 7047258153) (lf 15838576708) (lf 7047258153) (lf 7047258153)) (lf 3457327)) (node (node (lf 15235080355) (lf 1117015862554853472) (lf 15235080355) (lf 15235080355)) (node (lf 1794253) (lf 140754065293380) (lf 1794253) (lf 1794253)) (node (lf 8657952849) (lf 87966299488288) (lf 8657952849) (lf 8657952849)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 1116999920441557020) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1008916278968844328) (lf 1450033) (lf 1450033)) (node (lf 12839366271999406669852) (lf 9445804897225986129928) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 1071984262045827140) (lf 17114816747) (lf 17114816747))) (node (node (lf 12147990681) (lf 1144021519816441908) (lf 12147990681) (lf 12147990681)) (node (lf 3825541145) (lf 9298194957620464107604) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 8781695091172493295628) (lf 15504023779) (lf 15504023779)) (lf 8658034753)) (node (node (lf 52229017165851) (lf 1144050654123114616) (lf 52229017165851) (lf 52229017165851)) (node (lf 11806492703664705568800) (lf 15838576691) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9150634525732254580904) (lf 122060555403356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 15503532199) (lf 6862945485923151052828) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 1153042462899437660) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 9445804910420125663264) (lf 958563) (lf 958563)) (lf 3441023))) (node (node (node (lf 1188972293469052934) (lf 1144001176099864606) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751783057) (lf 900815594528817196) (lf 106114751783057) (lf 106114751783057)) (node (lf 69825498701855) (lf 693631312992616460) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599005) (lf 1153042459476590672) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 1035935129564659776) (lf 14429642899) (lf 14429642899)) (node (lf 16845856923) (lf 806241099449761800) (lf 16845856923) (lf 16845856923)) (node (lf 107598678076773038304034852) (lf 108862389141536) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 1157564758855778496)) (node (node (lf 1318945) (lf 774706006990356510) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 1112511164489383968) (lf 141300197630113) (lf 141300197630113)) (node (lf 8389501029) (lf 8560009910810986151962) (lf 8389501029) (lf 8389501029)) (lf 3178833)) (node (node (lf 89464347826477860678582280) (lf 9150359765465805717532) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132995625029) (lf 8559919828922833928200) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 129749620490276) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102264246198330))) (node (node (node (lf 7379454317793767399558) (lf 1144021519011135528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466515) (lf 9298194936729743179822) (lf 1466515) (lf 1466515)) (node (lf 9371950412022486253726) (lf 76971182948364) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711701987074490430) (lf 9445795942803289505896) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738724379) (lf 139651400097918) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148121757) (lf 1112477078286237708) (lf 12148121757) (lf 12148121757)) (node (lf 131407277777095) (lf 15972810788) (lf 131407277777095) (lf 131407277777095)) (lf 3326221)) (node (node (lf 123708011454623) (lf 1135001673762045996) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023060679) (lf 1112510066051481648) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735087) (lf 1153006175592775706) (lf 8523735087) (lf 8523735087)) (lf 3539301)) (node (node (lf 1342104577880981538) (lf 8412670146501176623132) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9076798001593970114710) (lf 140746616209416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 8117459201921619902512) (lf 16980549861) (lf 16980549861)) (lf 136352529252472))))) (node (node (node (node (node (lf 286727) (lf 878287699444989976) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 8412724189696705167388) (lf 1417261) (lf 1417261)) (node (lf 6510272537) (lf 1071931485487136776) (lf 6510272537) (lf 6510272537)) (node (lf 16443416757) (lf 8560280138883256778800) (lf 16443416757) (lf 16443416757))) (node (node (lf 147336437276676) (lf 878307491996762156) (lf 147336437276676) (lf 147336437276676)) (node (lf 2007221) (lf 9150539925943575281722) (lf 2007221) (lf 2007221)) (node (lf 53332690051105) (lf 792710504794947596) (lf 53332690051105) (lf 53332690051105)) (lf 141304358887615)) (node (node (lf 8043492070650799079562) (lf 1035944475614822484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1135012671697354908) (lf 135799081828364) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9076870068535266394310) (lf 120958090969136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227941)) (node (node (lf 106113677861009) (lf 123158725263456) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595147913) (lf 1071955129416925232) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 87966299226144) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309933))) (node (node (node (lf 1597579) (lf 878294296783290396) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 14967070931) (lf 8191345235418162102280) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 129749620490308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 96766755176584) (lf 1116999921649516590) (lf 96766755176584) (lf 96766755176584)) (node (lf 1368215) (lf 1035953272043389028) (lf 1368215) (lf 1368215)) (node (lf 70925010214945) (lf 9445624755439914237964) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 10805813389) (lf 1135030264486920288) (lf 10805813389) (lf 10805813389)) (node (lf 17114341567) (lf 1466436) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659625) (lf 122059079008326) (lf 128108608659625) (lf 128108608659625)) (lf 3473717)) (node (node (lf 55528894341157) (lf 7896161310237346398232) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925327) (lf 120958292295760) (lf 1925327) (lf 1925327)) (node (lf 8657936465) (lf 1153009474127560736) (lf 8657936465) (lf 8657936465)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 774706006654812190) (lf 1543577607) (lf 1543577607)) (node (lf 4362477615) (lf 8265096200508301541416) (lf 4362477615) (lf 4362477615)) (node (lf 139103322218653) (lf 9395798028) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 999907975236288582) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 810733705035399300) (lf 1026927929907249210) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622745) (lf 9150621006130030886998) (lf 12416622745) (lf 12416622745)) (node (lf 64328745951333) (lf 96767358402586) (lf 64328745951333) (lf 64328745951333)) (lf 141304359002305)) (node (node (lf 105014166282395) (lf 109961364504600) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 15973376110) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255283307) (lf 127558247841886) (lf 8255283307) (lf 8255283307)) (lf 3260741)) (node (node (lf 15503515783) (lf 8486258964412544385052) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 1071978769118249054) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 1062946276330831908) (lf 2007267) (lf 2007267)) (lf 85771571781660))) (node (node (node (lf 84122371432581) (lf 878300894658461736) (lf 84122371432581) (lf 84122371432581)) (node (lf 864788446912544936) (lf 8265096202707324796972) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025195735) (lf 6493974566855176880140) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249050861) (lf 1071984262045827152) (lf 17249050861) (lf 17249050861))) (node (node (lf 2214797321) (lf 1144019867797536832) (lf 2214797321) (lf 2214797321)) (node (lf 16980123835) (lf 999897532694511624) (lf 16980123835) (lf 16980123835)) (node (lf 129757943210210) (lf 129753110380576) (lf 129757943210210) (lf 129757943210210)) (lf 3547567)) (node (node (lf 53330676293663) (lf 1116985076229275688) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 12013142052) (lf 1630403) (lf 1630403)) (node (lf 139104127639725) (lf 792718202181648410) (lf 139104127639725) (lf 139104127639725)) (lf 3211609)) (node (node (lf 101716705222793) (lf 9297942725255005323292) (lf 101716705222793) (lf 101716705222793)) (node (lf 134155184283858) (lf 87970057289736) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131061) (lf 1153043558988234788) (lf 8121131061) (lf 8121131061)) (lf 13423370384)))) (node (node (node (node (lf 9518817198302440767492) (lf 878304192119652376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020201997) (lf 9150620974244193681436) (lf 3020201997) (lf 3020201997)) (node (lf 8120868889) (lf 8117360100739585015816) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 8707863098672456384560) (lf 974935) (lf 974935))) (node (node (lf 95118293082253) (lf 1008913530458210348) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123072213014) (lf 9298276008120105762874) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329681) (lf 8191147079233580695564) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106334)) (node (node (lf 18143888236557) (lf 1135023667417153620) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 999897532962947084) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 130853695766576) (lf 1908841) (lf 1908841)) (lf 3424553)) (node (node (lf 7084274890716363292816) (lf 1008922874427998292) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127556839325832) (lf 122057803939908) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976937) (lf 792721500716531744) (lf 7449976937) (lf 7449976937)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 109964250284060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 9297942731852075089960) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846119067) (lf 9445723832432693313544) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 1062970465587003460) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 109964250480692) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 1117019164847833190) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474209) (lf 1152998479011381260) (lf 141302345474209) (lf 141302345474209)) (lf 8658067577)) (node (node (lf 121506840682637) (lf 1117018065000661092) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819226783) (lf 1466448) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899593) (lf 140750776959046) (lf 136904835899593) (lf 136904835899593)) (lf 3359035)) (node (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 140749501890640) (lf 1925339) (lf 1925339)) (node (lf 8657903665) (lf 8560280130087163756576) (lf 8657903665) (lf 8657903665)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1008893187278503966) (lf 11208302727) (lf 11208302727)) (node (lf 4362477609) (lf 9371900844932887904296) (lf 4362477609) (lf 4362477609)) (node (lf 9298167940976811344028) (lf 122055186694156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227553884) (lf 8781695123058330501190) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 954862087519223940) (lf 1144021520219095098) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711688377) (lf 9372081019704308629600) (lf 16711688377) (lf 16711688377)) (node (lf 64328745918533) (lf 120956614574106) (lf 64328745918533) (lf 64328745918533)) (lf 141304224751841)) (node (node (lf 122606218076311) (lf 810733704497758236) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953526433) (lf 98416626106394) (lf 12953526433) (lf 12953526433)) (node (lf 15906726115) (lf 130857453863016) (lf 15906726115) (lf 15906726115)) (lf 3211591)) (node (node (lf 26940786647049) (lf 6420241642551826022428) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 1153057310265835630) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 122052099473444) (lf 2023635) (lf 2023635)) (lf 92368641548328))) (node (node (node (lf 110511187435657) (lf 954870334661230632) (lf 110511187435657) (lf 110511187435657)) (node (lf 864788446778294416) (lf 9298113870836938735660) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 140202699579551) (lf 8560009903114404757516) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980549853) (lf 8707863122861712195676) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805780617) (lf 123158724870211) (lf 10805780617) (lf 10805780617)) (node (lf 16980074669) (lf 1062947927477813256) (lf 16980074669) (lf 16980074669)) (node (lf 1892455) (lf 557092) (lf 1892455) (lf 1892455)) (lf 3227913)) (node (node (lf 10625756950164884652056) (lf 109962706681900) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1459212463387459588) (lf 130853897093156) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1067481769849749676) (lf 1044919782925172762) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162463)) (node (node (lf 828759099802173576) (lf 9297996768450533867548) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 122609976631495) (lf 108860778528776) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 891809487940780080) (lf 7852564565) (lf 7852564565)) (lf 117660831580246)))) (node (node (node (node (lf 1335429) (lf 963877532842246168) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 9372062967922403770396) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794139) (lf 990866690986770440) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 108857020432452) (lf 2023639) (lf 2023639))) (node (node (lf 7527046286980976582794) (lf 1116999921515298860) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515671) (lf 9298276011418640646208) (lf 1515671) (lf 1515671)) (node (lf 8657838173) (lf 9445525676248111906828) (lf 8657838173) (lf 8657838173)) (lf 9408965512754617893054)) (node (node (lf 10805813403) (lf 1035945575126450262) (lf 10805813403) (lf 10805813403)) (node (lf 8523358271) (lf 12013797408) (lf 8523358271) (lf 8523358271)) (node (lf 8121032807) (lf 14764703812) (lf 8121032807) (lf 8121032807)) (lf 3244331)) (node (node (lf 1335331) (lf 1144030863249358932) (lf 1335331) (lf 1335331)) (node (lf 1486246157188972610) (lf 130853897093188) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8657952873) (lf 8707655924293503942688) (lf 8657952873) (lf 8657952873)) (lf 3473779))) (node (node (node (lf 4630585349) (lf 1008892087766876188) (lf 4630585349) (lf 4630585349)) (node (lf 130854635831471) (lf 9297996775047603634216) (lf 130854635831471) (lf 130854635831471)) (node (lf 68725987057693) (lf 8707908112678497615880) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 1062971565098647620) (lf 8523833403) (lf 8523833403))) (node (node (lf 10403111059) (lf 1035935128759353396) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 9150593983432754987092) (lf 4362543145) (lf 4362543145)) (node (lf 140752589652128) (lf 9445723834631716569100) (lf 140752589652128) (lf 140752589652128)) (lf 8658067521)) (node (node (lf 1810589) (lf 1135033563021803622) (lf 1810589) (lf 1810589)) (node (lf 70922862583857) (lf 14899634270) (lf 70922862583857) (lf 70922862583857)) (node (lf 1117020816129425608) (lf 15838576720) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375425)) (node (node (lf 11342766243) (lf 9371657643955939688476) (lf 11342766243) (lf 11342766243)) (node (lf 15906611405) (lf 1062970465587003443) (lf 15906611405) (lf 15906611405)) (node (lf 13577380159482921549872) (lf 8707908125872637149216) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 3359103))) (node (node (node (lf 1122313) (lf 1116999920575774750) (lf 1122313) (lf 1122313)) (node (lf 97318524526737) (lf 9150620980841263448104) (lf 97318524526737) (lf 97318524526737)) (node (lf 1826911) (lf 140746884644876) (lf 1826911) (lf 1826911)) (node (lf 17249050875) (lf 1044956066809086032) (lf 17249050875) (lf 17249050875))) (node (node (lf 10268893331) (lf 1008911878976176192) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 12013600776) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 10737713184) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 1157564759124410592)) (node (node (lf 999903581619609754) (lf 1026906486611935260) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17248559265) (lf 98417028759584) (lf 17248559265) (lf 17248559265)) (node (lf 1941613) (lf 140753461313646) (lf 1941613) (lf 1941613)) (lf 3195211)) (node (node (lf 89464347826477860678582308) (lf 8264916049926136627228) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8043744303020015894674) (lf 630578719991365640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 1153030364848504868) (lf 1859795) (lf 1859795)) (lf 107214061830190))) (node (node (node (lf 7379382255801213173892) (lf 1035935127954047016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482931) (lf 9372080991117006307372) (lf 1482931) (lf 1482931)) (node (lf 9371954918371161194654) (lf 792710503452672012) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 8707908159957497610334) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 828750302635278472) (lf 136352865214584) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953428125) (lf 1153057303420731400) (lf 12953428125) (lf 12953428125)) (node (lf 131407277777123) (lf 14898937892) (lf 131407277777123) (lf 131407277777123)) (lf 3244301)) (node (node (lf 106113677910169) (lf 1026915282704957484) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736550504854511682) (lf 135801497747504) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8523735147) (lf 990876586591518746) (lf 8523735147) (lf 8523735147)) (lf 3391845)) (node (node (lf 1044936280432255112) (lf 1026930676673052700) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1108007568553951382) (lf 127552476479496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 1044931877553078320) (lf 16712114405) (lf 16712114405)) (lf 126453502009446)))) (node (node (node (node (lf 1335431) (lf 1116999920173121560) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 9297942726354516951070) (lf 15906250925) (lf 15906250925)) (node (lf 14967087323) (lf 1152996279988027400) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283625) (lf 1153030364848504900) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 97317584773261) (lf 878307492130979886) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466519) (lf 1026937276695609428) (lf 1466519) (lf 1466519)) (node (lf 70925010313249) (lf 1062926485121695756) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841377)) (node (node (lf 14832345243) (lf 1026943873429831776) (lf 14832345243) (lf 14832345243)) (node (lf 8523341871) (lf 974884) (lf 8523341871) (lf 8523341871)) (node (lf 66527500738601) (lf 15972810820) (lf 66527500738601) (lf 66527500738601)) (lf 3309873)) (node (node (lf 124256760676515) (lf 1135030261064368224) (lf 124256760676515) (lf 124256760676515)) (node (lf 1925325) (lf 999907980940656710) (lf 1925325) (lf 1925325)) (node (lf 8657952817) (lf 990879885126303776) (lf 8657952817) (lf 8657952817)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 1134992877333479452) (lf 9463472261) (lf 9463472261)) (node (lf 26941189365801) (lf 1026930677478359080) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861148) (lf 84671790792716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 1153049056546455620) (lf 17114816731) (lf 17114816731))) (node (node (lf 14295474329) (lf 109964250529850) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 9298276022413756923988) (lf 8120639529) (lf 8120639529)) (node (lf 15369789603) (lf 9445777877827245113356) (lf 15369789603) (lf 15369789603)) (lf 70926620958785)) (node (node (lf 52229017165847) (lf 1144050657881211000) (lf 52229017165847) (lf 52229017165847)) (node (lf 96718788228421268019740704) (lf 15839158380) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117020816129196200) (lf 127558113624156) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3547567)) (node (node (lf 11745419427) (lf 7084306414808068325404) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 1044957171353976926) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 96761587040292) (lf 1007715) (lf 1007715)) (lf 3473791))) (node (node (node (lf 1188972293469052932) (lf 774711504212951080) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751766697) (lf 7822257251347178405932) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825364418591) (lf 693631313797922828) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 1062971565098647632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429708439) (lf 1116998270033264704) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 98415418048520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132963) (lf 10738073632) (lf 130307766132963) (lf 130307766132963)) (lf 1157563659344150720)) (node (node (lf 35736342749213) (lf 1116979578671136798) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933327044768) (lf 98418102239268) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315693613) (lf 8707583863400931000346) (lf 7315693613) (lf 7315693613)) (lf 3211601)) (node (node (lf 89464347826477860678565896) (lf 9297933718055750565916) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6241820741) (lf 8707493781512778776584) (lf 6241820741) (lf 6241820741)) (node (lf 2007157) (lf 140746078945316) (lf 2007157) (lf 2007157)) (lf 107214867136570))) (node (node (node (lf 7379454317793767399556) (lf 783720902490964012) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1482805) (lf 9298276001523035996206) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 990868890009763852) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 9445804952201567518828) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 50031738740763) (lf 963886881576763476) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980025517) (lf 98415686221836) (lf 16980025517) (lf 16980025517)) (node (lf 131407277777063) (lf 17180917796) (lf 131407277777063) (lf 131407277777063)) (lf 3162395)) (node (node (lf 88521223381137) (lf 1144008873016803372) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486466157489772093634) (lf 999897535378866224) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826438291503) (lf 8560280126788628873242) (lf 69826438291503) (lf 69826438291503)) (lf 3359079)) (node (node (lf 1342130966160048162) (lf 9150539909450900865052) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6510272597) (lf 8781343808202534502408) (lf 6510272597) (lf 6510272597)) (node (lf 16980549845) (lf 990888681219424304) (lf 16980549845) (lf 16980549845)) (lf 138548129915004))))) (node (node (node (node (node (lf 548871) (lf 878294296514854936) (lf 548871) (lf 548871)) (node (lf 3288703013) (lf 9298167905236374257692) (lf 3288703013) (lf 3288703013)) (node (lf 8120885273) (lf 1152996279987765256) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 8707854091473201627184) (lf 991351) (lf 991351))) (node (node (lf 147337511018500) (lf 109964250415148) (lf 147337511018500) (lf 147337511018500)) (node (lf 466983) (lf 9298113878533520130106) (lf 466983) (lf 466983)) (node (lf 6510338129) (lf 7305703363693911605260) (lf 6510338129) (lf 6510338129)) (lf 141304358756543)) (node (node (lf 8043618171440365453450) (lf 1117009265149542484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671697289372) (lf 891811141905858572) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9076870068535266394278) (lf 122057602613296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861)) (node (node (lf 123705863905425) (lf 125357748519012) (lf 123705863905425) (lf 123705863905425)) (node (lf 15570903238) (lf 1153019922709741616) (lf 15570903238) (lf 15570903238)) (node (lf 1144045712696787118) (lf 990879885126041632) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3285391))) (node (node (node (lf 1335443) (lf 878300893853155356) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 900814494748737576) (lf 7449485359) (lf 7449485359)) (node (lf 16846151899) (lf 8560280116893024223240) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 130849266335812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 96767761850508) (lf 1135014320159031342) (lf 96767761850508) (lf 96767761850508)) (node (lf 2023591) (lf 1117018065336205412) (lf 2023591) (lf 2023591)) (node (lf 141302345490653) (lf 990868890010124300) (lf 141302345490653) (lf 141302345490653)) (lf 8658083937)) (node (node (lf 1319069) (lf 1144037459983581280) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 2023492) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915977) (lf 127556637229126) (lf 136904835915977) (lf 136904835915977)) (lf 3522869)) (node (node (lf 88253503491431971867082756) (lf 8265096191712208519192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695883) (lf 135805256138832) (lf 1695883) (lf 1695883)) (node (lf 8657936433) (lf 990879885126402080) (lf 8657936433) (lf 8657936433)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 878300893987373086) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 8486457129393218813992) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053717661) (lf 108861046964236) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 1071965570347958342) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 954848893111255172) (lf 1035935129162006586) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622837) (lf 9372081014206750490710) (lf 16711622837) (lf 16711622837)) (node (lf 59930430971973) (lf 10335322138) (lf 59930430971973) (lf 59930430971973)) (lf 141304358969569)) (node (node (lf 122606352326811) (lf 1008889889079164952) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744817) (lf 17181335680) (lf 141300197744817) (lf 141300197744817)) (node (lf 893035) (lf 129757271130206) (lf 893035) (lf 893035)) (lf 3293509)) (node (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 1153049059969204328) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 1071953475719790628) (lf 2007251) (lf 2007251)) (lf 107212853870620))) (node (node (node (lf 92919001325701) (lf 878304193193394216) (lf 92919001325701) (lf 92919001325701)) (node (lf 797232803100295312) (lf 8412670155297269645356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 140202833862871) (lf 720652910756888588) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249050845) (lf 1153049056546455632) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805780631) (lf 1144021520621748288) (lf 10805780631) (lf 10805780631)) (node (lf 12550840493) (lf 1112511162878771208) (lf 12550840493) (lf 12550840493)) (node (lf 134155989721314) (lf 130852622024736) (lf 134155989721314) (lf 134155989721314)) (lf 3383707)) (node (node (lf 35736342732825) (lf 783720902826508332) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 120958292295716) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 8117360110635189665818) (lf 139104127590573) (lf 139104127590573)) (lf 3227993)) (node (node (lf 128105521225897) (lf 900822190524940316) (lf 128105521225897) (lf 128105521225897)) (node (lf 1761367) (lf 9127100424) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1062977062656868388) (lf 8389566565) (lf 8389566565)) (lf 116557897359444)))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 9298194926834138529820) (lf 7315234853) (lf 7315234853)) (node (lf 8120967193) (lf 8191147077034557440008) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 8781650074967428808752) (lf 2040055) (lf 2040055))) (node (node (lf 6346382602072256233604) (lf 1026927928967725100) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515699) (lf 9372080998813587701818) (lf 1515699) (lf 1515699)) (node (lf 53332689952801) (lf 8560081960708442816524) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099734106302)) (node (node (lf 51129505521691) (lf 1144030866671910996) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 1112516660705427468) (lf 4362592315) (lf 4362592315)) (node (lf 7047274597) (lf 140749300564016) (lf 7047274597) (lf 7047274597)) (lf 3457321)) (node (node (lf 8265006124671624773784) (lf 1026937272937513044) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15570903176) (lf 127555362160708) (lf 15570903176) (lf 15570903176)) (node (lf 8657952877) (lf 8117360113933724549152) (lf 8657952877) (lf 8657952877)) (lf 3482023))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 104465417232550) (lf 900818892795314216) (lf 104465417232550) (lf 104465417232550)) (node (lf 1810525) (lf 8560289124092278980616) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1071977664975962180) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237139) (lf 963877534721294388) (lf 1237139) (lf 1237139)) (node (lf 3825639465) (lf 8265105231896812109908) (lf 3825639465) (lf 3825639465)) (node (lf 140752589668572) (lf 8560280119092047478796) (lf 140752589668572) (lf 140752589668572)) (lf 70926889590881)) (node (node (lf 14832378013) (lf 1135032463510175844) (lf 14832378013) (lf 14832378013)) (node (lf 17114325167) (lf 2023504) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899561) (lf 14764703824) (lf 136904835899561) (lf 136904835899561)) (lf 3391803)) (node (node (lf 3154452519) (lf 9150593950447406153752) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 140754065293392) (lf 1794187) (lf 1794187)) (node (lf 7047094321) (lf 8707854082677108604960) (lf 7047094321) (lf 7047094321)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 11215908654132681343016) (lf 9298167911833444024360) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9298167940976811278492) (lf 127552744914956) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14020102025498824900700) (lf 8781713137456840015942) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 954862087519273092) (lf 109964250579008) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416524441) (lf 9150621013826612281444) (lf 12416524441) (lf 12416524441)) (node (lf 64328745918501) (lf 127553684439066) (lf 64328745918501) (lf 64328745918501)) (lf 141304224751809)) (node (node (lf 855771900802187414) (lf 109961632940060) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17248559289) (lf 1071955127940530202) (lf 17248559289) (lf 17248559289)) (node (lf 16846266603) (lf 140753058660456) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 57727649128485) (lf 6862963500321660567580) (lf 57727649128485) (lf 57727649128485)) (node (lf 184724396580942) (lf 76974940848136) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 129749620391972) (lf 2056419) (lf 2056419)) (lf 107213659177000))) (node (node (node (lf 110512261177481) (lf 963877533915988008) (lf 110512261177481) (lf 110512261177481)) (node (lf 434227) (lf 9371900847131911159852) (lf 434227) (lf 434227)) (node (lf 140202699514015) (lf 8707583855704349605900) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980484317) (lf 9445732885811436437596) (lf 16980484317) (lf 16980484317))) (node (node (lf 12416458905) (lf 123158725681248) (lf 12416458905) (lf 12416458905)) (node (lf 12953493677) (lf 1071955126732570632) (lf 12953493677) (lf 12953493677)) (node (lf 61029942616135) (lf 13288128548) (lf 61029942616135) (lf 61029942616135)) (lf 3326217)) (node (node (lf 10625756967207516225564) (lf 954857688666898476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459221259480481796) (lf 140749501890596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135037413930401964) (lf 1062934181703090202) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3211615)) (node (node (lf 1044936280432255142) (lf 9371783744745506291740) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 118211661586583) (lf 9127460872) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 96762392510512) (lf 7852564533) (lf 7852564533)) (lf 123154967126112)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 9372080982320913285148) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376104027) (lf 1044909887320522760) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 990900775847247940) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 1135014320024813612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2023609) (lf 9372062987713613070400) (lf 2023609) (lf 2023609)) (node (lf 6510321697) (lf 891789696731480076) (lf 6510321697) (lf 6510321697)) (lf 2105473)) (node (node (lf 10805813403) (lf 1117010368419266646) (lf 10805813403) (lf 10805813403)) (node (lf 4228341807) (lf 16577200160) (lf 4228341807) (lf 4228341807)) (node (lf 7047274537) (lf 14898937924) (lf 7047274537) (lf 7047274537)) (lf 3309867)) (node (node (lf 303139) (lf 1008923973939626070) (lf 303139) (lf 303139)) (node (lf 1695949) (lf 135805658841156) (lf 1695949) (lf 1695949)) (node (lf 7449944145) (lf 8781442900588476366880) (lf 7449944145) (lf 7449944145)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1008913529384468508) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410598) (lf 954873083440300072) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725718556701) (lf 9445777875628221857800) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 1071978764487606340) (lf 17114833147) (lf 17114833147))) (node (node (lf 14161240211) (lf 1116999922052169780) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 9298185950421209350228) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 8707863078881247084556) (lf 6913040483) (lf 6913040483)) (lf 70926889394241)) (node (node (lf 14832345229) (lf 1144040762276560998) (lf 14832345229) (lf 14832345229)) (node (lf 70922862469153) (lf 15570722920) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117020816129425576) (lf 15972810832) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408193)) (node (node (lf 11745435815) (lf 6346436651858344083484) (lf 11745435815) (lf 11745435815)) (node (lf 14832738445) (lf 1062970470351863900) (lf 14832738445) (lf 14832738445)) (node (lf 13577380159482652917808) (lf 9445777888822361391136) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 1134993976845107230) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751783081) (lf 9298194933431208296488) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701911) (lf 693631310845132812) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 1062970465587003472) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 98415417786376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 96767761055776) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124410560)) (node (node (lf 999903581619609750) (lf 1116978479159509020) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197695665) (lf 87968916832288) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742821) (lf 720660605190799386) (lf 7315742821) (lf 7315742821)) (lf 3244363)) (node (node (lf 89464347790445215167578120) (lf 8412490002516081475612) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1744981) (lf 8117197971152999383048) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 120952453726244) (lf 1859763) (lf 1859763)) (lf 98965711314996))) (node (node (node (lf 7379454313395251101828) (lf 1116999921246863400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1532083) (lf 9297996778346138517550) (lf 1532083) (lf 1532083)) (node (lf 9371954918371161129118) (lf 76970377641996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 9445777922907221852254) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1269787) (lf 138551888011388) (lf 1269787) (lf 1269787)) (node (lf 16980123821) (lf 12013633548) (lf 16980123821) (lf 16980123821)) (node (lf 128108608643271) (lf 15570108452) (lf 128108608643271) (lf 128108608643271)) (lf 3260685)) (node (node (lf 106113677910161) (lf 1035922481959714860) (lf 106113677910161) (lf 106113677910161)) (node (lf 12027664488512300269574) (lf 891811144321777712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8523735143) (lf 1044919782925271066) (lf 8523735143) (lf 8523735143)) (lf 3424613)) (node (node (lf 3959808045) (lf 1117002669220626460) (lf 3959808045) (lf 3959808045)) (node (lf 1108003719927611542) (lf 129751499767816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 1062946276330995760) (lf 16712114389) (lf 16712114389)) (lf 126456924602470)))) (node (node (node (node (lf 1597575) (lf 1134990678310223896) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 9150539910550412492830) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853203) (lf 990866690986868744) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 120952453726276) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 97317584773257) (lf 109964250431534) (lf 97317584773257) (lf 97317584773257)) (node (lf 1564839) (lf 1135023667752697940) (lf 1564839) (lf 1564839)) (node (lf 8657838161) (lf 1071933684510654476) (lf 8657838161) (lf 8657838161)) (lf 70927023841345)) (node (node (lf 10537361549) (lf 1117015862219309152) (lf 10537361549) (lf 10537361549)) (node (lf 8523341855) (lf 2023460) (lf 8523341855) (lf 8523341855)) (node (lf 8121032745) (lf 17180917828) (lf 8121032745) (lf 8121032745)) (lf 3375413)) (node (node (lf 29140078370853) (lf 1117018061578109028) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679499) (lf 1044943977214443590) (lf 1679499) (lf 1679499)) (node (lf 7449747505) (lf 1044923081460056096) (lf 7449747505) (lf 7449747505)) (lf 3449251))) (node (node (node (lf 1122437) (lf 1135014318951071772) (lf 1122437) (lf 1122437)) (node (lf 3288719405) (lf 1035937876733116456) (lf 3288719405) (lf 3288719405)) (node (lf 123709890978005) (lf 87970325725196) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 1071986461069115460) (lf 17114816699) (lf 17114816699))) (node (node (lf 12147957893) (lf 963877535123947578) (lf 12147957893) (lf 12147957893)) (node (lf 8120639513) (lf 9372062998708729348180) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 9445795892225754628108) (lf 15504007331) (lf 15504007331)) (lf 8657838145)) (node (node (lf 52228882915351) (lf 1144052853146370172) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575601) (lf 15838666860) (lf 12953575601) (lf 12953575601)) (node (lf 1117020815994978472) (lf 129757136912476) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178821)) (node (node (lf 15503515811) (lf 900812294920142876) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1112516666208354398) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 96762392346660) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 878296496611885096) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390276241) (lf 9297996777246626889772) (lf 97318390276241) (lf 97318390276241)) (node (lf 105785658228184424664186958) (lf 8559982881516640485388) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 1071978764487606352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7895918115861830975622) (lf 1116999922857476160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953542837) (lf 135798813392904) (lf 12953542837) (lf 12953542837)) (node (lf 134706081112293) (lf 120957017227296) (lf 134706081112293) (lf 134706081112293)) (lf 3162371)) (node (node (lf 53328528793629) (lf 774711504548495400) (lf 53328528793629) (lf 53328528793629)) (node (lf 1597507) (lf 12013043748) (lf 1597507) (lf 1597507)) (node (lf 8389500973) (lf 792718200034066458) (lf 8389500973) (lf 8389500973)) (lf 3244369)) (node (node (lf 97318121824393) (lf 9371720694350722990108) (lf 97318121824393) (lf 97318121824393)) (node (lf 7852433477) (lf 8781280757807751200776) (lf 7852433477) (lf 7852433477)) (node (lf 8389599349) (lf 1062970465587003428) (lf 8389599349) (lf 8389599349)) (lf 105562781081664))) (node (node (node (lf 1155211) (lf 878297596391964716) (lf 1155211) (lf 1155211)) (node (lf 1387172460663054386) (lf 9372080992216517935150) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6510338141) (lf 1044912086343516172) (lf 6510338141) (lf 6510338141)) (lf 141304358985951)) (node (node (lf 50031738707987) (lf 1008922874092453972) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980025501) (lf 135799081566220) (lf 16980025501) (lf 16980025501)) (node (lf 128108608413863) (lf 11811717168) (lf 128108608413863) (lf 128108608413863)) (lf 3211553)) (node (node (lf 106113677893777) (lf 1026916382216585262) (lf 106113677893777) (lf 106113677893777)) (node (lf 7896134315035445444742) (lf 1044933531652653104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773452463) (lf 8707854079378573721626) (lf 140203773452463) (lf 140203773452463)) (lf 3408231)) (node (node (lf 1342130966965370924) (lf 9298113862040845713436) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8120885333) (lf 792708304429416456) (lf 8120885333) (lf 8120885333)) (node (lf 16980549813) (lf 1044931877553176624) (lf 16980549813) (lf 16980549813)) (lf 138551552508028))))) (node (node (node (node (node (lf 286739) (lf 878296495538143256) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 9371954881531346681884) (lf 3288702989) (lf 3288702989)) (node (lf 8120967253) (lf 792708305771692040) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 8781641067768174051376) (lf 1040503) (lf 1040503))) (node (node (lf 147337511141389) (lf 954857688331354156) (lf 147337511141389) (lf 147337511141389)) (node (lf 417831) (lf 9371900854828492554298) (lf 417831) (lf 417831)) (node (lf 8657838175) (lf 792710505600253964) (lf 8657838175) (lf 8657838175)) (lf 140204578824415)) (node (node (lf 8043618172539877081226) (lf 1117009268907638868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135009372759752860) (lf 98415686582284) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9076843046387410583718) (lf 127555160834096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375401)) (node (node (lf 123708011454617) (lf 136352864796792) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490503816) (lf 108863664209988) (lf 13490503816) (lf 13490503816)) (node (lf 1144045712428351662) (lf 1062937480237711392) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375473))) (node (node (node (lf 1597587) (lf 878307490923020316) (lf 1597587) (lf 1597587)) (node (lf 11142328850567662002214) (lf 7822194198753371848744) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967070875) (lf 8707854069482969071624) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 140746078945348) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 96767761850504) (lf 1144021519413788718) (lf 96767761850504) (lf 96767761850504)) (node (lf 9076653869361316282518) (lf 1135032463845720164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025212065) (lf 1044912086343876620) (lf 123710025212065) (lf 123710025212065)) (lf 8658083905)) (node (node (lf 14832378013) (lf 1144037463741677664) (lf 14832378013) (lf 14832378013)) (node (lf 12819325087) (lf 13289021510) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915945) (lf 129755660517446) (lf 136904835915945) (lf 136904835915945)) (lf 3359031)) (node (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794243) (lf 129754385449040) (lf 1794243) (lf 1794243)) (node (lf 7315529777) (lf 1044923081460154400) (lf 7315529777) (lf 7315529777)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 864777999202385950) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 9150539916047970631720) (lf 3288703017) (lf 3288703017)) (node (lf 9298167940976811344076) (lf 9395896332) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 14020102025499227619436) (lf 8707854103567829532742) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 954862087519273106) (lf 1116999922454822970) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526441) (lf 9298185957018279116896) (lf 12953526441) (lf 12953526441)) (node (lf 59930430971941) (lf 108861986488346) (lf 59930430971941) (lf 59930430971941)) (lf 141304358969537)) (node (node (lf 122606352326807) (lf 756690508969213980) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 17181892736) (lf 141300197744801) (lf 141300197744801)) (node (lf 909419) (lf 130856782774366) (lf 909419) (lf 909419)) (lf 3342661)) (node (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 1153057309863182440) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 108856349327396) (lf 2007219) (lf 2007219)) (lf 86871083409438))) (node (node (node (lf 110511187370117) (lf 878307491728326696) (lf 110511187370117) (lf 110511187370117)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025162911) (lf 720652911562194956) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 1153051255569743952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893321) (lf 116561655914580) (lf 10268893321) (lf 10268893321)) (node (lf 16980074677) (lf 1044933528968298504) (lf 16980074677) (lf 16980074677)) (node (lf 134156258156770) (lf 140748226822176) (lf 134156258156770) (lf 134156258156770)) (lf 3178761)) (node (node (lf 53330676293661) (lf 810742500590780460) (lf 53330676293661) (lf 53330676293661)) (node (lf 1859779) (lf 127555362160676) (lf 1859779) (lf 1859779)) (node (lf 1135037413930598604) (lf 8781442897289941483546) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195229)) (node (node (lf 128104984289417) (lf 7822257242551085383708) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839151175) (lf 96766150443016) (lf 5839151175) (lf 5839151175)) (node (lf 8389566549) (lf 1153051255569743908) (lf 8389566549) (lf 8389566549)) (lf 116561319952468)))) (node (node (node (node (lf 1138821) (lf 109964250251288) (lf 1138821) (lf 1138821)) (node (lf 7315234829) (lf 9371981903129110954012) (lf 7315234829) (lf 7315234829)) (node (lf 1549304248956272724) (lf 8560081958509419560968) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2089207) (lf 8707908134668730171440) (lf 2089207) (lf 2089207))) (node (node (lf 7526974222789667537028) (lf 1035935128222482476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564857) (lf 9150593972437638709312) (lf 1564857) (lf 1564857)) (node (lf 70925010329633) (lf 8707655913298387664908) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099733975230)) (node (node (lf 51129237069837) (lf 1008923977362178134) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 1112518859728715788) (lf 4362592303) (lf 4362592303)) (node (lf 66527500755045) (lf 13288128580) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 8265006124671624773776) (lf 1035944472192270420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 745551) (lf 135805256138820) (lf 745551) (lf 745551)) (node (lf 7449976913) (lf 8191147090228696973344) (lf 7449976913) (lf 7449976913)) (lf 3391859))) (node (node (node (lf 872488965) (lf 954870333855924252) (lf 872488965) (lf 872488965)) (node (lf 1071961176731410598) (lf 900822191330246696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057749) (lf 8781650052977196253192) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 1153042459476590660) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 9150548947436481200212) (lf 3825639449) (lf 3825639449)) (node (lf 123709958095008) (lf 8707854071681992327180) (lf 123709958095008) (lf 123709958095008)) (lf 70926889590849)) (node (node (lf 1286285) (lf 1144039662764933220) (lf 1286285) (lf 1286285)) (node (lf 17114325151) (lf 14765416540) (lf 17114325151) (lf 17114325151)) (node (lf 128108474212521) (lf 14898937936) (lf 128108474212521) (lf 128108474212521)) (lf 3522875)) (node (node (lf 6912548903) (lf 7895918118056491204636) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 1044956071842349148) (lf 1925259) (lf 1925259)) (node (lf 8657707057) (lf 8707863089876363362336) (lf 8657707057) (lf 8657707057)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 1026927928028200990) (lf 13355901063) (lf 13355901063)) (node (lf 97318524526761) (lf 8486529186987256873000) (lf 97318524526761) (lf 97318524526761)) (node (lf 9298154428528259072156) (lf 129751768203276) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768237) (lf 9445795924111591833670) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 5838675991) (lf 954870336271843392) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 9298276032309361573990) (lf 16711622825) (lf 16711622825)) (node (lf 59930162274341) (lf 129752707727386) (lf 59930162274341) (lf 59930162274341)) (lf 141304224555201)) (node (node (lf 999887088878043286) (lf 954848892573876252) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953460897) (lf 98417028399136) (lf 12953460897) (lf 12953460897)) (node (lf 16040943843) (lf 130857722298476) (lf 16040943843) (lf 16040943843)) (lf 3342663)) (node (node (lf 57727112224777) (lf 900814493943431196) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 630578717038575624) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 130849266237476) (lf 2056403) (lf 2056403)) (lf 94567664803884))) (node (node (node (lf 110512261243017) (lf 1008913530189774888) (lf 110512261243017) (lf 110512261243017)) (node (lf 483379) (lf 9298167914032467279916) (lf 483379) (lf 483379)) (node (lf 9371954918371161194702) (lf 8781370831999322030092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345131228) (lf 8707908158857985982556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393353) (lf 125357748936804) (lf 12416393353) (lf 12416393353)) (node (lf 12953493661) (lf 1112519958971924488) (lf 12953493661) (lf 12953493661)) (node (lf 108203214782563847118798886) (lf 655396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178765)) (node (node (lf 10625756967207516209176) (lf 963864887921655852) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953940565910645915652) (lf 140754065293348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413527748780) (lf 8191246166121964421146) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3318163)) (node (node (lf 1044931881915957384) (lf 954873082634993692) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122609976533143) (lf 120955406614536) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 990888681219326000) (lf 7852433461) (lf 7852433461)) (lf 123158389719136)))) (node (node (node (node (lf 1138823) (lf 1026927927625547800) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 900812295054360606) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869851) (lf 1062924286098440200) (lf 6241869851) (lf 6241869851)) (node (lf 8658034793) (lf 1062958370958917700) (lf 8658034793) (lf 8658034793))) (node (node (lf 88520417976457) (lf 1144021519279570988) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564851) (lf 9372081002112122585152) (lf 1564851) (lf 1564851)) (node (lf 70925010313297) (lf 990868890010025996) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841401)) (node (node (lf 10537361549) (lf 1135024766928781398) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 417828) (lf 4228341791) (lf 4228341791)) (node (lf 8121032805) (lf 15570108484) (lf 8121032805) (lf 8121032805)) (lf 3326251)) (node (node (lf 6644080675) (lf 1026943870007279712) (lf 6644080675) (lf 6644080675)) (node (lf 1679555) (lf 140749501890628) (lf 1679555) (lf 1679555)) (node (lf 7449944113) (lf 891800691847757856) (lf 7449944113) (lf 7449944113)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 4630618117) (lf 4630618117)) (node (lf 130854635823270) (lf 963880282695057448) (lf 130854635823270) (lf 130854635823270)) (node (lf 12839492374438441861204) (lf 9445795890026731372552) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 1062977062656868420) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147957907) (lf 1135014320561684532) (lf 12147957907) (lf 12147957907)) (node (lf 8120705081) (lf 9150621005030519259220) (lf 8120705081) (lf 8120705081)) (node (lf 7181475939) (lf 8707908114877520871436) (lf 7181475939) (lf 7181475939)) (lf 8658034785)) (node (node (lf 1302559) (lf 1135043458626453624) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705568816) (lf 16577790056) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1049465172316979368) (lf 17180917840) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440961)) (node (node (lf 11342766215) (lf 6420223628153316507676) (lf 11342766215) (lf 11342766215)) (node (lf 15906480269) (lf 1071977669606621276) (lf 15906480269) (lf 15906480269)) (node (lf 1007733) (lf 9445795903220870905888) (lf 1007733) (lf 1007733)) (lf 3408255))) (node (node (node (lf 1188972292462395396) (lf 1135014319085289502) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318524493969) (lf 9372062974519473537064) (lf 97318524493969) (lf 97318524493969)) (node (lf 53332690001951) (lf 6493947545257412608012) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599021) (lf 1071977664975962192) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429659287) (lf 1026927930309902400) (lf 14429659287) (lf 14429659287)) (node (lf 12819325083) (lf 135798813130760) (lf 12819325083) (lf 12819325083)) (node (lf 107598382910851810972958756) (lf 10737975328) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 1157564759124213952)) (node (node (lf 999903581552459926) (lf 1134992877669023772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197695649) (lf 135800424103968) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792478821) (lf 6493974574551758274586) (lf 68726792478821) (lf 68726792478821)) (lf 3342667)) (node (node (lf 89464347826474012186542088) (lf 8486276978811053899804) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5704933445) (lf 8190984947447971807240) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 122052099571748) (lf 1728691) (lf 1728691)) (lf 107214464483380))) (node (node (node (lf 7379454317793297612932) (lf 1135014319756378152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466531) (lf 9150539919346505515054) (lf 1466531) (lf 1466531)) (node (lf 9371954918370892693662) (lf 891789696731217932) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634616894) (lf 8781713156148537688168) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 138551888470140) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123805) (lf 16577036300) (lf 16980123805) (lf 16980123805)) (node (lf 128108608643239) (lf 15838576676) (lf 128108608643239) (lf 128108608643239)) (lf 3293453)) (node (node (lf 123705863954577) (lf 1116987275252531244) (lf 123705863954577) (lf 123705863954577)) (node (lf 12027736546106338197510) (lf 990890336124108848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 1071941381092147226) (lf 7449927727) (lf 7449927727)) (lf 3457381)) (node (node (lf 7181131821) (lf 1135017067730141212) (lf 7181131821) (lf 7181131821)) (node (lf 1108007568553853078) (lf 130851011411976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 1071953475719954480) (lf 16712114357) (lf 16712114357)) (lf 136349106659448)))) (node (node (node (node (lf 1204363) (lf 1135014318682636312) (lf 1204363) (lf 1204363)) (node (lf 15906218125) (lf 9298113863140357341214) (lf 15906218125) (lf 15906218125)) (node (lf 16846135515) (lf 1044909887320621064) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 122052099571780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 792721505079361672) (lf 1026927929101942830) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1564823) (lf 1008923977697722454) (lf 1564823) (lf 1564823)) (node (lf 6510223393) (lf 1152998479011282956) (lf 6510223393) (lf 6510223393)) (lf 8658083961)) (node (node (lf 121506572230797) (lf 1117015865977405536) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 12013928496) (lf 12953575599) (lf 12953575599)) (node (lf 136904835916005) (lf 13288210502) (lf 136904835916005) (lf 136904835916005)) (lf 3391797)) (node (node (lf 55528357437477) (lf 1135033559599251558) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695939) (lf 1153030368271532102) (lf 1695939) (lf 1695939)) (node (lf 7315726417) (lf 1062937480237973536) (lf 7315726417) (lf 7315726417)) (lf 3473785))) (node (node (node (lf 1155205) (lf 1144021518205829148) (lf 1155205) (lf 1155205)) (node (lf 35737416622121) (lf 1117002670025932840) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218709) (lf 9395535884) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 1153051255569743940) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295670937) (lf 1008908580441292858) (lf 14295670937) (lf 14295670937)) (node (lf 12953526453) (lf 9372081013107238862932) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 87971265249306) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002361)) (node (node (lf 52231030431771) (lf 1144052856904466556) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953575585) (lf 16577822828) (lf 12953575585) (lf 12953575585)) (node (lf 1925227) (lf 130856648556636) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 11745419399) (lf 7822176177757792567324) (lf 11745419399) (lf 11745419399)) (node (lf 7449747535) (lf 1062971565098647603) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 990888681219162148) (lf 2023669) (lf 2023669)) (lf 83572548526104))) (node (node (node (lf 92919001325703) (lf 783718703467708456) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751766673) (lf 1026930677746794540) (lf 106114751766673) (lf 106114751766673)) (node (lf 105784551419033653416149022) (lf 8707556834106585333772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249050869) (lf 1153043558988234832) (lf 17249050869) (lf 17249050869))) (node (node (lf 1253401) (lf 1135012668542779456) (lf 1253401) (lf 1253401)) (node (lf 12953542829) (lf 891811141637423112) (lf 12953542829) (lf 12953542829)) (node (lf 1099008067021611234) (lf 122056528871456) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3252619)) (node (node (lf 35736342749209) (lf 109962438246440) (lf 35736342749209) (lf 35736342749209)) (node (lf 565315) (lf 16576446500) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 84667764342810) (lf 68726792429613) (lf 68726792429613)) (lf 3293521)) (node (node (lf 128104984289447) (lf 7084333436405832597532) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832804051) (lf 9445363544462503018504) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 1153042459476590628) (lf 8121131109) (lf 8121131109)) (lf 107215269789760))) (node (node (node (lf 1269899) (lf 878300894926897196) (lf 1269899) (lf 1269899)) (node (lf 11363716797751741530148) (lf 954873084648259642) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332690051153) (lf 1062926485121433612) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985919)) (node (node (lf 10404368998033204142098) (lf 1008922877850550356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16979959965) (lf 806241099718197260) (lf 16979959965) (lf 16979959965)) (node (lf 131407143526599) (lf 108863462883376) (lf 131407143526599) (lf 131407143526599)) (lf 3326241)) (node (node (lf 123705863938193) (lf 1135002773273673774) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 1112516663121346608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144045712696983758) (lf 8707908122574102265882) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3424615)) (node (node (lf 1342130966965354530) (lf 8265105201110486532124) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5839167513) (lf 74772159692808) (lf 5839167513) (lf 5839167513)) (node (lf 16443547861) (lf 1071953475720052784) (lf 16443547861) (lf 16443547861)) (lf 139647641542782))))))
set_option maxRecDepth 524288 in
private def p27323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bbc3ff485182b21a8c77786131dd21fdc78187fa908f056442c88550d4621443068f0311e91f9605c8d0d01a60eb41d284751e0e212c42386a910b102e606983ad074a02e423a87e88173056403e8f17124a1a540b0815900fa029477f8ed50ff60c4436580bb01721fdc3f287d5056e17847864ec59d8a09f2492c15911eb01f40528ee8903b207446f40d382c2056403e80d3124a02943fd86c11dcd027e3fd809f11e9034e0ac807d014a034a773c15900fa029477384b29e070b4474a409f80fa01ac04f4eeb80fe0c8406d814c81a7034c3ee41619e06056403e80a50fda3bac78281610f7d3c1678f80bb1e091fa60ac807f029e3c220b0c07d02b2029403f81611dfe0c840a680db08061fa278fc07d02b202947818641075a0e743e18f13889a3c52782cf0300fa056405287ed0c820eb41ce84470fca10bc24f8dfa9dd73c0c03e8159014a1fb43ee86b501a63bac0b481670f7e3c4c3e14f0382b201f47818f051e2d3c6609987c29e0b0eb478281591e320d6c19182a11a1a19041ce807d1e3e042478a844f07c2029431287f70d2e1ffa78fcf0502b212cc03e8133014a1f0a78ccf051a1a0b2c16481591e323c1c03e80a50fee1efc34b87ff08ca3c7620287e89e333c6477f4f059e06056403e8f051e2d3c5603f807d1e2a315c0888d649e0b1b4436486951e32056403e80a51dfe1ffc3fb8f050c0e0c7431685dd0cee1ecc3db87b50f561e9c3968f1c85ab09bc07b82d49e3b1924323855d0f9e0bcc16f87c30fb2043478dc26f05a93c66781815900fe01f40a784671e3202943f487dd06421b440a687f701aa10143df4f1982b23c0c03e8efd1e2f02943ee4f0b80fe0a4c147814c9dfb01fc77e4f0382b201f47818d0d0d3a3c2c49280a50ffd3c2e7858efe9e071a547858f0302b201fc03e80a51dfe24940a784530ffe181c3168f17062619dc3df87b3056a1ed439983369e2f1ffc316860700fe05640a7845300fa03540a6830b064e1f64789867704de1f0c3db87ab0e5a0b5478ac10b021a3222789c07f01aa0534185814f08a61ffc78086070c5a19dc788c7331e1f1ed43d94f0b8662056403e813706223c2c34a80a51dd23b5405c80bb0faa1f9415585ef1e1b09f476283369e173c0c0ac84b29e073c0c25286b31a193c0e7818f099e0e3bfe0ac807d1dfd3c1e6828f0580fe04e46614f0382b201fc03e8925029e12940528d0d0d3a1ffa14fc29f06b53c0603f80d5017205343ea83211cfe1f7239fc7a50e7d3bfe05287c69dfb0c841ad829302991bee37d86ee9df70d7c779c0371de6020a38cc5310e313be606d8ef787a20fd277ac35f010a3bce1b58ef18df21cc43a34eef80fa0292776c76b0f461d6239cc7390e761ec2069c15900fe008c010800f002e0e94775814f08d60cbc0a680d30fda05a43df4eeb8f8e058c3f64ee98f8e057c3df47218f3a1c82395c7b50e552076490816910393b9e2218ed58f863b543e34ee58bfa032a771c7dd0fee1a8c3ff4ee18372141a76dc31f1db53b7e26d85d89dbb054c13e4ec18c1a0b3c7604edb836a09541164ed98c1a3b02471c1b504591a8619685828cf319e435088e28e4b20cc356883a8dc71b8c392427d84da09f276bc60f0c6a1a2a76ac15b0fb93b4e3da87969da33b3c0ec470d8f1a1c32492c07f08d2053a471c8e30d762492469c7370f371e743cd46a18d421a8c4694ecf8e1a1e343cf41538e3e1e620a7c14f053e054a766c16b0dfb1bc43d286fc9d9717343374dab8dc61ce26bdc32306b532b66bd8cad021636aa764c60d0be63b1c14886229d8f12e42834ec58e6a1c7e3d5871e8e4f18f434746e58dca1c9c1454ec38e6e1c2e3ce870a8ef71ed43bd4ec18be2188a3c5c78d0f153afe17780c89d7b09d4307863d0bb13aee105820d191d370e6e1820f18e53ae63bd87b50e0d08ce31a868c846308c414e82329d6f10840814e918c1a17cc4d349a98676170e1458e910e6513a630689a889c7138c2e184e89d6b17fc26f4eb38d920c8c34741f1859a07c24d6c123135701f401f808e86ab0b240b980f2868b0d541a282a68f031e043a0c7950e8124e61da803f0262023a48ec2cb0c511d8e39f87a50ec50dfe1b1837e91b7183438cc2cf0c5119e649c891d0d52236a113c5c10b9e0f8a0f9c607063619e411387bb0f1a1c620f7c1ef052207ca4d3c2cf0c4d034e06a80d308e20eb401549a5934a269c4d583fb13593ac6168862893530b4431349a5934626a41fe89a49347100420389a28c4317cc3104eaf81b611ac19783f30b9e1a3a36fc0850de61b7c3a0836c9d5b1bd4755c7850ed13aa61af84cf06d93a9e1af84cf00720db238ac1bd0376160a370c6e10e293a9607580c2835300e41af836d03523a8e3a287058ede1c12750c4230bb11c463d287109d3f109c1d84e8d806a3a340424e9d80723a6e0e58e99808e015a74bc547044a07ea74ac5f10c49006e01c81cd0992069a009c01b0026079c03a4e9385920d6a3a4c7a30e913a463da87268e1f1c3c3d186ee9d1f03a415346fb8f461bea746c1a70de61c0e3ca87029d170f2c2c34e898c2206e41534e878592060c0794e858c1e15f4741c1c10a11294e286851914a514160dc85049d03143425a84d49587035c1f941df83ca077c153460b8c12182c5614e7f85560cda73ec4b509dd) (q (ReplayFast.packedGroup 6 0x1cbe39787bc8f47044c3d14e49884e197a721c6810dad13b62768376934702bc0814925806e0daa428c5450db91f1e1e488508f57085445f47a981ca03b415347a58e7219223d1c0af01891e7627c837e83c707740f182a68dbf0d7c36f4795807a1f1a32fc3cb0cbd1a261e586888f0718243c14793840a3aea3c8c40d13451e3e3048e7c89e3182427844ef8c1213ba1b5c35f06d50dbe1af836e86d30d7c1b4436d86be0db230cc6050c3119de30386768ceb181c33a437386c20dca1bbc36106ed09fe136827e86eb0d841ba478d861a39fa3bace430776392239dc3cb12491cbe39d872e8b7b1e742de47318f3a1dd238bc7310e2d1ca63d287288e031e9438047778f1a1dda3b9c7ab0f1d1dae3d587a88ecb1eac3b9472d8f561cb23aac7950ec91d363ca874c8dbb1e8c36e400b8f46002a3a9c7a30ed516f63c885bc8ea31e4c2de43938eaa0e4a394c75307251b763a8839285171ca4145400b8dba002a770c60d1e051efe18d87be9d93184477042338c1e08ca763c51f1d913ade3088ec69d67183c7594eb180fe3ada757c60f1d5d3a0e3068eb08c431834310491d8c1a24724d3c60d134d040603f8100820b01fc082410780fe041a1c0c36307010dee1b1837a8d17183c34542db84ea0b6a349c60f0d251a36307868c820701fc08143d386ca0f4a049c07d0125025603e8094811b01f404646278c1a189a311c60d0c451a4630786908a0f184428345098c223a0a282c6110a11140e3088502897f1844282437d86c60df213bc367097d066e13b819a812301f4048408f80fa023a561c61315850fc630983f087f3184c1fc43f38c260fca1fbc61307ed3a462968e908c1718143054f258e7e1ba2791c3c907613c1e20f8f069e4310641f4839306ea1d4c3d2874a9e3f12ac1ac809d1e3b049c07581909d7303ac75c46df806e085c26786de9e1b01247864f17841e021278ac343045609a2789c4eb0a6d01ee04b807a9e1b012c1534eb99d72031246fc07d01360ed446f4eb9803201c2376ceb903a501ee03e83b5025600ec04740798e621bb2006c079001a01ea785c0471ddd3c2616480c29e0f10742ec4f05806e1b7a721ce4307820f0c72e4f019c8a15fa0f4c1e9054d3bfe29e853b0972142277ec3870a6d3be637486f18f4a1bc277bc36507611e160178ee28ed31da43c287428c7718ec3474eef81c60152775c85d110608fc43e4ee98bb239141b383b08eff1e743bf4ee78c3e1b52771c1d11d311e3e3c785bc9dab09ec0654ed3892a10e2375c0e300b1016e3ca86eb00b3016c00080589d7f0f6c77d493980fa24e21aac0d506a93a563098ef89cdb06d411747b588361ed237fc7310dfd397e3098ef69c8b15442a785d89c87392472283c51c8539261df83bd1c91394601383b08cbf12a432f46898d1211d26d4c6810b0935761b385d88df31cc437c47678f4a1d9a1fac61307e9249620d86811249315e20d8925894a11d247ac07f015e3ada46fc12b011d22fe01780849103184c307847890b3184c307846e90ab0e6c1ca885189f2160a425c12d0321187630e85d8908f00bc02b48439d7e031240ec491093e366a32fc68108e9194e329865f0bb11ffe27c857e868f0d1c1ab82a68fef09e413b802a8fd3072c0d2476f8922127c6d4471b8922344a249c76f0e35121e2438493090a12447364493890e396423e8e5e890f121c24e84931ca11f1e0f480ef00ed1e0e0d78e7c88ef1dbc3c1447388ee0e8423947278c1e0ca4393468f8c1e1a3a3dfc62d0c0e1a642bc86748f6b129c22647578eae0e4a3d9c35f006e0f341b587258e7e1d6a1a5c03702f302141e681678df21cc43b0415d858a030a007c15d02ce06240be8183001e007c1a9834b1a1a05e439288370c4a17d406246258c1a18920bcc17902ba0d4c686839d02ce06241d6817d089a05d40c187b3092601fc03e800f003e32246b280c305da36fc105888101ee210a3d9c07f00fa003c00f884b117e03dc62b80c305da3574105888882f305740b3817d03061eca0b3c15d02ce06040c381790f8e1f0c03f807d001e007c3d987d901ee315c06182ed1aba082c3e747b3801e007c3d941678ff6059c68686b10fd91ece16e80c28e33183438c46798f2a1baa314c60d0c51059e1a9815c82c308b40e0857e82bb335404fc16102ce1fec0ae82f7013d05760ae8167013e05643da86790f66027c0ac86c301721fa23dac7b302c20eb41ce8f1310751ece0b381610ff605740b3809f02b21b3c33ccefd0f8d05760b3809f02c2003c00f87b30cf2057478a87fb0fda10fc17880ca8f67059c04f816105ee1fea33cc7c302cf056477740b9875a0e9423a8eeb08dd027e0b081590f6a02e404f881c81a73b4c3d940b981a6056405c8f0b0f6a19e403e80a502b201fc1d6814f074a11bc06d814d064e0c2c22987ed0fba1ffc3ec816702d2181c31987c30f7e19dc3de8dab1e0119e634a87e50cf11ed60ac807d014a05843fd87b5017201fc0ac814f08ce3c2c06988471a1a1b2c3fb8f1d0f7d211e34a8ee30fcb183474a47b581a61ffc05c815900fe03540a683270fb218cc30381610ff60c2c150814f08a61f946868677094a1ecc78a87b50f861ccc78047e58d2a3c0c77140b981a6058405c87e5108e3b9c46f48479a1a05840ac83ad074a211c783847910a2) (ReplayFast.packedGroup 6 0x420610a80848ed30dac3b484368df71bec041507f8cc615a27f1c41b094a3f8a756cead010d3e460278f90a0fb06746e64f2386c63c8a81bc10b206d0dee1e4837aa0f7035c1fa4e519ca204127f3c03b011d01567f38054a0f30eec83bc49f079941d624683cc9cf7167473d405b80b61bca839c133002141c68388ceb19ea131467b5071a0e213242678d48a0e334642638d16a00f0ed48034fd587ea3f541f94ab3956628fc2898a3ca0df0ef4836c485079941ae27c822d0b05417e13a827320bd3cc60198f3120cd41a61b687250799419e0198054a0cb00dc0425063825a4186332844aa0bf04b41a986650605417626784c71931416e26d8f069f1700dc7c54a9f890a0fa454f505989fe0e0263ecc7d099e32da82bc65d0bfe112a82ac62d205619243b587b6847f0c3c11f81ad1f5d3ece7be8cc29deb178c7d947898f361e22560c72b0f4d2ace28e851515552abe01b8ef4955b1844307857e934b14943134791934a1e44556840307fe2aca556caaf08122b023c8c40b0f2210145565053a0a6146428e8aa4a0a728fc28b8a3aa0a31d6c7f44ead9d5a10e2827c415077a1ca2228c6f30de21d043ad836b079a0f5423d844b88960e64228504d89220f32825c0371ff5269e01d89a6a0930d3c1335047884e0514238504586a60642821c36b0ed210e2077c0ef0502030a7adc09d1eb541062a281fea07f155c21d503d808e0dd281dc49107b60f34392836aa06f00dc0414faf856640da4d3c3b71f5d15be29889a68ad315a41cd856ea07318d42328eb28b9f119475985cf158506ee01587f703760a9a81bc1d91d873b0c19d431b863619d20fec22503f91e761c1804d0f3940d61da812b089140ce36c86d70be2269a782c35f1e0940c631a86c10cdd40be3198f1aa05b179c21a8648a05718b433a50299b36190c6cf43398d3a0c4c19c4eed86220ce222eceed08b9409e2a4856ca04b18d434750238136024a15cc6f30de21d0475482b906d9408620d83cb0761407e01a821701093a2e3408e8aa03b1cb43844fdf82223f7c7f4501b87a63f0a80cc53f0c8215b27cac3d30a990ae602386e90e96015402b837705723e5277bc5491dee0ec280bc70d0e450c9e19389a28ecb074c3b284d4a02b0eac2b550139d021d963b28708a0230eac224500f8ab60db2806c8d3066d402e2528f3aa01300fc803c1310129401620b8fb8a007045c4d15001893e3f9c7774fff9ffa059e0b38fe89ffb00bc7fdc11101053fe61dd849f1fef3c2c7f3cfe707993fd621081049e770f2c79d4ff3822605144d14ff18c1a14d27f7c661095611341d585669fdb1bc47f6875b07993fb602386ef0de61d2433c805508060dd27f5c09b13593fa624c83cc9fcf01e43b04fdb9fb60dda7f2c1cf04163a327f1c661088d069e0ca81a69fc31d343ae4fdf82ce020a7eec4170e513f6e2888e989fb312942264fd789fa0a9a7eac3c706fd3f4e21381548f7b00cc3de4fd18e7e0daa7e7c36d0e8a1d1c3828079034e000c02b4fcd8446160a7ddc0331f753a3e1ed8e8e9f3300c47cc4ea39d46069a7e5c0331f930f6c7e3ced30ed20daa7e2c07900ad3eee7dd8e9c9f8715342b54fc189763efe0dd819a86df00e4267836e9f7b105c7694fbb8dd2133c39f836c9f7315143944fb78d0215fa7dac54503f53a3e1b587691d1d3ece1588618864f0c9c0824fb18ed6191a7d7c0991f5b08740484fab87f60dd2769c3db1da53ea60de84bd03353e9e06d83f68ec70dac3b1841083d307840f44fa5878a1b727d1cf7701113e861ef854c9f3f000c74b4e8f89063a3a7cec11b1f3702bc0824f999e163cbe02383c107d23cba7cbc0b107d60f4a0b5c0df02d503fe09c841901fd13b62a381fa87870f0c2764f95835e1bb43c14ef386c23bca7c9c0ef1e193be677c8f0a9f0f0d8c7c34f9180a20a9a77bc3671ded199e1d9866707c2113a74fc54900fe3a7a7c7c1cf1d313e3616180f29f173ddc041479d87921e727c4c03f01293e1e2a48f229f0b0edc04d821d01253e0e1088084818f17dc0634ef387b63bca7c0c0c30c0603127bfc4ab08993df601b82111ef713247bcc0851eef3bc41b6454d8a9a152c2ec4f7587d20dd27aecf070bb215341d8476d8e521db23c2cf5d0f093dce0e38056819b15243e340c7858a1892008c0cd0022031a7b8c8bf1df2211a7b7c7470df23db610580849ed7000c7464f69840602127b3c02f039e3d1479288469ecb082c45f4f63885217627aec6e90de23d727b0cef901093d7e25a81af09de17ac3be876509a93bde1d985670cab199c32a8f071dee17627aec207117d3d6e0f180709eb3196c2ec4f5787663d5633085668e1f00d40ca80890e1e3a5a349c6ef01110ca6194863d0d253b7e26e8ede8ea313543bb87509ea70e541d1856a9ea31c3c0fd4f4f8e061bcc0444f4d87a20fca7a5c4c10ad53d262a4856a9d1f105421c40f181e23a3a7a3c3ef01b93cd620a8f349e8b13241b64f4381d601c27a0c7490dcd3cfe01987410f793cf637081fa9e771a042374f39832a07ea1bdc4f906f53cde04b89ac9e6b11f421c4e9f87963a7a799c00b0dce015a798cf2506d93cbe373874906e91c5e0fd87170ead3cb6091808c9e570eac2bf4f298ee61df2793c51900ad3c0e08989a29cff02740f382689cfb00dc3dec3db06d5))) (q (q (ReplayFast.packedGroup 6 0x46362fc84e681a7034c33a42b987760ae28c5c2bf054d462605883e28d13129c20d8688a30f048c06151858afa14d28c1d16d21d945ee7dc917aa3033f847ba517f8c26183c239517d844a151c0ca8716a2f71d6c87651358992081489a517988323ee28bbc6c3046545d60da81eca2e707fc896c2d31f391e061b685618f0215827e5c5ff07c53b5608684171f9502ae0558ed4a10b0fa447446eda09e1d6a070c511035e03843764ed39da60e3c81d40e781ce3a9a7fbc49f00660eec7fb4f5f87763d7c1e645018a020e027afc047077600cc3ad87590eba44b439f87490cf2421c1b690851ebe015a8b8c75b0e7e421c3ae86790eb21d241dd903d07fe419a8b7c6e90dce1cfc3a48fab210d45b63ad873f0f7945ae01983bb207545a63a380790dd5458e07191629fb3106c7ec4f9b822e3e6a3b9c7730efa14423b8ce810f1e1dec3b84e638b4216447315147a28e1d127deceab1f79452e753914b0e893f1e1ed8417021a3f1a8b3c3e301914596267869ca2c70f6c3b151618d02129436c515f84f209cc064515d893238028adc03920754386097808c81cf1d0487040ad807a039c05680c4a2b33a9c3a0875d20f1403e0018001201e07ea8abc1190209117e1f4845ea2ab3a9c3a286e122a715141068f38a29b167c646879d229945462cf858f1c21453e2ce85ad1ced3f5e1c187951fae0dfa8a6c58f19210c96192822ea29700e48a4c4cf228f084c2a286e10e0a069c1208f388873105c0868438a13f0ed484f416d866a123c0b6445f8272106422f5145815e045c0625143822e43727cec4211f3945061b183890fc544fe1a78308a27b0e641d5856ca2770f441f14ef181123bc41b551398436440a89bc4c9226b065434e51338c220e02898c38500e913b60ca84ec9ebb0ecc7ae512f8766159c1d58446a2130e54884512d87763aa60238ea8a257424c83a5129877a106436e4fa5882a151c7d243c3808e0f0a893d0e7087544961398275060d448e13c8275020935566c2810f1aa93d3e1ed8aae803700dc1088f4f003544861de903aa23f0efc87a511d9f42113a88dc5c10b9a139288cc61301b60a9a7f8c6111fe1445e0858f8aa22b0ecc336812d0f69444e2fc84e49d4704447c5472586da0fb639290ec81b303641f6469d80723a8a19cc69d067110a608984288d233b5c34850d58bca4352888c3bb1fd13fbe1d98fee8e1f081c387510f80663bba136c03104d9054e15881529077042441d50c78d56431a077c03d01dd43ee01c8f449e8f00c47a2404f809e3d1a858c3b721f506c628681b0a02b026c80a5063863242c282cc3c920b126962fa89a4a05f12ac8314e49863240ba3c1c1451c9114462888782a0130ed4804510d8d963b82885c0d71cbd44261d1856ca20f19b41d9821b0ad944162a381fea20719b42b450a9876642a2867c09d069e09aa849c72506d923d61038aae87db035c1f690928f4700f407587a28d431a842bf44bf8972148c25f47e9894e112208dc11b11e909c637090ce84db09c413687e8a0cf011c83351018776421287fc4210242113a16bc11505ae050c08050fd828a109c08a8102a1f7087c04850f989923e2a87bc2d10c493ae601e8eb8a1eb00dc81d47038e061c4a879cfb90eb543c61078aaea1df02dc0154f3f9e7e1bca876c3bd08fe0f3283ac3bd20e943ae0888ebe9fcb06542648fe49abb0d946ae5097a12e1bca874c0332075439e1c783cca1cb11a43474ff3884e3fca871c6790eba4132870c75d20ed42fe0238f749d473a8c1b64fc59f8a1d1a2c3c3d107e116062c383a30b01054e85f81531de9437e1db8094a1bb02bc0804f7587823dd2348c6910e4e0c8c18243398c5a430419c50db8c62192286cc5e50c62156432350d78bda09f20d8c1b10aee1e3a86ac55f0c8d434e2ef851b074b0aec30c4161875e0e940b08230a1a3036c0ab50cf8dee0212390c6490e421eb2866c78b0b65432e2c88646a19317d42b750c78bba147430c50c5835a074a861c5e904f9430639c8646a17f178c13f50bd8d9a0b2c3f250bb841a31b285ccf0f20551c86390827c9eb718b433b4f11828e05247ad4eed9e223bb285bc649216b1dac3cc50b38cca1132858c6330ced3b0e2608f8a91fb17dc47e492185663b0c0e948fd858a189a41dc83b124210d447e50af8cc615b2856c0352157082c0bc50a98cda15b241dc83b086210cc484483b905a10bc41d43938e820e4a853c36306ca41ea3f6c7ef0fda00aa852c6bf0fc9428e0e08234a1430444043509f823e025274bc1951d2d3e0e01a8f828cd719ac2ec509d889a11241d8866b0cb20f7c6ae509b822e26aa84cc3a90b1107f62a381fca12f19e43755095809a01d2781c3e507013ac61d4802a930f3a0c4c34429815e3c0c2148eb121273e041f180c49f1f00c47c75091809a0dfa847c1a11b99423625c85029e831d6c3788f6c9d33011c74c8f410785422e0928190a113081c64d484b869e212a80ac12904320232059c0b30282040a7edc39920293aa6019875b0eb21d7439f87490cf23f6c1b64e5180fe10ac16c8e508c7715241d990210c760ec223bc0391d521d143708477099e06541068545035241042b0827b05a619041834093876e087c049508780660daa794c49d0799150e25a84c50a863ca43c75085808e0dda841c1cb00ad) (ReplayFast.packedGroup 6 0x1d240f3803d013a03ac84a80711a4201041dd8fab0695252e1df900e81cb00dc16b80e517e634c404286f30e820db42608aaf07aa2cdc59a804901021ef48c980ed071a34ec6a18d250766106c1e387e919c2028480787e1077e3bdc6a547e98836049c3f447ff824a0d3c0c841e5964e2ca42ec40e581ca012416b8037010a2abc37b86f307b61b8433c879117de34b47778f0b201e000c690839107720efc0f28d3e8f2300dc16b80850de61d041b684c1227201220f2c54909f23f340fd40e580920b5c01b8085155e1bcc1ed874106da1304072913919b9039601b82d7010a1bcc3a0836d09822abc1ed804901ca44e469640e5806e0214379874106da130455783db01ca44e45f78d2101db0eec7f640e5a32600dc04286f30cf22abc1ed86eb17de2cbc5988d3901ca071c0f280590ffe102469f83bf069503963758aaf07b6464c69c8037010a1bcc3a0836d09820f5407280ed024a1e423ffc3c70a9213e44a586a11f211e460088f13018d03b629a80ed09f212a43ff40ed8a6a1e4429e40e5878e2cc45978037010a1bcc3a0836d098203b4072894b0ffe3c4e10d907e9297152427c91b70b051bae01b80850de61d041b684ed898244e2134c3ab089d07e61df8d4681131304789404981120b5c15c8d49155e0ae469981f9069634cc1ed849f1a7a012467141f9877e0eec6a7879d1a4d022615c8d4905ae00dc0fc80890de61d041b5836d0cf20ae467b8bf5010234cc2768ce301421bac0e381a11ebe09a41ed8d3c84d31bdc370813312960bec176845104d20e448cc4f5f929209ac177896689db0ae4699803703f20224379874106d60f5467b8f5f024e13b20fcc109057233dc01b8d33010a07e40ca901b19c6042c0888ccf1a7a3f6c7ce501b806e0214378875b155e0f5408482b909da34f408790ed199e3fcc6a244ed8de21d6c37b86e1205e35442cc8d4f09da406c1de83bb1a8a349c253841b2365406e8178d510de21d6c7944fdb8dee1b8416982eb03fe0e4422844ed84463ce41c88f2883f30ae467b8195057234cc01b80850de61d041b6808109da071c0d081f919c60284085811104d6259c6678d3d05ba3e720fcc34f03f2098a276c03717ea021437987410cf21bdc3828aaf07aa3d7c02c81a501be09ec83941f9869e065401b80850dee1b8455783d502120ae459f8b3b04463ce40fc84ed07220b4c6a7834b060208ac114847b08620a043d4818d1a7a0a9c81781471aa2122c6a24ec38eb641da024c09d009136b60848ec2822702bc08980c29ab736b40878d5a9ea73f6c80d4d878416377258ec38306f910f61058d8685af0b5c58e843c85af0b5c21e820303ce433c7a942d7887a0b5c58ec203057246f458e8f8b224e13048814b1d8406042c088820b163a2c646788cc1220619b41d9910709ba3e8487f4f938c9e176216bc2d7087937961058de4887b082c67a42d785ae00dc1b687410eba47047c5843d1ea7082c669443d840610f22e5c5cb07c510f6105843c8fff34fc2cc8d40887b33bc58e843d1f2633c47f990ed19e510f6092834f087a440c883866d076613741d5911c85af1ffc260820305720b5c8e09103224d0b5e260820323823f6c881820b0212334c58e8b191f260d3c05780b304d60b5c0ef47ff8ffe080c2608f5323830ae48de47ff85721ffc8e09127806e020c378875b0dea3aac2608203237a15a43208663041633bc6788cfb092e449a7afcd3d0f7a2fd23ffd1c32382080c26082b9237a15a410586630102028467c8be519de33c467d8f930a92125c7f980af1ebe0b5c67690250ffd47163ae8f28a387130410182b9237a15a4331820b19de166467d51c18982080c15c9103237b082c67b4f939982043c678400d807a01d47c9800ca36f08a48de49a38232268a8c8c6110c1a14ea15cc20f236e470436f8cef041e1b7c15c858f19f21e748c88ceca383212c36f8cd2a37f0d4413551bd84560a9a8ddc1cf034d46e63f286250bea113a8c5c27323150ae615c820f236f468478251b586a2031a8d7c6cb018d46b61a88262857346bc15c91ac8aab2abc204834a85731b7c2aa850b047200dc107858f010a0ae4676820f006e0214378875b0b1e1b7c4258cd319f241d427c8cf30b021a048da500f893e0d2a2aad1ad0446212c36f8cd3006e083c78280850dee1bcc2aa86e10cf21d048078eee8e07133c8a98703034d39fe1ac8e7ea343133c2628cf495d3139c29c4ae795d22b9c1534f919f220fbc1c0484b841e1b7c8d091b519dd10f613982750601055e1ed8c00809300f407581e700e2006409380c3018a01241a790cf10960b94134818b094e10f48ab832b02ad46d62d18cfb099e3c128d9c85508913de62608f788f230de43c851b18c1a183c36c51af8dbe33ba8d6c6df17c942561c19094983b3d3c60e51ab8b1e34fa8d0c20f23421b7c55783db19e146a655791a787b634fa8d0c20f23413f463ad83d51fa1469611586830b01468e29e853b0972139a15cc03705714686557919f87aa40ba0b6c10b027205b28cec037088e11341ea81091de1466e2108121089946661118f3880b7072c02d8f82a32f3ddc7c1445f8912117a7dac2231f6946561de8485040e0d2a8c9c3bd090a0d2a830c13320c1464624f83bb0695463e1a9811503191bee093844a81ff042c37d810b01fd)) (q (ReplayFast.packedGroup 6 0xe345758b4286f716b42ce85af0bae0a6c268866b16da2dac2a4837b079213e47db83f28cd7167401981cb0cd613041b6874700f2015c00182050d3919ae0b385c7051a175c29e85370c4a13e482f83e3176e0f6c51a44d18baa171c146827309ca189c5b381cb145a28ec51f84d1056218643cc871f21ad0796146829903d617542e385d705360e1c1fa81e509ca189c8298b7d16ce2e740e583bb22e228dc51f840107990796146829903d6059c0f28ad515fe2dd43358a9f20cd2b560f2828d053207ac0b38b270cd63a748338afb153f037c5a6466b80661ba4373873f0e920db4044910083cb175c14d83f500660a3414c81eb03ca2cbc55786ef0de61d243a0836d098214dc275910116c219ac5ba805b07fe28da3dacad915da16bc2d68af115ce2b7c1dd8ad50072059c2eb829b070e0fd481d8ae10766049c33084ab0f6a2a7c5714b4d84e609e401f918695cf0a3414d829705322bac5734b2f83ca021258cc1cd22692bae1e4854915d51fde01e87f6961715241d99020960b03ac8af4941821e3e2a3fbc1670b8e175c139827901d6030c8af812707c51bd604b83b71359174613a8273043217421dcc27504f20ee2335c7f716e917461a783008773045408041e5840e082c5ad416783ca2c642e88b511626079411c8297051a16bc2ce85ad07720d6c5e48bc50a921f1c5cf83bb0cd62ee40b38b4e8cd709d413983b30cda2c2c5cb43b983ca2d441dc866b0a9210b42d685af16d21f1c5828b228cd70ee48e181e50b3a17444a08b13169a042c04386f10eb619ac5c943b983ca16742e88b13169e1bd475583b9176e2e4c08880371da50ee60f285ad16a2152459783b9077a0eec2c2868117761f1c5cd4b2f969e1bc43ad8b131fd22cba5d7c06500be00aa5a7c5d112822d3c0f245d18ba22bd25a7c0871f062d3a585c5671b5a0c0a582c6630a92250458985d1076642a42b384c1160a0eec2288afb007244ac5858681094a3f6417986d688a300dc7c5808502121142582c5d103ca2c145b08037232d2da62ea85c7178a2ebc33183b309ca159a5a8c1e5053208e414b822c966b0f6c21c4aeb85320a5c835466ba0ea19ac5e149418ba207944a0820515f52b4e1c790429283081c0f245d18ba20edc4a0803b043e259e0978094928307944b3821f1282169c575494183ca259c10f8b3503ca259c10f820315a60a3414c823903d6072c5b48b51051a0a6c079894096d306540e591651675259e569828d0532079411c81eb0baa171c1398b6915aa08144ae8967034225cc85884e696d32b4c146829903ca08e40f58b69166a42c601f90b096d3072c102895c966b169c5b44b338aca139a58cc5a716752c4608e8b109283038c4a04ad383ca08e405345d18ba22cea3fbcadf03962d822e8c5a703cb2c4c3fb8b3b15a62c640f2875b0e7e3a9c59141e58baa175c2e385d1166641e40f24b339676163c2cf8b430f3a2cd2569cb3b15a6167c59a8b190062168c2c78b451686449427c8b23099e455489582231d162cca892cad30baa17442e385d703ca3fdc5914ead9d5a428604c89389d5b0a3414d827304f204c48e447f796262c7c89287f715ea3ab40858b19006a020c378875b093e0f341df8b431fa715248834fbd82663ef2756c10b165e126420b8ead07b62c8a756d1cf1d591fde8928b1f0fee2c4a588c297053609d413c81011fa6448a3fbc2750fee3e7458847f7a3962b4c5888b2f15ea01fc3fb8b2707763fa43ad86f12142473e1058b18a397472c59151cd9fca01228e5caf500923f9458c5125963e0874097803f21bd3ef633691249f0f0ecc7c34ec59f7a1bd23fbc363009a1fda3c6c2ab1d8a1e328e1c1212385472601f80f30185471e10f90dea387108489147f7807a1fda576cad90b3a2bb27aec4dd1eb9455e0e78058a0971bbc82542d9815e0b648ab51c18db61b5c30f8685054d46fe1a48624800b001482751bd8c0217625edc58f17b5416e26e905a9ad3042c6b451b38742113a77cc02f1df23c5a7f6c03f1fd93bf626084eb1df9466610c8476a25f190436951278cc244ba7bdc3b31ef54476260912ea20b03b40424009891a00227d6c3b71f593a660188e98a20702bc8ab4e99839e3a627b0c0311ec143fe15d81d29ec33c2c10b8f609eeb00047ba4f41806a3d048374e139e8241e20d3c4c1034d15ce2c78e128013106409c810b078a03fc04180090dde1d4c894857308c13b0e7618084a1c308341078c74a03b21fc0d0888c87ef035c1fb501b832a4412761c6f11d853fb610c90e09fb708641324703807208343814fcd86ce0e5c1d4856d222615aa7e1c56d0ad2152c2724d55822235523c8c0370e7e1e42335c41b076612943354fab843646fa7bdc66d233519ae330919c8cb319643354f5f820e040c17082e904d52ba630686110b7e17245744b65a03a0762058c3df016203125a7cb4f02222d92793cf2706d93d4e2ff83e30ba6139277bcfd30209349617c80c8966f01248e082b9006e3dec67b4b29899237723c8c36d098215a2375c3bb0799098e0dd81bf054d08de1318291046d0b5e1d98569227a36b42264237851e08da072cfc301623d4a024c2d70092039437587911e9e34ea4a5c1e70436433a375c6eb155e0f6c6968b2919ba403c4a583bb1a7e1e746904b29955e0f6c01b80850dde) (ReplayFast.packedGroup 6 0xd0477b8d7f883612c26b4c20710bd2bfe36f8d7f1ce62bfc6d94d59996e11dc64c419986ce09cc8c58f0d033200aa6abc1b323160cf40f64cad873a0eb42274c7397a231ae0c38f8c98bb3c1c1e94bd185de0bc405f844a941f00ec86f4a09833606da4a3c94712af32b44ab8c5d022235624abc9571959260617682f10ad1256e6b48d9a92af04340878c6a92ab2f4464681cf18e5253e4ab894e92a725544c080f712b5251e4a38953033e2522501cc89040a31ea239c4730a9527e650489f9085e280a415c39d072e06ca18bc4070ff10b5618b82d4905315e42bb8a0e8dcb20a4415802a8c0b0e7c84c431b8af20c6a09dc26f0c0a06b415d83a50f2e3c3c3728f5b205604ec09e82251aad3a5e2ac8e970b652b1e03480f2956b14ac47e4ab18bc2179c5084aa19e1e418a500c51d0749120e241847f1b1527d64fa89f2936728044d9498b931606da54ec39523651dbe242876e95332a64218843515412a6654c84331539290e521843108662ad2521cab1086a2b1a4c5c05d014d255e084898b12ad20de5218435149905460b9832102a106fe18f81bf231520b641688368a030124626405180a20f242804e3b9c76012465d4fff9a3a0124629483393362942416c82d080e20ca7f1cc4d1fb3012468b4fd7817a02327e8d0dd1f4f05cc5524269873609a27d2c42b193126f64de89f3033e273a7cbc0f31f2b078c0064ef788f212c2503c625217a1b442254a058c1a183c36949f193e21ac434c8a0693e3284435b8a0493df27bc4fb842f13e12b36566851d0a26270a566c9c50a2a282a555c56d227a3e52552c32114792a8e0308a3a94a7113c25943d387a618fc2ec4a518c1e0c8c8c54a4f863e18440e0918a947b04040a64a3b830e03ca500c50d0a2e2aaa4ffc06b1d0d26c62608517136127d64de851b13e926ce55285131545040677b8100933706f44cd49b190ea146449549af949e294c5288acc9337070c0db498b886a10cc4c549919322266c28a8aa2933728ec4c8c50d0a3228f24a8c951132227fc22d8a069323116422b8a0092a326c44d784551365253e4ab8951085e253a4abc957132210c44cd4f939f1237dc2c78dec9f13169c2c88e2493a3274c4ed842f13a106de05e90ee836706dc0d94f7f8c620c6481587b704123ec211ac1b504693d7624c811115a53d3604080a49d1f00dc0888e8e9e6700cc7bb88be836706cc0154f2b897600aa31cc6390d152b4e1ed8ad32075370e1d9841b0cc22b9c22683d51b853c6e1af8fa49dbb043c6614ed38736404232dc5e31dea15367d8879889b7136c2a6865b09ba15a226dc56b0ada137426d8f9297933b4c6df8bc918013b4e7698e0303963092769c1cd039e302a714c4cf098e38a2766c4bb03353b2e2338fa6944700c48dd4a1b943615e45114a518a2a2942527c51d0a26145c5274ebb8c6619d2752c5271d9116d62ba85b49d3715c428445b58cea16d474bc78b0f753a560d08cf495b304bc56c428f853a0a3c0f54e63839e44da6e1c1091df52bfe09c810b1d9a40da02ac04700a92b661db8afe8e731acc19b873921b12b06318864715823c6a326c51b03422b62325c64b0b6e19324d4c609056606bc4d448d38bc63b7477a487b866e234c77a485f9d76370a42dc85b048e08f442f485b90b6090443d4e4385220a8c0794dad86c2011c7994da980623a6a63ec1cb1793074467a4b2787662c9a5e1c5a71cc52eee2d3914e9773169c8a84b9b894e2e6a5dbc2051d2d174609485d0864f02bc193462f876e18ba211c4231f2d1a260a48688974f0aec8634b6781b62d9a5a9c16716a52e760f28ba68a8704cc84e44cb8996150a5cdc41b20692e163408f3b07963caa5c1c3c1008e2cbe2428b2e96fb01347eb4b7b8062420a5bbc4db1eb92dd6330913d164d2dae74e86e90dce19e439f87490eba0dac81e83fb079901561dd805496d31a8411643a38746159a5b3c4671e992d8651680c896b725e42ac897296a303ac092818a969f031c0614b4d87b623d25a1c5f91d96139a59dc211042a3772549c6b916750cae34f86a70d322a4a11ac32b04692cee3598ad0885731f426284c918fd0b6621582d8965f46041e64b278cc23dfa591d13d08992c1610f900695ff087c7c449ab825e26aa57dc4a91c852bb61b18751870a1f8a317c21f0cc6409a2abc133089912de25b85570c5e1d42575c3bf20992b9e1d98fe295c706f425e850695c308148be4adf859617cc368862495b31abc0a94ad584fe405c0eb47738c1212d43b945cba21216122dfc5bf0b952a3e2eb85c707c526664cc8ad5151e1a9c5644ad58d4a1af454a49998d721adc34f8a908a97121c4ca899907fa262a13bc54b04ed2a7e20d8f3b1d2a1cea51fc3b30cc2409a041c10f010528d61dd8ffe945b17d431247f782ce2e223dac1e502ce212c59141e583ca2c8a37dc5c70bae09cc13c83e301951a7601e83e316090c0601e8ea483cb2cec0f28167024a0c02335c50b00910c0613a8273069e086c18044d1807244821f9c3cb1b510dee0918f8483cb2cec3fb85d50b8e0a6414681eb0f6a07941bd83f309a213941c6862720a62df2268caeb17050fce0198167077e166481d8b8516ee0ecc33084ab07e62dec0938fd887e700cc81d8b7702ce12141e68fd10df50dee3da81e5051a0a640f5859d06f6)))) (q (q (ReplayFast.packedGroup 6 0x36fa2e7c5cf05861a5c34dc183158d1a5e03380b70d2e173c0c184f70102018c17682ef05ba0b0c139869b067a0c2c829810112ae273a34dc5cf03063d3234bc5cf09ee019c4c082c30d2e1ab4107869a8d5b02041308d688d37020417789f51ad209cc19e830b1bc91a5e44081110306260421ec20f0879173e03382f105de0bb42e7869b0d2e061c031898105ba02dc7d390dd129a04446aa82171ab51a6e4bc8949086a25b22e7c067130a0bc4176806712d61a6c03382ed0b9e25aa34bc4f705da0f4c17782f1129e1a5a34dc55f13111a5e27b806705e2260c4c485cf0abe1a6c4ce45cf80c626046c344f780ce13dc250ce87094113de8da85f700ce0b0c47e862509420d04363806900ba04ec29b44a18bee1834161827311fa18941a9834101e6462c0f0800c80cf018c4c082ed05de0b7417882c300ce17dc31288fd13fe1a541a886d10d8e149405e808d094235a420f897312f225a44bd89750bca12f618c857520a91286046894f18f632bc23b8c968863083465742839bba377c2d18dd482c325bc4bc896912e213dc141897b0f4e1154550406780ce05844ff806305da173c1e94067886205844ff806313020bb417782f10d2e12f441b806f00ce1ab4046888119663224657834f0abe31a42508c7b033e2932440c0631302216e42d82171b0d216e1078ddc906f018c4c082ed05de0b0c07980bd069e023441b46ad82c210c434b84bd13fe018c4c082ed05de019c04686ad106f38141078c888d5b0bbc4c089ff02c21a5c037834f067a02dc16e8fa702020bc44a989970d37101c4c6469780c6173e0c384b2897b27fc17782f1129d118e52189f8886327fc031898105da0bbc1788463030e02f404684bc883f2744218841f14dd10c621a843314c5108e2188423086610bc4df44319492293421889c6897b0f4c4a784bc89ef1ab434d8a7088c705844ff806313020bb417782f1017a023423184f7097b2cec25e44f78966253a231c4b307a505864ff806313020bb417782f105860d4c1a880f3017a01bc030816108c60f4c0468d69129e12f6657821318f5118e17682ef011a217c1e942d9a2060b647b14423906e270220fc43114d50f4e4b88977080e25b2141c97912d225dc2ee90da82c30bb41778353017a023405b834106a2018c16e86c907a604ec4d78cf50202251a007c00f02c2216a09dc283016e02f417682dd05e209cc3088a4f231606f409d83790c7e357420f43d3850602dc05e82ed05ba0bc413985351fe2293c8c584f7037a04ec1bc83d3214e107e4cd83af90b6003a1bcc3af1d6104ee1d683a70055018e17782dd05e20b0c1398bd1017e09a46398cad06f2018c1d3841d083e106c5618eb3017a02dc1418a0702760d04185806f154614d47f8802b097a3172185c53d1d1214ca09dcbd1030e35fc031c2dd22060bc45e88187017e0bbc2278397195a31cc54e85cf094a02f405b814d00c6017c03781b3175e294477b8a091f52174c7ea406380c60bc41778bd1030e02fc54e85cf18e612940a68881018e113c1cb83790a160bb4656805305ba0c2c09d833d231606ac4cd853900d625e44b4897712b225244ae863105aa0aec5b2413b818e0bc428582ed1f1a061c16e82c302750c2e06382f10a160bb47c6818705ba0b0c11c813b86b602941858323063e25944bc896912ee25644bd895d0bba1a5c09d406385862f440c38c730b9e12940a680bd05e202fc177844f072e0de41768f8d195a2a744c0897d04720d6c14e8323063e3bdc0318207212a41ec2e98a0900c2108c231414d864205324becbd10b9e129406382f1017e0bbc227839706f20bb46398f8d195a2a744c088810a6a266c8c5833d10bd258e85d8c6092a726844b1899d12a6157c0cf8d608b9f0bc45e88187017e0bbc1bc8cad18e62a7413484b10d920d0436883f70c223fc4037853287ef0a0c05b80bd05ba0bc4161827303322df41fb83d288c725fc4be82050abe31fa18ac46312ca0c544b4442390be08ec4af4379816e0b0c17882ef17a2061c05f8cad161a184c85380bd1aae0b747ce88fd0b9e0bb46398f8d153a09a423d898101be108c1bc83f7096201341a081bb005616148c58063037a26bc67a89bd1ad22bfc5ad8e36937b32dc653858f19710de62e78f8d030e10b4252835b06160c7c03189bd1ce626bc1bc8384937b33d4231885f1ad2084c65b446392ca25e44bb897b0af2177434c905488470b0c17882ef17a2061c05f8cad161a184c85380bd1aae0b747ce828311fa173c1768c731f1a09a44c0827306a20cf4258918b0332118c4cd863f0bb2108c4d7838513792c3617882ef17a202fc54e82dd1ab2183c5bf8399161a35ac7d38478961b0b0c5e8818718e60bb47c6860d054a0a84308835b094a2c325bfc2c305e22f4405f82ef18e60bb47c68d590c1a0a94308844f083635ac586c1ed135e2dfc67a8bbd174a2e3c5868d9d8422464a6b5c18706a212c26acc2dd17a2061c6d9832305de31cc16186c906b60404063827303c629441768f8d05e202fc6568a9d130240440359053137b33d46ac89bd009236740858d6aa0230b0c1398f0d001a0e141b1899b070136ce1418db29f1b00ec803406380c6401c0524e7386b60a740f690529b670bc41778bd1030e02fc6568c73153a09a416e82c304e6317405e81990642) (q (ReplayFast.packedGroup 6 0x1a3c4e74315862a0b0c17882dd05de0bb416c80bf0d2a1b240e183f7142a119c3cb84a1138e1a3c4fb44678c660c6478781f50cea278c2ba8a4f14190fde318855d0c8e2ac42ee89fa862b0b0c17882dd05de0bb416c80bf0d2a1b240e187ad0f5e1e6c3c58315038e0fdc2508ba703ea27845278acd08cd128634a80bf05b20bbc1788a1110b627f2233c247174e15745058a130aea16ca1fbc9d9174e276a18ac7a71e1e09cc16182f105ba0bbc17682d9017e1a541a086c903860fdc18a89dd136a0c648158e890aea275a1fbc9c7142a3a2418c86330cea15d450643158f4e3c3c16182f105ba0bbc17682d9017e1a5436481c3062a272423383192056293c2ba89c2862b0b0c17781870d1e03cc034894c838727344f589ed13ce27a42ae862d1562191c3d6879b174e26e434789e482a31a5416c82ef05ba0bc418a85cf02a2070c4f589e9094226e20e1c5cf0d920d041a881c307ed119e0fa89b687ef05442e786c90d2a02fc16c82ef05e20fdc4e289c3137e27244e385e109790fde0a886c90d2a02fc16c82ef05e20fdc55889fb0d2e27f21fbc3f714021e5c3cc8f0f0ed6436c5068a150aea0c6475d43f79416284425e8a1282a30544233831506a20bb417782470aba02f41fb8e0521be14e20e1c6110277462c0e1813a89432e9c2ae84a082a320a423383150d921a5416c82dd05e20b0c0a88a8b151a217e123851d0576216c3cf870d0f16217c53a8a4f151206bc0ec80531475217e28e82470af206b42d9820d21fd054623383150d921a54178885f0e563c3c07a8151110307d453e415185e21b2418a8247127e0bb41a083510b9e003c16180bd016e0fdc5bc81be81eb0bc418c863305aa3924831867501ea114c0a88a1b149e15d4510485f9052119c18a86950f2e216c12382d905e224dc17686c906820d442e7800f062a0b0c05e80b707ee2de40df81f514f5216e2f08a009053119c18a86c906820d4434a8187017e0b6416e82f1058620a45428abf1576091c28e82bb0b961c1c07983f700a62de40ec81ab2315172e319872b1e1e0b5472490630b96287a414c4670d921a5405f82d905ba20a45418a870bba2e9c31690b69053119c18a86c90d2a02fc16c86310d2e2af42ae864b0f4e1cac78782d51c92418c2e58a1c8d2f1a542ee90db0f5a1e6c50044678b9e1b2434a80bf05b20b741788467148e292c5188a490632177482a85750af229145278a288b9f0c541a882ed05de0b0c05e80b707ee1a5c03485ce8d2f07ac41580950a711a3e0378a3a88cf0c541a8818705da0bbc16180f307ee119c4ff85cf8d5a14e2233c2f105ba0b641fb8a41145e1b2434a85e70c62436c3d3872b1e1e0b542338a571432392483185cb81ea114c0a84467830e0ff450b8a3708ce12ba250d0b50c950c5618a83f78d920d040c380bf001a180417682ef05e20b0c13484a501e642a41fb85c909cd0fde17882ef195a2a7413480b7017a003430082c304e6066478383f709c10c5605b80bd0d920d041a88187017e0b64006860105da0b7417882c301e60c54035806900ba003c09d853b15662ec40cc84e4862b1f3c18a87d112ee25b40df83fd0c2625ba185d0a706150b6616c86d1018d0b6605b80bf017a003455a86010c1a0bb417782dd05e20b0c139844b094223f40638e9101d6147c1a883410d8e003c0cc82d909ee0a0c29c85cf0b96088c2c08a25048236346b28e07021620a22e7cc890b96088c11285811961172e44281bf14b114e65018207041636fa27bcad909cd118e1058d548863256c64b442390b610c463d441f86461a3a0dfc31f037e06ea185c367072e2aac273421386461b1c1ad40678a92172a031cc930c86323a006c0bf05da0bbc1618067017a02dc006818300c601f404a83970426107c18584f70a723ea44c5441f84260bb417780bd00c602541cb807d001a019c4c0826115d2254a109c213130241c2185c069105607aa141ca9913dd084e177828300ce0bc434b4063801a0a0c03385cf00c6260417682ef05e20b0c139869b083e118c42f846306a20d0436890530616323465b8cf504262984532843513a9107e161800d0d360a0c03385cf00c6260417682ef05e209cc2118c751936417420f885f06821b44185485f830612ca211c9810b9e217c215441f883e067c211485f8586003434d818300ce02948da853c8d2f27cc54d8435154d003605e82ed05de023414185cf13020bc434b800d10be061c4a7485f98da31942678c60801b26042e78067017a0bb4177808d0d2e217c14182f1058609cc0ac894f11020d04368830b231603cc7d2800d037226ca440c2c305e20b7417782ed1302019c2e780bd0506023434b885f02b209cc05b8fd111020cf47cb4881910231d462c8c9b193e320c08682130c86276a440c94d021a317c2678c5490bf2c3c57e84cf16051a5e1778283017a0bb404685cf131a0f6c621428380ce217c4c28063130234f414185cf00c61a5c1a8809911011a5e176806300ce217c34b8a5e910332cc2d18ca48507060c42f806700c6260417680a706a20a0c1068a5e90bf02f42e7806313020bb417782c310be02340c188811c5638744a380f292a7019c19e82612316266c29b49478132169c6f748819a7a133c678485f995e325c2678c7a906f082442f46ad8076023234bc209041a) (ReplayFast.packedGroup 6 0x6fe2e88b1e837b0d6457d41b783ca2e220d9c44107c5066621f83e2827704ec0f28b2a82772c7c0cc81b3033204ec2a985d50b8e139c5b184cf16222d2c1068b1f04322d4c756812f174604344ea413b963e174409d41b385722c1a0ccc16710962bd458f85d102cd05861059136820304042e385d7017a049c34e413b9712212c583410182ce2caa07ec32b15262a5a05ec27304f20c0205bc27504e60d4c18140678562234a032c49d1a19018607e904080bf125c24d8d98801b0034743800d058603cc007c2ed05de3f5c1a7805f001e0b6417682ef05e202fc033405f801e2f42006c0eb001901766c784831b19004e104820f1905003602f801306820d4400782d9001a180417682ef05ba0bc41618273017e418405c80bd00ca012c030805d1e1a29443098283016d02f6416883b0a72221c4448407112102e61b383a9047902de29c816080cb019405f800f0026418402f835105b20bb417782f100cf253c29c83d280cb003416180b7017a00ac25d80130c021a6c03584e5001e0b6417886d3106614ea02fc00d0c020bb4177807d0d5a00ec04a805d072e06dc27b40138586003405b80bd017e004c00782d90c020bb417782dd05e209cc02f833d00ca019c29d919123160c2c78681bd00560de41ce856d07ed019e16e827305860bc417782ed001a180416c800f002602fc05e80b700be3e9c030806b011a099405c837900ce139c11e856d073a00aa05cc44b004200a40df861322fe152a032c2dd05de0b0c00680b704e60bc4176860105b2003c00980bf017a017c7d3806500c201ac1328fc1027618041bc84e500cf0b7419e82ef02020bc422582ed04e617242e68199236e1a341ce882d017215b418c84871111019619e860104e60194152804b1f2a03d427284b909760712032c60105da0bbc16e82f114a2462c309861122fe070c4a88ab31779017e225835b05420a741908323063e0c2c86e83af00be04ec032806100ba013475b8ab312ae27c44a78e7080cb0a74231405f853a0a8402f8061051d017e29d84b909ee139c0338eff014a4252009c00d0c020bb417882c304e60194034806f00be077405f80b7002606cc29181e706b6108c273856d1d9a0de2211c32105de0bc400780bf0896294416c85d31faa11ca0d9cfc309c5004e0ee805f00ca0e741cb802b08c612ec1ad81e709c9003e006860105da0bbc17882c304e6061c05f800f08461a3c05e80b7086a06cc635806900be0774529839d08c60e5c015835b0976004c270446385420c2c147cecd0055077614e81dd06b506ce21a800d084602dc05e8601075a0e9c0d984e70b9212ec8c58baf067a0a3a21ac2f105de0bb40c380bf001e10d2211c00f030e02fc006860105da0bbc17882c3084628ec0308435096632b42738367036f12ec0db4435a27a294c1d984b2838718442e49191156613dc0e184e088470bb417882ef001a180416c8187017e108c00784b2884709a485483f7a346138a18cc423062b118c4b1810d18aa083462f423d872e15b427341c3a27a440c4ab815184d242a209dcad909c503d618f825906b5003e0c380bf05b20bb416e869506a21b240a881c3001e10d407a813b0c2208f45138a6d14d2296c5338ba7063215d485c8796847b10d417682dd05e2157411e8b8107ee44f48818b48827703d40a881c3001e10d4364834106a21a540c380bf05b20bb416e918b035631ac02983150aba08f41fb813b14622a0c5d382bb0a3a3b4209dc4670bba2af409d8e49156e1cb452787b70f7e29da233c6310c8e2b043d683190f362af45d38a4a87ef04340878c6315b2364a11ec247047a291c5258a31145217745278f7f0aea291218aca2714da29a452d8ba70576147431685dd06321e5c3cf87991e1e1c343b586752196076207ac187058603cc161834104e63a240a881c3001e10d405f8069131e0bbc17680690d5a003405b80bd05861a3c1a0827302a2070c0078435085a1b2434a8187017e0b6430082dd05e203d48c581e906163f440d989570a26241207ac6ad086a03d44c98a7f02770c642ba8e490e5e40aa07ac10d021e2be2007c34106a202fc17882c3001e242448580f5149202f405b81b3231607ac2e4805f141103d61788187017e1a540e1800f05ba2a143648abf0b961c1c16c8abb05da29ac1a082c3048e0aec28e80f300a607640d581af2316184455c400f8d921a5416c82ed05ba0bc4161800f14ba2a2c54680f510be28ca07ac2f105ba003c161868f1501003e364834105b20bc40078ad101ea462c30983fd158903d615282f1127a24fc1768a73058602f405b81bf1101003e0e181510d920d041a88695030e003417682ef063218cc07a8797062a19d43db872d1c920434087813b07ee462c00781b5017a02dc2c0882b012a31ba1fbc6010b9213dc57c400f85e20bb4364834106a2003c0c382c3054a03cc05b80bd0d920d040c380bf001a180417682f1058609cc0cc830b09ee06fc2c08c6e82771b241a08351058609cc3088e8902750c5616c82f10af215d418a885b14f6293c567431585e20b0c18a8a7914aa06d40f58069133d0c561398a4f1d1228aa07ac72b1e1e03d20e1c2c305e20b7417782ed05b202fc34a86c903860c544ec89db13ba1774318831907ee1e5c78786750f7e15d44e58a4f13ad0fde4ec8a01136a))) (q (q (ReplayFast.packedGroup 6 0x4ec3d9850f0ea200dc2aa83a9072e15ac260836d0e7a1d240a983c30b2a30823d9c0a90aaa143c3a8800f07520e5c1b38023073e39946da8c35178e39e451a856d0caa39c20a9c15312a502a63d985550a1e003c0548da31df2306a054c7b3057202a23d9c54b193e1ecc2678c808f67152c64f850f17be00cc1b6874700f2152c64f85550a1e2f7c019800f1e1631c2054c54b01521554686850f17be327c7dd8c808153343410a87510a1e152c00780a88aab0d8c2a58ca31c3600dc3a883a9072e1ecc686855520ca1bcc3a082b906da3d2c727455586c6152c6518555041e393a2aac36317422e7c24b85548f670d8c2a58ca30f6608446e947b3801e152c11c850f0ea202a605487d08aab1d4424d450f86c634ac2a5850f175a2eac2aa8d0d12a622422aacd1d12b61d4400a8027040e22143e88aaf00d60f5440380c90816031c449450f92b634743a883bb0a1e343410388850fa2155403588068a1f3474007895b06c60124285838511b623cc14183bb006e41e424f875b0eb21ecc39f874907fa0db4287837292db23cc20088e892d7203c20688f291b7005400e8e8311b601da4b4c36506c61fe420684010f8241ec3f5495b8a96314a3a8c54b18a60d8c6958d1d0ea2086c59b475192b6080c68e90650de21d6c1d483971a6e44443a884731a812596289851510e9258e0dc850492bb1fd42ba88008a97152c69b45c990e21474495454b8a9634341cb80150b91256e0078ce692b32374406840511a11dde1cb801501220bcc04744e1848e220a0a9c3a9073e054a007c00f1a1a138469b854b968a2d1c2d3854b1aa113862708c52801f1384007809b18a513863bb8d0d1a3a0ea41cb8d37168a2d1c67d82110ea23c1426084e08eef020468e800f06c602745fc8fff1a5633ec0238f668ea3343426ac5a71aa1003e68e8397135a314c3bb84d5001e34343a88e3b0b2a354a3a8c777001e343459b9141073e0ea41b38015003a0d8c8988ec90ea1254e1d48397043612823bbc00f1a1a005400e80e903ce3d0a3a8c583049e3f3226ac36309aa177e285875089ab1354655800f0092343226ac3971359003e1cb89ad001e314a038c36300a601c20a9caad1795003e00780e986c601c61c387e2801f003c57680eb0fc6389c00a801d00e21f0429880e91bb5003e5768015003a0d8c3f18953001e03ac03887c10a62374c074c7f90422102c557400f92a62bb43f183a9072e0eec26a806f0f9a003c3fc80c70a563b843eb87f10ace06842d38de6801f1f8c57689530776135403787cd06ca0d8c83d87eb01d2142c3bb85df048a054c3ef800f0fad1dde10885df87fa2aba26ac7e30a16005400e80710f8214bc29885290fe21fe43fa85a7096a177c15e86190f3e1ddc26a8211081a0d2a4a9caed0fc6005400e83631c360eec07580710f8214c46e887f9006a0844206817892a30d8c1c2494f91da0fec204894d91d2429c40749478806100440d490791fe241c49ec36506c61034200881120f623ea484c3db05b10c5e18b87ec920b241448a83ff103524161fe840b1025234e34c88e0912332ac59b8e26853f0a4c14f4889809a2c72443c07f08423e1a440c4a71e39217e3a0875d0dd5216e22380c1089920ee0089189018520de2d78cba887710ec3ad4481882a12043b447b58b5234323d2c1c11d6e15fa3c7c3671e550a1e25a877f0b7a0a1c3c745bb85661e943b6455f8d621ed228dc19f0abe179428d90d30f3e1e643bb876b09aa16ec86a4833914a1abc451423b8bd2067413f9017047520b62048aae90571b4487b426584fe099474048298e3e09fa3dac42f0c951db6359824b066d11863b684608f5f0c3c19b47938a3a06740a9443d859210f41ad472f835e076211dc23b21891cb615790c28d3b0b2c312469b83063a4a34bc027002a030a0e0c57f03821612347cae30a0e0d9c01546678a9215fa1efc3df07c23ba226cce2b1c52372226bc4d70b72136232bc8371ad21e4c63f439d84223d3a138c271176d0546336815084d30e741344151a1520e740a845d7895642ca2e9c5d3164d17561a98afa8ba7416c7f745d18b3234322e7c6f10eb641ba2e6c5a703c913de3ad82030f210eb669280c4874310741d683a116ed12de20d84a5153e111a141c4b709ee0e5c00a8283187a172610c8966896f13dc25b8ce289ef13dc2e48b151626125a2e5c5a90091172666b8ad9187a00dc1b687470df20ea41cb8f690ad9152e1d48397043e128227bc4c107520e5c58a8b1309c3125c2b344bd8b4e335225bc4b719a912ee2cf8ce089730e5c1d4856a896f169c66d44a1892e15b224ec5fb07c5126e1d483970ad9125e32b86691ab9121e0198fce89070edc01f81172136112c0534473806e19b4854856704063de2233c1ad048243fa231c7430e823aac3ae90e7086d10ee3b38729203210ea225c21d21bd10f634a8152886b00c47fc4423809a0e0c03b43f78d8e1a321e9c43d12c50ebe3ae847b0dd50e761d586671f410de62528dc28683179425b431989823d5a185c49102f10c0e10e900886032d3466a42d9806e043c20b90428507020414142c38b4e338a147c2cb0da228b2141ccd7166e30f213cc5f521ed09963bb8722847b18e476b856c83bb087c09a866d1645024e09a809283870efc62841bf82762e240df87b51601) (ReplayFast.packedGroup 6 0x22dc49b82b10d3e178c49f8ebd060e096c128827d10ee256c2738723125a1c340d08466867b076c0078697002a009c0658279044e0cf416d87b3060d0a761cb8015011e097c04a41db801e0054013829d05e60bb417a81db07520e7c18f83230b0a266c453869911490a760db800f07520d9c1cf836309c20d6c14e831f064616144cd8505114e22842ba8df70b4a38f2270c1b7001e0e5c00a82cb05920afc27089670cae159644a850f8d56224a270c015004e0bdc06144a3872e00542704497a1c21f42152c4690e4d0a8664d820b1b990a5664d8dcd10c2082c42e4285936217220dbc97d036e20cc00785af1c4108ce00a801d06c644c48a041db9e120d6a0dbc1db07520e5c119856709ba1a741d483970466159c0ed88330946003c1b28285036e0a541508ede836f154c0db42a187520e7c15082a5155a2e54117822512b50a561d483970ada0b7c17982ed001e1d441d38015004e18fc191897f06b50a161d483970ada076c00a802705920afc17980c284670a1424b82950465138604a817d012108ce0ed88330466003c1238241112621f43e886b701ea0624445449787520e5c142856b0466071c0ed88330946005400e839f06c63b1c2958247092e1f44350869b00ee15ea24bc60d1066003c2cd8b93092d0a1617a81db9066143c11981c7001e076c14284e10942183c1e182410b36125c2b2889b230a2e4a270c60d0aa626842878285001e0ea41cb87790acd0a164be800f171e2e3424b86550785076e419850f09c208ca0eac1db050a0752430d01d033a067c4584833894633f23bcc8cd0a560f0a287c97d0946003c198850f0ef237cc419850f11c520ce1e1852b0d6623da3bcc24b046519561d4839706ce25bc2b34623802a009c064450f8a1e003c1988553036e125c30784a08af715ec24b8b7315ba072c5af460587fa243a2bdcb7115b6072c5ae42338c0a08cc287c5f10c1a0ea41cb8367002a0d94011839f004e1f940638ee1051a19548b342338ef21814119897d0aa6003c1d4839706ce0d8c2bd850f1d0a15ac17d86b9125624c445a84b5055617b4311450f801e143c250457b8a1e003c25086050af6154c1b2860f0c6a06dc76f47798a1e219c302800f0ef2265c25047798a1e18144338233001e0cb48128779132e23723bcc3650d6e235423288d107fa233c0ccc5fb03311816287857b001e267c2878993001d08ce287800f0466219c3bc800f0946143c11988670c0a183443085f10d4e090c43c8b7112ed181643386b910e908ce287857b001e181444d8233133a20ca119c00f0d4e229c30783a9073e125c14b82330b061ae429388a28c0b143c251800f07520e7c30289af0942183424b858516e208945c949af8aa6183c4d0c1b7092d18162bd84a30c0a266a4cfc3c3133b0ea41cb852d0acd266e68d822519f9265e16787e492e31ae444948e387520e5c2b3450f8946143c67e46fb863e238a302c3a9072e0e7c2c185230acd143e37d857b0c0a143c24d82df058e128c00783a9074e0e5c1b2897106b60a5c191863f1dbe159a4b8c3a9072e0e7c19f89710ace148c471858292e30cfc1d483971cda25c42b3852d12b51bee251800f073e18443078b730cce166c5ca450f8c0a15ec251800f05ee0bd44cb866d002a143c37d84968a1f183c5b98b5f040a143a4cbc3a9072e14b42b5498d81461fe434f88008c0b263443c8605001e1a7c85e8874931b1814251860f092e0bd45b88b5d040a217214ac295051a125a302c4a30c0a003a4bdc4051009181643b86ab0d321ac443a887910de0b2c30282128af7003c2bd898d12f60b2c163898f931e21da4bdc00f078625ec4c9c8670ef31acc43b462389a61de4371827c8af726344c984a3001e0ea41cb86230ada1d441e18997053a07b42bd499789460054013835b05da06044bf460583121f322bdc873063e0c8c43088790c0a15ec68d499386ce0d8c76485070522263443b800f0c46263e3558874931b25f45c68b8f092d262e1b3836311b23b24433498988ca0fc24c0c9310a2e24a24bfc187018525f600784a30b5616a46f6497b859e188a4bcc60f12ef18d46ae497583ea231a4b9c36300da0e224b8c2251a3520ce419889a92df17cc272495b91461aac45248db91b6345a311c3a9072e3b6431185f30acd236e00785a91a212246479851d10d11ece12f80a8894708e400784a30a96254a251c3a9072e086c2b6860d0c1e2d7c28784a104360e5c00a82f7012a082c581405f80be38742518d9a8ea31d4448f86ab12451e1641e86ab10711d4635886b7126d155647686b111ed152e0df87f68a1f225c34f88928943128435386b912751286472869f11b90f0e0a988e10d5623720a9c6b90d6624da054c7f90d561ff2007c3a9072e0d9c011839f001e152c3a8850f0aaa02a40a98b971b462e6464f8c1b1c7e15b432a8e2f146a389a0a9c50f0152054c2aa800f0785054e4ad80370ea20ea41cb856b09823ddc4ad81531a1a0ea43a883970ada3e0c5b68b6f092d054e4ad866b0a96054c0548cbd0ea23f320a9c0a90ea20ea41cb8153178a2f1c2508e7882a7143c0a98d0d006e15543a883a9072e1e142b5856d09820db43a380791dc62bcc57884968f0b143c0a98d0d015215543c28c3682a7143c0548555001e054c1e1ce67186e3fdc6db41538472)) (q (ReplayFast.packedGroup 6 0x160c07a8251166e1ddc7af82db060e0a74152c86110e2218c0d1885c853b31fc321813318f5099643c8935125e22e42ac82ad04770684132418784f223e40c082cb02de084c0c3812f0539061e0b78181030a0b2c109860d002608e409d8953030e08ec3f1816f014108ee1658013002a007403b80751056031c74180f504be17cc285823b110a2cdc4348559033e31fa11dc89f10e2223445882ad0475061e13087e2830b003c2aa801302de0604165800f04f20cfc109823902760c8c30683a9074e0d941cf8363030a247483d86250a4a170420f868d08e2160c06a91b6830b06041658a2d001e00540138185030e0bbc06241878d6222ba0c2c27b0c45060618a81db030222a42f4800f119a254438c852b0a16149443388d711b20ab40d081af0ab212d43b2859b0ee10606063831482df076c0b7800f03021ac446a418182de076c152815d04f2239414a88d1030a233c1ff880c82df0a940b7818102ba009c00a8187018905be1a7816f0946003c1ae83a9072e15b432b435d8d62222a0b7c2f305da05ba19fc6b1124d0a9615286ab001d0a960ed88dd001e0cfc3a84279801e09e4152433f83121fe2197c40b103d0a9634f8699126d09e60078279054a057419f80c706ba22dc2f7891d15be0cbc47b435d8d32003a197c7190a4a0cba19fc69912150cbe0078699125a22dc43b8933055a06842ba851110521df2152c6990d4a248a13cc1db11a6003a0edc331001e076c1e142559d7a23220edc1db04aa23dc295895084ab076c007892d054a057448585eb11ee254438c850b0a4a21dc06389330566092c0d788b7096a06840e9876506ba1c1a0aec015004e09e4516815d036f0d94220833e81970cbc872405f82a60952009c1b70026017c0848015004e032c13c80c2854b1acc35e8922836f031c009c00f002606dc1e14105874e009c08282a5020506de0db83ad0026003c13985fd12f212820c2c1850fbd0eb602f81090026003c00a802706c6032c061910b075a10fc35c88d1080223521d6c05f0212005401380cb067b17ec168c36507c506de02f81090026003c00a802711ba0cf41d6843f0196017c0db8109072e005416843ad86ca12741d642d185f6025416843ad836e003c02f801311ba0cf40848015004e12847729030867b1af448f43158786003a0a9c6bd0d4e249a02fc1530266017a168c25b1125095635288e482a7017c0a9801305a223840db82ff11060bf44548b4304aa235a168c013036e003c16884e311ae13643218e370a1a14644c542d1801e06dc1688013062a0a8446b83ad10ce06840cf833c875b14c4466433d91060be4454415383b6054a18ac00f0c82004c1e142d19b9a190c6e4429586ca0d8c4c441db8d66003a0a9c05f03b6054c0db82ff001e04bc12d897082a7076c0a9800e84ff180427341db80be076c14a82f9116e0aac18a88b7036e0a8449685ed001e21dc0d08dcd067a0b4431488f704fe149438e893306bb1dec2c68510867b0d9419e833f8bea0f8a19ec015004e0eb2150c36705410c5638c88f6852b076c44a805f036e0a52150c5f309cd076e00786a703b50a56097825a84ab068c67541db80be06dc17e82ff0be2076c3378635112e22e4497855b0679076e1b384e680bf004c0db800f104e017c0ed883904aa1ad4354883d107e17c431a866e84ab076c41c8255018e209212ac835002a009c13d80c303b620e40098827001e4434359883c83b7017c0098827036e003c35786bb0d4620f441a883f206217ec417840b100612cc41a81850f89017e0098827001e017c35c883880bf004c413800f00be1af441a405f8026209c02f910d100610fc41783a7072e0d941b191b905260fd41ff883080bf003c1d38397002a009c41e844f0d5e20e413c8b4e8027017c0ed805f069e06dc251825502fa004c3e8425584aa017c251833f069e003c1d38015073e009c1b180c3019605bc0c380eb02e609e48858471204a263212ac05f09460d3c0db82f104aa004e00990891be9095600780c70ac9076e17682f305ea05be0078015004e030c065818704f21d420a6c96704b5017e0a681db036e003c1d4836706ca0e7c3fb816f155a0bc402f85f11aba0bd417b86590c6a0a742c28b4304aa096414a405f829a003c0db816f073e0ea455687f703b60e9c1b38365004e0bd417182f70cb20a74082805f09660a8441a831508610a8644586b7112505360db800f074e0e5c00a8027029a0bb416e82ef012a041415085650f0a43841e98d6d0216326a150c0c70299096e87082a0829b003c0a681db0f66076c007814d0aca096c1ae895b03ea0b8446386ab11910d7612c80a8852b125c14a414d829a0b2c00a802716c105be0b785a30b1a38920b7ce230b3238f20a6c25b0266096c08c816f01aa05320b7c25b02320bcc170825b02120cc40b7433d834637320fbc559111905be06f81b7001e12cc02f835d06c6248c460884d111640a42ae8e171c4635b41dd81f701f605bc37f875684b70054013869704b609e4065425b87520e5c1cf825b0d2e0e9c72880270206448c0ed88db036e003c1b380150ea2032c1aa81e709660f842738ff11ab9096e34b81db11b6142c0db800f06ce00541b28027019609e419e83e108ce1aac34c88b512763af4183825b10ea139c4958559211d119e007836706ca) (ReplayFast.packedGroup 6 0x1f8a1fbc7cd07520d9c1cf83631db6160c76485290fc50cfe2bc833e86430c8406a8a3c846708cc6fe8bc31cc108ce5dd8bb91c1d0756229845908aa215c233891680e3114c22a84670fd501be037807080eb1dec2ba851080df01d447e823300de07543fe4071846601c21e0c3650c060f8a19dc559121508ce03787cd00ea01bc048824705da1f4203ac7fd01521a5403a82330a161fe403387d680e301bc3e680710ff90ab617982ac846701bc11942bf806e3e8a156c3a9072e15b42714283849e06842ac88b6849f156443b423b88b21f22074c3a9002a008c00e839f004e0d8c0e0868f0afd02463e6824b0fbd01d60378015003a0d8c0748075070a14ac3fe85250f9a1f5c3f883c10fea0ab42f4823a80df0244037824f0df5024604887fd057e01cc1e0427f86ce09fa048c06f0ffa02a419d83a9072e02442b3807305050f0e1b3836504e646f2048c24f072e0054048824f072e0054110812f011d0cee03781b5049e0b1c0f6850b0ffa02a434a83a9072e0cec2b6899d0ff20bb43eb82df0cb618c43ed433b8eee08841fb42d58c1a183c36a42bf8ffa02a40378283836a093c36a832d045907a64958817080a24420dcc98102b71434289892a81a718cc05cc0d31de901be1cf83a900de161406e87fd10021f4c3fa80a90d321efc3dc877f0f3606c43f880730daa1fe42898ef50fae180417680b880e714b416a406f80de0c8c0ed868502b61b143fe80730fbd056e307806f052e0d9c1b2832303b619fc2ec86830ffa07a43e9406f8ffa02a403786c90d8e107a06ec36706c6258a037c7fd0152093c1d48029002a00741cf80270fbe1f4c12180dd00de01cc06586c50b061fd43f685771bfe123470640738fa6090c18780a90d2a0ea41b3839f06c61fe42ee82b700e6160c0dc85070a1614a429186190f120f0a039c2b70bba02a434a83290fb61ce419b87f10e6e12fc3cd87f50a261862037c24f0fbe090c0c380a90c1e0d9c00a8365003a1a0433e85d903d21b1423484650ff21f243f5806f01d2056c03987c501760ff43f340dd849e1f4c3ef8243030e1ff405480dd00de1f8a0f4c7df048602a412783a7072e00a400a801d004e1b6c3f680cb0bea1fd422387e70aee10bc70340dd8fa61f7c121830f01520e7c00e824f07520e9c1cb8029002a009c14180dd0db61fb406585830fea15dc6ff8e0d08fe0afc70340dd81521a541b186c50ff2177415b833b0e6e1e6c2ef861880df183c00e802706c60e141c3840903d201bc234846501b912760dc85290a0d10261b186db0a620e12164c9070592102c204891e85932054164881a8863127440984311021127624e8431080623fa24ec90f081223ea24bc4750883125c220890f081a245224bc815103610044094475874e0d941cf836307e20fd406d847488cf0d941b180db07f1117e2f485dd116911062028403123d10c61ff83fb102905a60148015003a009c0b4441f8052005400e802707c105a63ef87ed02d21f02048c09107ef195c3e843e192d21fb20edc1db0152238213cc0a904f224fa0fbc3d303ee22521e9c55d0ab624b2144c5771ced093e144824f03ce03a21e1c50b01521a541b383630fe214cc2ac85050ae216ca127c36306ce0a2476487f5049e144c28687f905aa1fc2127c28906c60d9c76487fd07520e5c00a83c3049e1f44048856d0aba38dc0248cb687871fd41d48015073e1f4c2c185771c72012465c8fad09c639dc1e0c5590fe10a2611c87cd0ffa0f0c038c7f9174e14743cb8f0f051201c40ec428981521a541b38363051206b40d783c10fa61fd440085090ae240aa1e1c23904660756074850b0f9a005400e805300ea14ac29287f10fea17942ac81d5033e06843e887d705da0b943ef87db05660c3439c41d5a02607521e0c36706c606b40d787d31d0a1fd21d6c0a90d2a23cc1aec0671155076615d81d8867f15dc49a43158aea2282183c2b3060e1cdc1778315118e07660ec8ecf174d0bbe15982ee862b0acc144876c860f1e6c3858ba703b206bc49842ef861a1db2170c50b01521a541b383630a12147c2b888ef1d2e19d216dc30d066d0b561b3896e82df0a6c0b7405f88f6017a164c40712790afe09685d6855317bc13e429f843642ba14ec6a715250a4e1e0845e852300dc1b64265807e451211ac2570469084e09d854a833b0c8c8bb418782762dc2054c641015106168d891c083031504265416f85263e42082c3b316e903d62528a9e81970d9c1b18ea48153003c0658751001e1aac0c0800f04f2032c07a832302de061c4ad810506b60a44163819d015206120cec36706c6142c4b28507126102a6065816f0152003a082c0cb0ff2003c065818712b609e407a818104be143c0828974830f032c0c0818704b21fe20c3c0cb001e05bc0c380a980a6029c054418781960604007827901ea0c8c0b7835b057e22d42f4836306ce3a1449882c7131e06bc164881b12ca0aa414f802715aa06742b282f305be20e446386310e5a1c7439582d5154a214a0c2c0cb0302003c13c80f5064605bc1ad82bf116a0b2440d82c7131e0aa412081ad03b21c2438f872c820b0c8c31e82db05c2041207ac6ab1275032e0c28181059605bc13c8013001e0ea41d38397073e009c0c389510e32149429580c70c4a159c2ed85c104ca0c8c10980cb07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x127c40781831b5d02464b688ec80eb01d404888f301d2054c15b82bd0562233440788ab017e003447380d707fa23a20a9c8f311f21a7c007815d02a6233436788f70bba18b430c87990ed6191c2ae888505da0eb20a9c8f311f21a7c007815d06621b540ce87990f421c7c6d583130d3e0cdc124888505f622ac2f1827c81d301d404888f302ba03a434a86c10d9223dc46685dd056e18643cc87a10e3e36ac0d9815305820b34455872d101d06ce037823904ae1ebc44e415d86ce0d8c28585131d9223c20a9c075012223cc07486c9119a01bc1d48367073e0d8c0ae806902a63b240f888f1036a144c2c1889d048615dc708415380ea01bc0ae8069012223cc07486c9119a0adc36088f70bba1a541b383650a1618643d08dab02a606cc26e81eb1d7a06d445d889d04860b6a0d9c075012223cc07486c111ee1b2446685dd056e1a5428586190f321c7c0a9827f04fa22aa0a9c8f30bba0adc28586190f3e1e2c0a9415d812223cc03a80e90d92233415b86c111ee177434a815d11ce06cc28586190f3e1e2c0e9815391de15640a941d3812223cc03a80e90d8223dc2ee86c9119a0adc34a850b0c321e643b5836706ca17fc75e88bb0c62191c2a9827f075906ce47b85dd06ce0d8c76488f10a2618643cb877b036623bc2ff84e483670d8c1b38ec911e206c48ba889c82bb203c20588f282a70d9c1b1850b0a663a1406e889d0ae2090c2d940e980de003c35c88cd04c206241638d7a8123024447c86c50152054c47b409180ea0b3c04888f70d961f92048c075019623c42ba80a90d3218b403986d111de23342ac85e5062640ac7d887b680eb11ec1b1886900ea23cc04888f701521a5436886c5119a23e4159824b0c5a0c4c0ae823b01d223c42ba8515035e16d48158e4b0dd61ee43dd875b0e161e2c39f81d31d4e16ca0aec07511e6024447b80a90da2233436288f9062618b4434824b05661a543b687331e1e1efc33a889d0aea0b84478409180ea23cc00a8027221a1b2c0ae91af019101d643486150a3a024429e88ef036623dc03a800f0d72233417882a99d2a22aa03ac6950d82434c47c823b0f2e01d447841b391de14741d483970c8202a43558ba70ab2159c3d08dab03661b24466864d0a360bbc455888505ca22ea0d9c8f9047603a447885751ced0246048806f001e02a435c869f11ee233447c85f903120c8c4bc828d027608e41ad409190d2185434a8091119a1b3c36488f711f217745d3862d0f2e1e64787876b0f7e06cc44e4227863a116c7ad41b3863e01bc12c88f7031200a400a801d004e191c2a9855d014a221404581b30dca17fc81688e683670d9c26f853b045a13ec11840918d2a21a415d851d0496024447b86c111f20c4c806819d8c3217840cc88e681230cc415d861506ce0d943208ba705aa1b543cc87a10e3e36ac17788bb0c7a3af41e185ff11560aa4473408f86ca17fc0d9407187fa102c4a6406f80e2003c047806f0fbe024435c87f902a717c44bc828d214902e61b3836309390246038800f011e1f7c353880080e301c403786950d961b0418b809102a60adc05c85fd033a0b444008313044e0cda168c4eb06ce142c27281b8844f1ccc78787370f360c5c1898153056e024434a86190b6e15d433a419d81720c5c168806e817301c403786c11002054c04884eb062e01c403786c10d2a0c4c113819d07c218cc3eb895d0a2602e2113c3170626054c04884eb00e201bc36586950fae0adc1b3887b0a16444c0dc415380e201bc36587f8812301c403786cb01221fe2069c2730bfa1762048c1530fea089c048861100de0d9c1b2840681230c5c038806f0d821a540478091033a03741f088010fae15c418680d285a30bec0ce422780e201bc36083170c2217f41b3836504e6176431b82d10c561a541b182270f2e3c3c400831b0cea3a6c3e9422780de18442fe836706ca09cc2ec8651062e0adc34a86190bc2089c3f3415380e201bc360850b04761fd2038c07100de054c332800e883f11d419e843080e301bc1b3836500e208e420f860d02a6003c203c2130ca5061e1b38363063619d444c85710aea14244594071811e1f7c038806f05fe061a1f0c06f05d61f6a0c3c08f02a6003c8d8806f06ce0d940ce81870ca50b46189830d1195054e16887ee80bf017c0a988d4833b09243e841698592241c85384070c0901c6037819d00e217ec2f882c880e30f84047819d02d206445a9806f074e0e7c4bc87ef10021024038885916b110261b383650ca50f863f782d1001d0c5e04787de85a3023c35e87de833b01bc0148015003a009c3f690a7067a1fac1fd87e6811f01bc0ce87e70bf60c5c1cb801507c2023c17a87d105a219b432b431786a208e40378013027610242fd8979062d06661b28198881306743f343f78bf625e21f0c06f033a0d943f385fb088a0f8a11dc36706c603a4281419d833a01bc1b38029002a0d9400e80270476003c1f0860f0c6a10243f683f70d6e17642f887f8881301bc1f090390fd608ec31a860f033a0d9c1b283f70bb217c41fe87f887ef004c037813b048e0bd43e843e184760c5e007806f10021a7c85e87f8847701bc0148015003a009c36786cd062d01c6038823a833b01bc0148015003a009c3e683f7033a200420486cf0d9a0f82204c06f001e1a7c3fc8ec10a62) (q (ReplayFast.packedGroup 6 0x3c1d483a7073e248c0eb89370bea0b2c0068a2d134a43243638627031224cc43b8475127e11bc2bf852b116e07542ba892d034237820ebc00f029e248c1b283630412245c83d81d68413053c00784011245075e206881e832f0d941b1846b07e106261d38397030f030422683c0829f06e4007836506c60a3c00681d3030e0f040a78937103e101448b829507e2129413c414f83720a3c0068187078210b41b1806f070a0e1c036850b03120d9405486c9094a0fc40cb893b10ea24540a787b70f721dac3bf81d70b7217944958521126215d40d784ee83af02a4364893b0c5a1a54324414f81521a540378015029d065e0dc800d06ca0d8c0c383c1015212941f8806f070e01b40e98197035325ec43641978bba06e4006836506c6061c1e080a9094a0fc43648695085a180c13d8273001e01bc1c2838700a601b428581d305762e9c3cb879f0f321dec386876b041213042908197080a436c16e880a832f24644898575035e1cbc0eb84ef048e065c0d44187801e06e4147800d06c601bc1c3806d03a6089c054845f0d2a1b2415488b91012218c45a862d140210143cb88ad1e1e2d9c0c3831d10890aa600781b9051e003411380a90d9202a434a845f03a60aa449d881b0c5a1cb437187b10c8e19242ac842d012224aa154c0a90d2a0d8c1c2850b00cd089e1b183850a16074c1478937103e22dc2028917052a09e434a8066829f1efc11388a310a609640a780a505da427a104c3a9074e3fc41044289922e24dc202881e84fb19f476f42758676240212fc559102d095e0e9800c849f003c127893681ef138c07b41b9801a074c0dc424f865e242a124c1d9001908266ae82dd0c7d06e600a8027108506c61b3836303723b2414241a39012201c0d1881682d30d941b18169120e0b2448f83fb20f624520ccc24b135104a646a824b10dd017e295800c801f06c40cc82490252017c00741f586ce14ac26f4129849206648d881f5001a01bc1b3836505fe198c3298297053204ec5ce8239025208b403682091dd5092617b81f5801a005401381f503a6092430680c301a619440634249833200340e981b1092d07d6006806f06c606cc0cc81b1083d066601381f5001a074c00a8199018907d617e81f5088600340e98015004e0cf4064423580de0d8c1c2838700da14d2094c06f072e005405180a702520252119c367231907d600681f1802a009c0f6c1d3018506c6006836303620fdc14d828d1cbe074c8528a8f087e11020ecc363070d074e0378363036506c6006806f06c606c40d9c06b070d06c6307863501a6188a0d6c951001906761d3839f0cfa11ba0c1c86f10da115c420417591c2092c43b4153823a471a03ac075126d03de1528cf481d321d4033886281bb14f406e853281af093c43840d386ce0d94069409186ca3f2a03ac55d112500a62ee82b70a9a1862006c00d119a01d4476806f07520e7c35e800f00521b5c47c86d9062602441258243049221a444e8885019603a417582fb0afe22ec45582350c660aac424867502c63bb2048c07511da003446686bd001e00a436b91b106ce0d9409d86528053003403a88ed119a1af400791b107520e5c1b38029002a0d9400e8027012223dc36d80d701ee054c2a9856700e617cc4348ebd0bb20acc45d862b05b61cd43b586470abe192c2f488e7086622ac06086e482a7003403a88ed119a1af400780910db60a8407b8091001a01d447688cd0d7a003c36d88f706ce0d941b188ef0ab217940a9886905661464684817511e23a1444e830f0e7222ec75e85f70c360aa20bac8ef10d2146403783a9073e13ac25a81af0a6e1d940cf888504a622742c1828882a7024447b855901ee003403a88ed119a1af400786db00de032c478850d1a12095c44e81b10aee1dec3c385b281ef024406b800d00ea23b446686bd001e1b6c8d8836706ca08e4125824310d222741968e6d0cf617642fa894f11cd035e006807511da233435e800f0db623dc1cb83a90276092c434807311de159c2ac8b9c8123035c09d82390121035e00688cd00ea23b435e800f23621022048c07511da003446686bd001e1afc1b38363051a0a642e3813b0496090c1248869113a221474281ed166614ca006c07511da01bc0148015003a009c00680d702a60c8c361800f012209d4146813b11760d6c2d7817502fa0ee45a5884901ee1b920a9c8f901ae003403a88ed0d4a003c0378397002a0bdc17a8353012a0292074c36706c615c42ba850911e1035e006806f04b2097c44e888505c607d445d40918d8625e400785f10d6e23ca006c8f70306024447b80a901d20d941b1800d0d020fc2006c8f7015203a41cb8091001a227436388f306c60d9c74288f10a260c8c30783a906ca08bc1518299036a0fe429d867d046617642b386010759003647b80a901d21b1c03a88ed06a625ac04888f7015203a436388f300ea0e5c19188ed074e0d8c06f910b01ae054c4738447001a21a4448842f115609040d68df9087a06840ec80471e61060e1a880a8812323dc05480e90d8e01d4048415380de09840348183014d03a603a83a7073e11d423788e901d223c447c88ed08aa01bc1d4839f0afe15d472e8403093e203c0c18db081d323e4476847511d211541d3839f08de23dc03783a9072e024411d851f11de159c2ac8e5b0806) (ReplayFast.packedGroup 6 0x1b1406781ad075200a41cf80d1101e207c41088171022149431685e707ae15fc0c4881881a3003c05481db00be1b140ba81ad072e0ea40148567073e0344486800d0a4a15fc48185751a9d03461ff813c819f033c1b1884101a23b2c436810710d600340e983ff1009041e00780a903b6017c06886c510f221dc01488710bca219c0ba8257036e201441182b502ca0ce2068c00f10ee00a443885e5019e210405481ad03b6017c30d83970d2a0e9c1b38365001a1b5c2928ebd032e21cc432886d0c1212d4137863121b21eb42de83cf03ae21aa067c175035a003c05481db00be186c1cb83a90052159c16a83a706ca008c1cf8363026e041c09f817f07e20344067818310d62f04094c54307c503460cc813f0152235412b84031019033e0cc817f027e041c0ba81ad001e02a40ed805f0c360e5c1d480290ace0e9c1b280d1048a033c0948aaf07c6115c226813119690346159819901a205fc1b3800f0152076c0d6805f0c360d9409f86d71d7a0034292817505aa1a5409d8d5d0c56068c13781a902c60b6c2f290c082c70c44014800f0152076c34a891b02c624a20d4c311001e02a40ed86951266248c0b1c1631351068e18880d1072e0ea4014800f0ace02a40ed8695118223140b18457177e26a20ccc1ad001e02a40ed805f06ca0d8c0bf83f106ce186c09f86d71d7a00a4468891710da244445e824b06220acc39c417f8152003c0ed813f0dae04dc0d6805f0c360b541d38365073e0d8c238815f8cfa0fd414d8d5c827f041c0ba81ad001e02a40ed805f0c36142c1cb83a90052159c16a869506ca0d8c362800d0a4a074c0ec8b9d00a635740af862b063a04fc1f88453094a19dc1f187b910d6033c46789030e160acc397413f801e02a40ed805f0d8a06b40bf800d0a4a074c0ec805302be0c74285869511a221b4489813f102505fe00780a903b6017c36283a7073e04dc1f2847902ea06b41cb83a90052159c00681d90a4a074c029815f08b635120afc1ad0a16003c05481db0d2a239443c893510420c4409fc24b035e057c7d7410782fe041c09ec00f0152076c02f86c502ea0e5c1d480290ace0d941b183db027a0fc42528d3c827b0f741eb83db02ea017c0d6850b0052003c05481db0d2a245c48889190c0e18b400686450a4a1eb44898575050d041e0bf83d5026e05d40d6800f0152076c02f861b072e0ea4014856705aa1a541d3836706ca009c1b1800d0dae111c2928ebd020e0f6c5da8bb31afa357433e83f11cd623444368913027a04e409f819882ff0f6c1e783d5026e05d40d6800f0152076c02f861b072e0ea4014856705aa0e7c0bf86c5001a14940e9857f173a357431583ff07ba201440c8821102e06262ba8b410ee505fe1f28175001e0e5c1d480290ace0e9c1cf8363088e11c472383e91cd505d612b817f0052003c0fb81ad0152076c02f861b0a160b5403783a9074e0d941cf836302ea0fc41fa829b0546036c6ae867d18ae18fc1f1800d03b21494029857f02fa062415c80991892068c1ed833a834700a400780a903b61a5446b8817113e213c0af823e831301bc014800f03ee0d941b181ad0152076c02f817507ea186c16a829b1aba0fc433e839f0dae00340ec80db18ae0f8c25480a5011602b20bec253064905d60ba817d005202a42ac88d682fb05d40bf800f0152076c0d6805f0c3600a41b3836502fa0c4c1868559125e3af4461417f8052003c06b417d805205d412f824b035a003c05481db00be186c28582d500521a541d48365073e0d8c09d8d5d0c561564488840307fe003448d890106d2149436283e30e8224a42bf892f094a1d742da8775079905d6014800f0152076c0d6805f0c36142c34a88e110ee05d440f892d122e05f40bf84cf08060ffc4908923121605940db883c82ff0d9c1b28313061a095449f417d801e21dc02f81ad035e24cc292800c80bf00a400780a903b6003436d86d503a60a540f4805f0ab2003400780a903b61b6c36a829503a611ec0be817f03121bac3ad873f120a0daa0c4c00f072e0ea401485671a6505fe0d6817d005214d4275800f0152076c36d847b072e0ea42b38001007237641dd86eb1fc20dda0bec00f072e0ea4014856706c6349a02fc00f0152076c36a800d0db60a540e9828880530d9c01485ff06ca017c75e81ad0a16003c05481db06c600340e983870a5e14ac29080530db60a540be818902fe06a443a4189815225620bfc24b060d05f6007828880bf06b400780a903b6017c36a40cf8496233a014c00f0152076c16a81ad06ce0d94006852f0a56148436d86d503a60a54305817d0c020f0c75e862b0cfa093c01488dd10ea206c48a88c712620acc067826f05de0c340d785c2805309fc2a981ad001e0034297850b0152076c34a817f0052219a0bfc5dd04fe154c007800d03a606b428580a903b61a540378015004e0e943cc876b0c8a10b4062817f095d05f6013800d03a60054064414fa1da3c6c3ac40a9801e053c00681b9002a009c0c481ed072e0ea400781b9044e17fc2b3814f03120754054800d04120f5403781091df60bcc0fb817d04c209648d6417d85e601bc0be834d025e31fc32b82a51126222c03681eb081a390c0d14227801e06e40a783a7072e0d940eb4209829e06e400783a7072e0d942fa81d78aae0f8a0eac14f0372))) (q (q (ReplayFast.packedGroup 6 0x2e4414180270b22244420181bf020203cc06e401d802a003c006801300de0ea41cf86bf0be2019c2b7806b0a4a15fc00e8273052e0a645c9802916ba02a4152401d802a003c00680130d961afc23a860d00de0d8c00e81b3086101ae0068013002a1b2c35f84750be21834035862708620a3400e406b801e01bc035838c80cf00542f8800f00e607d2013c9230ab2246a00ac00f07520e5c1b18071004e00542b38521070900560138015001a004c36d8067001e074c40c8931002a009c00680130daa0a542028912804f01cc0384015801a004c00a866300e1005600a8397075201c42b3802700ea0ab4067407580e2154c033800f001a004c34a836706ca142c26e85211d7a24c449988b3118a18c432d4015801e074c0388015004f0ea41cb82ed0ad90056038800d00260ea41cb8015004e188c2b386d3011e030a038c067001e021c03880b90122223a038c071010e019c00780750a42223c068855d046624ca03ac087001a01d40fb8d1880eb01c47f8800d00260d9c1b2807504e6194a03ac087054a01da038c087001a004c1b383630176138c142807100ea2e3c07b81f70a0608ec33d80d280eb019c043888f036201c403a83d2810f003c1b1838701b601bc062808b001a080c6218109001e01bc035800d06c6021c37786f10e921d6c687806707760dcc4a383cc818b003c037806b0d2e031406dc00d1a210316068827f001e01bc1b18235070e18440628099001a03262d38cfc818b00341b18d0f0406019c1dd80c906ee1d343ae83cd08f60312064c00107760034062847b02f2310a062c273074e0e5c0b4801d030d01c600681b11c6d019e06d807107520e5c033856c8153094c117406780ce0e5c1d4800f001a004c00a8027053e0be48e381d3018a01bc033800d00260e9c1e08b27014901c600680130cc6019c13985fd12f202a403884eb001a0ea41cf857f1c7a0bec2ba889680cf036c03980cf00ce036c0078015004e03241cb83a90ace023c006801305e61b6a06dc0a901a3003468c406780e200340098695112621fc24d80670a16138c0ad40cf83e2003a065c363070a003a054c0a90aa6003c1b38015004e139c13f85ff0193074c06440a989d602a205dc00f12e601ba00ec00d00260d942fd801d07c502a611a800e80e3080c03884b90123080c0068397002a053203bc00d00260d9c1b28b5d16be194a03ac00d00260d9c1b28b8f171a194a038c20307520e5c038856d00e601c6038823304fe01dc101800d00ea41f445a4077801a004c34a8793116e157468c4071801e01bc038852f12e501c603b8071001a004c34a827f01d101de1d48397040615b4039c00d0cc6004a038c20300e2142c7e640718a16138a02fc17b089900a619f8315114d003e00788e70052003c473894f001a004c34a86d10d8a1b2c46688f911ee0c4c02f8e9110d2092c03888f10aea145481587bb019e4332038c51f0475017e00680130d9623dc36288f90c5a1b44466831307520e5c1cf856711de156402f8e3700e2032c434824b05c222742c285791c7901c647c800d07520e7c478857f0aea38f202fc50b0a1a08ec478402980e223ca00ec6511ab9003e048802900e6003c216800d00261a541d38397002a007406880a900be3574748862b0ca201dc43488f7017e02ec455844d0bd20a3c36288cd11f20c4c2dd40918052003c006801307520d8c7ab80d10122017c6ae8e1701b623a41f48e33094a067206dc00d00260d941cf836307e20fd406d867d18ad037612f881e80e701cc014c5ff0bea00a2039c00f01a2017c006801307520d941b18d5d01ba19f41f888e900e63d5c04881079c2e0fa47194073801e0d9c1b280dd1d7a22ec006801301a2017c6ae865111ee1a541d3839701521b1c03986c5119a21a442d824b115617a43c640dd81a2017c6ae88f901ba08ec28581070a3e02a2083c00f001a004c32888f70c560344216869500de0ea47ab802911de024460b80cb0bca21a432287ad0f4e1cc478784d70f7e067c0e5889d110a094c6fa40dd801e23e4068800d00260ea41cf88f10afe15d460c80dd1eae024471e40dd8aea0034009800f01a2017c6ae865111ee1a5403783a9072e02a403988690a2a033c71e856d1b9e072c2d98df70f0e094c78787bf1139033e2a982a081530344007805f1aba02a406740d1801a0ea41cf86110c1e2ab447888f90aea2e52067c8f3085a003400986950c56194447b85dd0c8a1eb43cd8ba710d2057430c8ef5057a22ac05f880e815323cc1b385531d6a142c00680130d2a09fc1ae405f801a017a014c00f001a00a405481b1171e0242054c029001e14cc3088091801a004c477855911ee17ec3288d5d00bf2e243fb85cd037d00a6007800d00260ea47ab836506c6385c47988ef0a2e38dc06e80f507e24214719400f801a004c34a836501220f8c1e085f511e623bc455851700cd0036007806f049201b4006400f84ae02a400781db019e1b5c0ba81ad00be186c1cb83a90052159c16a836506c62e746ae867d07e210c400780a903b606b402f861b06ca033c1cb83a905aa0e9c011839f0251033e0ba81ad001e02a40ed805f0c3618541cb83a90052159c1b2839f06c611ec36280cf07aa0f8c252800d0a4a15fc3ba8d33079a1d743aa840f1a4e0fa46a240cf84ae003c05481db00be) (ReplayFast.packedGroup 6 0x44443ad87590eba1d2433c808b0e7e0eec1b08ce917ca33dc58d8b17008e00cc02a90872202015c1b680df07aa0f640e4818104ca3f74660416599f2163c67b41558eb61cfc7fb8154826f3fdc09b85a7184d05567538c26829b169c6814103820605540b289a71886269c1dd814c82cb055405c816519ea022c21a8c1482cb02e40b28be902d310d46754165877602e48888163870e02248ad8be481131d7433c804700663dcc044415fa22200e4849415d89062f820aac103027a269c62440898eb61d6439f874906da02241bb413d9a2602e47fb8bee820704f40aa81031885056e2758666820733f4317810282ab04f40aa80b902b633f41dd8fe90eb61c445db8d1a82b703dc6dd41559c5a16746f7413d877604f456c814da07604fe01c8c3e827b2b64624413b89e609da03bc75d0cf2011c0198f7300ed04de7fb8c0a82533fdc600410787962ab475080c0820716bc68e40f78b3a373a05cc0b919b103ce10580ed87760c2a074c48502f100360068e9e81bb003458540db801a18ea06bc00d2041034600681ba818300341d8402b801a00aa05cc0b90182034415c8cd681a312f405cc0c10172034459b8d9e81a3335c06080d101ab19b406540d1818202e402480d101a743ec3a386f904164192068c037077640ec6c240b98172338a067c20b1e7102e606080b90cda335c065c3bb0196080c557834b08a20f5423d911c81971e443ad86eb08f60b5a05cc3bb0196362410380b91b01032e1808cdc817f02fc6c640c587b60da2060c06f187902fe1808c62817300d440e817881170eec8ad400b841a002a037c06f127202e2037c08b013201bc5f1408b8116335205dc0f50891022e66c80b90176335c1618cd3001a152458a83b502ce16b401c8ce10b5e339c51f86611eae022c26083a106da11343a083ae8177167467240b999b233741dd8cd722b6334a043c3db0922410a03ac59f19e901be0438cd3006233640378075187901be0378cd919a6021c018804707760d8410c8cd7041a002c23b811d197d02a610c9006812300c40484087810e334c66c8031187a02461059104810f021c671830300dd023e34087a4810f335c66c8033077640ec66e40778066014c3ad87590e7e1d241b68efd220101d6076901e80df335403782c280e7106c8054071814e24e2037ccd519a633640388da90cf21d74374873f0e02072c01883bb079a16bc039806f1b46152451f8f570406069a039c47b06da0dac26083d5224e339a038ccd900e200c41dd807500e640ec6c4407380e201d41dd807280eb00c41dd8d9b16d63632039d0e31b5101c66c2916b1b0101be6d0859d1b1101ae1ed820b155d019e3278f5880c319841d982d70406467422883ab0631017e09890090842012a005c545032a3a9c3a2873d0dc21b74030800a809702bc01f8f9b02060c9c0aa80d505ca030a014cff505ce466a013c2fb20e5008e10c80a6803b16540244015801a0cb4131401380960712007cc7d1c1207440e78dc0801b007403380230bb6003c00a805f0aa607d400680130d2a0ea41d3839706ca0e7c01390c901ae0f8c035892d127e00a426684c3058a02fc060885b134a037441e86d10afe24cc7c488e1035e0c4c0b2892080d7008c2ed800f002a017c2a981f503ee019c30683a9074e17942f488b104e63574172863e80cf008c2ed800f002a017c2a981f5001a004c1d3839706ca1b1435f802707c6216c01485e50bd222c2013c023004e24b42f5890a804f008c2f380268053008c49685ed116d009e2f2890080470054007800d00260ea41cb8365073e0d8c00e80230d8a0e1429585250ace15fc014845307e2009c70b8e3d07d2244c2ba8918804f00a40068013002a008c1d486c5073e003c1b183850a4a15fc01383e90ae63862014c00d0026005401183a90d8a0e7c0078363070a14942bf861b06ca017c01483e3094a38d42c78e1e805300a400a800f06c60e14295801d03a6017c06e83ff04e9017e00680150752003c1b18385072e007429585671a3100a600a83a9001e0d8c1c28397003a14ac2b380d1004f0034009801500460ea4362839f001e0d8c03783850a4a15fc30d852b003a18341d3836503ee009c1fa829b0546357431f817d0052346a013c015001e0d8c1c2852b003a01c2011c075003a0054007800d00260ea41cb80cb0a56186c2b3807700ce01cc011805f1c6601c400e802708060fec06e80bf067601aa02fc3970752005400780cb003a14ac2b3800d00de0e9c1b1808707d2385c013840308fa122406e8e1500be365a043c00d00260054065861b0c1a003c295807700ce01cc6ae862b0a4a142c00e8695122e243c488891308fa156425a864509a61cc43d6407380ea00341b18273170e2e2c5ae83e900e5019e03b80150c1a003400983a71e7606746ae8067172501de00a860d001a004c1b2836307e2057c23a4075802a003c037836300da14c41c54023803a0054306800f001a004c1d4839706c614ac30d85671aba06740118dcd1b8e372c1f48071922e15644884023801a004c00a860d0c3635740ce800f0a560e5c1d483a706ca008c1cf8073025201c2039c8ad122206844364071872e0ea400e8567001a0d8c0358283020d01ae48d83fb1201019e00e8015001e00341d4839704e60a6c14685c70c4e15bc295856716ba)) (q (ReplayFast.packedGroup 6 0xfc037813106e20204285802700f6112c0cb803f00de04c41b880810a16009c03d844b17ce01bc09883710102142c013807b0aa607940478ad70ba616bc602408f80de04c41b880810a16009c03d855303ca023c57785d30b5e30e2047c06f00fa037401c813106e20204285802700f616bc2a981e5011e1bac2428ae50ba630c2047c75b0e7e0db42608fef17f101be03780c9011e344c09b814d8b3e346209bc03f07760d841b883b7089608747f58109022e02e466284991fd2105c21d40c9811e01bc055c5ad19f9023e03780ab1a2d01be055806f011e34f42cf8d3a811f01bc047808106e20edc4d38f3700aa03162d68d02811713240b2406f811e02ac037808b01320dc42719071070a2612045c08b00de0532045c0ab011633d2037c08f076e3cdc1b8808100aa0dc41db8f3700de0eec7f4875b0e7e43ec2d689a719d1023e0408371019201542cf80c5011e34f2062c08106e2032402a80b9011e0eec7f4875b0e7e0314040837100aa02e41dd8fe91d522fd2064c08f01560dc41c480c902ba05a404d84e3026e2ca44c241698b5a167c702415d8192023c05583711cde057404d813682bb02ac064808f02d239ba064c1990192023c0a6c5ad0b3e3422091c5a717e9031626280c48193023c05583710192026c09b8d488193023c05583bb21d2303c2d38c32811f02ac04083bb06e20edc09180b900aa0534064821d17de3aa42ca85a920ea34fc6a08d390a923d241e5808e81930dc41c480c8829b02041b8812300aa02e41dd8fe91d52061c0ae4123876e02ac01f81231fd6437c1018167029a34ea0b3c1670b5a398c674416797ce2c645f2414d877643a45f940c9814e07bc5e4895e815702041b8850b00aa02ac79b83b70192346404083710a1601540558f37076e03241dd83611a7a05346a28ff3199e105c24883cd0eb61d643b3873f1fba1d2459e8b390a160eec1ed903b06d210dc000803906ea0f9c1a0414da1da1d643a483bb02cd02ae04083710a16015406480ab02463e1468c808106e2142c02a80c90156048c7c283bb029a00cc0b1d03b1a79053604083710a16015406480ab02463e145fa405787760dc402b40ab833a0eec0b1904d019202041b8850b00aa048c01f8d3d17de340c0a690df00661ba467882030e021cfc0e58195210e36b40d283d50155058e0ce875d0cf205341dd837102c501de1b8807717e906761dd819d209a344a0cec75d0cf233f45f48da919d505365f78d031b5233c2064c08106e2142c02a819d012e3fb4064814d01020dc428580550246067404b80eb07760d842a281a10eb61cfc827819f1d4e3fcc67941a1879a168c2d3847b208a34320cfc3bb06c21cfc7ee8ea71981067604083710a1601540cc819c83070f2c0c1419d81020dc42858055029a06742d38be6833b0eec1b085a7209a1d6c3ac8749217e34147f990051985066604d8fec832f16745f341898d0216bc629418787763fa43ad876709322cd20c1c4250aa203020c0c58f196105fe2c78c5082d7167462041679eea40ea08fc033225503e62d38df680ab02e402a802701f2310c83c875b0e7e047c61f81650982313c1d985490cda159a07cc0b9004e03e42c78c9d20f204f63ad873f023f3a9c61f40f9817201540138c43187e05942608c4f18a2167489c8c40804f015409e816701f2009c05c811f02d505ee2d38d06823f0ed41dd849f079a1d643a9817b1a2a0a4c662811f02fe03220bdc43517d105ae0138cea82cf03e401380b919d634547cc8d1917d2057e01d8b0481f3009c05c8ceb01f210d40bd40f981f2009c06440f9804e01f406e8d1881c304d48cc4027804e02e48ac80e081af0f2c20d8859076a01f406b855102620f7c76940e18172038449c80991fee2f92013c0b9004e017c07c90750eb21d4c56c8293199d03ee2a48f5481f32b646a24027817206040b380271fee03e2013c3b500fa035c29f80dd004e342483c8195040a1d6c388917281f300fc49c81310132057a013c3b500fa035c2a8853f0796037420d83bb06c22cfc6678d09093e41e40ca82050eb61d8438887290dfe04c480483df03fe03ec22780f902d6009a0c0c07d19ee037467990750eb2017c3a98293198105fe04c8fe682f708647c68be882bf029c2258bf4827b04f42c780b91a36163c8ac8cf8827b01540af817b027a353c5fa893901321674684417b82be33da0b2c039212641e20afc21f201105562ce8d1a823b16bc6a941038ac609a202ac155023a040c02a80b9187e057c621415582060154624411d8206313c02ac17b02ca02e402a8cf502aa345a02ac17b0172059402a85a702fe06040af8cfd013204720c0c15f07760d8467e8cc50132079c20b8195041a151438b82231fb5057e267815e82ff33a40bec0991fd9047610c811d0d5905ee0b28cf7011634620bac59d1a9d05a62d38e0282cb02e46788d3d22b2344a0aad1a102bd04f621a80b8826f46842718389130904a62098fb880ab02e409e805502d204a405c83bb17ca414438883bb06c2065410685451f7241047ee841305a63e6c5f04129817201540b48bf481c3169c6744055817204a409b83bb22b6015202bc38701110156888875d0cf21d643a4875b0e7e126411c81650ae22f94023803300aa440402b80e106d904a605c812902aa41e209bc1370932) (ReplayFast.packedGroup 6 0x46a208dc5af1a9903ee2d687b481e716b4685400b80163142074c58f193903563448359236201cc39d9161028e187c8db911909f63a2a065cc530b523132029c169106d009e0448c4c801716546264001804e000461f805300160eec7c786e70e9240f41f286790eba000401380cb217e41342d48c4b189201cc62940cb8016014c74c8001004e3142029c001004e002c02984910196310a029c053000206ca065c85f21f503262ca8bdc80a7014c000800b004e0dc40648c49076616542d48c5118a6198407d84b70982312c24283e9019602e40b28c4281970ecc04e8196819300040058027011316b462040538002009c627859f001500060008053077612441e6875b0e7e39f46754077813a0352000c05300160dc4678800119e6167c67b83b3011233e42d4817119f50006029800b20de01dc2ca875b000233e437880e91e2e080c67b83b3019102262ca800a80a703cc01a800b0112014c06580911fa6344a065c595006a346c048cf6f21f5022600580350b3e3db4379874121f6346202ac4ab1ef5014e005820b0b5a00d404286f30e8243ec67e400b801602440138c4c8017002c04881a2801706bc1b8809100aa032c01881b90236002c01383bb02b6014c01383bb06e20e1c0db8089038906de25381b6801706fc0188047004e0eec1b0800b22e207167948c52801731443c18c4f001630ea0dfc0270b1e313a0ddc41522f506e604881af008e009c03b8c4a835f024401381af187d06de11c81bf024f049c09b41af8196046c0d780270a0106be08d8091035e06ce0138bcc835f0dc404880550196009c0d7894b189d06c62cc8c52835f00e401383bb1d4e163c2d187410eba1bac23d84851896056c20d809d03ce08e40df8c5118a63c541ac8e7f0cbe458407a8f3a8237046c048c0cb00920242076c0ef1e1902460488cea81ab0d3c440409184160354048803501da34ea07bc21b209103ce01a80f28123035401a80cb1c260dc405c80f70122252c5f440f7806a0eec68c82170e3605e206ac20b01aa0dc407b80b8835b44546a141779a9a16646a540d59a2e032c06a894b17d22e0c88a8d1481ab032c0488be903ce027411c81bf006a346406a82170b463c540748d1d1a2a0d6473f807322c21cec07ac2290c3e446206acd1b0b1e3462065c0cb01aa009c62040d581aa032c67440d582ee032c07a8037077603540d4d03b1a05069e1ed8d0282ef03d436f8d090197032c0bb81a3804e30fa0bbc0f50b4e0dc40658055004e05dc62685af0b4e079401c80270346009c1dd815a83472bdc629819f824e174a0bbc027189d02c6039873b024e02c40a383f482cf40ec658415ba0763122065c15b01ea032c1dd803702ed058e81d853882b703d42ce80cb02c6169c2d78cf720ca1bbc3a48aaf077600dc8d3815b2076377a0b1c0370b4e08447c185af02c61bbc3a48aaf077600dc8d3815b207635020adcaaf07760d2c1ed919307f634e41b983cb0d02056a0b1c3bb02c5032e07a819f02ce032c3308028833f0eec07a85a706e208441a585af033e035407a419f955e0f546a8902f093e02e20bbd03b004e14e207bc03507763b0a07accfd0b3a05dc07b8f830de21d6c108803501ea0eec1b8819f01d23ca42d381791c6a390471e849f083602e40d0c127164d067e0bb80f7042200d407a83bb061638b20cec64f0da903de07a80f682ef03d40138176832f12ac33089950b0e0fc420e844682ef167464e40f599fa046c1dd837119d600d410885a702f203a468c85af0922345468e8d1301ea2b9a0b8c661096d05a62a48f5681d30eec07441678b4e33da08dc0271885035e2a483f2819319b481340bb894a02ea037c5951a15015e264912a805316bc67d402780de00fc054819700de009c0b4811b015e04c449c83b5007e05c40bb80290185009e0408371004e015c0b3407787762cba02bc077037e00fc03788df004e015c66185450b46343425580c91a0a035c0c3c58f1a15032602383bb06c23c82013c057004e03240c38d18832f015c0648187004e01dc6fa4187808e014c013806f201224e40408371014e00cc12e80550a160e24271899109d644043a5874f0e7e01e479340c980ee009c037803f11be342202bc057019205a6040837102cf167c02a405780ee009c037893900ae026468440c980ee01bc01f807b11be2f9a03bc5a700ee009c68c407780de032449c80270472014c05385a703ca01dc6a284a701ae05d203bc5ad1a92014c03b84850dd503260b3837100de01ec04080c882cf169c02bcbf5004f015c013806f026200fc2258cfc819316b402a402780ae009c047c5ad1a2d022e2d68c1480af01bc09883710102015c02a80b9007e112c2d6808b19d1015e013806f026200fc2259009040601ec02b808f019105762ca8d068193059c683408f8b5a31f467a8487098216bc7f78d4c80af2f9c2d68bf2804f01bc098803f0896015c67e806f026200fc22583710102142c013807b00ae023c0aa807d01ba33ac6d48f2f1a29023e2a981e5180e2b742e985af1835015e064808f00de00fc09883710102142c013807b0aa6079422580570dd611ec09b80648193023c037813106e20204285802700f6154c0f2807d0b3a16bc02b86eb08f6032409b8de901ba12146f141378cc228142e940c9808e0eec8b78e9c811f)))) (q (q (ReplayFast.packedGroup 6 0x56023801b188a34841088f4f0029006e0238d21008e311400d80270029006e00d801f008e00d400a8f4509921d1c7c586f9021e07542d48d6f041235c2013c04919fd007e0238d21008e00d4876875b0de2020c663401b808e005400d8cff008e3484023804909923e2c08885a90172348c3c18d2a8037011c67f80471a4200d40658048802b011c687400d88fe42aa003c01502be013c0358015110e00340138007003e3f4c00d401f9abe042c63c401b910e1e74623810b1ac63df46ba4007809e0054006801f000e33bc06e842d188e3f4c33680a5013e1f0c3fd82110f9e0be417482f30faa1f643ee82ab0bd218c419a8720800f00346778027009e01ac00a8887001a1e7401c8c471a6233246978fd31a0203fc003801a809f003400f8cda802b0034696804f0076003402b801519dd015e08491c6802b009c01c806b0a92013c03e83b71e46104c7e48014809f009c00a800d00d61e7402780571baa32947298d730992445a02bc04f004e0054006806b0f3a007c02b8cf5194e35d44ab80391d8a3fea02bc04f004e00540068057006e0444043807f1abd021e08890f880ff105c7e44057809e009c00a800d18f2316c01c8fc6809f009c006806b0f3a013c6ea8ca501a6394a027c027002a0034035879d009e43ac653404f804e0054006804f00ae021c75f8c7880af109c03f800d00d60f2402685490212044458489a3007a02bc02b8140810f009c2648f8b009e109c035807f001a0f240268549161200f405781410232268c02bc0ef064e3ea40a5838101a211ac2c4404f804e0054006804f18f23a3c6eb404f804e003400f84c903a2311a013c00d1a210056006806b0f3a007c6d38d831b3200544d38b191b15005600f806b0f3a00346d38d831b3213246d28c67002a250465f401580d6003400f854916a62d5c1e4804d00fe00f408c80af028203bc7d483810afe160c06c8014801b024401d8b05009e01ac2a48091076e01f479184130f3a007c055800d19ea34ec01c8027199a0434043400d803e01ac3ce8091009e02ac4d3800d0b5a33a46818cc30072023a006c9a7076e00342d68ce900ae3412055c9a719c216b466a404f80d602444d3879d009d0246035879d003e024444380ab015a033c7e980a50286333408590370de21d6c83a8d431e3203720a1c1431f6633020a1c10b1f16085c26480d78b5233ea067c03719a633847a287470df23e0c7e98cd4815b02ac03580910f3a313461f8b191fa63102055c06b0f3a345c0488fd301550246035879d019e035c0568037028633c40488d3a828700dc7ae40ad81ae01ac067879d079201342a48c4d187e312424c90fb07b61d0c7558439187601fc2d485ad18a6310401e80af015a050206bc06b019e1e7400f8cd3187a034c67040ad9e261e3c05640cf9a2601ac3ce8d1702a6310c0a18ceb006a3fec7ef86f707221b842d48d1d01ae088c0674153803e335a0a1c01f1886335c6758d131a2a00d41de8fde80af00e402b4141807a00aa083cfab1d221b5207bcfa90055032e1f68f4480d7011c0358d1e811f12640868ad280d7011c03589a719fe18bc2d78d2a804f00ec0a9401f8dea009c035879d009a007c7e9808f019607d43ce8106803f009c035879d1656311c6778d311a5a344400f84c91a02084415f810f01ee3322083c1d7194d032e71081d91bd9009e035879d009a009c7e9808f019603ec67a8d071a2e36740d6408f8cda04b488a888702d212ac1a990570dae1b6c27284e90d064164868818c804f154c0f2806b004e007c3ce804f011e1e74027810719ea0e7468341078f3a013c07b8107022716b4674410789923df476e8f8a81ef045401e80eb0852044c3d180af1f02050c0a082810b7e44ec02882a6811f340c6788f7d1a75013e0478cfc804f013c035879d004d02b638a819a809f154c0f2801f80d60f242a4809d155a086c07b90cf044e08a40f180f1003e01ac3ce80ad0469007e1e48549155a05bc0a383ef09fe15f40278479003e0e6489e8669020d08d604e84ad0ffd06f60de8c52815b086c83f8f53024a02b2035c06b008e3114119c1f51a1d01ae0238ced008e3114687804700d63482117c3bd1a45089e115834304cd085e0b48a3f0982080c15f41619bda321c6de81611bf9082633185d483a72f340248be8808f2b640e98549220e011c000850b188e07ae0248d1083a72b640f581d283ef34c430b8d3683d707ac0008d1083d707ac0fac3b30a9211ca0f5c00103d634020c1cff31ac5041e0c1810683db1bc47b241d581063fec65f4047800234c40f6800103e2075410d8553008e00046888cef0992074486781c702c107c60008d0083db154c02381eb800234b45a68d1083d3307460841db9a223df467741d98b56389a0e8cd2d1a223a8c66d402b80fe02bc01541c596d2160a023c0011a6607140e983b70a9208742b584c1134e011a0e2c0011a2234c40e28d00839b07440e68c1e83af321c2d58caa839b074460481cd17fd07566888cef0992011a0e9c001188d074663e8dfd039e36f20e4cc7d12a9011e0008d311a222fb46778047039e00cc7e2836c838b2c6467741bf981616bc61541b99a2a12ac06a41b78b3e3f8a0d9c59f1a0d06be2ca8fe282a304cc0a841a38b5234720cbc5ad1cdd05c62d68d4a816303ac0584165840e) (q (ReplayFast.packedGroup 6 0x1182021c3b30d2a086c11e866d227a44e42238acb0bfe1aac02191bf1591022610d8088818f2b6406280b90116031c03e40cd9e36412a063cc47006e34b46778f1b0222082c34940c58116344205cc00d19b6022e2d7808a815b12c40564093812604d410f8a0f014d02b61d981dc8117022c003859901572b64628409189623dea047c0071a35016610d8058811716640038d1b0b96342a044c00717520162006c08b0b3600340448d00811701f4044c599001a001c2d78d0a801b0dec006407d800e34d2006c00700fa1a543369107025a086c1a7913f0c72031c006407f8b32351a03ec07f188e0224335807c8113344403fc07d0a16001c03f85990092314203fc0070b32346a03ec69500fa01fc1a780071dae022203fc34f043601f4003808a80fb001c03e800704360d3c2b4911b0d161884006407d80fa01fc698408b9d8208dc76c4089895a2662043c1f119fd020e2ce8d5280ff164c2d58dfe80fb16bc07d85991c2101ae1ca83a280bb05cc19040599f7a0542021c6b30085015e1dd822e80a71244569405191fa1b52027c05d091a4572023c047048609044dd4047936e092c4ef40438d321ac45484027806e3bc2010c6132265007e0ce8f590da9005e88c90d108d6070200ac1c1045a1612007c68109521b62006c32b01fa0a743558a94800f2b64003800d19dd001e00680471a3e00346238549001a001c1d984731a21001e007800d000e005410583c90a9213e43508667019a088c2a980170459006e0208380802f142c2b88051006a07a404286f70de6124c38286790e82005c0e58b7b00b609b412680030086011415a8e8d034a435c391871f0f1616c434a8333066a3abc1458b55006a07a404286f70de6124c38286790e82211c02c800301be3a340d282af002e093419890d7024a1c8c0c6878b08ca16c434a84ac802f37ec3de8dec802b142c0f5400f801a34440068007001e00546538fd3190e08147318bd2802b001c00a8fe5001a34c2007c00d188e003c0038015801a034c60f400f800e473400681cd001e3d1c3a386f91f060582007ce531bfa084479f88be801b011c0078ced001e30fc2a981e5001a00541e484f90cce1524350801b019a142c00783b3085a001c02385711fa6028c11687f3035613c43be876b0cda11cc3fd80171b750056006800f1fa6007a007c007001e011c5f5800f000e2f341e4800f001a0ecc216855303ca001c02385490ae2005428584f90cce1a8400d8fd3014607143f981ab09e219b4239877d0ff6301c3b580178b5e192a00ac00d001e001c00a80a3002e022c6034017804201ac00b4021877a082c1a5847b00c203ec5f94017981a3df461640159fa60032007c00f002a011c6224015801e00342a981e5000e15241e4804f019a13e433386a1003600542a480a3038a06d43e581cb1881005627c83c90aa6079433385490d42006c00b838107ca00843388887002a312c1de8c3b08321214013404f809e003c621404f801e00340038fd303920224646804f040628fc41b404f890e1304029400f808e0034119804f001a3f4c00380a30792154c0f28549001e033427c86670d4207d400d822d036a1f2c0e58cfc8037152455683b30182036c82d8168801f00347e98007014607bc02b801b00fa1f2c0e5800f013e44546c8407d81ba38c202bc00700d6015c7be8d0480d703741c687e08037082c0e7801b098205a407d40579c12084479984c102d216bc73a404f877a00c40274029839e082c00dcf6b1ee100561e48549155a033427c822b0cce05bc1c0868703be46dc1f58edf0a6a04ec30e400d800e00345f2800d19e2003461f800d008e33b40068ceb001a0054017912119e6006c00fc11319e9006e1e484f90cce1a040148ce8802b00bc0068015224233ca00ac00d0092035c1048f1319a61304751400d800e005400d800d003e304c06980571846304c0248d9d1815015e1e48c2509f2199c6098681009206fa00fc01b1e82007a027c4852155007e00d800d009e03140068d13002a006c006804f003e340c108882d00b5007e02783c9003e340c69d84f90cce1a042d78d40803f007c734404f809e3f94689404f8092344a006c04f001a006c0038be9006a001c02b80cb17e1015e00380351e8a1d1c37c8ffb17c6020c7f98be0809f003400d8007009e2f9c1088f4f17d1013e00381d3001b001c02b800d0146001c28581ef039e257c285838c801b006c01a804f077a0032027c057003601ac248807d039e001c2858d15071a013c0d1407d99ae073c01a90971ff501ae02b8fe50035015e02b8491000e01ac051801b002a01f400f81ef1a86341c0e589610952046a03ec06b003601f466b80e300b633f203ecebf02220c02035c491002a006c7ec801f803e033202bc47f077a42b400d402788ba0f3200fc223006a065410588bf02f2007c37b401b8036312200fc3911e79006e00a83c9003e006c0188089189a310427c8c430cce009c0c48c4a804f0ef40ad401f802a0f242a981e50a922ab400d80311886009c00f8c4b189a1f1c27c815b044608a4115816f07221ef424883db15a60654153874508c60424370864103f6080410182d306920c1200fcf4718961d1c03c91570b52314c104801e809f1a042548359206628e2013c01b188600c4890401f81c630f200dc0071799) (ReplayFast.packedGroup 6 0x1468d8d13164a163c02c8d1881bb12ac2e983592361011602281f281b705dc06cc59501a316a46a940c79a7e165469d40bd86521a443318304800b001467e40b7a1da02cc70540b5830e3422059c5a300bd014610d866300a20c22058c47f21da23ac37640ad8c82190c0de40978b3e3132048ccd1000e333a018cd29000e349a015cce3000e3392002c091000a163c56c8d18800b2fa40488199012e346c0488ceb19ae00ac68a83bd006215148269001000a1d6a015ccd70932000468783c9085a00ac662810d0b3e345c27c820d007e0864097809513a60e6c7db84b28057000468783c90062109c03384f90a8a0654106803f1f360b4c0ff87130dc219e43af8eef209a168c02080891a3a00ac3408fbf0a9e15fa04bcd1b000e3462048cc4317d202446758aeb03da1d6a048c0011a1e023c12d807d1a3233ac45f86f10eb61bdc37085a322a6088c68d84f9209a02261de8d1d1d163452043c2231d15020e2cf8c9880fb053468b407b8d2a017a009c3bf1a15003e1de81f8801b004c007800d222a004c37a807d0026003c03d80070b32342a03ec07b190e004c007800d00f637ec06d8ebf1bd901ee00785af001e004c2cd807c80d30ef4625401380d2342400985a3001d01a600985af001d019e2cf8d16804f1e7406b40139a0234cc2d2800f801e004c0138d0d012e26b41db84d4804f01ec033800e804b16b42d38d48801f004c0078025000e020c6864025804a004c007855303ca001c03d80d3004e021c0348379015901a668583bf0b2a37cc87a8e02804f01341e380210952009a012c069009a01ec1e380210026003c2a981e5000e00f4075806b07062224211879521220fbc1f581e1004a3a22035c59d02e101a6009800f000e00042ce8d28801f003c684800f002600040638cfd00231b7c674400f8026000400785a70111003e009807b001e169c2548353236200440758125031a052405e8147078e2df4034866515f62eea034c4a9236203ac0c68149017a051c1e38b7d032d0046000806a801f01ec0098069085a03ac254812506a606340a48147236202f404883c70022003a044ce4f0b5a39e43ce8e7a801f2df40078bba80d7391c058859d1c9901a62d3801280cf12a403340139a6e01ec254801300cf025c06c404780720342009c0131a01009e1c1888900ce4242012c4f50a4e0372009cc47004e01ec88a8047004e01ec0098e59021e0222009c66309520d4c36b86850db6042405b8a05002600461e3803d01d606340a38b7d11fa00442fa883a8027198c25483530dae1a1436d8109016e281400380fb21fa109c0a280c50166009405a918f04620fd407880690026411c035851f211903ee664810f1a59011e013807b008e34dc036c41b0341011e69b807b004e198c25483530dae1a1400380eb024a01fc0c6846b08da03ec026837d070201b4851804681f734446968ef31a3d019e1f783eb09ea13f41a38067030903761a38685003d036e0878182804f34040138c4681b30d4c03f40899fe635e2013cd371a66009c04440c5828a04540c7402780f6009c0628e5501621e747308e231efa3762062c02700f603641a98afb0cca031206ccd2d016300f4058402780f634cc10a87831992043c0138d1080ff03ac845402787b6009a00ace45002901ee02f86f500f6310403d805f00fe01ec6234087991a1654648407f800e1674628407b80be154c03d81e500fe021c68684ab024e001c056800701b20ef403040d983f20182067c4ab00c101fe03d805f000e021c686807f1c1a37c488f8e0080ff33f424283bd23260f34101875b0e7e01fc14840ad9be616546fb408780f6017c00380870b3a351a043c07b00be001c0aa919500f7017c69b807b1a0101fe260907e80f701ec03f84ab0cc22814595819e80ff01f469783c51a220d7c696841515c233ba03dc1db1a61017e02f80b91a11017e05c8cfd00fe02e4056807b010e340466a8d0306be0ef483a875b00be45e4661408780fe02e40438d0119fa163c2cf8d0b1a0e1e7406d407b80fe02e468680ad00f633f468080cf01ba34041de906d077a0d7c3ad873f210e0f5468184ab01b1037624283bd079a1d6c39f8ea717f9036e1de90e917cd01ee03f80b9015a340403d8d03019f33f420a83bd06be0f6c674836f10a21cf2063d14d190902b605c807f018e033c6808c83180e083c05640d3800233fa067cd01000237ac2cf8df30f3a3e4a063c07f01723404620820f232502e605c80c71a3102e6067807f0172034c06d80dd014e338c07d80fd9272313a07dd0750eb61bc47c18cf681bb02e406980db1aa201fc0678bf5077a12141e6875b0e7e467c84340db81a602e4045c0011a4e16b40458d4881b304a481a40d780023112069c5a7017302e469940d1899e451c1b740cf818e34640638d3d00fe033c06384d119ed033e69980c78b4e02e468840c58b421644729879d1cad02e68a58cee815b173c45f40918002349a045c79d02e902262c88d3480ff34146a285a71a5d010e021800700fe34ba021c00d018e010c34a80ac8087031c00680d10116003405c80c7008603140448547078a19cc1af848f019e166c6b140898d2a001c6ff8ca9011202446bb40d18d2a0242044c16d0dfa40da021c08b0172031c0068695000e123c04486730962010a067c4190272))) (q (q (ReplayFast.packedGroup 6 0x86c0828053801e015c027875b0f222f32027c595079a30bc2458c388037005c0028003010e005c00280030036014c027806f0191014e2858049179d006e00b80050006014c01c8bdd18522fec087801a81472cdc5ed8bdc80c7018c060401d803a005c0028087000500760018005002e00745e64087979a01ce0038b36803b00745fb40578092015a037c01d180501960a78bd680af010c5ef4053803a2f32027c04917b1006e0298c28802f2f9c002c04f000a005c68685a31a11005e00d8005002e029c49c8005009e1a5402f80050006013c02b83d5188243c468440578036129483040178d2a0014027805f009e001400d821300ae02d400ac07307a2106c25583cb10b21a0439d8689002e197400a401787a21e0c34083cb15f61b4c1ab85f51c8a005a030c3cb07d613e47804057a05e006a027c005009e02dc002801b00ae01c40038213025612ac09b806f1a0d015e0028007009e031400d80031882015c05b404f809e000c002801b00c201c2031c13102064022030c41b000e04ac5cd8b2707aa004c68690870e824712027c007000a342c00d8005000631041bc85d08037028c03080050006021c0538d030036013c03183cd0eb6012c019873f06da018c1af8cd5018e330a025c03f022e426c04683990095006e000806519aa126467f8d0b1a12006c2cf8d0709f202b2063c7670932105c0868fdd207e3422032c57100c9028e0028d0301460014001803300c640ea05fcd05029e342a051c0050006028c019806521d20e3c68481a709221da42d186410baa3432051c007000a000c032c033002640ea030c00500c2000c6208d0300663d7405f4063877a3412030c065000a018468680030066028c6448c8b07b6120402180628147019400280030066028c700906f23261d6c39f836d018e156c70240c780ca001403080b780863432051c065000a000c051916d016d028e00280030066019400380c5207501960028c41000a01840328d0d0006028c06385a31c09031e00280611a1a001c2cc8e06814700cc874838f0146001c68481a70c861da2062c3bf077a3832051c3bf1fe63afc0878d6680c30184043c0050006001c009803303510186002807b0006001405184a906a603146818c411986069c0878efa80af1984030847b079a13dc1a5400b876a04ac811400580160864002401b87960f1c694400580164024002400b800a000c00d800b166e0124003800f00ae021c00e8ce520ea12343ad834b040602263368790810f001c2ca8d4680af2cdc003800f0092142c06780da8017006c00280030426312c0058c3d023e130402b9139189d015e6258c3d023e133c61f400b80ae313c003800b00d3010c629812d01b9015e6258069090a011609e83cc80370014001801b166e0124003837901b1006e00d80050006313c0228c3d000e070c628803320ee1d6c39f836b07aa2b9c0d84045a22a313a00dc0030572025c00182b900360004622858f18a230f40508005042613e424f80e30b46314c252873b0d0201144a283550db1011639d80731d16469407a401b800a163c00182b90426025c15c8c51094e03542d18c52800b006c002800304260224022805680eb44846a24057800e015c6a4807519c600cc8388cf706da073c8b4407580fa080c7318cf680af001c8c18d45000215c401884f9079200cc2488053015a0424015809b1fd601f41cd86a102350116044801b000a000c1af8057008a01d426280f11a8501d601987250b3e350a022c19900ea000c00390710b46138c22985710976167c6a6868122aa000c019836d0e8e01e41c6910f008a2aa202bc00106be021c0638d2300ae06ea063c087033200cc1e484f90ede02b48908cde810f000404380c719d9021e1e5819909f2021c6698499015b1ef479280ac810f0f2c753874700f2168c0438499015b02b407d910e810f339c043915482370e6c1ca8aad09f221542bf822904a21ea40c884690315044e8d084e3071a2612044c01b000a022400140fb80823c0a044ccf1000e031c69e401b80360014044800281cb43b47f48cde811302240728ad91a9d039667c80c7843204bc23b401b80360014001835f1a7e34e40638cdd20ea1d648d58d3d0a8e44a42418cca818f163c07d401b800600140638113042646ac000801b006634fc5988cdd1a4234f41e383b7043a16646a084db093e17141f583cd20021d6c020873f07020df41b5852107aa0392089d1ab01f70dec69e401b877e34fa002c003000a001c59b801a81e30ef40dd40ad8066458a00dc00301e202b40018005000e312407d8007189e000462283cb006613e461e815b09320f6c071838f0ed21d8c2ac83e500363cc2056c003015a03c6624806921d102b662480050006001c627849107b61ef405684628197082c0ca8f5120c90016002800301e2044c0248d3f19f200cc26480cb1f16351c087811101223fcc015411381e2000c01980ff8386059a078c003003a000c6248089877e43a2002c0030572070c019858f02cd000e67e8be900060014689803f015101f601f809b1e59000e00080f1000e3464687807d01e2310c033802f09f2335c24f820f1e2e05e437b86f30dc219e477785a300063ed4044407d800a03c46218d13000e084c03e80071a3200bc78b86f10eb6168c83781b91a3903ee04b8c4e81e3) (ReplayFast.packedGroup 6 0x960008d2e80430004698401f800233ba00ec0011a59006e0008b2a8033000468f401380022fb2008c0011a65003e0008d368013000468040038002000c6528e531b4a002400785971bf5003e000837b013639540898e1c801300040018da5194a006400640038002336c0028001076a3fac0018d30800b000462340038b2e3402000c00f001200140038d1b006e000469f8003003e00347ae8300801f00240028007015500060088013000a001c00480030002154c01880250472020400680a519f208441c18d1b0036127c8078983001e129408e401b8022004c0018239001a00240028007040e368400e85af1b71004e0048005000e011462840118022001400480070026007c685401380120014003800318a2269c6854011809e0026009801b001200440108547019a009c678804d1a05009e010802700210086004802a8023004c0018009001a335c02882250a8e032c66940098026009428580490006009400d84530012344c2a380110002343c1c184af0161004601280051296000a004c013003e001400d84530086004c68e8ceb006a082c0088cd70012021466286f70dc244b480d401b803600b401c8021002600dc04083bf02c6403a026c225019500e6016801b004f004c1df8026805b006c009801f00a5008600d8013003f19ac012401b9a2a0004687802b004200940028003070601341e3837f09fa13d41be83eb07de2c942a981e500360d14342801f0a3e3c4a015c59d19f900862cc8d1c80270efc0158021002600b42ce8005000e02fc681402d800a000c4d3813f02b5004e010802b00260efc2ce8d03207600e467440138042015424f802b077e00940028003134e079c62480011fd2056c622875d005a0f1c21187551112037c1f2801280ab014c01280050006269c4a58c3c80430084022c00502be000a010c045005600840b580050006269c6258c3f007213b48954021808a0154000859d083600141d9855303ca3104590809f004233fa02ac04500560efc0028003134e30fc24f803909da41a2022c04500a716740284045804a00142a981e50006269c61e804500d10146001800d19a901160028003134e01dc61e402b8b3a0112012c005000e00946a58053004a001400385531a3600dc02a8d3f00a23d740154051804a001400380551a7e014c67c8005000e346c01b8f450e863aac001800d013a12441ed82d919a23fcc6a385a91e6a354c084835900a101560028007004a014c2a98055005633e400280071a3600dc264912b1a8e0de406840558022001400380da80a700940028007000631444d380f2809f023c0024045800a000c67e89a7188500962ce8024804f001424f900f079a080c044875a804b05740028003134e06ba010c3c700c50076002800723260de46d8401b8006079c1c1804d000a154c0f283c711120dfc1f783eb09ea0d14153861f0a7a09f400f401180063c7c0064005802200140458002802300146848011166e00146848003000a05f462740119a3200162d3800500360ae4008401b8002343c00180670f3a163c68d4005800a02cc001817d0036000c2c7802718a1006e0028097003602ca002c5a7000a007400180d30f3a02d200ec0050b3e05ea002c005003705f4001401980764052009c3db0821001600e8019002606dc00280210006006c3ce81c30089006e000801a80430004010401d8002000c64a80830f3a03a200cc0130032000c0f3809d0039006e00d915b18ed00860018ca10f3a060200ccc430006027421584e3130a0e1402683c70042006200ec003024a00642df8eb880370eec6224019820200f400b40138026006c2d380010006006467f401b80064284001801301ae1e740db4013803600742c780f90b4e36546e2801301cd007600190a102fd006e0018077001900663ce81b2802f02741a78b51024a03ac0a48f11003203b200ac05109590016248849f18d1000e00a80050b4e000a00ac0051a32001404780050b3a000a002c055000a048c0028055002e007410c8025002a001400d8bf117de1054027805517ea0d7c87980e4804b04d45f2847717e90056002800117d6014c0028bf700aa2fd42d1859f17f22fcc27c8e8b044645545f24005800a169c0298055000a08e400a802b014e009407e80e300b633da012cd4f000200c40158d3d09320f2405684f90049005600a85a70009005602a8005002a08e42d780b8802b015400280531a9e015c69e8b9d047216bc6a88015205d015e01980571fe601d202bcd4f000200c4019809100ea105c0198b3f173a16bc0128d5109f21a042548b8500c20f6c248861b225e1da2029c58f00aa014c5fa405595b2001c02a8bf70b3a007202ac05500ae001411c807100aa015c0958053000a001c2d78d530aa6079400384ab026e01aa02ac05300aa001c628405780aa014c56c8033000e03fa02ac00500aa081c2ce80070aa622fc378875b00ae00ac83a8d4706f2047202bcaaf07aa16741d9800723261fa46a34055800a1674003816480a716740024051843602f433181071e25006e00b81990035013e1de8bf08037005c00280030036021c051821b009e19b402a911500a5013e0278bd517ba3fcc032404f822a3fcc10d834f017a003c024850b00a2013c3ad873f124a43ec0ab401b8006001400b801b010e028c096866d222a)) (q (ReplayFast.packedGroup 5 0x3b54016400180560054012802b0076000c002800b00a6007400a800b004e142c00980e300620e341bc89430002261a00ac03b0056000c0028015008701240184015802600ac01d8003000a002c013801d001200c400a80110f56085437b86f30dc219e47cf910e802b00c400483790085002e0238005001610b4018884b0022001c00a4047833200240058ad900a1002e00e800b008e00240278b370061011e027801d008e004410a902f07aa2abc018404f803a01b4023c01d009e002e002841b094e40d41ea800b04060ed4095844d0c822b640088545003e0154018400b95b2002c00880310012011c00f404f809e4454008404f809e1634007404f809e016e02d801080af16940044053801a0282027c007005500de2b8803b000700dc008801d060600740408003001a01c201bc591001215c401f80a9006d004e0068012807710b401b400d80ae0034013803b000a014c00e8495009e00b44848030809f009c00e8037000e0294002800900220854088804e80a7015c006803b014a00140138053005a042c0998009040e2524110800700ba00aa029c057007600140048035003610840908f9d015e0c9c01882d301de081c8328f0d0dee0504370819303fa4104032403b80c6007402b800d0076024c008403b8076015c022c55300a6002201dc063003a00ec02b8009160a04d4008805f00560184031801d076a015c004879d008a019a02fc063003a00ec582805f0021019e2d2800e80cb00ac003801080c710b401b800700ae0024028c011003e014401840618b42008202fc0570b22002202bc06100be015c008406180be004402cc03500b1017e0be8005057200c202dc84b0061015e003803680ab133c2b0836e800705640014037802a00dc00e804180620f6c10c803f025e3fb403e80950132009c1ca8013092a1ef401980e30ec61d0c3a383e51d5601e421c8f0b221e00b400c804101ee0e02012c58b002100560028031006e2cdc02b801d0062001402d801d006e006c01a802b002a3fcc01283c5082a00c4009854700a9015e002801d005a043c75f8030806f00ac02b800915b200da02ec70f003d015e00e80570061016e875802680af0f6c00288f5001101561af83930f79014e2d2805e80a30f6c023404f823208844a4404d822e02bc17682df018601748a14045883602ea01ec4c7041a288a00bc1c1054d0056092834f007a027400b801500fd00e60e38702800700740138003000a04ac1da8feb0072006c01a80090ba6010e2cd800e80730ed47f58009006f16440084001800207da01ac001165900c60008d10805b0004664402b800234d2013c00119b5) (ReplayFast.packedGroup 4 0xc4009800d0006000400380110066002c002800f0012420437b9149003d002e001800b0031003e006800300e60002001c031001e00ac01b8005002a002459b80150012000c02c801c802b003c015803700260014017801f040e09c2007c017000a006400b8005002a003c00380110332015a00bc015001e001c008805700e600c200ac0150042005c002801f000e004426380290025005e00a8021002e0066001801d076a008a00bc0070022000c00e83b51fd616840044015800e01ec00a8005003e001c0088003003a03840184015800e01ec2858042800700ec0038015001e000c00b807a800700ec00a800f000e00440098003000a00940138ffd0dee1c1400f803d00421b848a982230d02160427c8f610031005e0018005005a00c2001c015001e00ec003801100060d4c00b82190136099c1358031003e088c01c40178006002c00a800f0076001c03d4003802a003c006803b000e004400d8035025e00fc011839907360e540018f9b20060c9c0208009014e1684046804b00420134175868102963b9c00b40038062009c0018012804700fc097800d1356008c04a402d80e600ea012c03b000e00440058045004a066400240258076001c02d40158076001c0088643002600c4019801f099e151410687808007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27323 : (runProg 6 (evenMask 217) (s27323,get4 s27323 0) p27323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h82 h85 h94 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4048 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5171,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2229 44),(R Z6800 u82 82),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5670 u36 36),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2438,(R Z6958 u82 82),Z2438,Z2438⟩,Z3245⟩,⟨⟨Z665,Z4600,Z665,Z665⟩,⟨(R u94 Z1547 94),(R Z6062 u98 98),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2639,(R (R (R Z7110 u7 7) u71 71) u104 104),Z2639,Z2639⟩,Z3489⟩,⟨⟨Z819,(R Z4846 u8 8),Z819,Z819⟩,⟨Z1817,Z6484,Z1817,Z1817⟩,⟨(R Z2854 u120 120),(R (R Z7401 u82 82) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5305,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z2311 101),(R Z6862 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),(R (R Z7744 u98 98) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4404,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1389 91),(R Z5772 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2454 44),Z7003,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3270⟩,⟨⟨(R u94 Z707 94),Z4666,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1585 91),(R (R Z6124 u7 7) u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2676,(R (R Z7139 u7 7) u71 71),Z2676,Z2676⟩,Z3566⟩,⟨⟨Z898,(R Z4901 u8 8),Z898,Z898⟩,⟨(R u101 Z1895 101),Z6600,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2872 56),(R Z7451 u98 98),(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3864⟩⟩,⟨⟨⟨Z88,Z4192,Z88,Z88⟩,⟨(R u56 Z1208 56),(R Z5380 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2368,(R (R Z6889 u7 7) u71 71),Z2368,Z2368⟩,⟨Z3158,(R Z7768 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z504 74),Z4488,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,(R (R (R Z7054 u7 7) u71 71) u82 82),Z2541,Z2541⟩,Z3293⟩,⟨⟨Z751,(R Z4735 u8 8),Z751,Z751⟩,⟨(R u94 Z1636 94),(R (R Z6161 u7 7) u71 71),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u37 Z2703 37),(R (R Z7162 u7 7) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3635⟩,⟨⟨(R u91 Z980 91),Z5081,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z6678,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2931 121),(R Z7507 u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z176,Z4260,Z176,Z176⟩,⟨Z1244,(R Z5471 u36 36),Z1244,Z1244⟩,⟨Z2406,(R Z6932 u82 82),Z2406,Z2406⟩,⟨Z3198,(R Z7812 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z582,Z4548,Z582,Z582⟩,⟨(R u94 Z1529 94),Z6006,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2589 u82 82),(R (R Z7078 u7 7) u71 71),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3326⟩,⟨⟨Z784,(R Z4792 u8 8),Z784,Z784⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6366 u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2778 u38 38),(R Z7317 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3696⟩,⟨⟨Z1025,Z5112,Z1025,Z1025⟩,⟨(R u74 Z2162 74),(R (R Z6732 u7 7) u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2949 57),(R Z7559 u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4010 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4072,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1099 21),Z5181,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2236 44),(R Z6821 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7678,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4342,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1371 27),Z5700,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2442 44),Z6976,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3257⟩,⟨⟨Z671,Z4614,Z671,Z671⟩,⟨(R u94 Z1552 94),(R Z6072 u104 104),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2646,(R (R Z7115 u7 7) u71 71),Z2646,Z2646⟩,Z3509⟩,⟨⟨Z823,(R (R Z4866 u8 8) u36 36),Z823,Z823⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6538 u98 98) u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2858,(R Z7424 u98 98),Z2858,Z2858⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z5331,Z1181,Z1181⟩,⟨(R u101 Z2320 101),Z6872,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R Z7755 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z405 u104 104),Z4428,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1394,(R Z5778 u36 36),Z1394,Z1394⟩,⟨Z2471,(R Z7014 u104 104),Z2471,Z2471⟩,Z3274⟩,⟨⟨(R u94 Z711 94),Z4676,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1592 91),(R (R Z6136 u7 7) u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2683,(R (R Z7143 u7 7) u71 71),Z2683,Z2683⟩,Z3574⟩,⟨⟨Z908,Z5029,Z908,Z908⟩,⟨(R u101 Z1899 101),(R Z6624 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2876 56),Z7474,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4216 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1216 56),Z5388,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2377,(R (R Z6895 u7 7) u71 71),Z2377,Z2377⟩,⟨(R Z3181 u30 30),Z7789,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u74 Z509 74),Z4508,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1426 91),Z5851,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2557,(R (R (R Z7060 u7 7) u71 71) u104 104),Z2557,Z2557⟩,Z3300⟩,⟨⟨Z760,(R Z4753 u8 8),Z760,Z760⟩,⟨(R u94 Z1643 94),Z6248,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u101 Z2729 101),(R (R Z7167 u7 7) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3642⟩,⟨⟨Z995,Z5087,Z995,Z995⟩,⟨(R u101 Z1996 101),Z6710,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2936 121),(R (R Z7525 u82 82) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4276 u36 36),Z184,Z184⟩,⟨(R Z1252 u120 120),Z5478,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2418,Z6940,Z2418,Z2418⟩,⟨(R u94 Z3202 94),Z7833,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z596,(R Z4560 u36 36),Z596,Z596⟩,⟨(R u94 Z1534 94),Z6016,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R (R Z7083 u7 7) u71 71) u82 82),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3352⟩,⟨⟨Z796,(R Z4801 u8 8),Z796,Z796⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6390 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2801 u120 120),(R Z7356 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3746⟩,⟨⟨Z1035,Z5135,Z1035,Z1035⟩,⟨(R u44 Z2175 44),(R (R (R Z6738 u7 7) u71 71) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2953 57),(R Z7566 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,Z5190,Z1107,Z1107⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6840 u98 98) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7683,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z296,Z4358,Z296,Z296⟩,⟨(R u91 Z1380 91),Z5737,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2446 44),Z6980,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3262⟩,⟨⟨Z686,Z4628,Z686,Z686⟩,⟨(R u27 Z1559 27),(R (R Z6106 u7 7) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),Z2651,Z2651⟩,Z3519⟩,⟨⟨Z829,(R Z4874 u8 8),Z829,Z829⟩,⟨(R u37 Z1880 37),(R Z6558 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2863 56),Z7430,(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5354,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2342,Z6877,Z2342,Z2342⟩,⟨(R u57 Z3112 57),(R Z7759 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4448,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1398 27),Z5796,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7025,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u74 Z715 74),Z4700,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1606,(R (R Z6148 u7 7) u71 71),Z1606,Z1606⟩,⟨Z2693,(R (R (R Z7148 u7 7) u71 71) u104 104),Z2693,Z2693⟩,Z3613⟩,⟨⟨(R u27 Z954 27),Z5066,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1904 101),Z6660,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2880 56),Z7481,(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4242,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z5405,Z1229,Z1229⟩,⟨Z2381,(R (R Z6899 u7 7) u71 71),Z2381,Z2381⟩,⟨Z3187,(R Z7803 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z531 27),Z4524,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z5872,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2561,(R (R Z7066 u7 7) u71 71),Z2561,Z2561⟩,Z3309⟩,⟨⟨Z773,(R Z4761 u8 8),Z773,Z773⟩,⟨(R u94 Z1647 94),(R Z6310 u98 98),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u101 Z2740 101),(R (R Z7171 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3661⟩,⟨⟨Z1008,Z5093,Z1008,Z1008⟩,⟨(R u121 Z2093 121),Z6719,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),(R (R Z7530 u82 82) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z188,Z4292,Z188,Z188⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5507,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2430,Z6945,Z2430,Z2430⟩,⟨Z3211,Z7839,Z3211,Z3211⟩⟩,⟨⟨Z608,(R Z4572 u36 36),Z608,Z608⟩,⟨(R u94 Z1539 94),Z6026,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2619,(R (R (R Z7089 u7 7) u71 71) u82 82),Z2619,Z2619⟩,Z3373⟩,⟨⟨Z808,(R Z4806 u8 8),Z808,Z808⟩,⟨Z1765,(R Z6454 u98 98),Z1765,Z1765⟩,⟨Z2806,Z7369,Z2806,Z2806⟩,Z3775⟩,⟨⟨Z1040,(R Z5150 u36 36),Z1040,Z1040⟩,⟨(R Z2217 u108 108),(R (R Z6743 u7 7) u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R Z7647 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1135 94),Z5205,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z2291 37),(R Z6846 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,(R Z7739 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z391,Z4372,Z391,Z391⟩,⟨(R u91 Z1384 91),(R Z5754 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2450,(R Z6997 u98 98),Z2450,Z2450⟩,(R u56 Z3266 56)⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4648,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1566 27),(R (R (R Z6114 u7 7) u71 71) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u56 Z2660 56),(R (R (R Z7134 u7 7) u71 71) u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3540⟩,⟨⟨(R u65 Z872 65),(R Z4886 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1891 101),(R Z6568 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2867 56),(R (R Z7445 u98 98) u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4180,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z5375 u36 36),Z1201,Z1201⟩,⟨(R Z2351 u38 38),Z6883,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R Z7764 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4468,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1402 27),Z5809,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),Z7032,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u56 Z3282 56)⟩,⟨⟨Z728,Z4726,Z728,Z728⟩,⟨(R Z1629 u30 30),(R (R Z6157 u7 7) u71 71),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2697,(R (R Z7158 u7 7) u71 71),Z2697,Z2697⟩,Z3619⟩,⟨⟨(R u91 Z971 91),Z5076,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,Z6670,Z1958,Z1958⟩,⟨(R u57 Z2916 57),Z7488,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4250,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1235,(R Z5421 u36 36),Z1235,Z1235⟩,⟨Z2392,(R Z6922 u98 98),Z2392,Z2392⟩,⟨(R u94 Z3194 94),(R Z7807 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u91 Z554 91),Z4536,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1483 94),Z5982,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2567,(R (R Z7073 u7 7) u71 71),Z2567,Z2567⟩,(R Z3315 u120 120)⟩,⟨⟨Z777,(R Z4769 u8 8),Z777,Z777⟩,⟨Z1652,Z6332,Z1652,Z1652⟩,⟨(R u56 Z2764 56),Z7303,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3689⟩,⟨⟨Z1014,Z5099,Z1014,Z1014⟩,⟨Z2122,Z6727,Z2122,Z2122⟩,⟨(R u121 Z2945 121),(R (R Z7543 u82 82) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨Z192,Z4312,Z192,Z192⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5579,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2434,(R (R Z6951 u82 82) u104 104),Z2434,Z2434⟩,⟨Z3236,Z7850,Z3236,Z3236⟩⟩,⟨⟨Z628,(R Z4588 u36 36),Z628,Z628⟩,⟨(R u94 Z1543 94),Z6044,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2626,(R (R (R Z7093 u7 7) u71 71) u82 82),Z2626,Z2626⟩,Z3380⟩,⟨⟨Z813,(R Z4811 u8 8),Z813,Z813⟩,⟨Z1799,Z6472,Z1799,Z1799⟩,⟨(R u56 Z2815 56),(R Z7376 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3783⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5159,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2222,(R (R Z6747 u7 7) u71 71),Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z7654,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4040 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z5172,Z1095,Z1095⟩,⟨(R u44 Z2230 44),(R Z6804 u82 82),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2982 121),Z7674,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4328,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z5677,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2439,(R Z6972 u98 98),Z2439,Z2439⟩,Z3246⟩,⟨⟨Z666,Z4604,Z666,Z666⟩,⟨(R u94 Z1549 94),(R Z6064 u98 98),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2641,(R (R Z7112 u7 7) u71 71),Z2641,Z2641⟩,Z3491⟩,⟨⟨Z820,(R (R Z4861 u8 8) u36 36),Z820,Z820⟩,⟨Z1854,Z6486,Z1854,Z1854⟩,⟨(R Z2855 u120 120),(R (R Z7403 u82 82) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4128,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R u101 Z2313 101),Z6869,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,(R (R Z7745 u98 98) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4412,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1390 91),(R Z5774 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2455,Z7008,Z2455,Z2455⟩,Z3271⟩,⟨⟨(R u74 Z708 74),Z4668,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1586 91),(R (R (R Z6130 u7 7) u71 71) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2677,(R (R Z7140 u7 7) u71 71),Z2677,Z2677⟩,Z3568⟩,⟨⟨Z901,Z5021,Z901,Z901⟩,⟨(R u101 Z1896 101),(R Z6606 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2873 56),(R Z7452 u98 98),(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4194,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 Z1210 56),Z5383,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2371,(R (R (R Z6891 u7 7) u71 71) u98 98),Z2371,Z2371⟩,⟨Z3172,(R Z7771 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u74 Z506 74),Z4492,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1423 91),Z5829,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2552,(R (R Z7056 u7 7) u71 71),Z2552,Z2552⟩,Z3294⟩,⟨⟨Z753,(R (R Z4741 u8 8) u36 36),Z753,Z753⟩,⟨Z1640,(R (R Z6162 u7 7) u71 71),Z1640,Z1640⟩,⟨(R u37 Z2708 37),(R (R Z7163 u7 7) u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3637⟩,⟨⟨(R u91 Z982 91),Z5083,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z6682,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2932 121),(R Z7509 u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨Z178,Z4264,Z178,Z178⟩,⟨(R Z1249 u120 120),Z5474,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2409,Z6934,Z2409,Z2409⟩,⟨(R u94 Z3199 94),(R Z7813 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u44 Z583 44),Z4550,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u94 Z1530 94),Z6010,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7079 u7 7) u71 71),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3339⟩,⟨⟨Z787,(R Z4796 u8 8),Z787,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6370 u82 82) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2788,(R Z7335 u104 104),Z2788,Z2788⟩,Z3726⟩,⟨⟨Z1032,Z5113,Z1032,Z1032⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6733 u7 7) u71 71),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z7560 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4012 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4076,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1101 21),Z5184,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2239 44),Z6823,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7679,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z287,Z4344,Z287,Z287⟩,⟨(R u27 Z1377 27),Z5705,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2443,Z6977,Z2443,Z2443⟩,Z3258⟩,⟨⟨Z673,Z4616,Z673,Z673⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨Z2647,(R (R Z7116 u7 7) u71 71),Z2647,Z2647⟩,Z3510⟩,⟨⟨Z824,(R Z4869 u8 8),Z824,Z824⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6550 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2860 56),(R Z7426 u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1183,Z5338,Z1183,Z1183⟩,⟨(R u101 Z2322 101),Z6873,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R Z7756 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z406,(R Z4432 u36 36),Z406,Z406⟩,⟨(R u27 Z1395 27),(R Z5780 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2477,(R Z7015 u104 104),Z2477,Z2477⟩,(R u56 Z3275 56)⟩,⟨⟨Z712,Z4684,Z712,Z712⟩,⟨(R u91 Z1596 91),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2687,(R (R Z7144 u7 7) u71 71),Z2687,Z2687⟩,Z3589⟩,⟨⟨Z936,Z5033,Z936,Z936⟩,⟨(R u101 Z1901 101),(R Z6626 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2877 56),Z7475,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4226,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1219 56),Z5389,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2378,(R (R Z6896 u7 7) u71 71),Z2378,Z2378⟩,⟨(R Z3182 u30 30),Z7792,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u74 Z510 74),Z4512,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1427 91),Z5852,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2558,(R (R Z7062 u7 7) u71 71),Z2558,Z2558⟩,Z3302⟩,⟨⟨Z763,(R Z4755 u8 8),Z763,Z763⟩,⟨(R u94 Z1644 94),(R Z6262 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u101 Z2732 101),(R (R Z7168 u7 7) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3644⟩,⟨⟨Z1001,Z5088,Z1001,Z1001⟩,⟨(R u101 Z1998 101),Z6712,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2937 121),(R (R Z7526 u82 82) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨Z185,Z4280,Z185,Z185⟩,⟨(R Z1253 u120 120),Z5479,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2427,Z6942,Z2427,Z2427⟩,⟨(R u94 Z3203 94),Z7834,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4563 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u94 Z1535 94),Z6018,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2594,(R (R (R (R Z7085 u7 7) u71 71) u82 82) u98 98),Z2594,Z2594⟩,Z3353⟩,⟨⟨(R Z799 u8 8),(R (R Z4803 u8 8) u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6394 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2802 u120 120),(R Z7358 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3750⟩,⟨⟨(R Z1036 u82 82),Z5136,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2207,(R (R Z6739 u7 7) u71 71),Z2207,Z2207⟩,⟨(R u57 Z2954 57),(R Z7643 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5191,Z1108,Z1108⟩,⟨Z2276,(R Z6842 u98 98),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7733 u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z297,Z4360,Z297,Z297⟩,⟨(R u91 Z1381 91),Z5750,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2447 44),Z6981,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3263⟩,⟨⟨(R u74 Z698 74),Z4632,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1560 27),(R (R Z6110 u7 7) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2652 56),(R (R (R Z7131 u7 7) u71 71) u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3521⟩,⟨⟨Z830,(R Z4875 u8 8),Z830,Z830⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6562 u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2864 56),Z7431,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4162,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5361,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2345,Z6878,Z2345,Z2345⟩,⟨(R u57 Z3118 57),(R Z7760 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4452,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),Z5799,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7026,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4704,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨Z1615,(R (R Z6150 u7 7) u71 71),Z1615,Z1615⟩,⟨(R Z2694 u120 120),(R (R (R Z7149 u7 7) u71 71) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3614⟩,⟨⟨(R u91 Z964 91),Z5072,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1939 101),Z6661,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2881 56),Z7483,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4244,Z141,Z141⟩,⟨Z1230,Z5409,Z1230,Z1230⟩,⟨Z2382,(R (R Z6900 u7 7) u71 71),Z2382,Z2382⟩,⟨(R u94 Z3188 94),(R Z7804 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u91 Z541 91),Z4526,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R (R Z5958 u7 7) u71 71),Z1447,Z1447⟩,⟨Z2562,(R (R (R Z7068 u7 7) u71 71) u82 82),Z2562,Z2562⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z774 u71 71),(R Z4762 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u94 Z1648 94),(R Z6318 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2753,(R (R Z7172 u7 7) u71 71),Z2753,Z2753⟩,Z3663⟩,⟨⟨Z1011,Z5095,Z1011,Z1011⟩,⟨Z2112,(R Z6723 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2942 121),(R Z7538 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z189,Z4296,Z189,Z189⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5508,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2431,(R Z6947 u82 82),Z2431,Z2431⟩,⟨Z3219,Z7843,Z3219,Z3219⟩⟩,⟨⟨(R Z616 u108 108),(R Z4580 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1540 94),Z6028,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2621,(R (R (R Z7090 u7 7) u71 71) u82 82),Z2621,Z2621⟩,Z3375⟩,⟨⟨Z809,(R Z4807 u8 8),Z809,Z809⟩,⟨(R Z1786 u36 36),(R Z6456 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2808 56),(R Z7371 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3776⟩,⟨⟨(R Z1041 u82 82),(R Z5151 u36 36),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z2219 u108 108),(R (R Z6744 u7 7) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7648 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4030 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1136 94),Z5233,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z2304 101),(R Z6847 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3089,(R Z7740 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z393,Z4380,Z393,Z393⟩,⟨(R u91 Z1385 91),(R Z5755 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2451,(R Z6998 u98 98),Z2451,Z2451⟩,Z3267⟩,⟨⟨(R u74 Z704 74),Z4652,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1571 27),(R (R (R Z6115 u7 7) u71 71) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2662,(R (R (R Z7135 u7 7) u71 71) u98 98),Z2662,Z2662⟩,Z3550⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4887 u8 8),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1892 101),Z6582,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2868 56),(R Z7447 u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4182,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1202,(R Z5376 u36 36),Z1202,Z1202⟩,⟨(R Z2353 u38 38),(R (R Z6885 u7 7) u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7765 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4476 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),Z5814,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2523 121),Z7033,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩,⟨⟨Z731,Z4728,Z731,Z731⟩,⟨Z1631,(R (R Z6158 u7 7) u71 71),Z1631,Z1631⟩,⟨(R Z2698 u120 120),(R (R Z7159 u7 7) u71 71),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3620⟩,⟨⟨(R u91 Z973 91),Z5077,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1959 37),Z6674,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2923 57),(R (R Z7502 u82 82) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4254,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1238,Z5445,Z1238,Z1238⟩,⟨Z2401,(R Z6924 u104 104),Z2401,Z2401⟩,⟨Z3195,(R Z7809 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z557 91),Z4542,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),(R Z5990 u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2568,(R (R (R Z7074 u7 7) u71 71) u104 104),Z2568,Z2568⟩,(R Z3316 u120 120)⟩,⟨⟨Z780,(R Z4781 u8 8),Z780,Z780⟩,⟨Z1657,(R Z6354 u82 82),Z1657,Z1657⟩,⟨(R u56 Z2766 56),Z7304,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3690⟩,⟨⟨Z1015,Z5100,Z1015,Z1015⟩,⟨(R u44 Z2128 44),Z6728,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2946,(R (R Z7545 u82 82) u104 104),Z2946,Z2946⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z193,Z4314,Z193,Z193⟩,⟨Z1307,Z5584,Z1307,Z1307⟩,⟨Z2435,(R Z6953 u82 82),Z2435,Z2435⟩,⟨Z3239,Z7852,Z3239,Z3239⟩⟩,⟨⟨Z634,Z4592,Z634,Z634⟩,⟨(R u94 Z1544 94),(R Z6046 u82 82),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2627,(R (R (R Z7094 u7 7) u71 71) u82 82),Z2627,Z2627⟩,Z3441⟩,⟨⟨Z814,(R Z4812 u8 8),Z814,Z814⟩,⟨Z1812,Z6474,Z1812,Z1812⟩,⟨Z2824,Z7384,Z2824,Z2824⟩,Z3784⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5162,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2224 44),Z6777,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2978 121),(R Z7661 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4042 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4060,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1096 21),Z5176,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2233 44),(R Z6805 u82 82),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7675,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4332 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1364 27),Z5678,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2440 44),Z6973,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3247⟩,⟨⟨Z669,Z4610,Z669,Z669⟩,⟨(R u94 Z1550 94),Z6066,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2642,(R (R Z7113 u7 7) u71 71),Z2642,Z2642⟩,Z3495⟩,⟨⟨Z821,(R (R Z4862 u8 8) u36 36),Z821,Z821⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6490,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2856 u120 120),(R Z7405 u82 82),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),(R Z5317 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2316 101),Z6870,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),(R (R Z7746 u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4416,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1391 91),(R Z5776 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2464,(R Z7010 u104 104),Z2464,Z2464⟩,(R u56 Z3272 56)⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z4670,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u91 Z1590 91),(R (R (R Z6132 u7 7) u71 71) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2681,(R (R Z7141 u7 7) u71 71),Z2681,Z2681⟩,Z3570⟩,⟨⟨Z904,Z5022,Z904,Z904⟩,⟨(R u101 Z1897 101),(R Z6616 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2874 56),(R Z7462 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4204,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,Z5385,Z1212,Z1212⟩,⟨Z2374,(R (R Z6892 u7 7) u71 71),Z2374,Z2374⟩,⟨Z3179,(R Z7774 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z507 74),Z4496,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1424 91),Z5837,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2553,(R (R (R Z7058 u7 7) u71 71) u98 98),Z2553,Z2553⟩,Z3296⟩,⟨⟨Z754,(R Z4744 u8 8),Z754,Z754⟩,⟨Z1641,(R (R Z6166 u7 7) u71 71),Z1641,Z1641⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7164 u7 7) u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3639⟩,⟨⟨Z985,Z5085,Z985,Z985⟩,⟨(R u37 Z1972 37),Z6698,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),(R Z7510 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z181,Z4268,Z181,Z181⟩,⟨(R Z1250 u120 120),Z5475,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2414,(R Z6936 u98 98),Z2414,Z2414⟩,⟨(R u94 Z3200 94),(R Z7814 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u74 Z592 74),Z4552,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u94 Z1531 94),Z6012,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7080 u7 7) u71 71),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3341⟩,⟨⟨Z789,(R Z4799 u8 8),Z789,Z789⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6378 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2797,Z7337,Z2797,Z2797⟩,Z3727⟩,⟨⟨Z1033,(R Z5128 u36 36),Z1033,Z1033⟩,⟨Z2170,(R (R (R Z6734 u7 7) u71 71) u82 82),Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z7561 u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4014 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1102 21),Z5185,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2242 44),Z6824,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7680,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z294,Z4348,Z294,Z294⟩,⟨(R u91 Z1378 91),Z5707,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2444,Z6978,Z2444,Z2444⟩,Z3259⟩,⟨⟨Z675,Z4620,Z675,Z675⟩,⟨(R u27 Z1554 27),Z6088,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2648 56),(R (R Z7117 u7 7) u71 71),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3512⟩,⟨⟨Z826,(R Z4870 u8 8),Z826,Z826⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6554 u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2861 56),Z7428,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3830⟩⟩,⟨⟨⟨Z35,Z4154,Z35,Z35⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z5342 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2329,Z6874,Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z7757 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4440,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1396 27),Z5789,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7023,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3276⟩,⟨⟨(R u94 Z713 94),Z4688,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1597 91),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2688,(R (R (R Z7146 u7 7) u71 71) u104 104),Z2688,Z2688⟩,Z3591⟩,⟨⟨(R u27 Z941 27),Z5039,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),(R Z6628 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2878 56),Z7476,(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4228,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1222 u8 8),Z5401,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2379,(R (R Z6897 u7 7) u71 71),Z2379,Z2379⟩,⟨(R Z3184 u30 30),Z7794,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4516 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1428 91),Z5854,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2559,(R (R Z7064 u7 7) u71 71),Z2559,Z2559⟩,Z3303⟩,⟨⟨(R Z771 u71 71),(R (R Z4758 u8 8) u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1645 94),Z6286,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u101 Z2734 101),(R (R Z7169 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3645⟩,⟨⟨Z1002,Z5090,Z1002,Z1002⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6713 u7 7) u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7528 u82 82) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z186,Z4284,Z186,Z186⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5480,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2428,Z6943,Z2428,Z2428⟩,⟨(R u94 Z3204 94),Z7836,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4564 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u94 Z1537 94),Z6022,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2600,(R (R (R Z7086 u7 7) u71 71) u82 82),Z2600,Z2600⟩,Z3359⟩,⟨⟨(R Z801 u8 8),(R Z4804 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6398 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2803 u120 120),(R Z7359 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3752⟩,⟨⟨(R Z1037 u82 82),Z5137,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2211,(R (R (R Z6740 u7 7) u71 71) u104 104),Z2211,Z2211⟩,⟨(R u57 Z2955 57),(R (R Z7644 u98 98) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,Z5192,Z1111,Z1111⟩,⟨(R u37 Z2278 37),(R Z6844 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,(R Z7735 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z298,Z4364,Z298,Z298⟩,⟨(R u91 Z1382 91),Z5751,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2448 44),(R Z6992 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3264⟩,⟨⟨(R u94 Z700 94),Z4640,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1564 27),(R (R Z6112 u7 7) u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u56 Z2654 56),(R (R (R Z7132 u7 7) u71 71) u98 98),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3524⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4876 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1889 101),(R Z6564 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2865 56),Z7432,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u71 71),(R Z5373 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2348,Z6880,Z2348,Z2348⟩,⟨(R u121 Z3132 121),(R Z7761 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4460,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),Z5805,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),Z7028,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3280⟩,⟨⟨(R u94 Z717 94),Z4708,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1626,(R (R Z6154 u7 7) u71 71),Z1626,Z1626⟩,⟨(R Z2695 u120 120),(R (R (R Z7150 u7 7) u71 71) u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3615⟩,⟨⟨(R u91 Z967 91),Z5073,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1940 101),Z6662,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2884 56),Z7485,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4246,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1232,Z5410,Z1232,Z1232⟩,⟨Z2388,(R Z6918 u82 82),Z2388,Z2388⟩,⟨Z3192,(R Z7805 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z544 91),Z4528,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1470 u30 30),(R Z5974 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2563,(R (R Z7070 u7 7) u71 71),Z2563,Z2563⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z775 u71 71),(R Z4765 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1650,(R Z6319 u104 104),Z1650,Z1650⟩,⟨(R u56 Z2754 56),(R Z7293 u82 82),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3665⟩,⟨⟨Z1012,Z5096,Z1012,Z1012⟩,⟨Z2117,Z6725,Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z7540 u82 82) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨Z190,Z4304,Z190,Z190⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5530,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2432,(R (R Z6949 u82 82) u98 98),Z2432,Z2432⟩,⟨Z3233,Z7845,Z3233,Z3233⟩⟩,⟨⟨Z618,(R Z4582 u36 36),Z618,Z618⟩,⟨(R u94 Z1541 94),(R (R Z6030 u7 7) u71 71),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2623,(R (R (R Z7091 u7 7) u71 71) u82 82),Z2623,Z2623⟩,Z3376⟩,⟨⟨Z811,(R Z4808 u8 8),Z811,Z811⟩,⟨(R Z1787 u36 36),Z6458,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2811 56),(R Z7373 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3778⟩,⟨⟨(R u21 Z1044 21),(R Z5154 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2220 u108 108),(R (R Z6745 u7 7) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7649 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z5282,Z1137,Z1137⟩,⟨(R u101 Z2307 101),(R Z6857 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,(R (R Z7742 u98 98) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z396,(R Z4384 u36 36),Z396,Z396⟩,⟨(R u91 Z1387 91),(R Z5759 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2452 44),(R Z6999 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3268⟩,⟨⟨(R u94 Z705 94),Z4662,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1572 27),(R (R (R Z6116 u7 7) u71 71) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u56 Z2665 56),(R (R (R Z7136 u7 7) u71 71) u98 98),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3563⟩,⟨⟨Z894,(R Z4891 u8 8),Z894,Z894⟩,⟨(R u101 Z1893 101),Z6586,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2869 56),(R Z7449 u98 98),(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4184,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u56 Z1205 56),(R Z5377 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2356,(R (R Z6886 u7 7) u71 71),Z2356,Z2356⟩,⟨(R u121 Z3144 121),(R Z7766 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4484,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1404 27),Z5815,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),Z7035,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3284 56)⟩,⟨⟨Z737,Z4730,Z737,Z737⟩,⟨(R u94 Z1634 94),(R (R Z6159 u7 7) u71 71),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2699 u120 120),(R (R Z7160 u7 7) u71 71),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3632⟩,⟨⟨(R u91 Z977 91),(R Z5078 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),Z6676,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),(R (R Z7504 u82 82) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3886⟩⟩,⟨⟨⟨Z172,Z4256,Z172,Z172⟩,⟨Z1239,Z5452,Z1239,Z1239⟩,⟨Z2403,Z6928,Z2403,Z2403⟩,⟨Z3196,(R Z7810 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z560,Z4544,Z560,Z560⟩,⟨(R u94 Z1527 94),(R Z5992 u98 98),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2578,(R (R Z7076 u7 7) u71 71),Z2578,Z2578⟩,Z3317⟩,⟨⟨Z781,(R Z4784 u8 8),Z781,Z781⟩,⟨Z1659,(R (R Z6362 u82 82) u98 98),Z1659,Z1659⟩,⟨(R u56 Z2768 56),(R Z7308 u82 82),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3691⟩,⟨⟨Z1021,Z5101,Z1021,Z1021⟩,⟨(R u44 Z2131 44),Z6729,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2947 57),(R Z7554 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4316,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5586,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u44 Z2436 44),(R Z6955 u82 82),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3240⟩,⟨⟨Z637,Z4594,Z637,Z637⟩,⟨(R u94 Z1545 94),(R Z6048 u82 82),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2630,(R (R (R Z7108 u7 7) u71 71) u98 98),Z2630,Z2630⟩,Z3470⟩,⟨⟨Z817,(R Z4820 u8 8),Z817,Z817⟩,⟨Z1813,Z6478,Z1813,Z1813⟩,⟨Z2850,Z7385,Z2850,Z2850⟩,Z3786⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5163,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2226 44),(R Z6794 u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2979 121),(R Z7663 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4044 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1098 21),Z5177,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 Z2235 44),(R Z6819 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7676,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4334,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1368 27),Z5679,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2441 44),(R Z6974 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3251⟩,⟨⟨Z670,Z4612,Z670,Z670⟩,⟨(R u94 Z1551 94),(R Z6070 u104 104),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2644,(R (R Z7114 u7 7) u71 71),Z2644,Z2644⟩,Z3508⟩,⟨⟨Z822,(R (R Z4865 u8 8) u36 36),Z822,Z822⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6534 u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2857 u120 120),(R Z7408 u82 82),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1173 u7 7),Z5318,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z2317 101),Z6871,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),(R (R Z7747 u98 98) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4420,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1393 91),(R Z5777 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2465,(R Z7012 u104 104),Z2465,Z2465⟩,(R u56 Z3273 56)⟩,⟨⟨(R u74 Z710 74),Z4672,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1591 91),(R (R Z6134 u7 7) u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2682,(R (R Z7142 u7 7) u71 71),Z2682,Z2682⟩,Z3572⟩,⟨⟨Z906,Z5026,Z906,Z906⟩,⟨(R u101 Z1898 101),(R Z6618 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2875 56),(R Z7464 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4210,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1214 56),Z5387,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2376,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2376,Z2376⟩,⟨(R Z3180 u30 30),Z7784,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u74 Z508 74),Z4504,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1425 91),Z5841,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2554,(R (R Z7059 u7 7) u71 71),Z2554,Z2554⟩,Z3297⟩,⟨⟨Z757,(R Z4752 u8 8),Z757,Z757⟩,⟨Z1642,(R (R Z6168 u7 7) u71 71),Z1642,Z1642⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7165 u7 7) u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3641⟩,⟨⟨Z989,Z5086,Z989,Z989⟩,⟨(R u101 Z1995 101),Z6700,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),(R (R Z7522 u82 82) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z182,Z4272,Z182,Z182⟩,⟨(R Z1251 u120 120),Z5476,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2415,(R Z6938 u104 104),Z2415,Z2415⟩,⟨Z3201,(R Z7816 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z593 74),(R Z4556 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u94 Z1533 94),Z6014,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7081 u7 7) u71 71),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3351⟩,⟨⟨Z793,(R Z4800 u8 8),Z793,Z793⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6386 u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2800 u120 120),Z7341,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3743⟩,⟨⟨Z1034,Z5129,Z1034,Z1034⟩,⟨(R u44 Z2172 44),(R (R Z6736 u7 7) u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2952 57),(R Z7565 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1105 21),Z5186,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6825,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7682,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z295,Z4352,Z295,Z295⟩,⟨(R u91 Z1379 91),Z5735,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2445,Z6979,Z2445,Z2445⟩,Z3260⟩,⟨⟨Z680,Z4624,Z680,Z680⟩,⟨(R u27 Z1558 27),Z6092,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2649,(R (R (R Z7128 u7 7) u71 71) u98 98),Z2649,Z2649⟩,Z3517⟩,⟨⟨Z827,(R Z4871 u8 8),Z827,Z827⟩,⟨(R u37 Z1879 37),(R Z6556 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2862 56),Z7429,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4156,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u85 85),(R Z5353 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2341,Z6876,Z2341,Z2341⟩,⟨(R u57 Z3110 57),(R Z7758 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4444,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1397 27),Z5793,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7024,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3277⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4692,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u91 Z1598 91),(R (R Z6146 u7 7) u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2689,(R (R (R Z7147 u7 7) u71 71) u104 104),Z2689,Z2689⟩,Z3596⟩,⟨⟨(R u27 Z945 27),Z5065,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),Z6658,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2879 56),Z7480,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1228,Z5403,Z1228,Z1228⟩,⟨Z2380,(R (R Z6898 u7 7) u71 71),Z2380,Z2380⟩,⟨Z3186,Z7795,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z522 27),Z4520,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5866,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2560,(R (R Z7065 u7 7) u71 71),Z2560,Z2560⟩,Z3306⟩,⟨⟨(R Z772 u71 71),(R Z4759 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u94 Z1646 94),(R Z6294 u82 82),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u101 Z2738 101),(R (R Z7170 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3651⟩,⟨⟨Z1005,(R Z5092 u36 36),Z1005,Z1005⟩,⟨(R u57 Z2067 57),(R Z6717 u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),(R (R Z7529 u82 82) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨Z187,Z4288,Z187,Z187⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5492,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2429,Z6944,Z2429,Z2429⟩,⟨Z3205,Z7837,Z3205,Z3205⟩⟩,⟨⟨(R u74 Z605 74),(R Z4568 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1538 94),Z6024,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2616,(R (R (R (R Z7087 u7 7) u71 71) u82 82) u104 104),Z2616,Z2616⟩,Z3372⟩,⟨⟨(R Z803 u8 8),(R Z4805 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1737 u38 38),(R Z6400 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2805 u120 120),Z7365,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3756⟩,⟨⟨(R Z1038 u82 82),(R Z5148 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2214,(R (R Z6742 u7 7) u71 71),Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R Z7646 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R Z5198 u36 36),Z1114,Z1114⟩,⟨(R u37 Z2285 37),(R Z6845 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u44 Z3069 44),(R Z7738 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z390,Z4368,Z390,Z390⟩,⟨(R u91 Z1383 91),Z5752,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2449,(R Z6995 u98 98),Z2449,Z2449⟩,Z3265⟩,⟨⟨(R u74 Z702 74),Z4644,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1565 27),(R (R (R Z6113 u7 7) u71 71) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2658 56),(R (R (R Z7133 u7 7) u71 71) u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3525⟩,⟨⟨(R u1 Z840 1),(R Z4883 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 Z1890 101),(R Z6566 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2866 56),(R Z7444 u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4178,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5374 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2350 u38 38),Z6882,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R Z7763 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4464,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1401 27),Z5808,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2493 57),Z7031,(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u56 Z3281 56)⟩,⟨⟨Z724,Z4724,Z724,Z724⟩,⟨(R Z1628 u30 30),(R (R Z6156 u7 7) u71 71),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2696 u120 120),(R (R (R Z7151 u7 7) u71 71) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3616⟩,⟨⟨(R u91 Z970 91),Z5074,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1941 101),Z6666,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2915 57),Z7487,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4248,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1233,Z5416,Z1233,Z1233⟩,⟨Z2389,Z6920,Z2389,Z2389⟩,⟨(R u94 Z3193 94),(R Z7806 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1476 94),(R Z5976 u82 82),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2564,(R (R (R Z7072 u7 7) u71 71) u98 98),Z2564,Z2564⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z776 u71 71),(R Z4766 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1651,(R Z6320 u104 104),Z1651,Z1651⟩,⟨Z2758,Z7295,Z2758,Z2758⟩,Z3670⟩,⟨⟨Z1013,Z5097,Z1013,Z1013⟩,⟨(R u44 Z2119 44),Z6726,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2944 121),(R (R Z7541 u82 82) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z191,Z4308,Z191,Z191⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5556,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2433,(R Z6950 u82 82),Z2433,Z2433⟩,⟨Z3234,Z7849,Z3234,Z3234⟩⟩,⟨⟨Z621,(R Z4584 u36 36),Z621,Z621⟩,⟨(R u94 Z1542 94),(R (R Z6032 u7 7) u71 71),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2624,(R (R (R Z7092 u7 7) u71 71) u82 82),Z2624,Z2624⟩,Z3378⟩,⟨⟨Z812,(R Z4810 u8 8),Z812,Z812⟩,⟨(R Z1788 u36 36),Z6470,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2813 56),(R Z7375 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3780⟩,⟨⟨(R u21 Z1051 21),(R Z5155 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2221 u108 108),(R (R Z6746 u7 7) u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7650 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4038 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1141 94),Z5283,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z2310 101),(R Z6859 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,(R (R Z7743 u98 98) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z400 u71 71),Z4400,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u91 Z1388 91),(R Z5761 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2453 44),(R Z7000 u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u56 Z3269 56)⟩,⟨⟨Z706,Z4664,Z706,Z706⟩,⟨(R u91 Z1584 91),(R (R Z6122 u7 7) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2675,(R (R (R Z7137 u7 7) u71 71) u104 104),Z2675,Z2675⟩,Z3564⟩,⟨⟨Z896,(R Z4896 u8 8),Z896,Z896⟩,⟨(R u101 Z1894 101),Z6598,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2871 56),(R Z7450 u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4188,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1206,(R Z5379 u36 36),Z1206,Z1206⟩,⟨Z2367,(R (R (R Z6887 u7 7) u71 71) u82 82),Z2367,Z2367⟩,⟨Z3155,(R Z7767 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z501 74),Z4486,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1421 91),Z5816,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,(R (R Z7053 u7 7) u71 71),Z2537,Z2537⟩,Z3291⟩,⟨⟨Z740,Z4732,Z740,Z740⟩,⟨(R u94 Z1635 94),(R (R Z6160 u7 7) u71 71),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2700,(R (R Z7161 u7 7) u71 71),Z2700,Z2700⟩,Z3633⟩,⟨⟨(R u91 Z979 91),Z5079,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1961 37),Z6677,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),(R Z7506 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z175,Z4258,Z175,Z175⟩,⟨Z1241,(R Z5467 u36 36),Z1241,Z1241⟩,⟨Z2404,Z6929,Z2404,Z2404⟩,⟨(R u94 Z3197 94),(R Z7811 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z565,Z4546,Z565,Z565⟩,⟨(R u94 Z1528 94),Z5994,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2588 u98 98),(R (R Z7077 u7 7) u71 71),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3322⟩,⟨⟨Z783,(R (R Z4789 u8 8) u36 36),Z783,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6364 u82 82) u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,(R (R Z7312 u82 82) u104 104),Z2771,Z2771⟩,Z3694⟩,⟨⟨Z1022,Z5104,Z1022,Z1022⟩,⟨(R u74 Z2150 74),Z6730,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2948 57),(R Z7556 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4320,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1331 u10 10),(R Z5663 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2437,(R Z6956 u82 82),Z2437,Z2437⟩,Z3241⟩,⟨⟨(R Z640 u5 5),Z4596,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1546 94),Z6054,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2632,(R (R Z7109 u7 7) u71 71),Z2632,Z2632⟩,Z3475⟩,⟨⟨Z818,(R Z4824 u8 8),Z818,Z818⟩,⟨Z1814,Z6480,Z1814,Z1814⟩,⟨(R Z2853 u120 120),Z7392,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3787⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5165,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2227 44),(R (R Z6798 u82 82) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2980 121),(R Z7665 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4046 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27323 ok27323)
