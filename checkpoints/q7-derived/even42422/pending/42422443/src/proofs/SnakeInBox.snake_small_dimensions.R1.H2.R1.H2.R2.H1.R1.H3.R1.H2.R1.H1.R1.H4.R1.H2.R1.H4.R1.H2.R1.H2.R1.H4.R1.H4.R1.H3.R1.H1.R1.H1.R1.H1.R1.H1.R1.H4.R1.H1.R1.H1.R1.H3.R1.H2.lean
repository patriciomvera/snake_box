import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s12588 : Store4 := (node (node (node (node (node (lf 57349) (lf 1745106) (lf 3309953) (lf 96764271394842)) (node (lf 14429642899) (lf 131407277777123) (lf 7986708512) (lf 11811913776)) (node (lf 128105521225897) (lf 8523849851) (lf 792708307382304776) (lf 1044957166320730204)) (node (lf 9076653869361316282518) (lf 3178821) (lf 130851414065166) (lf 9076653869361316282518))) (node (node (lf 1105927) (lf 68725987057755) (lf 16107700288) (lf 7248511002)) (node (lf 18144022454295) (lf 7315742819) (lf 16576643152) (lf 655428)) (node (lf 3288719375) (lf 14167680482238421270592) (lf 999873890375925768) (lf 3288719375)) (node (lf 12953575599) (lf 3260753) (lf 5368971284) (lf 12953575599))) (node (node (lf 13356032135) (lf 53332690051105) (lf 74774776905736) (lf 13288128544)) (node (lf 811043) (lf 131957436235950) (lf 78074452492296) (lf 122053039210564)) (node (lf 1369121227842879528) (lf 3227925) (lf 1071934784021889038) (lf 1369121227842879528)) (node (lf 1459221259480481796) (lf 3375461) (lf 130849266237460) (lf 1459221259480481796))) (node (node (lf 11678113926) (lf 57731139264581) (lf 417812) (lf 122053039210528)) (node (lf 26940786663433) (lf 8121131061) (lf 74772964917256) (lf 17180917840)) (node (lf 1466515) (lf 3506473) (lf 8560081961807954444302) (lf 1466515)) (node (lf 181426532859970) (lf 3342703) (lf 15972810772) (lf 181426532859970)))) (node (node (node (lf 286727) (lf 122609976631495) (lf 1966147) (lf 6174572570)) (node (lf 18143619751945) (lf 9076843046387410583718) (lf 12013928496) (lf 999895880608481328)) (node (lf 3154485283) (lf 17114816699) (lf 74772965261320) (lf 127550597431388)) (node (lf 3825541145) (lf 3293509) (lf 1071934784022478862) (lf 3825541145))) (node (node (lf 1543626759) (lf 1567320846489067604) (lf 16107962464) (lf 96762392346656)) (node (lf 52229017165839) (lf 68726792478821) (lf 127550328897587) (lf 7248412740)) (node (lf 3154436111) (lf 3326211) (lf 1152996279988224008) (lf 3154436111)) (node (lf 12819226783) (lf 3490133) (lf 7248019476) (lf 12819226783))) (node (node (lf 9740061028098481635332) (lf 53332555735073) (lf 98415418245128) (lf 7248412704)) (node (lf 15302197410) (lf 141303419363561) (lf 8781289765007005958152) (lf 13288210502)) (node (lf 1080969475564880040) (lf 3490073) (lf 999877188910268430) (lf 1080969475564880040)) (node (lf 1468220762288046086) (lf 3424615) (lf 1071965570347876372) (lf 1468220762288046086))) (node (node (lf 46730922074131) (lf 64328745918533) (lf 12013371412) (lf 140746079174688)) (node (lf 10920940896786378440712) (lf 7852564533) (lf 74771354353672) (lf 130849266434128)) (node (lf 16443187381) (lf 3326251) (lf 78071500144654) (lf 16443187381)) (node (lf 22549364817) (lf 3424627) (lf 7248510996) (lf 22549364817)))) (node (node (node (lf 548899) (lf 6241869907) (lf 13423018008) (lf 140746078847002)) (node (lf 10268885128) (lf 66527500738601) (lf 6174572595) (lf 8560289146082511536176)) (node (lf 1342130966160048162) (lf 14020102025499227619420) (lf 891787499184635912) (lf 1342130966160048162)) (node (lf 12416524441) (lf 3162443) (lf 96760244682772) (lf 12416524441))) (node (node (lf 9597689991) (lf 12913288357932669026390) (lf 109961363685400) (lf 108856349327392)) (node (lf 122056462221454) (lf 1639378441399517228) (lf 130849870561372) (lf 15570108484)) (node (lf 131403519221927) (lf 3211529) (lf 1071931485487726600) (lf 131403519221927)) (node (lf 141300197744817) (lf 3490135) (lf 11811553300) (lf 141300197744817))) (node (node (lf 109961364447366) (lf 2097377) (lf 12013649934) (lf 884768)) (node (lf 6912598055) (lf 132507124957360) (lf 74772159561736) (lf 13288439878)) (node (lf 131954281685160) (lf 3277083) (lf 9529720846) (lf 131954281685160)) (node (lf 1035945575462789254) (lf 3309929) (lf 127550328799252) (lf 1035945575462789254))) (node (node (lf 10182981059645284720644) (lf 16443580645) (lf 108863664209946) (lf 999895880608284720)) (node (lf 128104984289447) (lf 974951) (lf 74772964966408) (lf 15570108508)) (node (lf 1515687) (lf 3391797) (lf 1071934784022282254) (lf 1515687)) (node (lf 6107619411) (lf 3408249) (lf 4563664922) (lf 6107619411)))) (node (node (node (lf 10872832134) (lf 8255168603) (lf 15033172012) (lf 127550328799258)) (node (lf 1270046982769172498) (lf 136904835899561) (lf 135802974339142) (lf 999907975236206660)) (node (lf 7315267629) (lf 141304358887647) (lf 74774039101448) (lf 7315267629)) (node (lf 1581237) (lf 3342667) (lf 6174228500) (lf 1581237))) (node (node (lf 10134610055) (lf 139652943757470) (lf 16107765804) (lf 127550328700960)) (node (lf 1297089471455674392) (lf 1648386740300103726) (lf 639585915622244360) (lf 122052099670084)) (node (lf 131403384938639) (lf 3211535) (lf 78071499751438) (lf 131403384938639)) (node (lf 565315) (lf 3342685) (lf 557076) (lf 565315))) (node (node (lf 148436083138566) (lf 15504007331) (lf 4563820564) (lf 7248511008)) (node (lf 11745419399) (lf 2007219) (lf 1071931485487005704) (lf 14898937936)) (node (lf 417811) (lf 3326241) (lf 792711604306575374) (lf 417811)) (node (lf 13490503816) (lf 3309933) (lf 753684) (lf 13490503816))) (node (node (lf 10268893331) (lf 61029808136231) (lf 135805658841114) (lf 108863462883376)) (node (lf 15637815465) (lf 2023639) (lf 1071931485487104008) (lf 127558247841886)) (node (lf 1466519) (lf 3522871) (lf 9530114062) (lf 1466519)) (node (lf 64327672045637) (lf 3375485) (lf 127550328406042) (lf 64327672045637))))) (node (node (node (node (lf 155653) (lf 1999061) (lf 10201096216) (lf 108856349327386)) (node (lf 14429708439) (lf 131407277777095) (lf 16576643104) (lf 127555160834096)) (node (lf 128104984289417) (lf 8389615707) (lf 891787497708224520) (lf 122053039210588)) (node (lf 3825639465) (lf 3195205) (lf 999877188910809102) (lf 3825639465))) (node (node (lf 1006706695) (lf 68725718605909) (lf 15034024032) (lf 130849266434074)) (node (lf 18144022454287) (lf 8255283307) (lf 135805658841168) (lf 6174670916)) (node (lf 7449485359) (lf 3162371) (lf 1044909887320719368) (lf 7449485359)) (node (lf 12953575583) (lf 3293521) (lf 262164) (lf 12953575583))) (node (node (lf 1122313) (lf 70925010329681) (lf 135798813097992) (lf 655392)) (node (lf 1368227) (lf 139654084812974) (lf 639585920051429384) (lf 1071978764487606340)) (node (lf 1369129474381430828) (lf 3277077) (lf 792711602964217870) (lf 1369129474381430828)) (node (lf 11953940565910645915652) (lf 3391845) (lf 108857020432404) (lf 11953940565910645915652))) (node (node (lf 11678236815) (lf 59930162520133) (lf 974868) (lf 1071978764487606304)) (node (lf 31339370061833) (lf 8389566565) (lf 999873890375385096) (lf 122052099670096)) (node (lf 1482805) (lf 3162411) (lf 8781442890692871716878) (lf 1482805)) (node (lf 22549364817) (lf 3482023) (lf 17180917780) (lf 22549364817)))) (node (node (node (lf 548871) (lf 122609976533143) (lf 86871619387416) (lf 127550328700954)) (node (lf 31338296188937) (lf 9076870067985174806694) (lf 108863664209988) (lf 1044931877553274928)) (node (lf 3959808045) (lf 68727732019293) (lf 1044909887320522760) (lf 3959808045)) (node (lf 12953526453) (lf 3342661) (lf 8560289127390813863950) (lf 12953526453))) (node (node (lf 2617368583) (lf 1826911) (lf 16108011622) (lf 11811553312)) (node (lf 52228882915343) (lf 68726792478765) (lf 127551335628892) (lf 140746078945348)) (node (lf 4228243471) (lf 3514795) (lf 999873891315466248) (lf 4228243471)) (node (lf 1581121) (lf 3359063) (lf 130849265942548) (lf 1581121))) (node (node (lf 1188972293469052934) (lf 70925010313249) (lf 135798813589512) (lf 140746078945312)) (node (lf 15302295714) (lf 132507192074417) (lf 74768535683080) (lf 108857825820742)) (node (lf 131953275027624) (lf 3162395) (lf 1044913185855062030) (lf 131953275027624)) (node (lf 1468229558381068294) (lf 3457383) (lf 655380) (lf 1468229558381068294))) (node (node (lf 10182836929063844724740) (lf 13134604257418583777378) (lf 7986839572) (lf 891809487940780080)) (node (lf 11879653543) (lf 16980549861) (lf 891787497707929608) (lf 1071978764487606352)) (node (lf 417831) (lf 3178801) (lf 999877188910612494) (lf 417831)) (node (lf 22549364817) (lf 3506547) (lf 130849266434068) (lf 22549364817)))) (node (node (node (lf 9518817198302440767492) (lf 8255152219) (lf 116558433779736) (lf 108857825738778)) (node (lf 12349284502) (lf 1621361843598311464) (lf 7986708548) (lf 8781650074967428808752)) (node (lf 1342130966965370924) (lf 2089087) (lf 8781541966586139164680) (lf 1342130966965370924)) (node (lf 16711622809) (lf 3195211) (lf 4563615764) (lf 16711622809))) (node (node (lf 10134560903) (lf 12913153249393756520478) (lf 131951596240920) (lf 5369266208)) (node (lf 122058542669966) (lf 1957999) (lf 130853897093228) (lf 884804)) (node (lf 105015240155279) (lf 3227913) (lf 1152996279988355080) (lf 105015240155279)) (node (lf 12953526449) (lf 3178845) (lf 999895880608120852) (lf 12953526449))) (node (node (lf 109962438189190) (lf 6913040483) (lf 78071500005390) (lf 15972810784)) (node (lf 15503532199) (lf 111830139851395718072385586) (lf 74772964868104) (lf 999907975236386886)) (node (lf 434227) (lf 3326235) (lf 78071499849742) (lf 434227)) (node (lf 126458200121478) (lf 3178861) (lf 7248412692) (lf 126458200121478))) (node (node (lf 2080579607) (lf 134155989721314) (lf 135802974158874) (lf 1044931877553078320)) (node (lf 128104447402121) (lf 974935) (lf 999873890375434248) (lf 884828)) (node (lf 1515671) (lf 3473717) (lf 108861181181966) (lf 1515671)) (node (lf 14430134419) (lf 3449251) (lf 5368971290) (lf 14430134419)))) (node (node (node (lf 1409359877) (lf 6376087579) (lf 13423198254) (lf 7248412698)) (node (lf 1270064574955216914) (lf 136905372803273) (lf 1071965574978715718) (lf 108858899480644)) (node (lf 1433647) (lf 140204578824415) (lf 1152996279988125704) (lf 1433647)) (node (lf 138551351525556) (lf 3178833) (lf 127550328356884) (lf 138551351525556))) (node (node (lf 11208351879) (lf 1843297) (lf 139654083887148) (lf 7248314400)) (node (lf 1297089473536073752) (lf 1648386740300070958) (lf 639585916024897544) (lf 127550328897604)) (node (lf 131404458745999) (lf 3293455) (lf 999877188910219278) (lf 131404458745999)) (node (lf 581699) (lf 3162463) (lf 6174572564) (lf 581699))) (node (node (lf 148437156880390) (lf 126459139874978) (lf 7986511892) (lf 130849266434080)) (node (lf 15503581351) (lf 1859763) (lf 74771354304520) (lf 15570108496)) (node (lf 1482931) (lf 3375401) (lf 96766553096206) (lf 1482931)) (node (lf 127556839325832) (lf 3211631) (lf 14898937876) (lf 127556839325832))) (node (node (lf 10671562903) (lf 108203214782563847118798886) (lf 4563820576) (lf 891809489417191472)) (node (lf 12416524425) (lf 113643749955258445950943288) (lf 1152996279987732488) (lf 140752387571806)) (node (lf 1564823) (lf 3440955) (lf 9530212366) (lf 1564823)) (node (lf 51132995510293) (lf 3416479) (lf 140746078552090) (lf 51132995510293))))) (node (node (node (node (lf 286725) (lf 1761367) (lf 1638467) (lf 5369266202)) (node (lf 1253401) (lf 131407277777063) (lf 127550328561696) (lf 11812044848)) (node (lf 128105521160329) (lf 8389615675) (lf 74772159954952) (lf 1071978764487606364)) (node (lf 8120639541) (lf 3227973) (lf 1044913185855602702) (lf 8120639541))) (node (node (lf 1543577607) (lf 1567305453124927572) (lf 15436677222) (lf 1071978764487606298)) (node (lf 52229017165851) (lf 893035) (lf 753715) (lf 122052099571780)) (node (lf 34637904994319) (lf 3195139) (lf 74774039199752) (lf 34637904994319)) (node (lf 17114341567) (lf 3342673) (lf 6174277652) (lf 17114341567))) (node (node (lf 1188963496369373188) (lf 53332689952801) (lf 98415418048520) (lf 6174670880)) (node (lf 1859747) (lf 1144046262788341934) (lf 8559928836122088685576) (lf 127550597431364)) (node (lf 1369129474381414440) (lf 3326229) (lf 78069889187854) (lf 1369129474381414440)) (node (lf 1630279) (lf 3359079) (lf 13288128532) (lf 1630279))) (node (node (lf 95668115988614) (lf 64328745951333) (lf 12013240340) (lf 1153043558988234784)) (node (lf 57727649128457) (lf 8389566517) (lf 74774038659080) (lf 127550328897616)) (node (lf 1387172460663054386) (lf 3195179) (lf 891790796243107854) (lf 1387172460663054386)) (node (lf 22549364817) (lf 3359091) (lf 122052099670036) (lf 22549364817)))) (node (node (node (lf 286739) (lf 1108007568553951382) (lf 10200907800) (lf 7248314394)) (node (lf 10330428900450345598996) (lf 1908841) (lf 135802974158916) (lf 96764271755312)) (node (lf 3959791651) (lf 70926889492573) (lf 74774039003144) (lf 3959791651)) (node (lf 12416622745) (lf 3162439) (lf 8781650056275731136526) (lf 12416622745))) (node (node (lf 4764852231) (lf 53332690001951) (lf 136354877866086) (lf 96763197653024)) (node (lf 122606218043535) (lf 1639378441399517284) (lf 16576774236) (lf 753732)) (node (lf 7449468943) (lf 3383707) (lf 8781650052977196253192) (lf 7449468943)) (node (lf 35738356162593) (lf 3408215) (lf 140746078552084) (lf 35738356162593))) (node (node (lf 1188972293469052932) (lf 70925010214945) (lf 135798813720584) (lf 753696)) (node (lf 15302295720) (lf 141303419363505) (lf 74768938336264) (lf 999907975236288582)) (node (lf 131954281685166) (lf 3195163) (lf 792711602964267022) (lf 131954281685166)) (node (lf 117661167575174) (lf 3506535) (lf 6174670868) (lf 117661167575174))) (node (node (lf 10182981044251920580612) (lf 13134604255219359170628) (lf 16576774164) (lf 11811717168)) (node (lf 11342766217) (lf 991351) (lf 74772159660040) (lf 127550597431376)) (node (lf 93696104730989123072213014) (lf 3309873) (lf 1044913185855406094) (lf 93696104730989123072213014)) (node (lf 5839167571) (lf 3252619) (lf 1071978764487606292) (lf 5839167571)))) (node (node (node (lf 1335431) (lf 6241869851) (lf 123155906297886) (lf 655386)) (node (lf 12349284488) (lf 132506789388489) (lf 135802974240838) (lf 13288128580)) (node (lf 1342130966965354530) (lf 70927023726687) (lf 9127460872) (lf 1342130966965354530)) (node (lf 11585104751532957909018) (lf 3244363) (lf 108856348983316) (lf 11585104751532957909018))) (node (node (lf 11208302727) (lf 140202833862815) (lf 1116976278525018136) (lf 557088)) (node (lf 53328528793625) (lf 1648386740300103782) (lf 135805658841196) (lf 15972810820)) (node (lf 131404458762415) (lf 3326217) (lf 78067070566414) (lf 131404458762415)) (node (lf 17248559281) (lf 3195229) (lf 108856349327380) (lf 17248559281))) (node (node (lf 109962438312073) (lf 15504023779) (lf 78073312280590) (lf 122052099670048)) (node (lf 11745419427) (lf 2056437) (lf 1044909887320129544) (lf 8560289158177139441734)) (node (lf 483379) (lf 3178785) (lf 999877188910317582) (lf 483379)) (node (lf 128106595147913) (lf 3195245) (lf 130849266335764) (lf 128106595147913))) (node (node (lf 5838675991) (lf 1892455) (lf 1466394) (lf 96764271558704)) (node (lf 12416589993) (lf 2089207) (lf 1044909887320227848) (lf 15972810844)) (node (lf 1564851) (lf 3359031) (lf 891790797719519246) (lf 1564851)) (node (lf 51132995625029) (lf 3187075) (lf 262170) (lf 51132995625029)))) (node (node (node (lf 4630585349) (lf 6107586587) (lf 16107601972) (lf 884762)) (node (lf 1270064576834265106) (lf 8855486620552901755048) (lf 1466448) (lf 1071965570347876420)) (node (lf 3288719399) (lf 9445881521099733975230) (lf 9127559176) (lf 3288719399)) (node (lf 4362592315) (lf 3211601) (lf 130849265893396) (lf 4362592315))) (node (node (lf 13355835527) (lf 53332690051153) (lf 135798813048840) (lf 130849266237472)) (node (lf 1335331) (lf 132507192058031) (lf 6493893499862860808200) (lf 7248511044)) (node (lf 1071961176731410598) (lf 3326223) (lf 1044913185855012878) (lf 1071961176731410598)) (node (lf 1459221260487139394) (lf 3318163) (lf 122052099473428) (lf 1459221260487139394))) (node (node (lf 148437157003279) (lf 1876069) (lf 108863664209940) (lf 140746079043616)) (node (lf 8486285992611741450374) (lf 9224480056518695862450) (lf 891787497707880456) (lf 884816)) (node (lf 1532083) (lf 3408169) (lf 792711605917188110) (lf 1532083)) (node (lf 15570903176) (lf 3285391) (lf 15570108436) (lf 15570903176))) (node (node (lf 10268893319) (lf 108203214755541699262988326) (lf 1466400) (lf 8191246178216592326704)) (node (lf 15637881001) (lf 13872528070710259515448) (lf 792708305771692040) (lf 15570141288)) (node (lf 1368215) (lf 3350935) (lf 127552879132686) (lf 1368215)) (node (lf 64327135043605) (lf 3383707) (lf 96761587040282) (lf 64327135043605))))) (node (node (node (node (lf 155655) (lf 12618104422856248672278) (lf 15033172035) (lf 557082)) (node (lf 18143619768329) (lf 9076870068535266394278) (lf 16576774176) (lf 130853695766576)) (node (lf 8560118009301034123400) (lf 8523833435) (lf 9127362568) (lf 1153043558988234844)) (node (lf 4362543145) (lf 3260741) (lf 78072574083086) (lf 4362543145))) (node (node (lf 4764803079) (lf 1567320846489067610) (lf 1966280) (lf 96761587040288)) (node (lf 18144022421519) (lf 909419) (lf 974940) (lf 127550328799300)) (node (lf 61026184060943) (lf 3318163) (lf 1071931485487595528) (lf 61026184060943)) (node (lf 17114325179) (lf 3391829) (lf 127550328406036) (lf 17114325179))) (node (node (lf 1188972292462395396) (lf 70925010313297) (lf 891811141637423112) (lf 127550328799264)) (node (lf 12080971938) (lf 139654017630382) (lf 639585921125171208) (lf 130849266565188)) (node (lf 105564995961000) (lf 3375385) (lf 78071499800590) (lf 105564995961000)) (node (lf 1468229559387742274) (lf 3408231) (lf 1044943972181000212) (lf 1468229559387742274))) (node (node (lf 1812111379) (lf 59930430971973) (lf 7248175124) (lf 127550597431328)) (node (lf 10920940896786848227366) (lf 7852564565) (lf 1071931485487054856) (lf 7248511056)) (node (lf 1515701) (lf 3244331) (lf 9530015758) (lf 1515701)) (node (lf 2752593) (lf 3391859) (lf 127550328897556) (lf 2752593)))) (node (node (node (lf 548883) (lf 6376104027) (lf 102264782405656) (lf 130849266237466)) (node (lf 101165338640520) (lf 57731273498665) (lf 16576544836) (lf 1071953475720151088)) (node (lf 7181131821) (lf 68727329366109) (lf 1071931485487398920) (lf 7181131821)) (node (lf 12953526425) (lf 3227975) (lf 2147696660) (lf 12953526425))) (node (node (lf 4764917767) (lf 69825364451415) (lf 16644964472) (lf 999895880608120864)) (node (lf 122608365592719) (lf 1639370194860933164) (lf 130853897093212) (lf 14898937924)) (node (lf 97318524477583) (lf 3178761) (lf 1044909887589253128) (lf 97318524477583)) (node (lf 70922862469153) (lf 3473751) (lf 96761587040276) (lf 70922862469153))) (node (node (lf 92369178402950) (lf 1843422) (lf 1071955126732570632) (lf 14898937888)) (node (lf 6912548903) (lf 141303419314353) (lf 891787497707831304) (lf 13288308806)) (node (lf 1080969475564880040) (lf 3244315) (lf 78069889237006) (lf 1080969475564880040)) (node (lf 126457260597382) (lf 3539303) (lf 122052099571732) (lf 126457260597382))) (node (node (lf 10182981059645083369476) (lf 15638241507) (lf 130853897093140) (lf 96763197816880)) (node (lf 15637749927) (lf 1040503) (lf 9127067656) (lf 14898937948)) (node (lf 1515699) (lf 3326257) (lf 78072573886478) (lf 1515699)) (node (lf 6107603027) (lf 3375481) (lf 127550597431316) (lf 6107603027)))) (node (node (node (lf 1335443) (lf 6376087635) (lf 1638444) (lf 6174670874)) (node (lf 50031738740763) (lf 132506789388457) (lf 108863664390214) (lf 108857825738820)) (node (lf 1342130966965370914) (lf 115457138711704186634747998) (lf 74772965359624) (lf 1342130966965370914)) (node (lf 137451705688242) (lf 3260747) (lf 213012) (lf 137451705688242))) (node (node (lf 13355786375) (lf 123160269340830) (lf 123158724870188) (lf 6174572576)) (node (lf 53330676293663) (lf 1648378493627318318) (lf 639585915219591176) (lf 17180917828)) (node (lf 131403519221903) (lf 3162383) (lf 9529622542) (lf 131403519221903)) (node (lf 141300197695665) (lf 3277149) (lf 5369266196) (lf 141300197695665))) (node (node (lf 1171471) (lf 15369789603) (lf 12012699668) (lf 127550328897568)) (node (lf 15503515811) (lf 2007251) (lf 74774038609928) (lf 753744)) (node (lf 417827) (lf 3277089) (lf 1044913185855111182) (lf 417827)) (node (lf 15570903238) (lf 3244397) (lf 140746078945300) (lf 15570903238))) (node (node (lf 5838725143) (lf 61029942616135) (lf 130853897093146) (lf 1071953475719954480)) (node (lf 11879653513) (lf 2023655) (lf 74774038708232) (lf 17180917852)) (node (lf 1466535) (lf 3408183) (lf 8191246159524894654478) (lf 1466535)) (node (lf 46734814781461) (lf 3219847) (lf 6174277658) (lf 46734814781461)))) (node (node (node (lf 4630683653) (lf 8255135771) (lf 13423296570) (lf 15972810778)) (node (lf 1302559) (lf 7449976939) (lf 2023504) (lf 1153030364848504900)) (node (lf 4228259887) (lf 70927023841377) (lf 9127690248) (lf 4228259887)) (node (lf 4228341807) (lf 3244369) (lf 4563664916) (lf 4228341807))) (node (node (lf 13355901063) (lf 70925010329693) (lf 74770213502984) (lf 140746078847008)) (node (lf 319523) (lf 139654084813030) (lf 639585918440816648) (lf 130849266434116)) (node (lf 1450033) (lf 3195157) (lf 78072573493262) (lf 1450033)) (node (lf 1459212463387459588) (lf 3514795) (lf 7248314388) (lf 1459212463387459588))) (node (node (lf 10604372102) (lf 59930430972003) (lf 16576544788) (lf 1044957166320730144)) (node (lf 1384489) (lf 8121131109) (lf 74772159610888) (lf 15972810832)) (node (lf 1466531) (lf 3457321) (lf 8191147080333092323342) (lf 1466531)) (node (lf 876635) (lf 3309935) (lf 884756) (lf 876635))) (node (node (lf 14429659287) (lf 108203214782563297027211302) (lf 6174433312) (lf 11811815472)) (node (lf 15637749897) (lf 13872496543863466164280) (lf 96766150443016) (lf 15972810860)) (node (lf 2023591) (lf 3547567) (lf 9530343438) (lf 2023591)) (node (lf 12544308438262509879316) (lf 3408255) (lf 11811553306) (lf 12544308438262509879316))))))
set_option maxRecDepth 524288 in
private def p12588 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7221f2c3af037d035600c83e501aa06023e0c1d5006e0f423dfc03d00c11ef639987ab84061eaa3ddc1e70f4e016a1c8c1bb07211ee63d387188f6f0c6416247b5804e1ece1f987b1871e079a3d7c24703c51eb611082ac86e70e3419983728f2f02fc068811086e7009c107879682f705ec1b9434f80360d3a3d5c39f03cd1ea63cf81e48f43092405187a103c91e9e19e83a48f4b08543d1c32507351e861cd871504dd004e033801287230fcc14f83908f3f0cd41d247278e4e072a1c7c38f073d1e7619f81e68f370e8c0f3478d842a0dda393c28f0e4d0dae38a836a873300243c84369854a0e641a983690f191cc608c87308f331d44056c0ad00bd1e363c6809a882b093c20a4391871e0e423cbc213042200740e4804500ea06fc0e081c9039607e412987228f2b0a941bb42338e6e06a439d41cd846608140e64793824e01723c8c2a5023204423c7c121054a04423b0c761037d034e01b81cf01a607323c6c00d02211e2e0fd87590ec30edc3b042fb830a0bea3c0c12d0e311dee1c3838b01ae0cd4003c06d000e01123b3c0670f011d6600f876683c31cbc0f043d78036008c1a7832f0e2a1dea082c3d700a1004e0dd802d0146004c3ac40f381e60412398c2a50e611e2610d83248ea3017c3a880608f0f0d141dc478580620fb23c1c0ad015e06023a8c1a90ea11c6e018871a8ec309043b04781814a086c04d435586aa02e23bfc0a901711df602081808ef7028c02c477980ce01b23bbc0a900b11dd60118044869f0224022434186820d3a0e3c277038d1dce15383248ee30a9c1bb476f84ba07023b6c0df008d1dae1e383bb04d51da60fd806c8ecf07ec0df476582421c623b1c35103c1027610a809c8ec3083c112475f871a0e023abc7570eb51d7607f804e8eb7019c04d4759867201623abc34b03851d5618682b08ea704843a9833900b51d4e1b282a502420ddc00881108e970ca41cc47118ea60702385c11106d20e62200c0f902a10fee011872884b7031412d43f7877a0f1a061c0c30031070e0fd81c2801f1c4c10a800f01350fd61078324801f003c19243f384ee072a1f6c0f7009d0fae14a8150850304dc030426f8046016212dc26f0502096a1f4c13700c5019601e806487cf001c02c42b9853e049c15c43d18506073a1e1c03d00bd034e01880d282cb0b840b243bf85e20f42179c2f10e1509f6178827c84ff0bc413f427b85e209ea0dfc1b9037d070e0dc81c2837b06e40de41c183720702103c2f3040d0e4e179871085fb0bb417e42fb85da0bea18bc2ef062d071e0dd81c6839706ec0e541c9837607221bec3f307250ca61be832886d30df41b4435386fa0d4a1a2c37d06890cf61be833c86ef0fdc1bb401387ee004a1d8c3bf07610ea61df83a8877b0fec1f343bb87f60f0a1cbc3bd08010e3e1f6838e864b0fd4192432387ea0c8a1cac3f507750b4e1f582d287270fa416941e1872e07821c8c39503c10dde1c981e0864b0e440f0416d86ee05b2009c32500250ca6194801286470c8c00941f38372099c00e874a810307cc040425585ee095239ac2f70e69065e0ae819685170bdc145420d85f208323a9c37506611d46097818087bf0ef41ef474f862a0ae23a6c29f05710dc60c4837086870d0c073474b83820e161c282ae866b0df419a43dd81fa06021bfc03b02720182082c10503010de60b6837f06f10d361fb834c853b076414e43b7876e0f741c3474983f614da3a3c24b044d005e00b80c887930fcc1e4436f86fa0dba1f3c3e705a51d1600a80c88e87005406343d780f60f5a1eac3b507390cfe1ea83f7073901361fb833e80970134000804a86830fb41a0434b86960fd41c0435586960fd41aa47418062014a39fc3a506b30df41ac473d86c60f4a39dc03100c11ce612681ea86af0f741ab43b587ee0ed239bc03100bd1c760f5814506da0e8a1a8c3dd06a10ff616682c287e3092431a43e582c2057c00c43e38dde0924327436d877a0db21ecc3a503c90f5e02980510322024a1e8c0cf0e150f2e12481ea86130ef41ec4081810208320d3c2f5034e0c2219bc045066e0fd41974399873207821d7c37507390cce1f68332874f0ce41c1c3f707a906560aa819486eb0fdc1c1416585da06140b2437181ce05b438e835a86bf0fec1d342ff82da0bfc1ba83fd07dd05ee1f1835e82cb0bfc0b280b3863a0fc2058c0b102f602ca196c3af07c60f2a144c32d07ca0b4a12ac25505110c761fd837086130c2418e43c5865a0dd40b643ad87fa0f121a4c3ad0e210cae195834887570f141fe834686870f141fe835a850f0ff41d54259836e01b206ec0c301b906de1c380d787ba0d0a04ac2f701ae09641434091812a05cc04841b1836e06c40c04327864e0f421c2c3d704070fb41c2420184020b5c101473581b6095414340d380be01840298051010606a40c880d286c70fd41b147338372099c00e81c08e63099c157472f87ba0eda396c0a30e5700b402c436587ee0d92394c12700b51c9e01380468e4b0a9c09181108e47081c1d6c2d3075a0fec1f3438d87ea0e32390c01500a51c7e15282ae8e3b0ff41ba471b81ee014a38cc02d00b51c5e07f80528e2b0fd419b471387ea0d2a388c1ed040d034e17b80d303011c3e0c780928517036c145470d82a60592078c10101e20602385c25304f5) (ReplayFast.packedGroup 6 0x90417d406980d20112062c0c50031062e0c58180830b08540c240db8f7e036c09e4353886a0d4c1dc44ff853e0ada258c759076e10d221dc2a70f4910d610a822583f60892219c1b90863083c1a187ea87eb0c3415843ab877e0eac11640b38102074a012c0b3004a190c28a86d707ea172a210c0890b950ffe14f837683f307e40fa872287eb0074044875903f61dea0dbc759036e1da2012c0b300490d2611e81e30f920e721a1c79507390c2e107879486030efc067808b068508a608d82c4804b08a4012862b060216c2182c2490d010c0600386808453009427f41f78eb207ec1148386804b00940f3411f83f61932012c025023e0e720cec6570eb2169a08fc375100900960ce8349023e0092089c0df0fdd00960f3801d054a04641c2839d04d2098c1d1836d07be0e7c199802506ea1f8c1c182b1054a06e40898377044617aa012c39d06ea1f8c1c182b1073e0ccc1b2801d054a04641c2826304d2001c044834f03ee012c004802501c61e443e2872502aa0c1425883bd1039047e1a4819d03ce0e741c182b102320a9400e83750382098c3f182e70e660acc0dc8091023e001c0fa87c90eaa0c2c2ee85db08c2118c2f183bd06320b241ff83010875047e08f85d886cf0b24128411f823200741ce837503821f8c173839f06660d94044834f06ce012c2188433094a129c004802501c60a6c3c88435023e0a421b3c39d07060ac408c801d06ea070413187e305ce1ccc1cf833306ca001c044834f03ee12ac254804b0012009407187910f8a207418283bc85630a9408c82b086930d242ef839d06ea1f620f8c1f107ed06760ce84ee835f0a0c0e9419d833a0f2c28e419d8a3e067400f839d03720a941bb84d3042a132a0cec39d03720a941bb8375037e0e0c08c82b104461472034c069064505b6129876b04f5044e14f83750fc60d941c181b90232048c1fa8791022604ec1bb82b1030e050c3cb8009060a067417881ef0fbe0ef4043816c820b0ef41e383be816702cc39b809f0b9618541a586d681671cc440980b3020a18aa0c9c2150f9d041605981050e6e00c40c9807b012603fc39d80310326063408d80c7017a06bc3c8436386c61e420d7c36704062012059c0b30bfd064e028875d03ad02ce0c980b300f61cda059c10501fe1d040598193820a00c43ae40b3851a024c387818d0326033414a842f083a10840d780b28d130924344481f803e1fa21a4c3cb0de504160eb8104805f00bc1a440ed81f603b40c0481d823a047c0b6481b87620e4a40cc07b0301205e3c4839a8f370f7c3cd481587460f7c09d47318e6217fe39b809f0b6217fc1a586808e631cc4409c7ab0bbe1f663ac86f28e7b093c40986508e631cec08d810503aa1eac40a87d9000a1cc439e8790902b17743ac86f0902710a4408c24507c50cfe19f87308347099c3f2413b854e068a032c0af027601923b4c01d0112019c3b4471f82321c7a407c2150449203610a83cb10171f3c1cd43dd81de0f72157c3cb001f003c1cd4285853e086a06ec28501b9086e10d87630ecd04f61e1813d0f7d068e09182b6820b00c40828736828b06bc0a2414d855e030a031c13300c6068c0a6476d80421db43a240ad807202b2404c03b0ea1201e099806285f30bdc17c803d03a5138e10a820f09c50d2e3ac834b0771199611e82470cc920162d187590c99200e01387268ee7083c3b94801804e0fca3ffc0f50ead1c1e122824d0e0d1ff63f081be8ff707740e7475782ce03321fcc1d305f2020c0c042e185c20e6a0e1c07b0125061600f8756816706140594165803e070a0a9c15302c90efe14783be870b0e140e0408185f202021fac15502ae0a9c08a43d9835e050a1ccc7ab0381056611182ac813b05640aa809c865306e40ac8157004600740f3832907490d1601387de86230e6c38a839d06ca04841cc87ec85f7083c113428985120fe41884007849200740fd808907b20cd41a2800685c306ec1fa422d8eb20232061c24503c902ce17080b305f5010602080c280ef08b403b42e185c21c323a5c0f701910656182819488030b3c200410f821a043c3a5423b847607a20c8c19103011fe60b380fb018d1ee63dc81e6830f05040c381428fef00f400c47dd8e2a1f721b5c1210fda0dac0a047ef804e1fba3fac02d07e50f561ea82268d371a6c36387a3826e1efa053c7a303c500a601480a700b11fce01b81ce8fe3008c3f7c1e70f3e011a3f6c12100b51fae11e81e8875f1d641d787ae84fb094c13e4727803a0e741cd839f06ea0e34199872703811fa63d587d88fcf085404d47e582320a940f482af867e0aba3f1c01d037d073610783950e2a09043bb80a9004207323e6c38d0e2a00b43ad8059040a1f323bec79705e50c5e01381ca80ef01dc1c9430186020c5a01fc03f0ef91ea601182ff8f5201120f6c1ed03fd0a4614880e105fd1c4600e87110fbd01e603e807900311f861d781e48fbf0074022433780460cdc02d47dd8736079a3edc39d03cd1f6613381c08faf007c0df47d583ce007c1f242fb85c20bea3e9c2f705ea0afa3e8c023008d1f3e14f832487fb0c641fe47cd813e08da3e5c3cb073a0dd43ac47c9841e0dda397c02d039504f60d4813c84531cbc114475b805a07221dcc2150eb50d4e1a983b88f8f06fc1db82248f8b0a9408a47c3804e)) (q (ReplayFast.packedGroup 6 0x57c0b080190042016438a839b07961192066c0f90495023e07b824a800f11f4244800707d2027c047817702ea05bc0bc845707ce0a941578464811f12240cb817902de023c00381370f7e033422287cb0891033604481d90821001e0af8161019a027c3fb80eb01ea005c22e8497000e122a07ac17702ea05bc0bc820b01d6126c013846f069e0cc41a683b901e903360cb817702ea05bc0bc815d078603ac084820b093606ec01382eb054a023c066846f01120d3c2078331012e0dda084c3c3002e11c402f8021078603ac0cb816f02f2057404780cd08ba006c04480670806103c04b810f081903d62578017092d03361e180eb032e05bc0bc808f0816022406640eb832e113c00b8446819b11bc00b845c80e3002c3e7406b807a0be407580f50f06017a024c16904e20332017c1930735005e0248197002e01ac017859f0b52133423685a6805f00bc32c863b09ee058c333402f837601c408484f509d2110421f8267005e1d641c483810612109a084c1090c720ecc23b4109837611b40ce8381032617e2038c65709e211b431b406b802e01240dd806b0b5216942c781930e460e6c3d785ac80d703e41258017009206ec0cb807109e213a42218759075e0e0427d877300d602b4279407181f2092c00b8049003601c432c863b065a121c1d780ad00d619a2038c049002e06ec03881090e4617c431f819307361eba084c1bb0eb20ebc1c081930e4617ea038c049053e006c01380f90496005c0dd8637090617dc03387230cba01c40d8825d070a07041c4838104060c241ef8323055a04243a6839f063d01c614f81bb0caa205c16a4017809206ec0cb8017025e01c43da85ef0bce20342cd412f8376135c269824903c60e6c0c984ca80e3005c02481bb00e216fc2f4846b08ce0dca038c049002e06ec14f81e7073a0e6c1cf838d06660c5c3e1827900e216ec406859280e30dd4013828d037604fc00e87e30fbe07043f7808b010e09a4073835b06ba0a1c1af83930f9207b200bc049032e005c25a80710a1a03563e5852480e306ec038824903c60e741cd83750eb2060a038c509103e148a00bc04901f2092c25a8197002e1434292844d075e1e2c29980710a55005e02480f9096a06ec0cb872301aa078c1ce839b06ea060c00b80ad025d060e284819309b5005e00f876f002d035612682490a51005e0cb8745002e1ffc030805f01aa027c225834b087904be14f81bb0586078c1ce83ff09c6148410d84e080e302b40354049832e012409780710c6613b4323846d0c9104be2db84d10ba211b42e94071825e141435386a90d46009c0388390825f04bc28c86e70dda058e2348758825f06ec09785170eb20e043e7821509bd04be23686e5036e1862024c16304ba04bc02486330c8a19243ac838906120fac391864a825f058c12e81970b6e13442e685d3003a07041c4830907d61c8c2eb404982c609740cb80490a32141428b801f03820e2418483eb0e46146a024c0490dce1aa40db861a8093058c12e80f9049606ec024848f0d4607dc056806b0d560fac1e987cf00e30854302406b81f204ba024c0890036009c0b1825d051a04fc0e0838907020e1c1c58309071a035c19a8317009209e4035818301ce0d7418e870d05ca178a035c07100d607ec033861682c703e412581bb038a0acc0cb8745002e0314030828b04c2058c2eb845f0b4217342e9830d038607f42e7416381f21d1402f809f02c618cc322834b0be5058e0cb81c501f2005c3a280c5056601841458261019a058c12581c683ef06ec35486a5050a18120e3c197038e146428285170a360c340fb41c7803602240e3822e84c30b3c14e422f8dce12cc35441c783760a7c0e3848f0d461aac18681c303fa1a920e3c089003601c40fd84a1038e07f63ff8798838f1b8c10d861680e301c40df41b18ffe1d143cc402f854e09dc00f81bb073a0e8c1cd83750ee20f7c1c681bf038207bc15a83f3038e07f41308307045e00ba097c2cf0802052c09781b08aef0864103437387960a9c1ce839b073e0c941ba8372896b009c1a7879f03cd12ce0fd80710eb1126610a849888ef009c1c8446d8e6611a63af880087d70c342f143b3842a17c217dc7630771070e3b983b305f504ce39f80b881ab04cc06a41978386065c38d41c382061d04018804f0e6e01ec0e1870f031a0fac06643e788da11a40c0432d8cc2196411e81fb041e1f1a175c4b3096a060208fc11f0b450b560f186650caa11dc32e42c384921c1a12bc1fb0de508a607a80eb030106ce05183e70fcd066e2c687c10aed04d63e98134829f1f840e040d184ea08a203bc72f0eb61cac38c80d105e60cb403b4135830204d40a781a5058504d60988134832f075c3c283c30f7e01ec09980930ff2059c0d987ff04ae09cc16a82eb032e066a125c15b02be031a09ac135030107de12581f681e303c40a541b58366053a0c5c15b0315037616781b4807700ec06e41b5836a0522391c1b508010c7e18f81e28bff1e6c27f44798596052a23bc24303c5082e23b8479030101c61c380d700e1074601b81d0807f00fc10581d28bc70a7c15642c585ea0b122eec80b03cd176e40d83cc884f0a7c0f487ad0f9d07760ee84268a3f1b5c0fd85ca87ef0c1c1fb43e587ca079a24cc30d0e8d0bbe17782f1056910d617c849885f7) (ReplayFast.packedGroup 6 0x3411180e900dd08d61ba838d0666011a115c045045608d411b8251002e065c28787cb09b1094601281bb0d6a20343034237846a08dc00b824b832e149a11bc0250d5908d60228235046e009c1e5839f06660d3c1cd838d073a0dd4124813f002e011c2e042378796009c1cf8333069e00942dc4235808a08d400b84b50bd508d601284b50b7508ae359822b0256043a116c13f008d056e0ad850c825700740954207803e00b41a7808906620cbc38887a906ea01dc3eb41f5802e0092087c109021e00920f8c0ef0c1d07b621b8367087103ae1ab80ea838701140dac249020d064e2a280310e761cdc08d809f028209e405c40ab8376092405581e882b715bc0cb867482ab04dc068411582aa045209cc1230f21043e00b8530808f009c00e810f062e011c18081c08203022408740ab841e0d0a03fc07f04a208da022c641008a04040c981390bea070c10a80ab02b618ea055c0ab036a07b20e1c02d0c6e19642d2801f0fd203dc32b82cb02c2052a0dac21502b706ec081c7950fb50116080819302720114320802d036a17d410a81c30c7a056c3d98339073a18e438c87af0206046c06e863e838717d40dd80ab03da00bc14281c30b5507b62d48661038701e43ac402f805e079a0dac1910cb5064e320862b011e04e20c8c7dd0f01062609387ba82b718ec11a863c827301142a8411380121ca2055c0ab038501160228113032e13c40228113032e06441f4809f099a04e4274411382021cec08d8737013e009431d86310c4e18dc08c81bb0bea08541b44101808a13ba073c1010369034617b82c4819f0b2c3e980f0811b0a743294075804e1c541c6805b01a20c5a034c1bb03ce056c1cc83e50fde0e741cd839f04a609a41df8795071a0ccc1e383cd03de1f0c1a283bd076201d42bb40458c8201a40224061826e0182034c13f0376079c1ce80690c6e18ec3ca82150be901a600e815f0226079c1cd838d0f860e7c199815b004e06ec00e839907ca0d143f7825d031201d406780c901ce02f41b0832b00d20232071c25304961df203ec1e702b60e741cd838306ca0e3408c82a505621c7c3ca877d0f860c0c171825303e10116320862b04d6064c022801d0036167a022c2b3004e06ec3f781e702b6038c1ce839b073e0e0c1ba838d06661f0c022807503da11ec31d879505621c7c1098211061e01f20f6c3ab0731064e13581bb03ce0e6c0f6801d032507b613581e707360e343e18027073e0ccc0228075073a0dd43f780e302b606ec0c9839907ca08b40fa8347075a0a1c1df81ed040d064e31d863d032617d2135c6590c6e18b401281e70622154a09cc34b0be904ae0f3839907ca056c1cd839f05ce094c1c6833304d61f0c1a283c100ea04e202cc02307360e7c38a833300b601643e88775025604a40398370853b005c3204191832e064427c42998a0e065c2b342978ce200942af4271807a1efc08d827103a50a4611884fe838708f40e1428f83ca0e3c0e54175803a05d2145c1ed07350a1637587050b1a198c0e3862484af095c2ef417989ca149427b81c7098d04e61438392807f05e401f403b827200ea0d9c0e3036500fe0b9803e846b06ec1ff40e9851e033c07441a7846a069a118c231025a048c2ac427981be0214027427783f61f5211dc12d00b908e628f86a0846319dc0908570840b083c0d8416b84a60f241be816b05e5077e07a8556831b03ec02a8721031a031a0d0c18f034206a40c0807f047103a617480e8820b04140f4400b8e2a0a7c192800b0e51074618a874f0576077c13a8231040a0742101c25d0e95024e07287f080f30e0410187cd073e08ea031c0790125018603080390296018c11441a98352206200cc019091109c61528275056d09b601e87fa84c3008c09687ba849b094c125c3c7077609b2123c71f074e1fb211fc79d0e3d08be003849c83ef18bc0fb862c814b02941a9421b81560d4a0bfc17f1011082e0fd859683fb092438041f7848208f431441a5902219320c5c245020d05a611e810681b3068406c818a82c705a40b14191802e13aa03dc2f5034a062a029c0a300b21c541cd83ca80230d943ca812300221e42028c03106fe0144029815d00f606420f6c1b90ee5078e05181e70f4e1caa0e3c1050795070e39587a703c9060e00087e8821f009c17f40fd8eee1e9c06140ef814a060a01dc0ef0075034e08780d2809303f402441b385da0a420d8c1190ea501de38a838d00ed067638a832500161dda0c1c767048a02241aa417b806e1c5a082c39d020a0e6a0bac1e70f3e1dd2078c281007204dc165806301e105be3f480010f7501a600d8068820b0d3438a81b281d31c340bd80e880fb0bc4129810480f701ec03e805e82d305a437b823d0dc105a611f82430dad058e37d86d9048e1bba0b0c11b0f75057e013872703cd057603081a900bd056e3d8831682a71e9c3c0412f83ce1e9c1fd410f82be05843fb4109832e009205bc0b703d1041e18881e88197008c3f64007800e0b6c16c815f02b6032c06380ff04e503d618881e6800f056c0af80c7019605dc0b78007027e041c1468299052e056c21781530839033600d80e50fdd023e09087b880330b6c16c815f02b6033413980ca800f1224003847d08a211d4051801900ce023c3f3835101d70e841e5408f87ae023c22440198146))) (q (q (ReplayFast.packedGroup 6 0x181a03bc165076e0892034c77906820ee2019c30f04ca0ab2014c1570229004e009857a8037092c2c44013832e1472006c3a705610016107823d07aa1faa001c00d000607142dd8609092612440338045000a12d4284801303ce0e741d1839b07060d341b687150e5a15a40cb87370e7619bc04f811b0136087c10e8119047e0ac41ec82e304be0a22009c0030d7a00360098003038a0114002800d0456065c2a283cb07360e343fa860f051a09240e28032801b04fc0e3821507960e740dd800d00361e540ad40138006004c2fe821500ed004e009802900d2000c06681e7074a0d641d1836d038a183426d8045049203d404e4069800601a203bc1bb020619d200dc01b0492040203ac249008901a610a81bb02061aca009c597042a06ec08185de801b1e542df4003838a01140028003001a01a400f815f0fd2004c03b852480270714002804500060034034801f0fd200b407e80750c421c0c0098079017a080c0e04075838a0014022805700060034034801f0fd2057c0bc40698b32078c29c819709a61ef42f4400d800607140028045001a007c3f4807500d201de084858680d30714002800300d101d60e28005008a003400f87e900ed00362cc815f03ce134c1cd81090e2a1cb429c4003838a001402281bb07961f2c1ce880306ea000c00680470142135a006c3cb07360e3438a8249051a071402b81c70fea003401984ca8007071402287cb00ea000c03d4075838a01143e5808f00ea0286084853e811f0f2c1cd87150f96071c38c81210b2101f62c281970a4501ee012859101ea14d203bc08f0d19011e13381bd0706011a03ac1c5000a011403483cb100600940bc406982be009428084c301ea1492029c0f50b09011e15281590f2900d615282e10fd500a60e28004801b1504396859c800b00140064021859a1eda002c045005209240028021008e01a41e5803381ee0e6c1d2871506b21c6408d8147035602ec04283ed002a00cc01a8745018e095403d82c6808f008409f8029008a03a400282b300ea00b402983cb073a0e6c1cf8375071a0ccc30582490f96011c26a4075879603e4165802d00a60924159839d07460e6c1cf8375072e1c541c683330e32046c0a481ab01ba01dc30884db061a0c84189807480ef04fc12487cb008e132a010c029008a03a40028249020e00b402985fd0492041c01680530f961642002c02901d2011400380050042065c03480f10ad901a607b82490596054c0a887d3035601341f6808501d602ea026c015006603640634021827e0924159804d03b60f2c1ce839b073e0dd41c68333004215b402384c480430a041f481370042106c20b84230396042c13a841f05820b1c16681a6809b033c1e582b3027e0a9412481bb073a0e6c1cf83750f1a0e34199804d008e1512026c4bf0f9612da002c02901d20acc0dd804507960e740268069054a1e343058109000a1582034c3cb056601dc33980690a1501de1e58249000a01da026c029008a0f2c1ce80e9056606ec02682a50f1a01f42fe83a506b20e8c1b68249013b04640c9407d83760f2c1ce82a50f1a04242a1800583760f2c1ce87950422084c152878d07360e341b2838304921c7c158811904d2088c3fe800500021f1408881cb033e0654178816b06f5000e1e5839b071a0e741ba834d076a09240dd809d042a1e3440780ab044e0a8415182a90382000400181cb03921f9c17880a103f101de1cf833307360e341ce8375004a011c25e404d805201141e5839d01d206ec152878d009a07d40228249023207640f6404d804a0132034c1bb073a1e5415283830e3e0ac408c830f04460e6c1c6839d06ea0d9418b87e301c500a602280e900d20acc03b86bb0052179a03bc02d00fa01dc0b0815280ef03d43404029803e00b407e87bb03ce0f941cc8129073601dc1318715071a0a3c13d80290bb61d6a03ec51d0d5a0acc10385d880d303a4159807d0b0a12a425586bb021201a4291407d81d2001c03e86ad021215ea03ec07d019e15ea03ec2b30376043c24984910a1201f4337410f804a115422984c300d3007403440e981d2011437986c50f9617ba074c04501d21bcc08783cb038e0e6c38a8719023604ac0a9c0ff08f104ae3b28600821f00b402b80fd02f20f2c1cf833302560d3c2df40e981d215fa078c7cb0a7903a600380f1021e03a408486c481d3011412482b307960e741cd839f06ea0e3419986c501d214ba087c007019e009435940f18b0e1c2425680f1004a1af2006c00d008a043c0c382490322054c0f4422b89b612d42c941f58b5e12d427e4191821e061c35a802d00a61f2c2ce4187821e064437a410f8af6159c037c7cb0a6d01363e58534801b08ac022804d00de09240dd810f030e0a7c00b81e903ea0e743e482490ce216f4091800c830f02ac36181090a59043e0dd802707960e6c1cf8333069e043c0fa87730b79043e1e5839f06660e6c1c6839d06ea09240dd80e906161b0a074c22d004901be026804500de01141e5839b037607d43b986c080df01bc08786c680df09241e5839d07360e7c1ba838d066601bc09f80470d8d01be01286c6809b011402681f50d59013638286bf048a042401281e50a4e04fc1ce839b046a0e7a006c1e907460f7c14f82b706da0e741b2804d070604643f2801102720ac40a08187000a) (ReplayFast.packedGroup 6 0xe0c35683f50d6d003e14680090006015c004800d00d604fc020400d80121ab40108023001e0024035801b02ae032c00681b08043003c0104039851a00240358003003604fc11880210046016c19c833b00721ad2010c0090acd003e023803d05f2001c007828307a201940d7803f00760f740c0825b04121d5c02482950041003e004800f0d5a0a34004806b0006006c05a839d074600e61c1836507be00e202cc0090d5900e638f82b105c604e401c813a80af1a5c34e800900ea02d41ce83a307060d941ef80030036002403587e502460ac43c8813b061e00e605f8038808f00240af4039849a09f2017c02f02ee058c0f5402f8d7e1fac361402185ba0c6c01c401b80121aca007c6b50013003c004851c80270e741ba81b9008d0026004800f016607941ce83750eb213340e384ca801b08840064009801e020c00780030012144403a84dd013a133a004c00f0042002400180130f46003c26040138a26132401e805f09ce027c26c834b0035003e009800f01ea000c368801d001e004c04986fd0012007400780130dfe1eac3f181c105ce024c0118283065203340ba81e701c20e6c0b68715084a10ac02d826f0536049403980dd085900ae12482450b05004e007813f004a1544037857a80130024009813f004a00ba009c013005e0026015800900ae017427040578056002402c402f80120acc0dc84bb00e2130a009c0210056015c0048059002500ae00484f701aa135a004c00f027e009401781e707460f7c14f82ef01f2098c00e83e505ce0e7c199839d06ca04bc0dc802b0aa6114c2a385dd03de087c16983a9022e002409c402b803a0f94097802a805f04fc012812f0afd00ae0dc802f03f614d2000c12702de000c0dc81e7031217742ff83a3000200ac1ef839907ca0ae4134826304fa07bc1fb4083827e0522038c4b9098e20342644059837200bc13b84ca80730a0c15f400f801e00860358681002b18ac3e585b0801f008400a8095002a008403586f3001e01143e580030372046c2ca843b0795003e37983c3013e194430e86ff04920a9c00781e4802b000c010806b0372006402c87a3002a00e403a8071019e10c436a4039802a1e8c00181b90da60a940228613102e030a00ac28100720fa43d18003015e011400a80750f9601c42e3837f026e0b2c06880e7030100561408039002a04dc21a8229018e06640a34059804201ac02c808301de046c04b83c3047a027c30f83530bc103be00e81b9005e082c1f240978cc61f2c2f640838032025c0018435003a06e414f81e701f20e6c1cf825d06661ffc3b6875100be020c0b286d30f12184a04bc6230e0a196c07785ea80b300840358019012e016408d83c30c3e027c1a585e080b3000c0dc802f01fa016208dc003008a1f2c2e440fd85f211ca04bc021000601ac00c843500b300740f380f9073e097419987ff0eda1e62010c06b004201640be4071803a053a02cc06b00b2007408d405980d6008400e87e900e21f2c1e5846308c20162038c11f0f561f8a010c07100d615ec00e8023012e1bcc00e87e90c9a036c3788283094e12942ec805901121ce419b80210ded025e04b87e902f203f4377417988fe120402c809b03c901c6038806b02f205ea0bec06f0aa105ee00e874907c905e6035807104c2194c3e585e082371eac12b81be822f0d3c0ff40978cb203f43814071823615ea02ec12d053e079c3dd839d073600241b2871500e2045c04b805c80d701ac35641658f3609c208dc2610de901ae035866c8167092427740958f4602ca035c50700d6025431a80170c0e1acc14f82af013e0f0c34a40b5879618d2035c06b0a0d029e107819c80d7006403580958ace18d43d0860680d701ac28787a30a1a140c0dd8075054a02d4053406b82ca046c03580cf0d6901ae001869b00d61a7409b83fd07961a7c1ce8603076a1262035c7a30f7e01ac13680950e6a03220b2c63d0f46011208dc0030d36046c06786c30c7a07c42e0411b8006046c34c81db054a10141a4411b8f460f0c31e809f054a0abc30740218236008205ac21509b501de033801f042a01dc0b28185016a09620bbc2c9014103b6076804e82d7000c34b400b8fd6083c005839a829f099c0a74161800615ca0afc0030d29036e00186ce8143028406d86848143036c34080a101b619fc219866c82bb1a0c3e0868682b7000c33c41598d161f043474157820e159a0a9c2f9091903060608288829300942604115848e0f4c004836281b7045406d873c822b1b7406dc11501b61ab2088c1070ac9036e050820f01b6044209ec0d30f8215c208ac115004a044407a857a825703d42ba4129830603f208ac11108660282088c6a10dae00942bc80a10372083c152811902421c2c004820481b71fac088839c8167000c3684041807a04f406d80b3008104462048794821f108428a40a181421b62085c10703fa197a082c12709fd040e0da870481a7075406941018f821a4a050c24f014103e600e839881e308943c3876881d70e8c1cd83df072a0742074c1d502f5038e36486950d9e1f2c2e240d982ee036206ec2df036503660be817e819b00743f840ab807a02aa05dc1f7048a1a22055c05f02ba08bc3df837f057a0fe2050c09b08510276258850281370f8c11e81a4811f09fc149407b849215ea03cc249020a)) (q (ReplayFast.packedGroup 6 0x60018000800f0024001c003000d001610a81e10931000e0018033000a012c14f8015005a015a00ac1b9008100160028030801f00bc00b80148003002400d8197001600c40038003002e003c1e18041013e0074019800100b601a402b401b804a0102002c0410066001c00281fb0086000c100809100b2104a002c00b0082007c025801b001e0084002402d842a028c17d4021805a04643b2806300420ce406f825d06ca032405e878e803f00cc00d801f000201140eb803e808b001c029813f0032013400187610089006e003800b0f82000c025801b00660104133803d00ad018e08c836a809b03fc165815102960134098875d0342063c18c8135035201fa02fc21501e101760b880d88003000411c405b8002043a02cc0010841015e000861480ab000425140538002127a028c0010c91013e00085d28097000436e404980021b9a023c0010dc9011600086d880830004350403b8002175201cc0010b9900de00085d6806b00042d040338002172a018c0010dbd00be00086ea8057000437440298002186a011c0010c2d006e00086da802b000436640138002170a008c0010d95003e00086c8801b000424a400b80021452004c0010af1001e00086d6800b000433f40038c86000600088130d6600060048001000a000c0068007038a1f040ea80d3001e0a9408c800b0056030c0a6839d07060ac41718011027a16240dc87c880230464152839d06ca00a41c182b107460f7c091801102720bbc075820f0432085c060400b8a9e002c2a9400f801215ac2aa819b0b0606e44068548801b000c00480390002001414b8013001a1f0406985590aba158c14580c2801b000c0008039052e0034012866b006a05aa006c2a50ab21574005c1b90691001e00180090002001c084816080070014000800d0016003c0c5800f0012000c3e08102801f002402287c10cb605a4331400b8016204408340038006070c369400b8c9e002c326400d800200e40048005051a003400180bb03d20e6c0078015003607540e681588037000401c800d017607a41cd8003005e19ea007c0bb03d20e6c38a800f001202ec0f483a307be000c33e81d5025a13fc13a87f2802b040433e401380120114069854c801f02a411d400d807218aa002c00100120014084800d001e004c00a857d00260004002800d001e00240848015001a003c12281070d050056061839d0706099c38f81290ab5004e0008005001200340848048801f00340048109001e1a44085858a801f0024084800d001e004c2c187cb0a75004e40f80f50b65003e0118554801b0024084800d002a14f437c800f0162004a00ac6f90012003c12280430162004c03e80a50a95004e12280a90829003e2d386570aae08f410d85f4801b0024084800d103e004c2d281290a71003640f80130bc9001e02280030d32030c1ce834d0b6a1d9c301400580020024002813f000e000c006803102a6028416880510e76075c15e80ab03a605cc07d8081041a031416b82730ead003604d8156800b00040af800d017619c4337824f080e001420c400d801200dc0cb809b049e101c1f68419010a07941d28359001a1abc002c34905560012006c5690d721dfc31b40018072003c00a80250012000400d8033049200ec01b87c103aa073c13a81b5001a160201dc003036a15ca019c001003600e40078015004a002401d80370f8207540e782750af61bd408c80328077000c095401b800200e40078015004a0c140ad855b0012075401b81cf04ea0a340ae81e907460f7c09684fe800300e40078015004a002402287c10c5600042a880450012075401b81cf04ea1f040f483a307be04143294001808a006c0008652802b002400386ad07e20054018803b0006054c1198737015a027c079804f07960214099403b8012034c022401580120fc400a8041006e07540e78275020e003409e401580120fc4001866b006e1f040ea81cf0cee09d40f483a307be0a42007c039007600940248047004a0054007833f0795011e01c803b004a1a040238052809318ac0ef8047834603d400d40418006044201dc03b0c6a000c0a9800900621ab41f8800703d60e941ac82330e6e02b404f80ed010a02e201dc0390cda1ab41f88156807300e401d800901d2011400180e2807700ec009c009032e01043e58537038e0f2c009859a8083002401f81d7006e0fb4042811f0b46007c3ac838701ae01b403385f4807700ec00480e901b500fe07b818d00aa1c84031403d83f601da01dc6f1103e176201cc6ad0012010c31a807905310006093816f001200e413a82f10fe607542428000807304141ed83e106ca0cf408981388067049c08283e107be0dbc19e83a3028602dc3c9402f800619f415280a6804703d4317400d902a07a2004c009001a141a010c121022a1c7a00dc07b0aa1003e07a857c801b00340048634801b0034004806b01ca003c1598003003600841ce83a3073e0e0c1b683270666012c0438089011616ec22d845904920464152871f0e3a05140a0803304be06b408e83c506f20fbc1e782fd011d00861e58058801b003400486b0801f0034004806b027e0b440ee400d801e0034004806b027e00840bb8023001201ac00d86b70486055a011c00900d6006c07a856a804300e4007c00d001e0024035813f003605dc159802f073a) (q (ReplayFast.packedGroup 3 0x2c02081b9003a006c0018011002a012401c8023004e0b2c1f482a500ce011c04f873303e60e043898323021a0262001c00300ae001c007801b0082065c005800d000a0234004805f0025001600381b9059a0fa40b1809f06a600d401b82a50009003e00382f705ea003c09b82c6801b001c00680ad0082017409f8019045206043ab816704ba1d0c140808d007a004e01d80170025000e0038041032e002c0148051036e013a000c001000e000c09f801900c1006e00387a30001003e0078006802b001c01580170021000e0038003002e055402a400f8006005c02a400d815e201a004c00f04820232001c2f90019) (ReplayFast.packedGroup 0 0x41000e00940008007032e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12588 : (runProg 6 (evenMask 217) (s12588,get4 s12588 0) p12588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h39 h44 h56 h70 h72 h82 h85 h94 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u18 := (R u82 Z883 82)
  have u86 := (R u94 (R u82 (R u70 Z1138 70) 82) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72) u86 86)
  have u102 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u86 86)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u98 := (R u102 (R u101 (R u70 Z1938 70) 101) 102)
  have u118 := (R u102 (R u101 (R u70 Z1941 70) 101) 102)
  have good : Claims4 f s12588 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110),Z3891,(R (R Z7340 u77 77) u118 118)⟩,⟨(R u91 Z554 91),Z2621,(R (R Z6327 u80 80) u110 110),(R (R (R Z7667 u44 44) u108 108) u110 110)⟩,⟨Z1033,(R u57 Z3106 57),(R Z6823 u110 110),(R Z7833 u110 110)⟩,⟨(R u91 Z1393 91),Z3632,(R (R Z7156 u44 44) u108 108),(R u91 Z1393 91)⟩⟩,⟨⟨Z88,Z2332,(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R (R Z7385 u77 77) u110 110) u118 118)⟩,⟨Z725,(R u37 Z2706 37),(R (R Z6608 u104 104) u110 110),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108)⟩,⟨(R u21 Z1151 21),(R Z3288 u56 56),(R Z6869 u110 110),(R u21 Z1151 21)⟩,⟨(R u91 Z1584 91),Z3692,(R (R (R Z7194 u74 74) u80 80) u104 104),(R u91 Z1584 91)⟩⟩,⟨⟨(R u65 Z130 65),Z2439,(R Z5971 u80 80),(R (R (R Z7454 u44 44) u80 80) u108 108)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2855 u103 103) u117 117),(R (R Z6741 u44 44) u108 108),(R (R Z7760 u98 98) u118 118)⟩,⟨(R (R Z1224 u8 8) u56 56),Z3415,(R Z7051 u74 74),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z1735 u36 36) u38 38),Z3775,(R (R Z7255 u74 74) u98 98),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z2544,(R (R (R Z6205 u44 44) u74 74) u108 108),(R (R Z7480 u80 80) u118 118)⟩,⟨Z995,(R u57 Z2950 57),(R (R Z6773 u77 77) u110 110),(R (R (R Z7802 u44 44) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3514,Z7114,(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3825,(R (R (R Z7276 u44 44) u74 74) u108 108),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z2207,(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R (R Z7356 u77 77) u98 98) u110 110)⟩,⟨Z576,Z2644,(R (R Z6466 u44 44) u108 108),(R Z7673 u110 110)⟩,⟨(R u21 Z1043 21),(R u121 Z3144 121),(R (R Z6842 u98 98) u110 110),(R (R Z7837 u110 110) u118 118)⟩,⟨(R u27 Z1402 27),Z3639,(R Z7161 u110 110),(R u27 Z1402 27)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z2355 u14 14) u38 38),(R (R (R Z4885 u8 8) u56 56) u72 72),(R (R Z7426 u80 80) u104 104)⟩,⟨Z733,Z2758,(R Z6657 u110 110),(R (R (R Z7745 u98 98) u104 104) u118 118)⟩,⟨(R u21 Z1160 21),Z3327,(R Z6873 u110 110),(R u21 Z1160 21)⟩,⟨(R u91 Z1596 91),Z3713,(R (R (R Z7199 u74 74) u80 80) u118 118),(R u91 Z1596 91)⟩⟩,⟨⟨(R Z165 u36 36),Z2450,(R Z6006 u110 110),(R (R (R Z7465 u80 80) u104 104) u118 118)⟩,⟨(R (R u82 (R Z932 u66 66) 82) u86 86),Z2890,Z6746,(R (R (R Z7769 u44 44) u104 104) u108 108)⟩,⟨(R Z1249 u86 86),Z3437,(R Z7063 u77 77),(R Z1249 u86 86)⟩,⟨(R (R Z1787 u36 36) u39 39),Z3787,(R Z7263 u74 74),(R (R Z1787 u36 36) u39 39)⟩⟩,⟨⟨Z463,Z2558,(R (R Z6222 u74 74) u118 118),(R (R Z7487 u80 80) u118 118)⟩,⟨(R Z1013 u18 18),(R u57 Z2955 57),(R (R Z6783 u80 80) u98 98),(R (R Z7806 u104 104) u110 110)⟩,⟨(R u82 Z1348 82),Z3525,(R (R Z7131 u98 98) u110 110),(R u82 Z1348 82)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3837,(R (R (R Z7280 u74 74) u110 110) u118 118),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u37 Z2281 37),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7361 u77 77) u98 98)⟩,⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z2662,(R (R Z6545 u98 98) u110 110),Z7678⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z3181 u30 30),(R Z6850 u110 110),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u91 Z1428 91),Z3661,(R (R Z7176 u74 74) u77 77),(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z115 65),(R Z2403 u39 39),(R (R Z4956 u36 36) u86 86),(R (R Z7444 u80 80) u98 98)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z2777 u38 38) u56 56),(R Z6667 u110 110),(R (R (R Z7750 u44 44) u98 98) u108 108)⟩,⟨Z1181,Z3352,(R Z6881 u118 118),Z1181⟩,⟨Z1641,Z3722,(R (R (R Z7231 u44 44) u74 74) u108 108),Z1641⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),(R (R (R (R Z2487 u80 80) u104 104) u108 108) u110 110),(R (R Z6142 u44 44) u108 108),(R (R (R (R Z7471 u44 44) u80 80) u108 108) u118 118)⟩,⟨(R u27 Z954 27),(R (R Z2908 u104 104) u118 118),(R (R Z6756 u74 74) u104 104),(R (R (R Z7779 u44 44) u108 108) u118 118)⟩,⟨(R (R Z1253 u72 72) u86 86),Z3446,(R (R (R Z7075 u44 44) u80 80) u108 108),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z1815 u97 97),Z3799,(R (R Z7268 u74 74) u104 104),(R Z1815 u97 97)⟩⟩,⟨⟨(R Z485 u14 14),(R u82 Z2582 82),(R Z6258 u77 77),(R Z7647 u98 98)⟩,⟨Z1022,(R u57 (R u27 Z3014 27) 57),(R (R Z6787 u80 80) u110 110),(R (R (R Z7819 u44 44) u108 108) u110 110)⟩,⟨(R u91 Z1380 91),Z3564,(R Z7135 u98 98),(R u91 Z1380 91)⟩,⟨(R u57 Z2076 57),Z3859,(R (R (R Z7297 u77 77) u80 80) u98 98),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R u37 Z2290 37),(R (R (R Z4806 u8 8) u72 72) u86 86),(R (R Z7373 u77 77) u104 104)⟩,⟨(R (R Z639 u5 5) u14 14),Z2688,(R Z6580 u110 110),(R Z7736 u98 98)⟩,⟨(R u21 Z1099 21),Z3245,(R (R Z6860 u104 104) u118 118),(R u21 Z1099 21)⟩,⟨(R u94 (R u78 Z1538 78) 94),Z3670,(R (R (R Z7182 u74 74) u77 77) u110 110),(R u94 (R u78 Z1538 78) 94)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z2434 u103 103) u109 109),(R (R (R Z5469 u36 36) u56 56) u86 86),(R (R Z7449 u80 80) u98 98)⟩,⟨(R (R Z799 u8 8) u14 14),(R (R Z2830 u39 39) u56 56),(R Z6732 u77 77),(R (R Z7754 u98 98) u110 110)⟩,⟨Z1193,Z3384,(R (R Z7047 u74 74) u110 110),Z1193⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3749,(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R u121 Z2529 121),(R (R Z6193 u74 74) u98 98),(R (R (R Z7476 u80 80) u110 110) u118 118)⟩,⟨(R u91 Z979 91),(R u121 Z2934 121),(R Z6762 u74 74),(R (R (R Z7798 u44 44) u104 104) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3475,(R Z7108 u98 98),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z3816,(R (R (R (R Z7272 u44 44) u74 74) u108 108) u110 110),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z541 91),Z2613,(R Z6288 u77 77),(R (R Z7653 u44 44) u108 108)⟩,⟨(R u82 Z1028 82),(R u121 (R u91 Z3041 91) 121),(R Z6791 u80 80),(R (R Z7823 u44 44) u108 108)⟩,⟨(R u91 Z1385 91),Z3579,(R (R (R Z7145 u44 44) u104 104) u108 108),(R u91 Z1385 91)⟩,⟨Z2134,Z3873,(R (R Z7303 u77 77) u80 80),Z2134⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110),(R (R Z3975 u8 8) u72 72),(R (R Z7353 u77 77) u98 98)⟩,⟨(R u91 Z557 91),Z2626,(R (R Z6328 u80 80) u110 110),(R (R Z7669 u44 44) u108 108)⟩,⟨Z1034,(R u57 Z3111 57),(R Z6839 u98 98),(R (R Z7834 u110 110) u118 118)⟩,⟨(R u27 Z1396 27),Z3633,(R Z7158 u110 110),(R u27 Z1396 27)⟩⟩,⟨⟨(R u1 Z89 1),Z2335,(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z7386 u77 77) u110 110)⟩,⟨Z726,(R u37 Z2708 37),(R Z6624 u104 104),(R (R (R Z7742 u98 98) u104 104) u110 110)⟩,⟨(R u21 Z1152 21),Z3317,(R Z6870 u110 110),(R u21 Z1152 21)⟩,⟨(R u91 Z1585 91),Z3694,(R (R (R (R Z7195 u44 44) u74 74) u80 80) u108 108),(R u91 Z1585 91)⟩⟩,⟨⟨Z141,Z2443,(R Z5972 u80 80),(R (R (R (R Z7461 u44 44) u80 80) u104 104) u108 108)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2856 u103 103) u117 117),(R Z6742 u110 110),(R Z7761 u98 98)⟩,⟨(R (R Z1225 u8 8) u56 56),Z3417,(R Z7056 u77 77),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1737 u38 38),Z3776,(R (R Z7257 u74 74) u104 104),(R Z1737 u38 38)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z2547,(R (R (R Z6207 u44 44) u74 74) u108 108),(R Z7481 u80 80)⟩,⟨Z1006,(R u57 Z2951 57),(R Z6774 u77 77),(R (R Z7803 u104 104) u110 110)⟩,⟨Z1307,Z3517,Z7116,Z1307⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3830,(R (R (R Z7277 u44 44) u74 74) u108 108),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z2214,(R (R Z4734 u8 8) u72 72),(R (R Z7358 u77 77) u98 98)⟩,⟨Z582,Z2646,(R Z6534 u98 98),(R Z7674 u110 110)⟩,⟨(R u21 Z1044 21),Z3166,(R Z6844 u98 98),(R u21 Z1044 21)⟩,⟨(R u91 Z1421 91),Z3641,Z7163,(R u91 Z1421 91)⟩⟩,⟨⟨(R u1 Z100 1),Z2382,(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R (R Z7427 u44 44) u80 80) u108 108)⟩,⟨Z739,Z2762,(R Z6659 u110 110),(R (R Z7747 u98 98) u104 104)⟩,⟨(R u21 Z1162 21),Z3337,(R Z6875 u118 118),(R u21 Z1162 21)⟩,⟨Z1606,Z3716,(R (R Z7200 u74 74) u80 80),Z1606⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z2451,(R Z6008 u110 110),(R (R Z7467 u80 80) u104 104)⟩,⟨(R (R u82 (R Z934 u66 66) 82) u86 86),Z2892,(R (R Z6748 u74 74) u77 77),(R (R Z7770 u104 104) u110 110)⟩,⟨(R (R Z1250 u72 72) u86 86),Z3441,(R Z7064 u77 77),(R (R Z1250 u72 72) u86 86)⟩,⟨(R (R Z1788 u36 36) u39 39),Z3789,(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R (R Z1788 u36 36) u39 39)⟩⟩,⟨⟨(R Z480 u14 14),(R Z2563 u18 18),(R (R Z6223 u74 74) u118 118),(R Z7643 u98 98)⟩,⟨(R u82 Z1016 82),(R u121 Z2977 121),(R Z6784 u80 80),(R Z7810 u104 104)⟩,⟨(R u27 Z1368 27),Z3545,(R Z7132 u98 98),(R u27 Z1368 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3840,(R (R Z7281 u74 74) u110 110),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z2284 37),(R (R Z4742 u8 8) u72 72),(R (R Z7364 u77 77) u110 110)⟩,⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z2672 u36 36) u56 56),(R (R Z6547 u98 98) u110 110),Z7680⟩,⟨(R u21 (R Z1066 u5 5) 21),Z3211,Z6854,(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u91 Z1430 91),Z3663,(R (R (R Z7178 u74 74) u77 77) u98 98),(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2404 u39 39),(R (R Z4962 u56 56) u86 86),(R (R (R Z7445 u80 80) u98 98) u104 104)⟩,⟨(R (R Z774 u77 77) u80 80),Z2806,(R Z6702 u118 118),(R (R (R (R Z7751 u44 44) u98 98) u108 108) u118 118)⟩,⟨Z1182,Z3353,(R Z6882 u118 118),Z1182⟩,⟨(R u94 Z1643 94),Z3742,(R Z7233 u74 74),(R u94 Z1643 94)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u57 Z2490 57),(R Z6145 u110 110),(R (R (R Z7472 u44 44) u80 80) u108 108)⟩,⟨(R u91 Z971 91),(R u57 Z2929 57),(R (R Z6758 u74 74) u110 110),(R Z7782 u110 110)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3449,(R (R Z7076 u80 80) u110 110),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z1817 u97 97) u103 103),Z3810,(R (R (R Z7269 u74 74) u104 104) u118 118),(R (R Z1817 u97 97) u103 103)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z2588 u98 98) u118 118),(R Z6260 u77 77),(R Z7648 u98 98)⟩,⟨Z1025,(R u57 (R u27 Z3015 27) 57),(R Z6788 u80 80),(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118)⟩,⟨(R u91 Z1381 91),Z3568,(R (R Z7138 u44 44) u108 108),(R u91 Z1381 91)⟩,⟨(R u121 Z2106 121),Z3861,(R (R (R Z7299 u77 77) u80 80) u104 104),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z2291 37),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R (R Z7374 u77 77) u104 104) u118 118)⟩,⟨(R (R Z640 u5 5) u14 14),Z2690,Z6594,(R (R Z7738 u98 98) u118 118)⟩,⟨Z1148,Z3251,(R Z6862 u104 104),Z1148⟩,⟨(R u94 (R Z1548 u86 86) 94),Z3689,(R (R Z7184 u74 74) u77 77),(R u94 (R Z1548 u86 86) 94)⟩⟩,⟨⟨(R u65 Z126 65),Z2435,(R (R Z5505 u56 56) u86 86),(R (R (R Z7450 u80 80) u98 98) u118 118)⟩,⟨(R (R Z803 u8 8) u14 14),(R (R Z2831 u39 39) u56 56),(R Z6733 u80 80),(R (R Z7755 u98 98) u110 110)⟩,⟨Z1194,Z3388,(R Z7048 u74 74),Z1194⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3750,(R (R (R Z7251 u74 74) u98 98) u110 110),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z2537 u97 97) u117 117),(R (R Z6195 u74 74) u98 98),(R (R Z7477 u80 80) u110 110)⟩,⟨(R u91 Z980 91),(R u121 Z2943 121),(R (R Z6769 u77 77) u98 98),(R (R (R Z7799 u44 44) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3508,(R (R Z7111 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1867 u98 98) u104 104),Z3820,(R (R (R Z7273 u44 44) u74 74) u108 108),(R (R Z1867 u98 98) u104 104)⟩⟩,⟨⟨(R u91 Z544 91),Z2616,(R (R Z6309 u80 80) u98 98),(R Z7654 u110 110)⟩,⟨(R u82 Z1029 82),Z3074,(R Z6792 u80 80),(R (R Z7826 u44 44) u108 108)⟩,⟨(R u91 Z1388 91),Z3593,(R (R (R Z7152 u44 44) u108 108) u110 110),(R u91 Z1388 91)⟩,⟨Z2135,Z3875,(R (R Z7306 u77 77) u80 80),Z2135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2170,(R (R (R Z4011 u8 8) u36 36) u72 72),(R (R (R Z7354 u77 77) u98 98) u104 104)⟩,⟨Z565,Z2627,(R Z6333 u80 80),(R (R (R Z7670 u44 44) u108 108) u118 118)⟩,⟨Z1035,(R u57 Z3112 57),(R (R Z6840 u98 98) u104 104),(R Z7835 u110 110)⟩,⟨(R u27 Z1398 27),Z3635,(R Z7159 u110 110),(R u27 Z1398 27)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z2351 u14 14) u38 38),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z7390 u77 77)⟩,⟨Z728,(R u37 (R u21 Z2710 21) 37),(R (R (R Z6629 u44 44) u108 108) u110 110),(R (R Z7743 u98 98) u104 104)⟩,⟨Z1156,Z3319,(R (R Z6871 u110 110) u118 118),Z1156⟩,⟨(R u91 Z1586 91),Z3696,(R (R (R Z7196 u74 74) u80 80) u110 110),(R u91 Z1586 91)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z2444,(R Z5990 u98 98),(R (R (R Z7462 u80 80) u104 104) u110 110)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2857 u103 103),Z6744,(R (R Z7763 u98 98) u118 118)⟩,⟨(R (R Z1227 u8 8) u56 56),Z3420,(R (R Z7058 u77 77) u98 98),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1765,Z3784,(R (R (R Z7258 u44 44) u74 74) u108 108),Z1765⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z2552,(R (R Z6210 u74 74) u110 110),(R Z7482 u80 80)⟩,⟨Z1008,(R u57 Z2953 57),(R (R Z6776 u77 77) u118 118),(R (R Z7804 u104 104) u110 110)⟩,⟨(R (R Z1329 u18 18) u30 30),Z3519,(R Z7128 u98 98),(R (R Z1329 u18 18) u30 30)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3833,(R (R Z7278 u74 74) u110 110),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z2219 u108 108),(R (R (R Z4736 u8 8) u72 72) u86 86),(R (R (R Z7359 u77 77) u98 98) u118 118)⟩,⟨(R Z588 u44 44),Z2647,(R Z6536 u98 98),(R (R Z7675 u110 110) u118 118)⟩,⟨(R u21 Z1047 21),Z3172,(R (R Z6845 u98 98) u118 118),(R u21 Z1047 21)⟩,⟨(R u91 Z1423 91),Z3642,Z7165,(R u91 Z1423 91)⟩⟩,⟨⟨(R u1 Z101 1),Z2389,(R (R Z4895 u8 8) u72 72),(R (R Z7428 u80 80) u110 110)⟩,⟨Z768,(R (R Z2774 u38 38) u56 56),(R (R Z6664 u110 110) u118 118),(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110)⟩,⟨(R u21 Z1164 21),Z3341,Z6876,(R u21 Z1164 21)⟩,⟨Z1614,Z3718,(R (R Z7201 u74 74) u80 80),Z1614⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z2455,(R Z6020 u118 118),(R (R (R (R Z7468 u44 44) u80 80) u108 108) u110 110)⟩,⟨(R (R u82 (R Z935 u66 66) 82) u86 86),Z2894,(R (R Z6749 u74 74) u80 80),(R Z7771 u104 104)⟩,⟨(R (R Z1251 u72 72) u86 86),Z3443,(R Z7070 u80 80),(R (R Z1251 u72 72) u86 86)⟩,⟨(R (R Z1813 u97 97) u103 103),Z3791,(R (R (R Z7266 u74 74) u104 104) u110 110),(R (R Z1813 u97 97) u103 103)⟩⟩,⟨⟨(R Z481 u14 14),(R Z2565 u18 18),(R (R Z6224 u74 74) u118 118),(R (R (R Z7645 u44 44) u98 98) u108 108)⟩,⟨(R u82 Z1018 82),(R u57 (R u27 Z3003 27) 57),(R (R Z6785 u80 80) u104 104),(R (R Z7812 u104 104) u118 118)⟩,⟨(R u27 Z1377 27),Z3550,(R Z7133 u98 98),(R u27 Z1377 27)⟩,⟨(R u57 Z2067 57),Z3854,(R Z7285 u74 74),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z2285 37),(R (R Z4777 u8 8) u72 72),(R (R (R (R Z7370 u44 44) u77 77) u104 104) u108 108)⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z2685,(R Z6572 u104 104),(R (R (R Z7734 u44 44) u98 98) u108 108)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3219,(R (R (R Z6856 u44 44) u104 104) u108 108),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1470 u30 30),Z3665,(R (R Z7179 u74 74) u77 77),(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z117 65),Z2418,(R Z4963 u86 86),(R (R (R (R Z7446 u44 44) u80 80) u98 98) u108 108)⟩,⟨Z784,(R (R Z2827 u39 39) u56 56),(R Z6704 u118 118),(R (R (R Z7752 u44 44) u98 98) u108 108)⟩,⟨Z1183,Z3359,(R (R Z7037 u74 74) u77 77),Z1183⟩,⟨(R u94 Z1647 94),Z3743,(R (R Z7248 u74 74) u98 98),(R u94 Z1647 94)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R u121 Z2516 121),(R Z6147 u110 110),(R (R Z7474 u80 80) u110 110)⟩,⟨(R u91 Z973 91),(R u121 Z2931 121),(R Z6760 u74 74),Z7787⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3469,(R Z7077 u80 80),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z1854,Z3811,(R (R Z7270 u74 74) u104 104),Z1854⟩⟩,⟨⟨(R u27 Z522 27),Z2594,(R (R (R Z6266 u44 44) u77 77) u108 108),(R (R Z7649 u98 98) u118 118)⟩,⟨(R u82 Z1026 82),(R u121 (R u91 Z3038 91) 121),(R Z6789 u80 80),(R (R (R Z7821 u44 44) u108 108) u110 110)⟩,⟨(R u91 Z1383 91),Z3572,(R Z7139 u110 110),(R u91 Z1383 91)⟩,⟨Z2122,Z3866,(R (R (R (R Z7300 u44 44) u77 77) u80 80) u108 108),Z2122⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z2294 37),(R (R (R Z4834 u8 8) u56 56) u72 72),(R (R (R (R Z7380 u44 44) u77 77) u108 108) u118 118)⟩,⟨(R (R Z643 u5 5) u14 14),Z2696,(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z7739 u98 98)⟩,⟨(R u21 Z1149 21),Z3260,(R (R (R Z6863 u44 44) u108 108) u110 110),(R u21 Z1149 21)⟩,⟨(R u27 Z1554 27),Z3690,(R (R Z7186 u74 74) u77 77),(R u27 Z1554 27)⟩⟩,⟨⟨(R u65 Z127 65),Z2437,(R Z5968 u77 77),(R (R Z7451 u80 80) u98 98)⟩,⟨Z830,Z2839,Z6736,(R (R (R Z7756 u98 98) u110 110) u118 118)⟩,⟨(R Z1196 u85 85),Z3390,(R Z7049 u74 74),(R Z1196 u85 85)⟩,⟨(R (R Z1733 u36 36) u38 38),Z3756,(R (R Z7252 u74 74) u98 98),(R (R Z1733 u36 36) u38 38)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z2541,(R Z6198 u74 74),(R (R Z7478 u80 80) u110 110)⟩,⟨Z985,(R u121 Z2945 121),(R Z6770 u77 77),(R (R (R (R Z7800 u44 44) u104 104) u108 108) u118 118)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3509,(R Z7112 u110 110),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z3823,(R (R (R Z7274 u44 44) u74 74) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z546 91),Z2618,(R (R (R Z6322 u44 44) u80 80) u108 108),Z7655⟩,⟨(R u82 Z1030 82),(R Z3075 u44 44),(R Z6819 u98 98),(R (R (R Z7827 u44 44) u108 108) u118 118)⟩,⟨(R u91 Z1390 91),Z3613,(R (R Z7154 u44 44) u108 108),(R u91 Z1390 91)⟩,⟨Z2137,Z3881,(R (R Z7333 u77 77) u98 98),Z2137⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2193 u44 44),(R (R Z4023 u8 8) u72 72),(R (R (R (R Z7355 u44 44) u77 77) u98 98) u108 108)⟩,⟨Z570,Z2642,(R (R Z6340 u80 80) u118 118),(R (R Z7671 u44 44) u108 108)⟩,⟨Z1040,(R u57 Z3117 57),(R (R (R Z6841 u44 44) u98 98) u108 108),(R Z7836 u110 110)⟩,⟨(R u27 Z1399 27),Z3637,(R (R Z7160 u110 110) u118 118),(R u27 Z1399 27)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z2353 u14 14) u38 38),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R (R Z7424 u80 80) u98 98)⟩,⟨Z729,(R u37 (R u21 Z2716 21) 37),(R (R (R Z6631 u44 44) u108 108) u110 110),(R (R Z7744 u98 98) u104 104)⟩,⟨Z1158,Z3326,(R Z6872 u110 110),Z1158⟩,⟨(R u91 Z1592 91),Z3708,(R (R Z7198 u74 74) u80 80),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z2449,Z5994,(R (R Z7464 u80 80) u104 104)⟩,⟨(R (R u82 (R Z930 u66 66) 82) u86 86),(R (R Z2858 u103 103) u117 117),(R Z6745 u118 118),(R (R Z7766 u98 98) u118 118)⟩,⟨(R (R Z1248 u72 72) u86 86),Z3432,(R (R Z7062 u77 77) u110 110),(R (R Z1248 u72 72) u86 86)⟩,⟨(R (R Z1786 u36 36) u39 39),Z3786,(R Z7261 u74 74),(R (R Z1786 u36 36) u39 39)⟩⟩,⟨⟨(R u1 Z411 1),Z2553,(R (R Z6221 u74 74) u118 118),(R (R Z7483 u80 80) u118 118)⟩,⟨(R Z1011 u18 18),(R u57 Z2954 57),(R Z6777 u77 77),(R (R (R Z7805 u104 104) u110 110) u118 118)⟩,⟨(R u94 (R u82 Z1344 82) 94),Z3521,(R (R (R Z7130 u44 44) u98 98) u108 108),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z3835,(R (R Z7279 u74 74) u110 110),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 Z2278 37),(R (R Z4739 u8 8) u72 72),(R (R Z7360 u77 77) u98 98)⟩,⟨(R (R Z612 u74 74) u80 80),Z2651,(R (R Z6540 u98 98) u104 104),(R Z7676 u110 110)⟩,⟨(R u21 Z1051 21),Z3175,(R Z6846 u98 98),(R u21 Z1051 21)⟩,⟨(R u91 Z1426 91),Z3645,(R (R (R Z7173 u74 74) u77 77) u80 80),(R u91 Z1426 91)⟩⟩,⟨⟨(R u1 Z103 1),Z2394,(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z7429 u80 80)⟩,⟨Z770,(R (R Z2776 u38 38) u56 56),(R Z6666 u110 110),(R (R (R Z7749 u44 44) u98 98) u108 108)⟩,⟨Z1180,Z3351,(R Z6878 u118 118),Z1180⟩,⟨Z1626,Z3721,(R (R Z7228 u74 74) u98 98),Z1626⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R (R Z2483 u80 80) u104 104) u108 108) u110 110),Z6022,(R (R (R Z7469 u44 44) u80 80) u108 108)⟩,⟨(R u27 Z945 27),Z2903,(R Z6755 u74 74),(R (R (R Z7776 u44 44) u108 108) u110 110)⟩,⟨(R Z1252 u72 72),Z3445,(R (R Z7072 u80 80) u98 98),(R Z1252 u72 72)⟩,⟨(R (R Z1814 u97 97) u103 103),Z3792,(R (R Z7267 u74 74) u104 104),(R (R Z1814 u97 97) u103 103)⟩⟩,⟨⟨(R Z484 u14 14),(R u82 Z2571 82),(R Z6226 u74 74),(R (R Z7646 u98 98) u110 110)⟩,⟨(R u82 Z1019 82),(R u57 (R u27 Z3012 27) 57),(R (R (R Z6786 u44 44) u80 80) u108 108),(R (R (R Z7818 u44 44) u108 108) u110 110)⟩,⟨(R u91 Z1378 91),Z3551,(R (R Z7134 u98 98) u118 118),(R u91 Z1378 91)⟩,⟨(R u57 Z2070 57),Z3858,(R (R Z7287 u74 74) u118 118),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z2287 37),(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),(R (R (R Z7371 u77 77) u104 104) u110 110)⟩,⟨Z634,Z2686,(R Z6578 u110 110),(R (R Z7735 u98 98) u110 110)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z3232,(R (R Z6857 u104 104) u110 110),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1499 u77 77) u85 85),Z3666,(R (R (R (R Z7181 u44 44) u74 74) u77 77) u108 108),(R (R Z1499 u77 77) u85 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2430 u103 103) u109 109),(R (R Z5466 u36 36) u86 86),(R (R (R Z7447 u80 80) u98 98) u110 110)⟩,⟨Z787,(R (R Z2829 u39 39) u56 56),(R Z6731 u74 74),(R (R (R Z7753 u44 44) u98 98) u108 108)⟩,⟨Z1184,Z3382,(R (R (R Z7046 u44 44) u74 74) u108 108),Z1184⟩,⟨Z1650,Z3746,(R (R (R Z7249 u74 74) u98 98) u104 104),Z1650⟩⟩,⟨⟨Z300,(R u121 Z2523 121),(R (R Z6170 u74 74) u77 77),(R (R Z7475 u80 80) u110 110)⟩,⟨(R u91 Z977 91),(R u121 Z2933 121),(R (R Z6761 u74 74) u118 118),(R (R (R (R Z7797 u44 44) u104 104) u108 108) u110 110)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3472,(R Z7078 u80 80),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z3813,(R (R Z7271 u74 74) u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩⟩,⟨⟨(R u27 Z531 27),Z2600,(R Z6286 u77 77),(R Z7650 u98 98)⟩,⟨(R u82 Z1027 82),(R u121 (R u91 Z3040 91) 121),(R (R Z6790 u80 80) u118 118),(R (R (R Z7822 u44 44) u108 108) u110 110)⟩,⟨(R u91 Z1384 91),Z3574,Z7140,(R u91 Z1384 91)⟩,⟨Z2126,Z3868,(R (R (R Z7301 u77 77) u80 80) u110 110),Z2126⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z2296 37),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R (R Z7381 u44 44) u77 77) u108 108)⟩,⟨Z724,(R u37 Z2703 37),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z7740 u98 98)⟩,⟨(R u21 Z1150 21),Z3267,(R (R (R Z6866 u44 44) u108 108) u118 118),(R u21 Z1150 21)⟩,⟨(R u27 Z1564 27),Z3691,(R (R (R Z7192 u74 74) u80 80) u98 98),(R u27 Z1564 27)⟩⟩,⟨⟨(R u65 Z129 65),Z2438,(R Z5969 u80 80),(R (R Z7452 u80 80) u98 98)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2853 u103 103) u117 117),(R Z6738 u98 98),(R (R Z7757 u98 98) u110 110)⟩,⟨Z1201,Z3413,(R (R Z7050 u74 74) u118 118),Z1201⟩,⟨(R (R Z1734 u36 36) u38 38),Z3763,(R (R (R Z7254 u74 74) u98 98) u118 118),(R (R Z1734 u36 36) u38 38)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z2542,(R (R Z6204 u74 74) u104 104),(R Z7479 u80 80)⟩,⟨Z989,(R u57 Z2948 57),(R (R Z6771 u77 77) u104 104),(R (R (R Z7801 u44 44) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3512,Z7113,(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1885 37),Z3824,(R (R (R (R Z7275 u44 44) u74 74) u108 108) u118 118),(R u37 Z1885 37)⟩⟩,⟨⟨(R u91 Z548 91),Z2620,(R (R Z6325 u80 80) u110 110),(R (R (R Z7660 u44 44) u104 104) u108 108)⟩,⟨(R u82 Z1031 82),(R Z3076 u44 44),(R (R Z6822 u44 44) u108 108),(R (R (R Z7830 u44 44) u108 108) u118 118)⟩,⟨(R u91 Z1391 91),Z3620,(R (R (R Z7155 u44 44) u108 108) u118 118),(R u91 Z1391 91)⟩,⟨(R Z2140 u44 44),Z3882,(R (R (R Z7336 u44 44) u77 77) u108 108),(R Z2140 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12588 ok12588)
