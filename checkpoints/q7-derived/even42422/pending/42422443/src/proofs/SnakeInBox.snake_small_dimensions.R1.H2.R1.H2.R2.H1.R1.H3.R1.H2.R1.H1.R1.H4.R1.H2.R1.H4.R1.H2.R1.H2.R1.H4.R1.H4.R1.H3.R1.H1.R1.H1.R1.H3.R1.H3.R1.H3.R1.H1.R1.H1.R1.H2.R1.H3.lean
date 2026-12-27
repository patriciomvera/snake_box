import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 57349) (lf 57349)) (node (lf 12550774947) (lf 1008893188150378520) (lf 12550774947) (lf 12550774947)) (node (lf 8486430125394151096454) (lf 135805256138820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153054011731837104) (lf 891816085010546748) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1206988891270258698) (lf 123158389784600) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849705) (lf 1008911880922071080) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 891787498379329544) (lf 1761367) (lf 1761367)) (lf 8389615675)) (node (node (lf 10268893321) (lf 1116999922052169780) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 131955624050772) (lf 12953526441) (lf 12953526441)) (node (lf 59930162520133) (lf 8781650055176219508748) (lf 59930162520133) (lf 59930162520133)) (lf 141304358904001)) (node (node (lf 1297071879269629980) (lf 138554572824700) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4228341791) (lf 12013649934) (lf 4228341791) (lf 4228341791)) (node (lf 7449976939) (lf 1062937480237973536) (lf 7449976939) (lf 7449976939)) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 12684992653) (lf 900806797361922076) (lf 12684992653) (lf 12684992653)) (node (lf 1679555) (lf 5239505895649074839560) (lf 1679555) (lf 1679555)) (node (lf 1859795) (lf 1062958370958917700) (lf 1859795) (lf 1859795))) (node (node (lf 87420906365063) (lf 1135014318951071772) (lf 87420906365063) (lf 87420906365063)) (node (lf 8855301943827497287824) (lf 1080969475228434476) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 189124053745688) (lf 6493893502061884063756) (lf 189124053745688) (lf 189124053745688)) (lf 8658067517)) (node (node (lf 33537319477261) (lf 1035935129564659776) (lf 33537319477261) (lf 33537319477261)) (node (lf 2056379) (lf 1117024663211278420) (lf 2056379) (lf 2056379)) (node (lf 1892455) (lf 122055320911886) (lf 1892455) (lf 1892455)) (lf 9482761497348356702400)) (node (node (lf 123705863905425) (lf 864777999537930270) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356260897) (lf 1112492472791433248) (lf 35738356260897) (lf 35738356260897)) (node (lf 68726792429613) (lf 130853695766576) (lf 68726792429613) (lf 68726792429613)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 900825489059872796) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 7305550239107557474312) (lf 5436465167) (lf 5436465167)) (node (lf 16712114405) (lf 1153030364848586822) (lf 16712114405) (lf 16712114405))) (node (node (lf 97317584773257) (lf 954870334661230632) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098981675520925874) (lf 9150422829054728552500) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825364451415) (lf 108861046964236) (lf 69825364451415) (lf 69825364451415)) (lf 1153060609204256956)) (node (node (lf 18144022421519) (lf 1035944475614822484) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 1144050660901109880) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1908841) (lf 999877188910612494) (lf 1908841) (lf 1908841)) (lf 3293453)) (node (node (lf 11745435815) (lf 109964048859200) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 974928) (lf 106115557171377) (lf 106115557171377)) (node (lf 9298240007367613317292) (lf 17180917828) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 116561319952468) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959783715618958) (lf 1144046257217454108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 22549241934) (lf 9127460872) (lf 22549241934) (lf 22549241934)) (lf 2023655)) (node (node (lf 1237015) (lf 1135014320024813612) (lf 1237015) (lf 1237015)) (node (lf 9076653869361316282518) (lf 9298276008120105762874) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 76971183210508) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841401)) (node (node (lf 122608365609119) (lf 16107962563) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 9396215820) (lf 139101174472861) (lf 139101174472861)) (node (lf 132506789388489) (lf 108862389141536) (lf 132506789388489) (lf 132506789388489)) (lf 3326241)) (node (node (lf 10920940896786848227366) (lf 125359359131748) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 565315) (lf 17181335680) (lf 565315) (lf 565315)) (node (lf 8855513644349823500462) (lf 130857453863016) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162463)))) (node (node (node (node (lf 90119) (lf 3260781) (lf 90119) (lf 90119)) (node (lf 128654538801314) (lf 1008908581313396760) (lf 128654538801314) (lf 128654538801314)) (node (lf 15570903238) (lf 135802974240838) (lf 15570903238) (lf 15570903238)) (node (lf 111830139851395718072385586) (lf 1153024867290349628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552868493) (lf 1135014318682636312) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766697) (lf 131954818482216) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 8781541966586139164680) (lf 118211661586583) (lf 118211661586583)) (lf 8255266875)) (node (node (lf 12416393353) (lf 963877535123947578) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 138553499123836) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418583777378) (lf 720654010268516366) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304224686305)) (node (node (lf 123705863954589) (lf 1144052856904466556) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 98415820701710) (lf 8523341855) (lf 8523341855)) (node (lf 8255299691) (lf 8781541979780278698016) (lf 8255299691) (lf 8255299691)) (lf 3424567))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 900812294920142876) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794255) (lf 7305541231908302716936) (lf 1794255) (lf 1794255)) (node (lf 2007157) (lf 127550328799300) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786694) (lf 109964250300446) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 417827) (lf 1144024268058640428) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 8190993956846249820172) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 1279055281669775372) (lf 1144021520621748288) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 68723839311931) (lf 1117015867252473942) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029808365639) (lf 140747018862606) (lf 61029808365639) (lf 61029808365639)) (lf 3326211)) (node (node (lf 8264866511433774596240) (lf 864783497096069160) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567473) (lf 1062947929088426016) (lf 70922862567473) (lf 70922862567473)) (node (lf 1639378441399468076) (lf 12617121852) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3178821))) (node (node (node (lf 13355835527) (lf 117660831105035) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 123158725361692) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862223) (lf 8781289765007005958152) (lf 7449862223) (lf 7449862223)) (node (lf 16980549845) (lf 8781713137456840015942) (lf 16980549845) (lf 16980549845))) (node (node (lf 792721505079378056) (lf 1035935127954047016) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1515687) (lf 1135030263480287284) (lf 1515687) (lf 1515687)) (node (lf 12913148743045081579550) (lf 129751768203276) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 115457138711704186634747966)) (node (node (lf 52231030431759) (lf 1144030866671910996) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 12013600776) (lf 139101174472891) (lf 139101174472891)) (node (lf 66527500738601) (lf 1152999578522910734) (lf 66527500738601) (lf 66527500738601)) (lf 3244303)) (node (node (lf 15503515811) (lf 1035933477075992640) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 14899142750) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826438291503) (lf 129755660517446) (lf 69826438291503) (lf 69826438291503)) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 126456924602470) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 1008908581716049950) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 130851011411976) (lf 6107603027) (lf 6107603027)) (lf 70926621024313)) (node (node (lf 10671562903) (lf 109964250431534) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 1008923977160769600) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490593) (lf 1071933684510654476) (lf 141302345490593) (lf 141302345490593)) (lf 1729453183866994808)) (node (node (lf 14966579343) (lf 138553499082876) (lf 14966579343) (lf 14966579343)) (node (lf 139100905906333) (lf 1112492471449255948) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108474212521) (lf 129753110380576) (lf 128108474212521) (lf 128108474212521)) (lf 3522857)) (node (node (lf 128104447402121) (lf 138553498665084) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 103366106054716) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 846773491532791856) (lf 132507192107241) (lf 132507192107241)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 123158725328920) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 135805256138832) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007251) (lf 999902477678149692) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453732493) (lf 878307490923020316) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833297) (lf 1080989266169593896) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108003719927611542) (lf 1071931485487497224) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114816731)) (node (node (lf 14698143901) (lf 1116999922454822970) (lf 14698143901) (lf 14698143901)) (node (lf 11585104751533025091634) (lf 1117019164847833190) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 130307766132963) (lf 8560009904213916385294) (lf 130307766132963) (lf 130307766132963)) (lf 141303956250817)) (node (node (lf 123705863954577) (lf 810733704497758236) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 1062947927880466446) (lf 17114341567) (lf 17114341567)) (node (lf 16040943843) (lf 8707908125872637149216) (lf 16040943843) (lf 16040943843)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1008905283046899740) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 8707493781512778776584) (lf 1925339) (lf 1925339)) (node (lf 8121131061) (lf 1062971565098647620) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520417992845) (lf 1116999920575774750) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466531) (lf 1008905284254859310) (lf 1466531) (lf 1466531)) (node (lf 6107602973) (lf 87970325725196) (lf 6107602973) (lf 6107602973)) (lf 141304224719037)) (node (node (lf 1286285) (lf 125357748936804) (lf 1286285) (lf 1286285)) (node (lf 68723570860061) (lf 138554573062268) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777095) (lf 846754799835119630) (lf 131407277777095) (lf 131407277777095)) (lf 3178761)) (node (node (lf 8265006124671490523280) (lf 131952670801960) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96716463925156082222497824) (lf 12617932860) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132507057627309) (lf 130854501072956) (lf 132507057627309) (lf 132507057627309)) (lf 3293509))) (node (node (node (lf 1188963496369373188) (lf 107212853870620) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403519221903) (lf 1135017067730141212) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 720650712538939400) (lf 16040714439) (lf 16040714439)) (node (lf 16443416757) (lf 1153043558988234832) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147957893) (lf 1135014319756378152) (lf 12147957893) (lf 12147957893)) (node (lf 1466535) (lf 123158725607482) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 7305703363693911605260) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887647)) (node (node (lf 10805829783) (lf 131955758227542) (lf 10805829783) (lf 10805829783)) (node (lf 103916399599773) (lf 74774777298952) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835916005) (lf 1062927584633421838) (lf 136904835916005) (lf 136904835916005)) (lf 3490073)) (node (node (lf 8486285992611741450374) (lf 1144019868133081152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 15838576691) (lf 141300197630113) (lf 141300197630113)) (node (lf 13503584176538181550126) (lf 15570108496) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3195219))) (node (node (node (lf 7379454317793297612932) (lf 136352529252472) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 7084324435803647606824) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698602707) (lf 846751501300236296) (lf 14698602707) (lf 14698602707)) (lf 141303956185273)) (node (node (lf 963857191877664902) (lf 1116999921649516590) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8120705081) (lf 1135030264285593664) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668512) (lf 8707754992490189996044) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002361)) (node (node (lf 8191210140627843072142) (lf 1117018065000661092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 891811141905858572) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835670185) (lf 8707655924293503942688) (lf 136904835670185) (lf 136904835670185)) (lf 3506479)) (node (node (lf 128105521160329) (lf 136355549151352) (lf 128105521160329) (lf 128105521160329)) (node (lf 1459212463387459588) (lf 108863664209988) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132507192074417) (lf 1044931877553078320) (lf 132507192074417) (lf 132507192074417)) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 59927477723149) (lf 1135030261601239064) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 1071984262649856104) (lf 647179) (lf 647179)) (node (lf 2023603) (lf 1153024867290447932) (lf 2023603) (lf 2023603))) (node (node (lf 9961593097067773902854) (lf 123158389817372) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7084346957107568115856) (lf 900815594528817196) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120885273) (lf 8707908112678497615880) (lf 8120885273) (lf 8120885273)) (lf 70926889607277)) (node (node (lf 119859250970780) (lf 954870336271843392) (lf 119859250970780) (lf 119859250970780)) (node (lf 1548475) (lf 1008923978502946900) (lf 1548475) (lf 1548475)) (node (lf 129757943210210) (lf 103363622961166) (lf 129757943210210) (lf 129757943210210)) (lf 9482770506747171700928)) (node (node (lf 106113677893777) (lf 123155772473372) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 12013797408) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 11811815472) (lf 1941613) (lf 1941613)) (lf 3277117))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 61027123601455) (lf 1080966175619760156) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 78074452492296) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 1071986461069115460) (lf 7852564565) (lf 7852564565))) (node (node (lf 97317584773263) (lf 878300894658461736) (lf 97317584773263) (lf 97317584773263)) (node (lf 1387172460663054386) (lf 9150422825756193669166) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 191321063718940) (lf 8191075021639542636556) (lf 191321063718940) (lf 191321063718940)) (lf 9445872513900345131196)) (node (node (lf 12684894365) (lf 138551888470140) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311901) (lf 1117024664285020260) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266394310) (lf 8560136005003482988558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178765)) (node (node (lf 3154452519) (lf 123156980432942) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744829) (lf 2023492) (lf 141300197744829) (lf 141300197744829)) (node (lf 9298240007368016167084) (lf 14898937924) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 107214867136570) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583343) (lf 1080989265364287516) (lf 16040583343) (lf 16040583343)) (node (lf 16040714383) (lf 96766150443016) (lf 16040714383) (lf 16040714383)) (node (lf 974951) (lf 8707908159957497610334) (lf 974951) (lf 974951))) (node (node (lf 116558702772356) (lf 123158389948460) (lf 116558702772356) (lf 116558702772356)) (node (lf 2023615) (lf 1117015865373425722) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 7305757406889440149516) (lf 122610245099679) (lf 122610245099679)) (lf 9445881521099733975230)) (node (node (lf 88521357582479) (lf 125359359549540) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 806232303625043980) (lf 106115557138589) (lf 106115557138589)) (node (lf 132506789404841) (lf 8781713106670514438158) (lf 132506789404841) (lf 132506789404841)) (lf 3490079)) (node (node (lf 57727112241161) (lf 16107765904) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595480224) (lf 15972810803) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203907735727) (lf 127558247841886) (lf 140203907735727) (lf 140203907735727)) (lf 3244381))) (node (node (node (lf 122891) (lf 878294296514854936) (lf 122891) (lf 122891)) (node (lf 97318524526737) (lf 7084360464600666636328) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704933445) (lf 999873890375729160) (lf 5704933445) (lf 5704933445)) (lf 1121531563521933496)) (node (node (lf 2214797321) (lf 123158390014004) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 1144046259633373248) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 1044912086343876620) (lf 15772459235) (lf 15772459235)) (lf 141304358969585)) (node (node (lf 35736342749209) (lf 1117019164512288870) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 1062947927746248716) (lf 4362592315) (lf 4362592315)) (node (lf 9150634525732254580904) (lf 891800691847757856) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375413)) (node (node (lf 1044936279962468488) (lf 1144050654458658936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027664488512300269574) (lf 16576544836) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141303419347121) (lf 8781541988576371720240) (lf 141303419347121) (lf 141303419347121)) (lf 3506535))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 15772115117) (lf 6862999526919656341528) (lf 15772115117) (lf 15772115117)) (node (lf 8486466154191170060422) (lf 129754385449028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153054011731804336) (lf 1044938474622844988) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 9887652997285959254020) (lf 1035935126880305176) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783057) (lf 123158725460008) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839151175) (lf 8191246156226359771144) (lf 5839151175) (lf 5839151175)) (lf 8523833451)) (node (node (lf 88520954929289) (lf 1135014320561684532) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 123159665246294) (lf 12953526425) (lf 12953526425)) (node (lf 59930430971973) (lf 9445777877827245113356) (lf 59930430971973) (lf 59930430971973)) (lf 141304358772929)) (node (node (lf 1297071879269629976) (lf 139654084452478) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523341883) (lf 16577052686) (lf 8523341883) (lf 8523341883)) (node (lf 7315742819) (lf 1071944679626932256) (lf 7315742819) (lf 7315742819)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 15906349229) (lf 1008893188418813980) (lf 15906349229) (lf 15906349229)) (node (lf 1794253) (lf 5903588682303826657288) (lf 1794253) (lf 1794253)) (node (lf 1859763) (lf 1071965570347876420) (lf 1859763) (lf 1859763))) (node (node (lf 96217938927759) (lf 1144021518205829148) (lf 96217938927759) (lf 96217938927759)) (node (lf 8855301943827363070096) (lf 1026930677746794540) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1794139) (lf 639588117464072204) (lf 1794139) (lf 1794139)) (lf 8389566573)) (node (node (lf 2214830093) (lf 131954483134528) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 1135039061720793172) (lf 1548349) (lf 1548349)) (node (lf 57731273482311) (lf 127552879132686) (lf 57731273482311) (lf 57731273482311)) (lf 3162371)) (node (node (lf 123708011454617) (lf 123155906691102) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 98417028661280) (lf 35738222010417) (lf 35738222010417)) (node (lf 1639378441399517284) (lf 140749300564016) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 12819243183) (lf 7896071240443822080028) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8190993954647226564616) (lf 6375989319) (lf 6375989319)) (node (lf 16712114389) (lf 8707863110767084290118) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 963877533915988008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123072213014) (lf 1008911881727377460) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364451359) (lf 9395896332) (lf 69825364451359) (lf 69825364451359)) (lf 2089087)) (node (node (lf 34636831121423) (lf 131955624009812) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 1144052859924365436) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500755045) (lf 1044913185855406094) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 11342766215) (lf 963875883037933632) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 2023504) (lf 106115557171361) (lf 106115557171361)) (node (lf 1957999) (lf 13288210502) (lf 1957999) (lf 1957999)) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 117660831580246) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 6862945487022662680606) (lf 1450033) (lf 1450033)) (node (lf 22549241934) (lf 122054918258696) (lf 22549241934) (lf 22549241934)) (lf 2023639)) (node (node (lf 2080579607) (lf 1144021519279570988) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 123158725656640) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 999876089398984716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841345)) (node (node (lf 10671546511) (lf 136354475827320) (lf 10671546511) (lf 10671546511)) (node (lf 103915996946589) (lf 16577036300) (lf 103915996946589) (lf 103915996946589)) (node (lf 132506789388457) (lf 10738073632) (lf 132506789388457) (lf 132506789388457)) (lf 3375401)) (node (node (lf 10920940896786378440712) (lf 126458870759526) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 581699) (lf 17181892736) (lf 581699) (lf 581699)) (node (lf 9372026984762365821102) (lf 140753058660456) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3211615)))) (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (node (lf 128655344124076) (lf 9150422813661565763608) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490503816) (lf 1062958375723958342) (lf 13490503816) (lf 13490503816)) (node (lf 2023669) (lf 891816085681651772) (lf 2023669) (lf 2023669))) (node (node (lf 774704907479523460) (lf 1144021517937393688) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390276241) (lf 1117002670025932840) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976533143) (lf 999873890375827464) (lf 122609976533143) (lf 122609976533143)) (lf 17114833147)) (node (node (lf 101715631349897) (lf 123158390063162) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 1035953272043389028) (lf 16711622809) (lf 16711622809)) (node (lf 13134568226422340206660) (lf 7305631307199385174030) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304224686273)) (node (node (lf 88521357598865) (lf 131951597060120) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575611) (lf 98415820800014) (lf 12953575611) (lf 12953575611)) (node (lf 13355992209000642732130) (lf 1044923081460154400) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3473719))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 1080956280014962716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925327) (lf 630578719991365640) (lf 1925327) (lf 1925327)) (node (lf 8389599349) (lf 129749620490308) (lf 8389599349) (lf 8389599349))) (node (node (lf 927837191354318991) (lf 123158389833758) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 417811) (lf 131956429127724) (lf 417811) (lf 417811)) (node (lf 1827035) (lf 8559928838321111941132) (lf 1827035) (lf 1827035)) (lf 141304224768189)) (node (node (lf 1319069) (lf 116561655914580) (lf 1319069) (lf 1319069)) (node (lf 33539064504349) (lf 131956697989220) (lf 33539064504349) (lf 33539064504349)) (node (lf 61029808136231) (lf 792711604306575374) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 8265006124671624773784) (lf 109962438246440) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 1112518861070893088) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091621) (lf 122058407919676) (lf 139104396091621) (lf 139104396091621)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 15033982987) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 1026930676673052700) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 87970057289736) (lf 6375989263) (lf 6375989263)) (node (lf 16980549813) (lf 9445795924111591833670) (lf 16980549813) (lf 16980549813))) (node (node (lf 792721505079361672) (lf 131952670171176) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515671) (lf 1135039059573309492) (lf 1515671) (lf 1515671)) (node (lf 12913288357382577569822) (lf 130851279847436) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 115457138711704186634616894)) (node (node (lf 10551816850933027094542) (lf 123159664312331) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 103916399665325) (lf 846775145363636232) (lf 103916399665325) (lf 103916399665325)) (node (lf 1621353597059760168) (lf 8191246159524894654478) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260687)) (node (node (lf 11745419399) (lf 131954281414720) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 16577708126) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584176538450182222) (lf 130855172161606) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3260753))) (node (node (node (lf 6198790635083801870468) (lf 16107307019) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416605737) (lf 8486340030305348829214) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 140746616209416) (lf 6107619411) (lf 6107619411)) (lf 113643749955258445950943288)) (node (node (lf 14429659287) (lf 1026927929101942830) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 9298122889031309770816) (lf 8120639541) (lf 8120639541)) (node (lf 17181712606) (lf 1152998479011282956) (lf 17181712606) (lf 17181712606)) (lf 1729453183866994752)) (node (node (lf 14966841503) (lf 139653010710654) (lf 14966841503) (lf 14966841503)) (node (lf 7084401006900703232156) (lf 76970377764876) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136905372803273) (lf 130852622024736) (lf 136905372803273) (lf 136905372803273)) (lf 3408175)) (node (node (lf 101716705222793) (lf 139653010292862) (lf 101716705222793) (lf 101716705222793)) (node (lf 1859779) (lf 135802303053884) (lf 1859779) (lf 1859779)) (node (lf 141303419363565) (lf 891809487940780080) (lf 141303419363565) (lf 141303419363565)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 1008922874964770840) (lf 33538393350157) (lf 33538393350157)) (node (lf 15570903176) (lf 129754385449040) (lf 15570903176) (lf 15570903176)) (node (lf 2007219) (lf 1044938474622943292) (lf 2007219) (lf 2007219))) (node (node (lf 918828892453707908) (lf 109964250284060) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751733905) (lf 1080990365681238056) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108007568553853078) (lf 8560289124092278980616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114816699)) (node (node (lf 14698373279) (lf 1135014320964337722) (lf 14698373279) (lf 14698373279)) (node (lf 1414197357364863026) (lf 136355549610104) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 134706081112293) (lf 8707583856803861233678) (lf 134706081112293) (lf 134706081112293)) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 837755302262030364) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 1112518859862933518) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 103365904662576) (lf 16846282987) (lf 16846282987)) (lf 3473723))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 900822190524940316) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398220994) (lf 8781280757807751200776) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8389566565) (lf 1071978764487606340) (lf 8389566565) (lf 8389566565))) (node (node (lf 97316511015053) (lf 1135014319085289502) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 1008908582789791790) (lf 1482805) (lf 1482805)) (node (lf 8389353501) (lf 720652910756888588) (lf 8389353501) (lf 8389353501)) (lf 141304224653501)) (node (node (lf 1548445) (lf 126457260564582) (lf 1548445) (lf 1548445)) (node (lf 35738221977645) (lf 139654084690046) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777063) (lf 7305757407988951777294) (lf 131407277777063) (lf 131407277777063)) (lf 3211529)) (node (node (lf 1368227) (lf 1134999474738790440) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241712) (lf 16577429564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127590573) (lf 140750105870396) (lf 139104127590573) (lf 139104127590573)) (lf 3342661))) (node (node (node (lf 1188972292462395396) (lf 107213659177000) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745419407) (lf 1144024266984898588) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 8191075019440519381000) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 1062977062656868432) (lf 2023543) (lf 2023543))) (node (node (lf 14295670937) (lf 1144021519011135528) (lf 14295670937) (lf 14295670937)) (node (lf 1466519) (lf 1080980471284400186) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 792710505600253964) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887615)) (node (node (lf 10805829775) (lf 1117010368419266646) (lf 10805829775) (lf 10805829775)) (node (lf 139100906021037) (lf 135798813491208) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608659657) (lf 8707863079980758712334) (lf 128108608659657) (lf 128108608659657)) (lf 3490077)) (node (node (lf 1384489) (lf 15034024080) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 15839158380) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735787) (lf 15838576720) (lf 140203907735787) (lf 140203907735787)) (lf 3227993))) (node (node (node (lf 7379454317793767399558) (lf 138551552508028) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369129474381414440) (lf 1008900885805629480) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1744981) (lf 846751502105542664) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 1253401) (lf 1135014320159031342) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 1080989267780206656) (lf 3825541145) (lf 3825541145)) (node (lf 17181712544) (lf 8781541968785162420236) (lf 17181712544) (lf 17181712544)) (lf 141304359002353)) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 1112497969007476748) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9150666052579048063176) (lf 846764695439769632) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211569)) (node (node (lf 828759099802173576) (lf 138554572406908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1459221259480481796) (lf 108859637678148) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 141303419363505) (lf 1062946276330995760) (lf 141303419363505) (lf 141303419363505)) (lf 3359079)))) (node (node (node (node (lf 106663500628100) (lf 3359091) (lf 106663500628100) (lf 106663500628100)) (node (lf 12685025453) (lf 1080989265095852056) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 1112519965414375528) (lf 876635) (lf 876635)) (node (lf 2056419) (lf 108857020432452) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105863866925062) (lf 1035935127148740636) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8855301943827497320616) (lf 1008901985585709100) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120868889) (lf 8781713103371979554824) (lf 8120868889) (lf 8120868889)) (lf 8389615725)) (node (node (lf 14631256220) (lf 963877535526600768) (lf 14631256220) (lf 14631256220)) (node (lf 16845873339) (lf 131956429455444) (lf 16845873339) (lf 16845873339)) (node (lf 134155989721314) (lf 9530015758) (lf 134155989721314) (lf 134155989721314)) (lf 9482770506747171569856)) (node (node (lf 123705863938193) (lf 1026906486611935260) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 10738393120) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478821) (lf 122057602613296) (lf 68726792478821) (lf 68726792478821)) (lf 3309885))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 9150422815860589019164) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 6493893499862860808200) (lf 5436465223) (lf 5436465223)) (node (lf 7852564533) (lf 999907975236288582) (lf 7852564533) (lf 7852564533))) (node (node (lf 88520417976457) (lf 878304193193394216) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387172460931489842) (lf 1008911881324724270) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 191323345469468) (lf 96766418878476) (lf 191323345469468) (lf 191323345469468)) (lf 1153060609606975676)) (node (node (lf 103914654638221) (lf 139651400097918) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810925) (lf 1117024664419237990) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 8707709957593427836942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195149)) (node (node (lf 6912548903) (lf 864790094165835828) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 13289021510) (lf 106115691323553) (lf 106115691323553)) (node (lf 8855504637150434525356) (lf 15570108484) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260743))) (node (node (node (lf 110510650499207) (lf 105562780467211) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452239) (lf 1080990364875931676) (lf 16040452239) (lf 16040452239)) (node (lf 22549241934) (lf 103363220307976) (lf 22549241934) (lf 22549241934)) (lf 974935)) (node (node (lf 116560313417880) (lf 1035935128222482476) (lf 116560313417880) (lf 116560313417880)) (node (lf 1368215) (lf 1135030263882940474) (lf 1368215) (lf 1368215)) (node (lf 140202699579599) (lf 846753701128798220) (lf 140202699579599) (lf 140202699579599)) (lf 9445881518900173848766)) (node (node (lf 122606352326807) (lf 126458871177318) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 1112477078286237708) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835915977) (lf 96767761055776) (lf 136904835915977) (lf 136904835915977)) (lf 3211553)) (node (node (lf 57728186064937) (lf 123159530569812) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933327044768) (lf 15973376110) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 129757271130206) (lf 140203773452463) (lf 140203773452463)) (lf 3277149))) (node (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 7084387486198430908456) (lf 132503030849709) (lf 132503030849709)) (node (lf 696389) (lf 1062924286098440200) (lf 696389) (lf 696389)) (lf 1153058410315186360)) (node (node (lf 3825410057) (lf 1026927929504596020) (lf 3825410057) (lf 3825410057)) (node (lf 12416622761) (lf 9298276011418640646208) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 1062926485121794060) (lf 15369789603) (lf 15369789603)) (lf 141304358969569)) (node (node (lf 35736342732825) (lf 1135033563021803622) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 1071955127001006092) (lf 4362592287) (lf 4362592287)) (node (lf 9150666052579047833768) (lf 87966299488288) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391797)) (node (node (lf 1044936280432255112) (lf 1144052853481914492) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12027736546106338197510) (lf 122057803939908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141303419314353) (lf 999895880608383024) (lf 141303419314353) (lf 141303419314353)) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 12550791331) (lf 1008905282778464280) (lf 12550791331) (lf 12550791331)) (node (lf 8486466157489704943750) (lf 130853897093188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153054011597586608) (lf 1062952873400762428) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 95117487743109) (lf 131954482806808) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607919) (lf 1026930677478359080) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376054855) (lf 8560181037701221892104) (lf 6376054855) (lf 6376054855)) (lf 8523833435)) (node (node (lf 10805780617) (lf 878307492936286266) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 16107962568) (lf 16711688377) (lf 16711688377)) (node (lf 64328745918533) (lf 87970459942926) (lf 64328745918533) (lf 64328745918533)) (lf 141304224751841)) (node (node (lf 1297071879269613592) (lf 1135043458626453624) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4228243487) (lf 846775145766289422) (lf 4228243487) (lf 4228243487)) (node (lf 8255283307) (lf 891800692518862880) (lf 8255283307) (lf 8255283307)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 6862945485923151052828) (lf 15906218125) (lf 15906218125)) (node (lf 1925325) (lf 76974940848136) (lf 1925325) (lf 1925325)) (node (lf 1728691) (lf 1153030364848504900) (lf 1728691) (lf 1728691))) (node (node (lf 783713206245908614) (lf 878294296917508126) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 434227) (lf 1035937877001551916) (lf 434227) (lf 434227)) (node (lf 778331) (lf 7305550241306580729868) (lf 778331) (lf 778331)) (lf 8389500989)) (node (node (lf 4093911069) (lf 1116999922857476160) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 1144046260975550548) (lf 35738222026805) (lf 35738222026805)) (node (lf 61029942616135) (lf 129751902421006) (lf 61029942616135) (lf 61029942616135)) (lf 3252619)) (node (node (lf 123708011454609) (lf 810740301567524904) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738222010401) (lf 891811143248035872) (lf 35738222010401) (lf 35738222010401)) (node (lf 1639370194860933164) (lf 12617023548) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3277185) (lf 10134610055) (lf 10134610055)) (node (lf 11879702671) (lf 1080969474154692636) (lf 11879702671) (lf 11879702671)) (node (lf 7449731143) (lf 8559928836122088685576) (lf 7449731143) (lf 7449731143)) (node (lf 16712114357) (lf 8781650087062056714310) (lf 16712114357) (lf 16712114357))) (node (node (lf 792713258540826760) (lf 123158389915688) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515699) (lf 1035951071677956148) (lf 1515699) (lf 1515699)) (node (lf 69825364418591) (lf 122055186694156) (lf 69825364418591) (lf 69825364418591)) (lf 70927023824991)) (node (node (lf 52229017165839) (lf 1117009268907638868) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 135805524607027) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273498665) (lf 1062927584633323534) (lf 57731273498665) (lf 57731273498665)) (lf 3162383)) (node (node (lf 15503532199) (lf 123158188392512) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 14898937907) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438324327) (lf 122059079008326) (lf 69826438324327) (lf 69826438324327)) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 15033983120) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 1008901984646184990) (lf 26941189365801) (lf 26941189365801)) (node (lf 2752593) (lf 127552476479496) (lf 2752593) (lf 2752593)) (lf 2039929)) (node (node (lf 5838675991) (lf 878300895061114926) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 1026930679088971840) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 1044912086343778316) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808577)) (node (node (lf 14966579351) (lf 138553498501131) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971885) (lf 1112485874379390988) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835899593) (lf 122056528871456) (lf 136904835899593) (lf 136904835899593)) (lf 3408169)) (node (node (lf 97318121824393) (lf 16107962512) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 135801497747504) (lf 680003) (lf 680003)) (node (lf 9372026984762097385646) (lf 130857722298476) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344107682) (lf 1008911879848329240) (lf 128655344107682) (lf 128655344107682)) (node (lf 127556839325832) (lf 1112518863621029958) (lf 127556839325832) (lf 127556839325832)) (node (lf 2056437) (lf 8191246184813662093372) (lf 2056437) (lf 2056437))) (node (node (lf 918820095555379332) (lf 878294296783290396) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 1080980470076440616) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951430) (lf 1044909887320621064) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980598971)) (node (node (lf 828750302635278472) (lf 1035935129162006586) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405299277976) (lf 131956697792612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13134604255219359170628) (lf 720654011073822734) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 711654512695427100) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 135799216144398) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 1062937480238071840) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 900814493943431196) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 8190984947447971807240) (lf 1794243) (lf 1794243)) (node (lf 8121131109) (lf 130849266335812) (lf 8121131109) (lf 8121131109))) (node (node (lf 927837191354310790) (lf 1035935127282958366) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482931) (lf 1135030262943416364) (lf 1482931) (lf 1482931)) (node (lf 1794259) (lf 8707502790911056789516) (lf 1794259) (lf 1794259)) (lf 139105067180221)) (node (node (lf 10805813389) (lf 117661167542358) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860085) (lf 1135032465456332900) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798886) (lf 7305703364793423233038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 8265006124671624773776) (lf 123156577779752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35737953509409) (lf 12013928496) (lf 35737953509409) (lf 35737953509409)) (node (lf 132507057823917) (lf 127555966140476) (lf 132507057823917) (lf 132507057823917)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 16107724811) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 131954818383900) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 6936696422425988169736) (lf 7449731087) (lf 7449731087)) (node (lf 16443547861) (lf 1062971565098647632) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537345157) (lf 131954482937896) (lf 10537345157) (lf 10537345157)) (node (lf 2023609) (lf 1008911882130030650) (lf 2023609) (lf 2023609)) (node (lf 12913288357382309134366) (lf 140746884644876) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 141304358985967)) (node (node (lf 10551960982613844549654) (lf 123159665205334) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103916399665309) (lf 135798813392904) (lf 103916399665309) (lf 103916399665309)) (node (lf 1621361843598295080) (lf 8707754993589701623822) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3293455)) (node (node (lf 15503581351) (lf 1116998270368809024) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 15570722920) (lf 141300197695665) (lf 141300197695665)) (node (lf 13503516619794991923246) (lf 140750776959046) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3293521))) (node (node (node (lf 7379382255801213173892) (lf 16107307075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369121227842879528) (lf 9150422816960100646942) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 102157552558725185994768402) (lf 792708305771692040) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141303956283625)) (node (node (lf 10671546503) (lf 1035935128356700206) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 131956429291584) (lf 4362543145) (lf 4362543145)) (node (lf 15101313184) (lf 891789697402585100) (lf 15101313184) (lf 15101313184)) (lf 1729453183866961984)) (node (node (lf 122606218043535) (lf 1035953271707844708) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 98415686483980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136905372803241) (lf 140748226822176) (lf 136905372803241) (lf 136905372803241)) (lf 3440943)) (node (node (lf 128105521225897) (lf 131956697333860) (lf 128105521225897) (lf 128105521225897)) (node (lf 55531042021381) (lf 1112518862949941308) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192107185) (lf 96762392510512) (lf 132507192107185) (lf 132507192107185)) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 1008923974476415000) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 135805524607056) (lf 745551) (lf 745551)) (node (lf 2023651) (lf 1062952873400860732) (lf 2023651) (lf 2023651))) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 1117024660258488360) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120885333) (lf 8707863076682223829000) (lf 8120885333) (lf 8120885333)) (lf 9372081034554964132026)) (node (node (lf 12483543196) (lf 1144021520219095098) (lf 12483543196) (lf 12483543196)) (node (lf 12819341499) (lf 138554572865660) (lf 12819341499) (lf 12819341499)) (node (lf 1099008067021611234) (lf 8781370833098833657870) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303419248833)) (node (node (lf 106113677893785) (lf 864776900026302492) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 1112519959374577678) (lf 17114325179) (lf 17114325179)) (node (lf 1958123) (lf 11811717168) (lf 1958123) (lf 1958123)) (lf 3506491))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 7896044218846057807900) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480269) (lf 9445363544462503018504) (lf 15906480269) (lf 15906480269)) (node (lf 8389566549) (lf 1071984262045827140) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520417992841) (lf 1144021518340046878) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363716799950966136882) (lf 8412553062806469427246) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389304349) (lf 7305631306099873546252) (lf 8389304349) (lf 8389304349)) (lf 139104664527037)) (node (node (lf 12684861581) (lf 16107765955) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311925) (lf 1135043460572610680) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608413863) (lf 846754800640425998) (lf 128108608413863) (lf 128108608413863)) (lf 3227913)) (node (node (lf 1859747) (lf 864785696119324716) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268288241696) (lf 557107) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127393965) (lf 13288128580) (lf 139104127393965) (lf 139104127393965)) (lf 3162439))) (node (node (node (lf 1188972293469052934) (lf 107213927612460) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16040452263) (lf 1008923974744850460) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 8707583853505326350344) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 1071984262045827152) (lf 991351) (lf 991351))) (node (node (lf 14295670941) (lf 878307491996762156) (lf 14295670941) (lf 14295670941)) (node (lf 1564839) (lf 1008923976758116410) (lf 1564839) (lf 1564839)) (node (lf 140202833862863) (lf 8191147079233580695564) (lf 140202833862863) (lf 140202833862863)) (lf 9445881521099734106334)) (node (node (lf 12819112095) (lf 1135024766928781398) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021021) (lf 1062947927477813256) (lf 139100906021021) (lf 139100906021021)) (node (lf 136905372803303) (lf 8781650056275731136526) (lf 136905372803303) (lf 136905372803303)) (lf 3408159)) (node (node (lf 26940786663433) (lf 125357748519012) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 15838666860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203907735783) (lf 15972810832) (lf 140203907735783) (lf 140203907735783)) (lf 3178845))) (node (node (node (lf 7379454317793767399556) (lf 139651064135806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524526761) (lf 6862972514117985091624) (lf 97318524526761) (lf 97318524526761)) (node (lf 696403) (lf 8781496930589865377800) (lf 696403) (lf 696403)) (lf 9445854497302812360888)) (node (node (lf 2214797335) (lf 878307492533633076) (lf 2214797335) (lf 2214797335)) (node (lf 8120639529) (lf 1117024661869101120) (lf 8120639529) (lf 8120639529)) (node (lf 6913040483) (lf 9445624755439914237964) (lf 6913040483) (lf 6913040483)) (lf 141304359002337)) (node (node (lf 18144022470681) (lf 1144039662764933220) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 135799081926668) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9150666052579048063144) (lf 7305757417884556427296) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309873)) (node (node (lf 1044936280432255142) (lf 139654084034686) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1630279) (lf 135802974158916) (lf 1630279) (lf 1630279)) (node (lf 141303419347177) (lf 1071953475719954480) (lf 141303419347177) (lf 141303419347177)) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 11879686285) (lf 1117024659184746520) (lf 11879686285) (lf 11879686285)) (node (lf 12175328519692063621130) (lf 1071986465699643500) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056403) (lf 999907975236206660) (lf 2056403) (lf 2056403))) (node (node (lf 9961593105864873598986) (lf 131954482839580) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8855234388183685070992) (lf 1008905284120641580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 189124053745748) (lf 9445804897225986129928) (lf 189124053745748) (lf 189124053745748)) (lf 8658067565)) (node (node (lf 14631256222) (lf 123158390112320) (lf 14631256222) (lf 14631256222)) (node (lf 16845873339) (lf 1117015867118256212) (lf 16845873339) (lf 16845873339)) (node (lf 134156258156770) (lf 108861181181966) (lf 134156258156770) (lf 134156258156770)) (lf 9482770506746634698944)) (node (node (lf 123708011454621) (lf 1116978479159509020) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 16577200160) (lf 1581121) (lf 1581121)) (node (lf 59930565189677) (lf 127555160834096) (lf 59930565189677) (lf 59930565189677)) (lf 3326269))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 11142112670088899641358) (lf 9297996768450533867548) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376005711) (lf 6936615357632695353352) (lf 6376005711) (lf 6376005711)) (node (lf 7852433461) (lf 1062958370958999622) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316510998665) (lf 878307491728326696) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685090997) (lf 1008908583192444980) (lf 12685090997) (lf 12685090997)) (node (lf 191323345420316) (lf 103363488743436) (lf 191323345420316) (lf 191323345420316)) (lf 1153060609606910140)) (node (node (lf 12684861581) (lf 123159530987604) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810909) (lf 1135039062928752742) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076843046387410583718) (lf 891790796243107854) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244301)) (node (node (lf 6912598055) (lf 123157383086132) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 655411) (lf 141300197744817) (lf 141300197744817)) (node (lf 9298240007368015970476) (lf 15838576708) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342663))) (node (node (node (lf 110511187370119) (lf 107215269789760) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 1117024659453181980) (lf 131403384938639) (lf 131403384938639)) (node (lf 22549241934) (lf 9127362568) (lf 22549241934) (lf 22549241934)) (lf 2040055)) (node (node (lf 116560313385092) (lf 131954482970668) (lf 116560313385092) (lf 116560313385092)) (node (lf 2023591) (lf 9150620990736868098106) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 8560136003903971360780) (lf 140202699579551) (lf 140202699579551)) (lf 9408965512754617893054)) (node (node (lf 105014166282383) (lf 16107962379) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 9395658764) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108608430249) (lf 103364830920736) (lf 128108608430249) (lf 128108608430249)) (lf 3277089)) (node (node (lf 57727649128457) (lf 131955623592020) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602263833815416992) (lf 15972884590) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762366017742) (lf 130856782774366) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3293533))) (node (node (node (lf 1206980094170578948) (lf 878307490654584856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751783081) (lf 1008908582387138600) (lf 106114751783081) (lf 106114751783081)) (node (lf 958549) (lf 1071931485487398920) (lf 958549) (lf 958549)) (lf 2056315)) (node (node (lf 10330428900450345598984) (lf 1035935128759353396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 123159531028564) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 1071933684510752780) (lf 15504007331) (lf 15504007331)) (lf 141304358969537)) (node (node (lf 10625612834976808796184) (lf 1144040762276560998) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 806232303759261710) (lf 8523358271) (lf 8523358271)) (node (lf 9150666052578913616040) (lf 999887084515262496) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424565)) (node (node (lf 11745468579) (lf 7084252369413516525592) (lf 11745468579) (lf 11745468579)) (node (lf 127008023060679) (lf 135804584968260) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153054011731837160) (lf 1062946276331094064) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3228009))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 102266259734690) (lf 900822190256504856) (lf 102266259734690) (lf 102266259734690)) (node (lf 128106595147913) (lf 135805658841156) (lf 128106595147913) (lf 128106595147913)) (node (lf 958563) (lf 1071960072789721148) (lf 958563) (lf 958563))) (node (node (lf 95118293082253) (lf 1116999920173121560) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849681) (lf 1035937876733116456) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641372183) (lf 8707754990291166740488) (lf 52232641372183) (lf 52232641372183)) (lf 8523833403)) (node (node (lf 12416458905) (lf 109964250529850) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 136354475868280) (lf 12416524441) (lf 12416524441)) (node (lf 107598678076773038304280644) (lf 6936696425724523053070) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304224751809)) (node (node (lf 88521357631641) (lf 1144050657881211000) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 1112492471583473678) (lf 8523341871) (lf 8523341871)) (node (lf 7449960547) (lf 8707755003485306273824) (lf 7449960547) (lf 7449960547)) (lf 3408183))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (node (lf 103915728511117) (lf 7084306414808068325404) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695939) (lf 6936606350433440595976) (lf 1695939) (lf 1695939)) (node (lf 9224480056518695862450) (lf 122052099571780) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927828394321764486) (lf 878307491057238046) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 483379) (lf 1117002670294368300) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 639588118269378572) (lf 8255168603) (lf 8255168603)) (lf 114852675792889672658419772)) (node (node (lf 4093878285) (lf 1135014321366990912) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026797) (lf 131956429471830) (lf 35738222026797) (lf 35738222026797)) (node (lf 57731273252903) (lf 130851414065166) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 7084274890716363292816) (lf 837761899331797032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 999897534305124384) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399517228) (lf 108864268189756) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3309953) (lf 11208351879) (lf 11208351879)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 5302181903) (lf 8707502788712033533960) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 8707908146763358076998) (lf 16980549861) (lf 16980549861))) (node (node (lf 792721505079378060) (lf 1026927928699289640) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564857) (lf 1117015864970772532) (lf 1564857) (lf 1564857)) (node (lf 12913288357382577635406) (lf 127552744914956) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 70927023726687)) (node (node (lf 52231030448159) (lf 1135023667417153620) (lf 52231030448159) (lf 52231030448159)) (node (lf 106115557187741) (lf 1112466082901360648) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500754985) (lf 1071934784022282254) (lf 66527500754985) (lf 66527500754985)) (lf 3211535)) (node (node (lf 11745419427) (lf 1026926277821235264) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 14899634270) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826438324271) (lf 127556637229126) (lf 69826438324271) (lf 69826438324271)) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 125357412974692) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622125) (lf 1008905283181117470) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 129751499767816) (lf 5839167571) (lf 5839167571)) (lf 8658034793)) (node (node (lf 5838725143) (lf 878307492130979886) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 131954818678848) (lf 3825639465) (lf 3825639465)) (node (lf 9371950412022486253726) (lf 1062926485121695756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889590849)) (node (node (lf 12819095695) (lf 138553498501187) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 846775145632071692) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835899561) (lf 127554087092256) (lf 136904835899561) (lf 136904835899561)) (lf 3457321)) (node (node (lf 128104984289447) (lf 136354475409528) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 103358656905267) (lf 1630403) (lf 1630403)) (node (lf 9372022478413690945710) (lf 140753461313646) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 128655344124066) (lf 9298023787849274884120) (lf 128655344124066) (lf 128655344124066)) (node (lf 127556839325832) (lf 127555362160720) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007267) (lf 8781541995173441486908) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401540) (lf 878300893853155356) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607917) (lf 131956429094952) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951382) (lf 1062924286098538504) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816747)) (node (node (lf 12550660253) (lf 131954483085370) (lf 12550660253) (lf 12550660253)) (node (lf 1531963) (lf 1117018065336205412) (lf 1531963) (lf 1531963)) (node (lf 13134604257418583777348) (lf 8191075022739054264334) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141303956250849)) (node (node (lf 106113677910161) (lf 756690508969213980) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 1112516660839645198) (lf 12953575583) (lf 12953575583)) (node (lf 1941739) (lf 1071944679627030560) (lf 1941739) (lf 1941739)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025420) (lf 1080959578549895196) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925315) (lf 8559919828922833928200) (lf 1925315) (lf 1925315)) (node (lf 8121131093) (lf 140746078945348) (lf 8121131093) (lf 8121131093))) (node (node (lf 79724190736521) (lf 131954482855966) (lf 79724190736521) (lf 79724190736521)) (node (lf 1532083) (lf 1135039059036438572) (lf 1532083) (lf 1532083)) (node (lf 2056411) (lf 8781289767206029213708) (lf 2056411) (lf 2056411)) (lf 141304224719085)) (node (node (lf 12684894365) (lf 15034024131) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860077) (lf 136355549806712) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214755541699262988326) (lf 8707655914397899292686) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3383707)) (node (node (lf 8265006124671624741008) (lf 1026913083681701928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 16577331248) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091565) (lf 129754989428796) (lf 139104396091565) (lf 139104396091565)) (lf 3260741))) (node (node (node (lf 1122313) (lf 107212585435160) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 1117002669220626460) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 720650711733633032) (lf 14966972615) (lf 14966972615)) (node (lf 16443547829) (lf 1071978764487606352) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147990681) (lf 1116999921246863400) (lf 12147990681) (lf 12147990681)) (node (lf 1564851) (lf 1080969476167958586) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 792710504794947596) (lf 140202833862875) (lf 140202833862875)) (lf 141304358985951)) (node (node (lf 86441664369572614550765582) (lf 1035945575126450262) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100906021045) (lf 74772159815688) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789404901) (lf 1044913185855504398) (lf 132506789404901) (lf 132506789404901)) (lf 3326223)) (node (node (lf 15503515783) (lf 1135012668878323776) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 16577790056) (lf 141300197695649) (lf 141300197695649)) (node (lf 13503584176538449985582) (lf 14898937936) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 16107724944) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381430828) (lf 1135030262003892254) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 8707655911099364409352) (lf 14430150867) (lf 14430150867)) (lf 141303956283577)) (node (node (lf 14429708439) (lf 131954482987054) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 1117015865776078912) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668512) (lf 8191246158425383026700) (lf 140752589668512) (lf 140752589668512)) (lf 1729453183732744256)) (node (node (lf 122608365592719) (lf 131956697751652) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 135799081828364) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132506789159081) (lf 792721499911225376) (lf 132506789159081) (lf 132506789159081)) (lf 3457327)) (node (node (lf 128104984289417) (lf 131956831551590) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459221260487139394) (lf 108856349327411) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 141303419363561) (lf 999895880608284720) (lf 141303419363561) (lf 141303419363561)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 1117015863091724312) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 135805658841168) (lf 876623) (lf 876623)) (node (lf 2023635) (lf 1071960072789819452) (lf 2023635) (lf 2023635))) (node (node (lf 9961448981879698046982) (lf 963877533110681628) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132504104607889) (lf 1135039058768003112) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167513) (lf 8781650052977196253192) (lf 5839167513) (lf 5839167513)) (lf 2072701)) (node (node (lf 14631026844) (lf 109964250579008) (lf 14631026844) (lf 14631026844)) (node (lf 12819341499) (lf 139654084493438) (lf 12819341499) (lf 12819341499)) (node (lf 1099008067021611234) (lf 96766553096206) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770506747171700960)) (node (node (lf 123705863938201) (lf 109961632940060) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 10737836064) (lf 12819226783) (lf 12819226783)) (node (lf 1925347) (lf 108863462883376) (lf 1925347) (lf 1925347)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994319) (lf 8412553052910864777244) (lf 34637904994319) (lf 34637904994319)) (node (lf 15839371404) (lf 5903597689503081414664) (lf 15839371404) (lf 15839371404)) (node (lf 8389566517) (lf 1153049056546455620) (lf 8389566517) (lf 8389566517))) (node (node (lf 97316511015049) (lf 878296496611885096) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363716799950966136882) (lf 8486340039101441851438) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 191323345469524) (lf 720652911562194956) (lf 191323345469524) (lf 191323345469524)) (lf 1153060609606975724)) (node (node (lf 10805813389) (lf 136352865214584) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311917) (lf 1080990369707769956) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143297191) (lf 8191201123528620867598) (lf 131407143297191) (lf 131407143297191)) (lf 3326217)) (node (node (lf 1368103) (lf 131952939237420) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 1466436) (lf 106115691421873) (lf 106115691421873)) (node (lf 9298240007368016167116) (lf 655428) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211591))) (node (node (node (lf 1188972293469052932) (lf 107214464483380) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12819226767) (lf 1135030261869674524) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 8781370829800298774536) (lf 14966972559) (lf 14966972559)) (node (lf 1040503) (lf 1153051255569743952) (lf 1040503) (lf 1040503))) (node (node (lf 98966516727940) (lf 109964250415148) (lf 98966516727940) (lf 98966516727940)) (node (lf 1564823) (lf 1035951072080609338) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 846753700323491852) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099734106302)) (node (node (lf 14966595743) (lf 1144031966183538774) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138605) (lf 806222408020246540) (lf 106115557138605) (lf 106115557138605)) (node (lf 132506789404873) (lf 8781695092272004923406) (lf 132506789404873) (lf 132506789404873)) (lf 3440927)) (node (node (lf 57727649128487) (lf 126457260146790) (lf 57727649128487) (lf 57727649128487)) (node (lf 9445602264933595545760) (lf 16577822828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192058031) (lf 17180917840) (lf 132507192058031) (lf 132507192058031)) (lf 3195229))) (node (node (node (lf 106507) (lf 878287699444989976) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 1008901985317273640) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 74772159954952) (lf 5704933445) (lf 5704933445)) (lf 1153058410315284664)) (node (node (lf 1677910025) (lf 109964250480692) (lf 1677910025) (lf 1677910025)) (node (lf 8120639513) (lf 1135039060378615872) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 999876089399083020) (lf 15504023779) (lf 15504023779)) (lf 141304359002305)) (node (node (lf 35736342749213) (lf 131956831969382) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 999897532962947084) (lf 1564735) (lf 1564735)) (node (lf 8855486620552901755048) (lf 8560136014899087638560) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326257)) (node (node (lf 1044931881915957384) (lf 1135043455203901560) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12027736550504854511682) (lf 12013142084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057856689) (lf 8191246178216592326704) (lf 132507057856689) (lf 132507057856689)) (lf 3457383)))) (node (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 15906250925) (lf 6862900449926877265948) (lf 15906250925) (lf 15906250925)) (node (lf 1695949) (lf 1112519965682810988) (lf 1695949) (lf 1695949)) (node (lf 2056371) (lf 1044943972181000260) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044522893318) (lf 1116999920441557020) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8855301943827497320592) (lf 1008911881190506540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 189121772027928) (lf 78074720927756) (lf 189121772027928) (lf 189121772027928)) (lf 70926889492541)) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 1080990368634028116) (lf 1564859) (lf 1564859)) (node (lf 134156258181349) (lf 9530114062) (lf 134156258181349) (lf 134156258181349)) (lf 9482770504547611443392)) (node (node (lf 106113677861009) (lf 1134992877669023772) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356260913) (lf 846775146974248992) (lf 35738356260913) (lf 35738356260913)) (node (lf 68726792478765) (lf 129754184122416) (lf 68726792478765) (lf 68726792478765)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002214) (lf 9371783744745506291740) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 639585918440816648) (lf 7449747535) (lf 7449747535)) (node (lf 16980582645) (lf 1071965570347958342) (lf 16980582645) (lf 16980582645))) (node (node (lf 97317584773261) (lf 109964250382376) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443220149) (lf 1080966177230372916) (lf 16443220149) (lf 16443220149)) (node (lf 1826911) (lf 9395798028) (lf 1826911) (lf 1826911)) (lf 1139548161054703804)) (node (node (lf 1302559) (lf 1026937276360065108) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 1135043461646352504) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870067985174806694) (lf 78070694838286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260685)) (node (node (lf 11342766243) (lf 864793392700719162) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 1466448) (lf 141300197744801) (lf 141300197744801)) (node (lf 9298226494919463764140) (lf 15972810820) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 13423370384) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458745999) (lf 1135039057962696732) (lf 131404458745999) (lf 131404458745999)) (node (lf 22549241934) (lf 108860778528776) (lf 22549241934) (lf 22549241934)) (lf 2089207)) (node (node (lf 116560313417860) (lf 1116999921515298860) (lf 116560313417860) (lf 116560313417860)) (node (lf 2023575) (lf 1135039059975962682) (lf 2023575) (lf 2023575)) (node (lf 140202699514015) (lf 891789696731480076) (lf 140202699514015) (lf 140202699514015)) (lf 2105473)) (node (node (lf 122606352326799) (lf 16107962435) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 12013633548) (lf 139101174472877) (lf 139101174472877)) (node (lf 136905372803301) (lf 10737975328) (lf 136905372803301) (lf 136905372803301)) (lf 3293473)) (node (node (lf 57728185999369) (lf 131955757809750) (lf 57728185999369) (lf 57728185999369)) (node (lf 1597507) (lf 16577839214) (lf 1597507) (lf 1597507)) (node (lf 9372026984762366017710) (lf 129757942218856) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3342685))) (node (node (node (lf 1206988890263601156) (lf 109964250251288) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524493969) (lf 8486340035802906968104) (lf 97318524493969) (lf 97318524493969)) (node (lf 16376307922) (lf 1152996279988027400) (lf 16376307922) (lf 16376307922)) (lf 8523849851)) (node (node (lf 10805780631) (lf 131954483036212) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 1026937276695609428) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 1152998479011381260) (lf 1876069) (lf 1876069)) (lf 141304358904033)) (node (node (lf 1297054836638056472) (lf 136355549569144) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4228341807) (lf 1112477078420455438) (lf 4228341807) (lf 4228341807)) (node (lf 1925227) (lf 1044923081460056096) (lf 1925227) (lf 1925227)) (lf 3473717)) (node (node (lf 12550791341) (lf 1008892088638734360) (lf 12550791341) (lf 12550791341)) (node (lf 7896134315035445444742) (lf 127555362160708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1085498367919587504) (lf 8781650074967428808752) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p30542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c1704cf38d4a390a3afcd0b08823534350843f1e9a32d421c8cf3027e1a946c38e491c960e9c09286d104b63e3c723875f190e1f9c3ba8f629c8f00f405780a899e7342c2208d4d0d4210fc7a68cb508723d2c3528d871c92392c64383a70da233cc72385ef087233d612d8f6099e7077479947618f3e1d82678c6631dc532d668584390832105c79c8cf11e7e110421f843d196a353467986a119ea3e040af86d11f223d1c2188f7f003e01fc39d88350e6639bc7ad4f818832105c7c04f9182be1ac279fc6a51c7932d66858cf11e72098c21c8441196a0e9c0908f3f0e821cec3f388350eea1d6c13782311a9a3d4409f8f8e9a9b1a946a64cf18d4a33c27c7c3a703013e36107801501593e2e17c83d29c773e2471f84491c753e2621f843d1c893e1e23d84b69f0b12ac08c4f83836a083a358c4e90d613e067378e4299eb106420b8cf51cde392a7bfc419082e30a47378c869efb1b442f14f7b8c7e1afa7bcc3eb0c4d3dde09880d69eeb04b47b8808c9ee70c0c1e94f718846045a7b7c10500d93da6118839d04dd33ce20c84171c9239bc6794d0b9a16370a7acc4ab02393ce610a821319e11d0e3cf87429a17105c2208f4d1e723da46a68d330b4e110421e8d4b1eb2055c6854f6d88e6036407980509e7f106479f4f699ed210f46e24f6b8bde1b342f14f6982d23ce23aec8130eb93d9e01e80af1e293d9641a87d69ec709bc139823103ba391c2f78f618b2a178a7afc0151e853d76058825b01553ce67a68f389eb7096c05685e3005617bc02981dd1c8d3d6620a81251eaf20247aace8f09753d4e2ca84329ea302ac0568f4f807a032a65ac419082e32d27a6cda7042a37227a5c03d015e029a7a4c12509753d1e01e80b5014d3ce620b8f390b4e201441a8f2e9e8b007c78e4f43867e0c3c7a0c595041d3cfe09080809e7310f47218f391e7b047c79dc4ab022d3ce620a84bb0fb6204c3e584649e6f1d0c3cf87cf08c93cd600f807e9e6711941398f319e261f32797c7c708c93c7620b8f1c9e5b198c32f84e69e57198c32f84e09e53140c6f2462385a2188c29d4f2781723c9612880a89e47007c0294cb59b0e39bc65a4f2181b20d6406e4f1f8be6178a358c6d109c91aae35586b10c4d3c7678b807e9cdf1a9410c81270b4e39bc04047dd8b4e202c3ee43bf877e0f3c1704f1b88423c66158801a9e2f39bc2d34f1584b602a2789c7e70ee93c4621a8092837f06fc00d4f0f83e204240384f0d82b205741704f0b8376396a405c7e710150c1e183810c9d83197c1ca8ec08db3197c36c4f0987c2008c22e83f11e0f1eac3e34f0580463c0e03f8f0188ba3bfe3a1879f0f9d3bf61c883d49df70d5c06b4ea38cba3a8a77cc07f0e7a014c39ac8250e6919ee32e83050ad619ea768c65d0cf520ee768883a9def20d44024e818cba3a0277ac30b1d013bce2b68eee9de30e4438083da907b20f441d4eef8cba0c2433a4eed85ae0f6a775c19d07b13ba60cc83d89dcf3b7c03f47ab906a1eaa757ceaf07e53b961f08ee180463b8403e4ea38ae23a8a771c46f09213b861f88edf8e861e7c3d947498f7220943a44edd8fc220cc3e2477d905a1df23c6c83d0f193b6e2ac8ed9838a14f276bc5110c4d3afe32e8ebe9dab0a9c1c0865505ee038c3c14ea7871e0f6a73ac1e1058639d43b14783829a0b0c75387568e5b1cb43c142b7854a0ada769c65f0d161b52768c83d104d1d9e40c87669d9f16bc35e482b905a20aa766c5610c093b2e3b38819105d1dee3bd88289d930a443024ec7906a1d6a3d2c72d0f491fde40c87f69d8b19743208ec3059219d240dc65d0c8a0bfc33a472f8e5e206c3044ec389ee14f23bdc8390ef53b0634986d88f0b1cbc3c282c28fe720f43f94ebf8c7e19d23a8c0f105c11cae39587509d7b0abc32f86930c4d0b0615682c09d771a04188c2a7062129ee0f18a798fe620f43b146c18d161b5a35ec6c10c1a1af2513ca2714f20cac53d4eb98cc603ac237848e9d6f19743208a16968319745a04a158c921afa28fc65d1429146633081c909fa14ea1eec5190c1e147a1ecc3dd058e0f625a0c3090c8619e20fcc2c705aa07e257acaf5167e1b8c5a04eb582ae045a759c1371d6300a404647ff879a0ef417047278e4e1ffa757c8071d5b20943d64eab85aa0f52754c3050cf53a9e416878888030f9c2004ea58cba3a8e184867a8c3b183430e847e8edf20643b741fb81d604320fbc1f7059207ea50bc3090cf1284e5098a169d430c2c33d4a15861619e2509ca15092a284a74fc6410ce53a761368e9b8e7620d43b94e99814e02a4037806d01de0e5c1838e6a9d2f091c2f04e9587c2140c01083f28e4b01fc39e87250f5a0fca749c5030b493a4639f8e8f90261f6a746c58d08653a2e18b815502293a2611d809a9d0f163c11285bc9d0b12ac219407f80ee01fa741c03300a53a0631f8676813701e404d4e7f848a02a273ec30703e939ee18183da9cf320e440e47b590661ed273bc2c30ef239d641e87849ce700e404d474590661d12738c10305c139be40587e70e810336066801a9cdb11542f24e6b8cc207141704e6988b202b2733c303033e0432732c65f0bb62cee0e6853e952b2cec2a28a949cc7071429d4e61810e08ba15ac2e5054a0ccc15a4e5f81d6123a72ec1ed03ce0b8272dc4f50a59) (ReplayFast.packedGroup 6 0x26a76ac0391d3712141fc4e99847639ca72dc5810476173a724c531080138ee0f281eb05c1383601c83f899eb114c02480a6908f11647bf4845803e3e7a41cc03d1d3120de03b8ee0906b10ec7cc48338876117a416c2151d35209603b8e4890470f84706482182ea3b5240fc0771dc9201622c8804903b164c7b54819804e3c3a358c4550d61204e32c8f0a8fd3196472d452f8cb214ba296c6590a590fc61f083f087df0f841f743f387c20fca189c2a7062519ae32a866a8d97195c36546c98cae1b221fbc3e307ed0fee1f183fa813b01e404e42bb854a0aea15cc2a50571025e03c8096813f01e404f409980f202621fcc3e307f101f603b807c810301dc040408380ee020a3cfc79f1c751e9e22c8cf48f3f10ec7c447978f4e1e5a3b4c7a70ed11e1e4168786801b1e7c006479d8f3e1e723a7c79f0e9d11b641a846c8f1720d43c547538fd21d4a3f7c8190fdd203e41c881c8b1720e42c54801907220da3f6c8390fd91e3e41c878e8fcf1f9c423479b8fce1e6a3fec81310891f8641287fc8fa720943e947b9904a1ee23c4c8330f111c8e41987228fa320cc40747c390661f82304c8230c111f0641086088f7f207c304458b9002162a236c7d108d910763e1841c8f171f0420e47898f7e1072161c78b05851e1e3c482c28e531e1c161400d8e520032391c723001939ce22380791ce53b6632e8ef48cf71c4433d4ec58cc23b62761c6611db51b0632f86c08aa315447624ea98cc23b0a750c65d1d413a7e32e8e9e9cc719747544a178cba285a202c3e708091b5632f86d48dbb197c36e46d78cbe1b5a33cc65d0cf119d632e86748ce7197433946db8cbe1b6a33bc65d0ced14f6330853c9677198459d453f8cc214fa29cc6610a710ad631d82b49cbf1984731453b8cc214ea201c3e708050ffe1f383fe8c47198c72f448d8cc61232247c663091d124e331849284bb116412e46198c32188a75bc5671d6d3eee05c8fb98092114c73f47e590261f927dbc20102351eb63d587328e7701fc39d88350f593ed622884329f67199c4f84fb1890a10741fc87c1106a1eda7d7c24905c120563f388149f5b1b1c2e74fab88b209442f04f2588b23c927d4c10501b13e9e1e58fa3807e3e8a7d2c5210aed3e6603b8f989f4701041704fa18b02173a7cfcf2300a20bcc73a4f9d85861e24416876d8eda08fa53cca7903c13e6e012808c9f33007c7cc47378f3e1cda7cccf0100f93e5e118820880eb07bc039c073001e01d27c9c595048e08227c8c4151f071a9425d4f8180663c8a7bdc0f903093da601984189cf30b0c3048e790f0d0976023825d01513d8e32386be9ebf0c0c06b4f5d85f6035a7abc16305c11c9601187249c7738ec22184451c9d3d160f882e09e870b8479ec1f11f013b1e38e8f7b0e3d165e2cb8f829d5f06143ebcec70fad3a6e10b8cbc9d271ccc70cc8350e75385e1088e929c2b007c7c94e098d3a38223edc7db10261eba709c6a50b4d384674d826e9a6b095c1704cdb807a31ce013806a900b1b4c12f85e28f5b1ccc028479984b639a23bac417082a3d5a248c663092112a61d3826e883303e402841af835e3d8c2548419023e10ec2238d35088638440af8f3a883306bc21d84a908723d8c2238d35088638440af84451c2e385420c8f5d19b5106621d8439088e34d42218e1102be3d1c6398033088a385c20c8217003e3d1404086970e821cec3f388350eea1ccc34e8e1909d21b447c88053086207747098eae895306bc254843b088e347a254cf6302a610e47b184a90162029c0078f7489533d8c0a984a88eef165410544a9835e110c21d84a91e7a049c67b47738f3e1dda254c4391ec63d1c0d7843b0832105c3d681af08763e6422184a919ee39343528f44895306bc7b184a908763e5c7cc843908321dcc6098c1519f602043a087e70eea1e6c1378231015a005402380451e861a8472b83bf1f351dce0d784a908763e5c7cc8439082e1a942d38805101220d440987730f3209bc1188f5f015912a621c8f631e8e06bc21d8419082e12a43d6cc2b1cde323a254c1af0876110c20c84171ed206bc7b18f9708763e6421c83a9073a3e6c2548e5709563e42254cf63035e10ec21c84170b4e201c41287ad1e8a33fc27486d11f2212a47cf86bf0c7e3e7438f4f9f8e3a3e762f78cf91d2a33827cdc43b08321a5c3528cfb1cae007c27486d101021c7439d85ef106a394c3998f929f3308546e94f97887611146ea4f81821201aa7b1c1af1ec63e02709c5ef1c253e4e0ee8e829f0310ec6d4481d903a18227b1c1af1ec63e4c7c04f95805204c406f4f93842a3e3620b8415024a3d5e3528f570b4d3e060d7843b1ac53dfe12d85951f193da667b8e6f1c991d663f487589ec710ec6e94a438932290a706c0230a061c92705c0f900a934ce07c817e835f06bc7058441087a34cc7068f3f1c023d6e20a847b08ca12e47a6cf650f8d3cfe08f8f3382d23cea771c805106a1f1a757c71d1ed2178a02bc0231e6e01fa02ac05700020152725c47b0971392623d8ee49a9b0b5c1e94d0b9d26140c7574cf38e7e1d740c24cb58f561d6a605c3eb0b2e10ca0d7c1af1b851d7e00a8206835f32d46858439088210fc21e8d4d19e61d7c35086970162057c05580a7008e01143528c0d1816392472583bf04be13a4368871b035e)) (q (ReplayFast.packedGroup 6 0xaf406b5141823e108c8a0811aa04b03048125143800202628a0c319024e36b289fc423226144f62118fe2a27700cc1fc513988f644de22e8f0707e144d6011807ca26701b403780e91c753fd60128ff51c8d44c618c811aa25f3d34230509d886a4272896c4591c8d44ae0dd854503c544a636d86d5058e170630686768b7316e421285c0a24f006c78c81c705c1062e0c580a302e144961c386c884bf097c0ae80aaa247101c0218e48a2431c7c38e863f142d1c961f0872496231a2c37a86b6961f1a1c1884b0b8092114c05446c18de60e642ec86c09517175436d4a8796162a2c543854315092c2e58785490a8e2c2a587cb110a8a2c3a88fc3ef07c2166c3c4511d8882117c875809aa23716342de51198d161b6288bc4a5097529e639e8e191d5a29e41f951158bda11642f05113887e117a888c83321d639ca736c6d11cd9443e019910d9f92442e8708832a213048c86fd0df08b9441e3c488030b4d29e601987330f6e014402983fb05e629e2882c7670efd427e84f8116a20307848808508a20710c42dd51018fda1d9287fd0eb08b943f625590fb8262045a87ccf0121ef007c87ac12300f943ce39a8f68a00b438c22e4731a00a1cc220ec41d1d1e12da75ac12b1d6943c622b815f014d43be1e882a2a1db40143e250e78882439c22e50eb8e9e1f3a874c0bf1d65439e3e287451f3d43963e2845aa1c71cdc3e74e839d060fea870c7b90f9140fe2c685ed04a2116412e903f0b75437e77f807ca1bb3d3425e50db88ae138a86cc7cd08bd435e00f90d590663bfc03f50d382be3daa741c5451d05434682c8626a19f14d417050cd889e1002685c3e11a15432e2558170a19300847eb50c78b1a178a862c64f0581430e2ca90408fc71f8c26450a788f6429a815c43520554306010847b217f392c3ed83f0a16f02cc85b50bd83a60a7285bc21d216d42ee39b8052a1733ebc0b6c16d014d42de122808f0152109400a8208a16b00e422380989edb00847b683f0a16705c416580e91f9542c67b28e4aa15f1d3c83750ad9e960e5c72350ab88ae05bc7a550a984760272853d0a707e120e62298043080220e41ff5095804a4252744c44d1d11429e3ed900ea14b0bac33550a38e5a0ada1cac693072a1b5a850c13f1f3d427e1c9811a9003115c0b48f4a8d4f2004353509d817a426e115808e9f1302cc7c450998e9e1f7a84bc21d0125425605e9093843a023a845c03d016e3ebc71d908aa1231214264508f827e045a846c16302ce38ec170908b8212336a844c0ef092539fe01e8e7e9e8b07a47a25027816e091481345178c8e145a843c4490f113ebe0538faf015141de09190769a6b094c69a5085892e05fa841c16d02de0b827d7c3971f5d29ce1348a729cff02dc73f50819ed241fe3998e191f8941f628c8404a0f7011402382e09f9311147e44f5782ce3d5a53cc1bb14f2204a83cc4f313d141de1f18836a0eb04247d15073827e02623a5c17f0eba1d2a838c04d05c141be2258145013116962c085a4a0db1634742506b85fa0432834c0230a06413e827807ca0cf16547424e4988a23922830c43520c141960588eb2a0c700a40495061844a024a82fc257014940e63229038a0bb41347394075818201d282dc48520a120de23d8836a0b3035c32880d8a0af057c22b8f46a0ab02d422c825d1e1a3d1a829c0b5007a3c5622c8f149e4f11647935051888a14941fb504f9dbe0fca826c7471c3201fa7e5c0d71f960362825c1b50a3541261fd8231208f14842f05045820a01aa3ecc7b90fb1410e39e87351f01410612d820e8fc71e2c3f1503f9d521782190c4af0642046a81ec44b1e1540ee10f85ba9f7f163422885e91f7d40e617f8676a05f40bc7c0474987f61d2473950378b1e087c104503582a602b2819c4ad0c4d40c63fa87ed0a113f760a98fdd1fc5385670a902f9d263cd2816c435004a02ec815c225011d40a622c8f4aa04f087c0f785f705393fce09f8ff2a04b38ec0355023805a014a810c7210e3e1a2c36e501f872a1a4c36e4ed78a263b5a80ec5090fde1efa80dc6f10d75406620f842b0b75405e118826ca02b029c02282e0a02716342f685ba9fdb11347f650118b1a17a42dd47ad83ba014c3d683f09ce3042c738500f894a12e2806c74300f9402e1f887b50f511eee26487e50f7540263db8e1900f93fae32486ba900f16944038ead07e51ac62f786b10da23faa803c0ed003540163a28098a00702fc10e8fff0022022a800c0bb1d653ffe10e8f929d0b11547424ffd81361d34789826c9ff7010c00d4ff98d3a169a7fbc2fd05813fd620f808c9fe708c40524ff19f4601aa7f7c21d01153fb60168e889fd710c42ee4fe9848e0a827f3c0c107a2069a7f2c80f0fe93f8e09581169fc3008c1f94fdf818207bc1504fdd88523f6e12280aa9fb3008c7ebc47b07e1210e1e885f305411e5e3cb88429fab11cc06c4fd38b4e106c25d4fd1825603627e7c01104113f363c3883e9f9719441604fc98a4a0fea7e3c1d300a53e5e7cb8e729f4f0eec7d34fc5803e01f2639c10518e53f0e01183f09f8311447dfc5310bc13ef612082e09f3f00b404c4f8984a202aa07fc0ff020e0b827bfc45107fd3dae05c825108b202aa787c02d00a13c2e016809a9deb10ac1044ee588a601240564ee18a66074276dc07f0002) (ReplayFast.packedGroup 6 0x4f47cd4f6f804e3dba938c30b0ced49be22e8eff243549b63e390d8a4d7009c7d45269804644e2933c019041149962278432a4c7009410e80bd0115498623d900ea4bf1ea43d987450e6e211292ec21710453de61f48f78a4b7192c7fb5259804244e292bc0b31e49495620a845ca4a704c479949df931612644ef52518c8619ca85ec2312179493e2ca85f11d2d49361f184a508861e22925c5e10bbe0e6c2c9924989ae1b6275ac4ab1d69491e0198e9a897312e4897c43d225d48e62c78208a177084410450a588960262843d0bb0f651e5e252908683fb00f405b8f24819b07f40664687831a466a2f2c3830d0e0c443cb86c88bbf179421585de8ef748e43bd90a49d37110c74d52458db63b041c88370a48718ec15b52418c5a152491fc2f50cd548f63c68ebaa47718dc15b4ea58ada3a9291cc631056d48de17c92358c960b02919c63f0ce548c61cc86daa45f1b8c916c67f0d9540960ad81612049476e22691daa0ff1a1c3654679803e00b483f805285ff191417f4035806a00dc3c342ff85fe19e2824c447209148ae1f383e923312196432801a9dfb0c1437e8efca453054c7ba5159872e01b403791590212070417052278cce279a912c1cd04c1488e1ae83d8a443468c040521f9e6209ba90ec3a90d421baa90dc123010144b612d912ca43309b4176826e9c0b38141098ce6a42f084c0938080a42b1d14909c7c510654846036856f00d54746220802d03ba4742907cfed0e8a48363e29112a41701fc70c87c72225482618c8114a40f04cc89852058092006a901c1311d6148060988092a3ff088404951fd885e179a7bdc3a71ef50cfe1d4833ea1c700cc8718832a3f716542f351f984b617fa8e1c0490f9a470c40a841b0b95476e8ed809aa3ef010c03751f5890210128f9c0391f91061e01e8ff5030e02928f8c25101662c2a83cc6a120f147be212820ca3db10fc3508f4d88b63d3425d51eb8ac20f728f4c42f0035479e1288b0a9f9f08747e751e5806a050404c51e3844e3f3a8f0cfe323bf12b48eed05908fe03628edc74d102a173a605c5390956302a8ecc0430801475e76085e6a3ab46d418c84310235474e220802d08be438e8718052a3a3117c8718f22a39f20cc8718f80867f1a8419f51cd8276089c04551cb82a2045a8e4c2210276022a8e3c1251f1d39260248e48a38b04cc79951c388a61f343e288150f86132c263813f090202b420282310a4217428e0c19b031233d28dfc0ad032202a28dec3c9078a180a8ddc43f087a38ca881c423220546e635285811e2d46de0dd852f89ea14ba741c0210f8e1f143e487ab0f6a1cd474183f2a36b0c6410544e3888e138a8cac0f9232940762c08589203945d641f86caa16f45a48ba504980721d143da904901353f3e05982451f9e023c00780111dea02a27e7c245083e10947e790b6812310d41168090a3670e9c13950af9daa00e485787bca36304942528f829c1b00841f844e38f6a1d1401c8e0d0132120427151af80660fea8d6c21700fd3c7610b8f1ca103048c84047db87e21f6c25b51ab81de123a8d4c11f201d403625d900d0fbd465e07c9196a34f02c40af8cf4a0e31acc2dc404b809641c28d2c64505fe0b028d1ceff1065468622283f8a33f0a0c1044fb587ce3ed273cc4f51cf14676024845307fd466e18183d6a33303ac248519780aa1cd43e48464a32b00b42209193a00a014239dc02d0e754646852877b0571463e1fd90e108bd463614683d8a31715bc0fb5189888e38328c3c4d707361b6a8c2cd1b1a46140c69250cd8922433424751838caa0bdc0718786a2ef01a42b784109427123c5094731805a1cc4029516da2ee45b239dc01f0e7546060108050a2ff008c03f517d8882026a8bdcb81005a2d2212cc25504b20b828bcc503198d45de10b916ea2eb140c1f9504f8046413a8b9c6610cbe179a8b8c2191b2545be6cf82131b5d45b64168cc8960707f400d4097805a025a508cb0314221264583516b88820272231c43d08c545a6783845ea2cf3c1c1f750a58c6242928b2c54714b53b9e0118ee707e1458e21884292283198432f85dca27f10c421180930022083286cc44108bd2ca6016911c8f5b00843d64b1d84de06bc78990d89633140c5864a1394262c64594849716392c6624d8499163144f65448b0d0a922c4a797cf2f1b75447e2c0843f0f113d5635280811eaa1cfa78fc6d11e3d42c6097913e899b04fc24084cc9e5f3cbc6e844e3827e138a7c8c025017601b2797d0b11e5e10f46ec84411e66348a797d0b11e5e047c70c8f65226a331c21a813d1bbe3e446d650b1a162376489e811f08ba1f1c70c91350262331a858c45d094a1f1c3e290b1223e4504663511fa1621eac7b284351bbe3e1c25a83f10006447a8a3c4a5087a1e2a89ed13d1ace11743e287451e66348c8b09146a27b11743e28745227a04fc0af8d23013245860009138a2bf3bfc89a515d88823e7a8adc03907f5450e70c8745228601f28acc0ed01d201b28abc02321e94556036806f038239f284ec02521393c5e78b8082a2a709141e2829ea2a339c4812514f844a45362c7820c8f3b1e743ef514b82a245147d190248797041401383c507963f2a8a4c4351d61211600f802d1e1602647918051070a038c13281b91089451e04c906f027e3cec6ec51458212))) (q (q (ReplayFast.packedGroup 6 0x4c3601e80af004a01ac8568f4b1c8e03a49865315821234d2989d30908ae3d44057816d2156009401e93131e8a15bc4378f18a62700f4057802500d6115c723816d21564c36129810917a60b82984d12d0bfe02bc983c40913b146ce09e808a9ea30094057803d22b2217c78c42398472332279ec0270202036250ec03d0f31120e00083f8847332ec658930908764c1c01e845f0f9a1f1478987b516be08e411884a9197a094c2418a1d262634d250ec43b020203c4240916107f1120e013803d01463cf49884239a61210ec22f87c50f6a4c1c50e8ccb04723d4422b8cc5075b458474d42398b0210ec22f87c70f562d745b087cf0ec21f143da87cd102a00f41f0813f23664c440db81b303d2074429083fb07ee17342e58001001200ec241823907e60fc488f85050a02125c342880f03060eb439451b38876117c3e787610f9a3c4c2a0804f05c64c4c5ae8b61197a20b41d384a92366060c11c823526194c4e0999114943b4c2421d845f260e00f47348a1d262206cc9894a1d807a39a409f859508b21f3c3b087cd0fce20640848a1d0bce178436185ef199a0ebc37581810d3e047c88a8cbca62707a4770531196be3d5a987c133023529de135826714ed4c3607a87850ec6078a50ec7c50f6a1f1c3d585210ab6155c1fd83f700020fc424b849514394c2e07482e0a613385c66044a9842a12a2983ce17198e4c1c660843b1066096c85b87c5199600043da8fc8a60f331c660843b106642dc3e280010f6a0fe41fd8fc90a42332c22c85950bc2179c30286d1090a3312981c10101e149ce05484270035385e01e83e708a64c0c05780251e96391c78c8839027e101c70b8d9f08a6391c7a5813f007a0f9c0128f19015e20e42038e17215a35a409f8025007a11943e78761238e36bc09e8163222a449a70bd273004a02bc6ce850325fa1ec43d78ead10163a3c3e4845b082a4c1c20b8e16a60f022c08f8e4aa4e749cc6b3850304b635ac21f916988f645a41f7527387ba02bc23287cf0ec24c1c7978f9b24e6047c7c78daca60f140c8fc89eca607332422983e7007a009c78c93032246101c40c84010a4214d423287cd102a332c21f85810b9a08c4982cf571dc94c0e66393018a06119497fc7c70f564bf623d83eea5f7160440350cf880e20648678400a5f313b458252e388a64b8a709c2151c25441e2c09106a5ef44fc6d452f583663b82979c0111e814bc688f87c48fbb46c435287dca27f088418c8135227e046a977c13101b11f8e25287e2a5db0c641b852eb9a6a3d428acc03d015e00947a591591c8d4ba609881148faf04948d887d71f1d093612680ab071e0a7a748ce91010505b6022816ca5cf0f9c206885ea5cb108c21885bc9f5f011c7d752e38cc2198c0248404a57711bc23f4edf81063b7c1f852af878a0f446d952ab820a336a641c43b087a320a076c0b904a24afc12f858d08b217b42f180ed053e187c1e886d8a077163c81d508b887e10ec6c4424980c202dc585824d049233d422983e7007a009c9558cdb1e32042484592bb0c3319842024061816e2c2c1268cf508a607f401e81ef03d64abc030840107fe18640778e6aa55f07ac0f780b7161609341248cf508a60f9c0fe803d1e3220e495d84050a324aba970c03d004e4b7e204806ea53f107c94f52dd80663a0a96dc5f908ae09442c68f7ca173115c01e80b721714b662c782450415495692a84baa5af0abc08d52d5827e1b0c26552d389fe4a62847c133211d4b462579032a59f00f4966c0b51edd4b2e21e9138a59338649624f0787e23c1c23252c78272054c9044f5ba2ae048c70c87c71eb61172962c7c708c54b0e8ab81230e7e3a3c23d84bca58310fc93452bf88ae057c05552bd88ae02b280ac60d0c36146a236cf0d202903b612884590b1a11b479285e3053a0a7c05580ed07360c0473552bb8cc603bc17052b9887e43e295bc7ff05354ad6122858f23694ace2c7904b04194ac63e887c49f5b11247d652af807a018400d52ad8c8e146a955c10119b54aa636389f4a52b008c94a8832a54f412c00d52a39cfe10ac95152a5a49a1f12951c24523694a861f98f0708c549d634b85b88b8f105c2e351e1825647828dcc2192371491676992449db7110476d50af888e42ba358c4550d6145c601084189cdf01dc737477b85d61dea76ac4471da9451610b9170a22b009c8a2446d84a244520c5c39703150f961f2846ca45f088c93a4687871e1a1a914c0b1245147361be922ea2b702fc8e6507f888e456a1c1c38320fd46de2a291b69feb02bc7fa4b0f87062c3a12fc45904bd3e2622c8f8890271514409523786b648da94fc42b0b794a7678390d8a537110494c49fb80863dba4fcc9f913a21b9c4fd5299a52a117a94bc0c1078a0a8a94acf0707e54a4e0748170a5230e34130528f87e63c1c88944c9894a13222e3c4a50b8e3b762318edd09954a3674583c50256481c18c821b08620454106836b0416054400a8011057a449a945c4731fa11226075848923b94a26123829ea50f091c8da5285888244e27e8c027020a3f420d6c155077606b2941c44121bd003622083e100f20aac154802d0042117c00687cea503008c93fc07f24db3864936527d8e0a3b6293dc033230149e621d91ae9d1704bc745527784360c541218206a4eb163c18a820aa4e7) (ReplayFast.packedGroup 6 0x8c53c533788a214c49275335a226349a823c25b208d4cce34e84baa64f195c32c85ca819b03349929326a663008c997c43b22714c9e6cc93271ba60334996c217265711ec773501783a6405a4cbc069132d4ca64118f03087e3782993c0cd264b008c60653238696035a990c5890e494c7698e8208a63f0ebc0c2531d863208ba2c4c5031ba1129e2c484a70f1129662a48a58a637191c28e4e9d9d3a46b2975c43f25d5407621f8f0494f310ec53c45878b0e407298cc2f905c115662ac85fea62b140c9474a1b855e0ac47a040cd819a48a450d5313a1923182988c7a92191286e50d8cc282bf115c0af80ac8bb717642ed8574a5d716042e652d5887e44e250dc0cd143648a60149228a59b118c8708e9aa3f73b8c22d51819ce23d14035517987ba27b282fc21520bd0c3615e830ca2cf02c412d92be8a6b114c2008cf50a6a05748acc1591e8a39c40394a1b97da286c612484988f60f8423187c70f5621241f88003228d441e09792089437033401e9057016a33245af92ab259a04140138b63143607c40f48f0d23c1286e5b18b5f019a0f748bc8409161633d40e08f0d06123c542ff8cc51672286c231849b22cd43ce3d583eea1571f242315031838207d23cecee30b51060e1c683d4819b03340c190310f39417e35285a8a063358c9298c611b9e1294860812525ed3abe8d881251d5d3f4e2c084450f153d2e38a83d89e8712144964ecb890a12344964e47842a1a948834b0387221b6a3cec18319850d063ce8340830703340c18bed1606316270bd0051ed1307e29b840496072fb45814c0d88f63c1a329c83308761f1c3e287c90f561ed439a86531c192fb62328bb38f8e2ebe3d590c89757116412d87a725aa02b25d3c413150907ee06f80d905fa07ea5d2c0090f2d2d16108826e9607312c63384650f8e3d9477b89b513a344fc62d49c98a6210124e3c2150d4a270e2c085a6938317bc73649b5842a1a940928fd29093106c3d58f6507de166c25b47e38262046a296c4f5206214b20c1c0cd03064b8c5a38b5b04722dca0c1ccbb1962033461280210fc6332c88987c90e6a060c2298f691981060e66480cd184a1f8c66591130f8e1f2439a87ab1c1a11cc5af80cb0306003c0158045008e460407980dd10924c449754849857a0be4117882d197a0e9c4da41839996444c3e387cd102a1f2439a843f00421eac1f987cf0ec21f4c2c080a9014e08c409f85cd0a4221246608405090203e402a8183094246dc4a5d24110b71fdc417484980423da23f1c0cd184a032c12d8b0b047233023eed1130f8e1eac70687c90e6a1f143da843f0ca744ec24b927a8ae3104c4ec446b901e1fd44094239804220cc87987c8819b03345e180cd04722ebc5ce846b02da15c421f8bde8ae3117c3e687cf1e261d842b88231095244fc5d94571804a02bc01e8e47014a107c09f808f0442471c5d9446b804a02bc97183e1181a10ec0b68c1f22261f142358221236511ae60f8b451756197c32e865305b20b34330866317da0f4c1d389c310b6272c4e689d1138227242ff85610ade18042e28529138e26a436f87890c5a490423586850e5e209a11ccb63019905b622c865f0cc2096c8fd40cd819a0f8411c8571225a2c0c3ee8f4b1c8e212409f8253080e05b43cf8dd50b0213b46e18dcf090a1f8c0b18493129505b68568025015e00f40b68bbf1e851f766b18025015e107c22b808f042208846d48dd50b021f746e74b03a25a17fc1ee8dd1015e140c4f64849977e45622b8c0cd198508e66e980cd9c2e08e4066884907c244b42b888011ac235946b5848508c6160408087c709da124c4a591468ae3212401280af007a01ac0368409242207a40f88ecb0ae22e9458181631e952e9669a8493174a3c645d389ef890a25422b8c03d015e0094036806b0ae2484422b816d13de189478c8491110a25fc7a8c49912a13b2e01280af007a391c05284271e323d5a4d8c5031acd212676589b1004a00f41f0905f1bee3d44896845d0f8a04246cd8d971b4204c42528101090a3fd4893911f0926212282fc9b11d9602bc22b816d1c8e2eb498a4ff3866a1dea765c9b1004a02bc01e806d081200f4057802500da01ac2b89211175a3d447a28ecb01de277e4ef89f09ea302bc01e816720bd27be0578457215605b47a249b1804a02bc01e8ff3100227bc23289b101d23b2e7a580a51607107c2138b03011d26c63e7876101e6150405789b1215a107c7cd84ed261a047c06781852632274a4d8c7cf0ec203cc01280af007a26c420f84271f364c4c0528109224d26c607980af1e96391c7a8823100d204fc2a08025009e1f1c3e687cf0f563c4c3b093130306022c4d884ed261a08444f089ad0aae15ac90c850513c6279c8958ecb0cd54c664de856b074e0ebc98bc77b13cd4c4e08f813f02fd27be40093171fe526c62a084ff0aa615942b083ef136227bc4f881bb05ea18bc3358ecb03c5060e1d781829fe702bc2048ff29bef10ec21e8df6a6130ab406e4ff39ea2276422c85fe819b35a46cf8e1704724c4c98480cd03a60094057803d08ca1f343e78f130ec24c5c07980691ea2107c7cd808f023e08440bf8ff304d94c5e01280af007a4844986c4ed13c9033611c803d015e009403580f308ca1f3c3b0930d083e109c7cd808f023e05fc09f80cd0149)) (q (ReplayFast.packedGroup 6 0x74c2fe80231df231a22b9c40b0ae52c662fe901d269915ce0ae81591e1a39ac30586150cba14742b94a17855e0ac41074797a042448450b860d0db917f6030800d0172084410c87970ae22c2c2fe800d01724afc58580231b9637746f08443216e37523cbc00d017215c458592bf00c2084410c85fd0b02008c03b83e11632140c1f993510f2e1ea258ccdad1ba231946e38de307924c1c87145fda55e0a7c14c85fb03a631ac6eb91cf1b9915c6122800c80c34d540309321001a08449a98061043236a41e2821126aa1b7c00680b90b3217f4122829e80c3015c006935516321b7c2cc8211043215c402781fd0bfa01822b8c6df0ae24d4c05c85fd22a631d22b8c6df017215c49a985fca60f074c14c4b19801a02e49aa86df0b32170c2fe85710046482c030c00d01724d6c58c8061260d2c662cc83dd18ca104c58c4571809e15c29b3c6c70b02084401184610f8e1f343d588150fce0fcc7d685a104621bac1ce8298a6cb4bac9b1c81526c31f3488953519b8a373c631935126bf074c8e7535b842202e4122829ca6ab003405c935b26aa102c36f800d0172091495f935d89d6274a9adc1ef25554d6664892471c7d4d5e05c8245257d4d567dd800ca6a73c9c00a8f92a6a302e46d583c5048a0a629a2c44b0f114d0634e89c2a67b091c10d829a8807010c2015339869e0832791c04b09161012258c02d1e1e3c8c07981d3034e4ce414c400d801a12c49a044b38cbe177a258c4b109654cd625284b6896312c410c8da909622f0c946d207085a4a32258c02300ee0f84220927f21b21f1c3e28e190f5601f41f983f10b3a12c43c452fb83d63f2a978c2191a314a2603b8807a5e2444a006c80726564a240064845908a4362944c0c1268e4a22422c7c50f921d1439a8844a5130864108854118c236a492fd25f25034cfc6ea525f843236a45e08bbd00ee0f842c0844d1a163fa639987471089342e3c58b838946481a006cfe91706003468582190422008c0f79277078a4a5c14c85f104624a0486c91db0f8e04fc70c807d023e497a940c3c500ee0f845e18dd7177e375423d869d0482090c2c0844d083a39c42528dcf025e055c0d3527780464a146d4525f820a069a8edc44122974364875809ca07b106c25b4fe980462e0c93f800d1a1607bc9a18da9078a04140138139034e06c40358fa9008200fc88a80d720b20ab4275847f02c2185c1704fe784360a62749c21b1d2501d608280749d2717c49444b839a1607bc082802700d60054749821917022e0c68c8139222a49dc7f84e939a1607bc013810500d6009c082800d00463f5c9a187b30e86020c08f80d901ae416423f82ad0c2e0f2c0d881a709d605847d191151a3134de75a8d369a1700349958807268e375c630802d1a16074c79187330f564c4a685c2191b5204e41e28bbf1786084415182990be208c412182411baa476c07f86c7034e055c6e748078046303468f47279e6a3a4c787400d9fd2008c03b83e1001a17cc39388070432342c2c48dd51b520fcc2c087a90f2e355e7c28dce9a17008c03b83e10882436485b87c70f8a378470c87ab1a16447a403c0232502162440385811ba91c9e00685f31fd21664011918507e63ab43e48d272226347a2a6c0430811014628192fa801b00340608fe907a2008c02884b304220a8c14f81d30462355c2c48dd107e6091c3d88dd5101620543938581089a3e842d1854d0d861a5c33287189aaf008c03b83e1088242dc1238de10b0243643e38e190f561e2c685c07d183312c41f844b3a5024c82028c00d01823fa41e88599004646141f98ead0f920144108829f1a3e091c99a4051804616647f4918507e61ecc3a1800d0106047c0288b8b171a049c6d48105004e3a2c8a58fe680a3008c2cc8fe9230a0fcc3d9874301063ab43e4800d25f60144685841708b5014606083d11aae091c14f821b024e34e2006cfe9001a30642c480510be6008c1f987b110161ea403b83e1209e37542c0844d0f1212cc2d1405198c2008c2c483f30f661cdc3a187a90e8a0f440168f3500a608446e881d300a20a6c2748231207a373a7c2c157025e0c647c240518a06008c1f987b30e6e1ea43a2802d00a241a402980f3023e074c0d593390535306668f800d9fd20f44011925f088242dc60c8c65001a17cc99e4c19a502497a006c023088242dc86c800d0f8e1f343e287c90f5620543a2873507e621142ce93271831497e7f48599004646141f98ead0f924cd42cc8fe9230a0f742f9841316193fa692f93451fd14d3e06089fa9fd317ec0f78fe91baa4d362c0802300ee0f8423d83f10f521e5c75a8dce9fd30f440608fe8a68b0f4492f80c10bf607bc15182111fbe08c40119345088201fc39c87451ce6026c01580c1048e008c9058dcb2697101c7b75345a4be03049988d1d13f7101c4fd525fa4be4d1463053498f6a3b529a2d345268f008c9425345a4be30e27f2c6851fc947de20391f6a687008c23d81271dbd46e609391b8a4bf17ec2a083d100464d04995821104324cf46d48bbd17824cfc6ea844d08f6497c1f8534180ee0f8499582110432347c68c933f1a4e444c2c087c50f2e3ad4690533f8b2a4a1a8edc02d0b02476a99ec21100464cee59482310536074c8e9457b849e1b4c2ef44f78afa15ec27b851ca67304fc118809694f3) (ReplayFast.packedGroup 6 0x3a3c3e384b10bee2d4a258cd13027212c2288c11f03de084401184b10bee4a5c28844b1804e344c7d484731e0d014e25880531c1612c40298b8d9eb6353a5a9d27524a912c60298b531b52008c4118211005e008c69d85f70246413c03e84ff0e7e38642dc8e8f0f8e12c25a9c211005e01fc5de8dd30bee048c5e8904e8e6f1cdc20c482382464a0a258c69724a901fe0178d250bee08440118123209e01f427f873f1c3216e474787c70d2e01fa1d0d2070642440c2568ed680a7014c6ae80531b524d1c23d802307e23ab43e484631a6d014e0298d67179e4a32029c82307422d4c25880530bee008c1f98ead0f921ecc39b87a90e8a084486c8c511b0a408c85e8f0a8963008c1f98ead0f9200bc25890d91b1912c601183f30f661cdc3d48745042200bc09c83c509624a746474b5380460fcc75687c916a617dc1088b8d0a232dfc5be920722064b9428885130d5a40ca5c6cb8d078a3a4c5ca4b53805e344c6a883c51d262f521d0c07b01863564029c02307e60e842fb82111bc60f1409c87b30e6e1ea43a2928d24122d4c09f80529bc7008c94d46178c2e11fa1d0c7ab005e374c22083a09ab301ec061802307e63ab43e48d58971b2e349464b95a51a444c5ca4d599a3e3ad42318d2097ab444c6ac4823904617dc5ea4d85888e11042268de31b092f561088bd189fe440c9034823805e35a40178bd7251916260178d2487432f545e88fe918cd025e2fb901880ff495468f4053805a025c029823103a60a6a030c3210db214ca028c145216900be80e8061005e003401183a100fe07f44118da90b120142411c02f00fe07f41d0901d1ec101fe1d0901d00c2008c841807f1b52162609080830e7a3ab42c483f280ff0e8480e8023104601fc70c87c721b2348a890c02700de41d40395083a1060e8680e8061005e008c10c8da9074207f46d693151b610e8610c901d00c2008c6d683a11a31420e00680612686357280ed01d2655093e125824ea0d30f3414d501d805e07bc0308211043240740fe80b71cfe09146d8843908ae0a746d48dab0bf64d9c6d9501d801a018410c8da9043235745de92f080a3362c0288d8e9ec3008c9944f0f8266045a030c06126553be67398e97846239aa74ac3c7054539d605b824925c1395622b8169014d0186017806104224a8a53cc243076e0a622cec5951d2d01862ce854114f200340308d62849f093c170459d801a16746918d671c172ef46e84c198be2091c14e4bc180462f025ded0d917073bfc8ab459d804600340178bc104220f8403b812300fa413c39c8e190b3a1f1c5c18bbd21b24a025c1d1131a3e11345c187889783358c9428d04977b347c6938833224634725cece5d05392c6610d8e6a8f7b1ffc150417d855a4c62017c00d005e05f43de8c51191a29e6011850307e61ecc3a191568f7b1ef474a87b30e8605f487b8a788f7b05f40178dd082fb00bc0be87bd104631920bec17d00ad1ec63688533848e3d820bec02f02fa14cc10c80231df236b428190692542047c7998daa8ae33e4c00a8e688a67018410880231cd62c6497843a1888242da1bac34701ad05f60178231165209142cc8023230a091c9478d2680c30864108800d004626c46b38b99173a35741f9904f216e4a3c3d8811f252a105c220843d1ad6202c6b08d051aca09447c985a31dca06cc34b908307820af41ba402f80c231840118f0f00fe1cf439a80610ae2091401781d303ce07b47c0901d1dca370a017c57100c239547878245004601fc39e8735005e3b947b48dc2805f04fc72a806117822ef40118f0f00fe1cfc3ae873d0e6a150413185331b52048407c91711c1605f4017803105da0e8473a45338ae20184787824517862efc10d8c191bae448422c85f1249e16543d3933d0a66082c1e090831d814486011807f0e82202c9a08dd4a03b2f0c5df8f569e1f01842b882451e1d3db618c82069e1f08646d48ef9842239aa60cc5fb183139ae9038431236939560308a789bc74cdc6c74d0b848a3b9253cc00d1ac501860308a790f7a008c03f8e190f8e20cc62f47bd8f7a0864108933f18b529e6030933700461ef49058c688f7b0f8410c807718b631a42c0843f1a16117a030c061004601fc39e8ead21911c9e382903880c308642b8872700c24ae411c8dcb1b4e084499f4061843208442a0800d04c635846ae803300c229e46b58fc508b2493c7c9811f0a42004493c87b70f7a1eac39b8f6c80c30f840304c19878e0a6a393c727108b3cdc87b4727801a008c1f093371ad64a2488987c71c321eac60c8fc48ae31c9c63087271a3e21140068570908b08646d482110a82497a393c0230e4e211493f83e10432084462d8de3267e31a26f1c44100ee160486c8d0b9a161f1a422cc390e4f1c9c2208f050e4e15040068023108a2c6686c84410f8e1f143e48e190e8a1cd47e28f9f02ea3c3a422c441172e2e6c422472780ae1c9c0068d0504723472393c3e125e24cdc0308d268ae3008c68f872701f2358a030cb832511003600680610ae202e401e85fd82a602922b9c12f034d0186006806102a63daa030cb19001a02e4030857116164afc2b98e551922393c74a87a90f6a4d622b9c00d017215c495f8b0b0f3e17f47824061801a02e42b885991616018458c8de717b60f442fd82a103ce07b42b980a50056)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c5fd44779f9e2eb20fecbad08c61f1c02f82b103fa11dc50b8b5488ef3d9402f82b123622f545a541fd975a118c3e287b50f8e3d9421e84bf056243e473f8e7516f246c40fe8bd508ed07f6059802903fa2fa25bccb79016604c48a48c0296f32dc45bc8c1124f22dec2908e9184a211642c685ed0bc139d65d6843d21f239fc23187c70f560ac415782ad1c1a11cc7ca8b71182239d45bd4e7f85620f9c024801b00522d7a73ac2511e81353e15883e71ff526561f380431a9d264e21a80af1d61264615782ad1326264419289949ab308b47884d4f804e3c62680c0d905fa037a5d9c1131dc900c60188d011c16330402f92b918bd00c60188d011a9e017c612843f197e008485b8cc68063394c01844a19766444a018cd591a02353c70591130f8a1f2439a803119c6129400484190006001c88f40098012002c88f447796ee46c45b340318f921f4c39a87cd102a1f1c3d587c50a8210fc2c08263004238341f985010a0a0f846628b5d01f245c423b8055001200c42504d4fa572017c0178c5c9a03353c680431d863a4c3a1d2c1250749353e661801f1a9e46e46d44e1781f243dc0918e169ca705a46854e178e7e1d74253817e8f7f193c31344a7827e342a250c789264e129c3df87f70ece14bc0f085cb05ea13042504e0b9f9e017c6088c4b1c2e30447298d5f003e382a729ce1718221f746594e179ac630467e78c109aef1a841d586ea9823304402f8c5d182234040878d769c17111489c4de38242361678080809aef30446bb4d5980be35626bbc05f18493566612901d18b930467e78c109a9f091458c4d3b80663a6c8e28cc4982334ec6a78c11197d353e661801f210134ee7e78239061a330a3fec6ef0ffa1f2a69cc02903f934de8a392c49a23202c9b04d0180be3182628c1690159306e255816921b530562fc85b8897b1a5c25e4c11888a303e00f8e1697af444c77193408a97152c9234bd5848a086c7b64bd1886a426a5e7c1691eb12f0611492b497070bd40f043a58d4a12f205bc3a51f99017e05b805f17712aa63f287e0816f02dc01e80271e32109c73f4aa780023a6a05bc03d016e0914052802724e606cc05b908c8fc31f2c23147b9a0b6152e3dc90aa8873000488642498432369202fcfcf00bd07f611391b280bf07f402f8ccb00be330c5538e7503d6074c124805f08722d8c5af8cc1198e42e42928503198a152c23187e10f9110e621c805f19912a9e02f8cc3016e07bc66d81090872017c6648b6316be42e44248cc4942f091481b461587d6108421785bd255a16ea21cce7f0c2a084484e805f007a02dc0fe843908a6115c8138e751996330c6628a1708c617e414087cd0f8a029440a87c3027e2a9a50bc03d004e285a553ccc71982331466685250d8e172c20d84ca8c2b02dc0fe82451f72409c81b851908121852552c43f087a340254cc2451fcd285e2139019253e191c953442ba18a48d42dc429984522a92087cb831065017e54c802f007a02dc73f82450856029402f8211154e00440d9829903d601a4105810f072746d47e542998422082c1c98a17053a0a64035830301d20b848da86870bf22f5a02fce7f0856091401e80b7014a10e402f81eb03ca3c141228a1717863d5a02fc0b719b600bc73f8439016e3ee454c8409204e2aa401e8245014a10ac50b805f24e606cc0848f5695533c1460a4aa79cfe091477a4a99a59e091454c4aa58bf23a5254cc03d016e2a640544aa389e2274a54cc45709da274a30ac0b7007a02a422b842b03fa087c96c8a1717822a64552901f0c16185432e8aa90a362a9c2e48aa30a86306a5e0c03d016e029410f92d924720e4c0089132972b086c1044b93a196046a5c7c36301b91626290859c854700bc2c48b8f054635a25c7cb8f005e15346d74b8f8b12008c0179285182a4a321ffd0b107fe16ea2c3d12703960b8223cc63908f2161a1ffc58f07fd2e368d280dc8d7718fc35d4b87843e16f25c2c1ef0bee08a494b4b7f8046049c7488b4096fb1a8492a4b418d42445a029c053265529e61149070906f10fc6aa46dd89fe3e9230ec1b3041d014e029854d824e2092288c6a1097912c600880d687ff0c642de86b525650f0609580d6876f06d407490d080a7014c186c3e1024620da151cbbd1ba501fe20383fe80eb008c884405380ea014c1f0807f061a35dc151811f106d0a8e082802725f60304151430d842200bc9a38e53181e30446c58139018204141e281a703620a8c186829f0486091c71d8f3d02b62d0430e84eb0dba1acc38c430d818204e408283c50362069c2fc8281245e38ec0ad84ea8547041401380730a9a01aa080c4ab240d01fe93b81ef042200bc03f81010bee4a5c6b14101804e36346098c150272030408283c5053201ac0d38041007e0e5c88a82e080ff01fc10881ef0bee4a5c5e0407f80464a0c08f81ef042200bc03f8d69020a0f140d38299027e08c48ed407f805e03046b4407580ea01fc5c6407580a601d46888d39171e4a3203ac027042200bc0f780751a0e2e1c69d8b85018204142fb806b1f4e0a8a03ac211005e01d40608d0d0a2212c203ac21103de009c03a85f7252e0a8c14e8b7f16fa0edc1e08ff102023ef203ac21103de009c5c88d13172629e403a8105078a4a5c7f8856b061912c60178023209e01f427f873f1c32) (ReplayFast.packedGroup 6 0x11142e65081827e3f8a818c59b07dd40161ae8ff1868e08327e6c5d907321b5a57fc3dd198e2bfa7d4c2e718393cbe8a2916e9bc336ec6de4dd995ea37446ec4ddf872e09826e8c6e51ba137663708af69ba31b9c5a1462585a618942474dad99be00e46514cc79b5a331a6ddc2171b2936b62818cc89acf0a048184c65804e478220ccdd1083236ea18ec4af063921160989060883310646ec84a5108a3cbc1f0913908ba11ec001802300421f1c6638c651eca1eac8a39001201e12dc1f78d671fe2166c6ef4d9d88ba438476a4d23a18a16da25cc4a5097110664228fcd1b5a36748408d23017202cc02f8dd11ace331c632801f1bc2401420c4de19b5a36748408d231f52377c7e680b90166359c0188de104a2115c0158c50a10336b46ce8fa91f9a02548408c65017a331c1518dbaa13704fc846c4ab1e1d42066e88845009e117484687c50e8a4202846c0951f9a3ad40614fe7804246526d6cfe7198e36b46b384ab02ae04b408b508388aa179c2f086d10c0936b66e888451f52377c7b68dad1fce44fc66350819f3e419609f90fc9fcf3ea46ef82171ba221147808fe69f53374479b8fa8a0c712ac1f392649f533ea48318cc7004636ea831cfa9003a3cbc90082111fce0894663505b823e3fce01490609f533fcc66390f51f51409e1169062a03b00a47fdc13720c13fce1128f2f005248027f8c1251fe208b46d64ff19e5e047c8314fe9807a39527f3d21b1f513f366e88dbb1f9a331c01188451d6a44246b34fcd9e5e480a7dec16909c93ee62f687b188aa1ec27d4ceb51acd3e9e1f387b38812217a39bd0c9004200b439b87b29edb11743e38f651dee26d27b0c4f31b8f0f644e24845908a348c2208dd0908b3db47b08dc71ace3e9c632884524a6331a7d3ca1b1b7521164228dd09b8f374421f8de11b8e01247b08ddf20ae469c7938c65198e36747d2c01f1e6e46b27b0cfa51b8f3d846e34fa59f4a3db67b68dd89f4b374479783e7087e41b46f04f6d887a37427b0c43b1ba13d3e01e92bc89fb072427e853c9e37017c02947bb889612143dd91889deb1c442af86749dc70c1432087130ced3a0e3738ff2983b0adc88281e2980b0ba415c4c038abe3a7a235c65909ea11aa5f8cd950426369230bc60b0c2d184e312861308fd273e37089ce97d300cc21d8bd59d06117a26ac0a9072e029a267c4d5099e10ca5e9c13701912f3601690a4978f190c33b4bbb83fa2fda5d1d10b24f12e7e1c58694973307f4513800d176d2e46014813716f5289e5138bb696f7184c31282ad08fe037a5bbc4411e152d5e22a8f7c944f2d5c5e98b490042289c5af8b891e0649fc21f8b8113422f6a09dc43520c9024609d809096e30ac41f3920496af009c0fe86130c4a041423f93089437017c066461f96aa2f4a168c231143507f60fe826305a23c1c30f49a185620abc861461f8c3e07f415882af134208c45b88b5704763d045bd4b7185a207f45b88b91042e11943e38e191de92dc64d0823105a207f411d8b71042e3b8a5b8c2b1055e3d0460e4b598f8e1f1470c87451db526fe000927e934307f41318f05042226845c089bb8882269687f8f011db5268630f8b5916ae11045bb914a85a326a4168499188b2264473449958a7a179a4c8cf4f01550b465d882d1087607f44d283a70562163c157820f04622e242dad21f08bd0b4616881fd134a0e9c158858f055e083c1188b890c3e2dc40908e1101010b460fe89a5074e269c2c78263059e0b141e9861f05a216d44ca80ca8b6b114c1f382af055a2f544dd89bf19ea16d4195843302222642168c3e7134e0ac42c782af041e0b3c16283d305a20ab4063826117aa26ec4df84510b6a0cac7a989911d0a04444d08b81028a2f1a5c4c211134d2de620a90be934b26944d4c223134f0ac4157914c934b2e7c0fe861f16b2084c093874d9e6e020235cc8ff064a243a30fca270c3e353c0fe8263134a2e8c6018bf108761ae45c48f0516f200e4110809917d21d3478984a905620abc118823b1e82301235ccba3004a098c16782c5007a02bc78d8f19011e088435c49a583fa098c0668b8103fa187c6a78bbb00720ac4157911d046208ec7a08bda8d730f4c5f483a710b9187e30f82210d71187e30f86b983fa098c7b08f048c3f07f47b68b4904c60b3c16283d305a207cc30f8613042208945d889a503ba2e645db8bcd074e03345ea8b8122f6272c35c911d0bde08ec5ed49a5855e0ab44d289a7064a26a27b6c1fd04c603247b0ca2703fa098c783c0cd176d3c1616882cf05620abc103820d0b2a098273ac1dd21c52f5615782ad137626fc19689ce94e308ec88e4a2785620abc8a749a9855e0ab45388a27010e26a255fc33506522afa0fec1fd17322f5473a8b809d2b1f1c8a187c49ceb3a547718e749deb020408f8ba89dc711045d4811f1b093a5673a8bd304322ec40998ba89d27007c93f4e7f80722eea73ace7502622ea273acb77088243fc220809900024a145b64d4f804a353a608c0990e8a303e3e290d897ab2d545d64b77827e0abc5ab8145023a12ac5bb4ba9859e0b4c157811521964b5a5bcc2af027e05147ac8bfa96ab0ac4157821f22992d2e1188f4083fb2eb40fe8b4b1f9e2d625a5cba3056200bc50b8ba888ef10ec60741fd88ee07f41578b4b179e2dda5a5c2af061a)) (q (ReplayFast.packedGroup 6 0xc4a1c1cb39077a0ab413e82d9077e033c3af8b0900960ddc1c786df143e018c03280cf05fa0b048d286110c52294c1c184bf098a13b43118a5487070e0c41f882b145248fc5274a1f943e28f451f82fd218a28dc16091a50c2228ec51a922d107e20ac9208a2500d228ca51ac4bf098a188c51a4b09855a09f416c83bf20d51d7e17e82ad04fa0b641df810d0a820bf406783bd03860bfc86281f50ebe01944cd899d0a92263a525c1a31e951d7e3af8a4a877b09f41c7804b07792bf621a85b6952b2bf425a8b08849b093406449db883e108c272460b93b612d44f4427d85fa182c0be41c383862a540678c8504fa2662026c04d08a2307a5adce371e36340a343c05f19563c6c6a1427d84fa1a1c08f81c300960bf41568115023606345b48429085a12ac2568b5b00be3d5c31189d7008e1014206427d84fa047c0258c0b033e02cc6224687823e012c5c985fb0d0e0452605c0d10115182e30582c09727302c17e90c51725302e08f804b05fa0ab4160860b19192e4e5c991a50ae92e4e13e81c3160e2a5414e427d809609f40c683bd823e045213ec11f009609f4211811a84fb0a3408f804b05fa0ab4758827d16b60ef20e1c2fd03860b022beccdd1c05070e0e1860b052e033c02582fd055a09f41dec17d022a046c0c68b9316d1070e7fb864f0c8a070c1de82930afa10621decff70c9e191430581c3055a0ef41dd84191cba15f21dec0cf1fee182c02582fd055a324c1de8c0b0219324e13e919a991b09f472e4c858346033c02582fd021a017c622cb690229302e71d912097431a847048dae972710a47d74b69871e2a4a59cc65f072205f2583c38d0cc207340be4aff8346043254ac0651ccd0906120897e8ebf28a42a48a4e83870bf4160860b0096070c0be80cf04fb0e3c08a41c385fa03448d290c5009609f40df89d7112e0a3c142875f05fa43148d2804b04fa06cc0e14a93972604524ebc1c924e509f600c842f13ae09f410749d78032005c4eb81d1050a225a4ebc1cd0e7710bc207c019041d09062a488cc80970bf41c590c50582469406880cf0c1605f40d9804b0e761504207824113ae109c00b8421085a10bc08b82090d0e06341468289160e07440b88f1f1815275e12085410366012c06780d105fa0ab40e181bf1f46073c44b8297051e082421881170d0e1c5420689d6912f2a4c54a8b38881f150417e82c10c16012c06791a5218a0f4c0c68105022e07dc21681c3039e103c543473b87160bf4160860b02fa06cc02580cf01a248dc862873b07a60f540d1819f031a04147ba8117085a108c21881c30396082411785b70bea10344e9404b85fa0ab41f3804b03851cee1c582fd0582182c0be81b3048218440679237234a431406982ad23321cec75a810d1f46070c217889716d2082414784b51742251239dc17d0366090481b80cf01a203cc94b819f031a0f2c7ba8117252a10b421881c3037e08240e78211051e15d42088c450e76339423d8afe8e771cec1518d42988b324c6468c851b3a311294bc0cf05fa0ab40868fa300be070c0b8842d022d49ce0e781c2960f06cc023927293af2a0c4eb8547160d2e864a8849512852da64a38955092a261244bc897112a125444f4b5b97422d6c0928b689743048c0938ba0a52b011c0524ee183a23b8429b92de9c0b381410a821719ad070e068801a837f070c0df4ddf8382028c6ef476b8f1e1daa944d2610fb23a6a943c83321c24622414c137105131960828c649ebb01cc7ae8fcaa50712943dd52818b2a420a93bd28500024652900c48b02d6433a7e4c03924023f22826c023209a41ba853c0230246429a66ec05319b91d2601c84470e9149d63398e9f0c7e16da679d0f7024633ca932c025015e023a92fc1452151490e3c68af8a1bb091c3bb432b8656490a5bcc47b16f244e2746c4591d19264e86e845c9053264c06646a78d4e20a292ac58f041536469278d7e966f2b241928af09363134c84446219362493c6c8460f8c42183c23f4a93966e2a442a18a92966f15242a38b36a49f35a42818d5ea04f04f48135215a42a42d2804c01f201241fa90fc43d24b1482e0a98f46a40b1e345875201a1c243628edc6bd13d1432e01990caa04f10d481351c38a923a0a8d9c1b904ca07826ecc2fb2469374615682fb05c12be61c08eba8df31be47e64af59bb22bd46e88af8a32b41bc8758462a3270124585815f019545c60ee84189bb31b0c6ec4187815e061a2b8c25b0ae12dc612a92f490732dc441c4e5b889a396a77ac3051de9301631e8c0494f317e453c516f807e4c0a8a9c0b5255542f62ca90bc831703a40c54c13944e304a8a7c5991639453622491c2a29710ec87f8e98a28b02fc8a1c13700523fba899c0390da211543a4c5e30bba08c429087489b3b11046ce5127889601e43a28789001641ba12fc4590162097412f846ca19f010c8674f1f88aa3c7a0b5c16b063e3d62885c25b21b705a47a74b9d8262022a126c0b301990116792804504a217c41268b9ca07f3c94024903e8157116405550d183ba465a865c43b2325430e7f68baf975e1d1a7a0c3af1b6502ae78a859504b6005400b84330156044c7a050a9889a42a23c1c3850f0542f610d9286a16f110485b8001223942e634e86a51b6515ce0828572a15740e406b50a584264d0a2e6c5250b02) (ReplayFast.packedGroup 6 0x1c0468184b1041d344679d8ec09a070be41ab83d499bb13445194caf8cc207341704cab8ac21022649c5dd039a178a303c4fd0a7a0fac00d450f8b1a17a42ee450b8a16181c2874c8d8a061062642c2471729311601191ac983f2cbc59886e715d930664f489e70dce2712609cf012359002e3a285810f12002c7444c118bda446a605c2cb058e05c25c7cb8f01b12f6e7f88092977710bc00c838b17630e341074b938cce1bb25c8c6ad0b790d361a6820c9717192423f46af8d521abc7bc46ad8d5a1ad47bc4b818836168a5b6c1b304a648e257fc2250b1e116412d92390416005400c80ad02262bfa048c0b101212d9e21a80290262480c59280c889b313648d54b55837a17243f44b4b87020c440a687958eb21e525a4c38f02e12d0e0dc826903c117463638fad0ba2106c29084c70902100a59fc4a50892107259ec44118212c961158f10813336a404c80b3017a02fc68c8b2518b5026604c91431ab92c8e220928508ba2c8600090ec813336a46d28b2118b6017c68c844121b21f149428745000202649018131027e3dc2590cda916422c8a592cd5d164300b4873919516412c8e7e78d18964341946d54b1f843a30623a1c2170b4a200c40687450e863a2400091ac961f132c11886c30bc52c26021840700e12c1e12d9192960304c47f94aff8b1e10d42194ad38dfa1b5a54ac1dd23a52a3606680c894c33cfc6b2499d9ac64c946af41b5863208340da899c838f071c1304a5f844a48e252dd1130a5a49e252ac43b2121294e21a822524c9011622c8044949f481c11192e4947f163427684f3147b11542f58f7c947301e49a24a35854a0dec73b87e4945f1bc488c49bb860a19d2389c3050e262f1a4c6c98d01951fd61cb930a8fcb18dc19a82b68fc3190c938461f88de43322e2c1ef23ed105e20d8f8686b7121420d84170fc21f9426385c508c643841fb42b1888210fc65742af801a26ea103c54100a50036006861f175900365df8bad001a3f3c5d687f503f900365d681fd001a2d7c5128bad05620abc10e820704620d6a512cbad05620abc512821d146928965d68b551422017c1518b5e94232eec4ddc9bb17222db24ddcbf7175a01ec51249a78a424baa208c41114210dae0c980a685a30b4410889a706d60b441088f071e090dae5aa836b13762efa1b5c2d1182628bc5df81fd055e084415683c502720daa51ad1ef212928be5af8219176126862a2841885a32efc0fe8b9105a22684512cb9916d9268651381fd05a21fd60068b5e8fa31b84494474d847611347fe46858b5e1b8449344c38c4a467201ac43f0b02200c3e89327101a1dcc3a2823b1cb63a2404e826f24320df400484c3006a1a148ba462f887e160499387450476396c744809d04de486433f837d0012130c01a917486df13d43fa87ed0a190b465df8bad05a2289c2cc860103fa18bc4dd836f023e04e43a68b6686df18bc5ed8a2703fa2ec41b78697079334444e1436f855e0ab41e4836e8c5f2f6c51383bd8b02344470942d1877a26843178d4f05a239fc88e8bbe8c5f26844dd8b8b144a18ba4ddcb9103f926864d08b81177e2d7c16889ba944b16644ebca27177d18be50d8bf6877b2efc4d08b81077a2d222f2c74522f90ef615882af005a2d2c88e435ba2f644745c04359870a038c3c2405d86b6399c02e404b809606341ac834302290ee61f5842f0a3614742fa81ca86b70d6c02ec0d300ba0ef21adc0d300960174032835906b6289217ec6951ef101760d1805d09e50afe255930e839710842de851c821b0e3414183da81a30e3414283da80bb1794381871501a60344025834306b60c8c086805d104e1e340e584b5168628d456f41cb964a2c3c569410d967e12d4590405d8bca1c5402580d306b60bf402e810d096a2a340e58b00821b1c5454b81cb16290176025835b0346034c38a862f0bca1c0c1dc86df05fa043491f8547057e12d4580805d163d0afe381871500960ee436f81a301a60d6c15f8b228c5f18bc3158b228bcb1c0c38a804b07721b7c1ac8343064628e4530889d147a28bc2f285c914b619844eb817c947b012c19183590dbe1c5417e835b068603443818a3914ba298452f9205104e18ac5838a3d1456072c5264a3da2ca48fa51bc37f062128d60258323161d0afe025835b05fa18bc91f8547162a2cf4086805d80ba0afa0e5c06915fd034602580d10cba0d5c1a181cb207128ce1c886d894530e4437e83da944b2a545244a218846107c1c7839109cd072e1dc81ca943f0094045499f8e2a18124cbc0cb1436031a0e5c1cb02f90ef61de804a8397265c0d981cb040d0ef61ac835b07792676987831d2065265e0d991e904190afe02582bf01a20d0c1ad82ad0cc205f40e4899723d21a547bc89d6932f10b400d498f804a3c424c6c0c700b202b23afc285206d182e210842f0b7d0ef6305899884fb10840df404b85fa48d402541c388162762025c27d05fa070c02582d507a6067c0d180d30c150e0e1c0831084fb070c02582fd05aa09f41e943779126006a189c42723f9029601e80a480970bf491a83bd0386012c1ec827d8346067c0ca899880970ef413e838f019e2c240258a2100ca2632025cb39077a09f4067875f1612012c1bb838f0dbe287c1c18997019e1b7c17e82c1234a18a44cf898f133a1a0491f88270f1a))) (q (q (ReplayFast.packedGroup 6 0x2992533c263108a033402587b30c0a10ec22f87c50e8a15bc27988c514cb09a47398d2894b7098c0258323074e0f644a5c9171d9a15bc2ab856b123e22f449089251213252c4094845802621123d9c04b1ada1ecc09e8421002647fa3d9c263009636cc1ec83a7124509d682487c4809709d4666804b017631ac3d98dc10ca6375a13ac3e71b9a375c1f3804b1212030413a80951b82014c2a0840d054600e48868a5b193a17b449a4a5b807211045ea4a3b8cf240242a2904e92131ecc13a8dc11bae24242238f08921337043d98dd71476047c48480131fa928ee8d19134921301ec13a80950096041406247b387ce373213ac3e71b9a1ecc6d18dc10046012c69480b5019a16646eb8be317c231ac21d82750422242435692d30c151ece02580b91a5109d65f4917f0e4a3b9c81787391c3218e40ea87b50f8e296a025cdc10096368c21080132126333451d87b30096368c1f3827525ce017c5ad8d2921b21f143da8dcd23e6379a13aca3b0096368c00b8f2705464b9c213842f0bda0fac009801707ce4b7c762827494c710bc2108229172128ee0258da30026005c03481ef208909d62f082750c291ece1f38a3b0a821eca51dc3e71c8228ec67f804b1b460fa400b8f1b00a6102c8788ecb1ca128ee0258a339b4610840099092809710847598ccd009601a61f3840b10bd012e7d3885f009621c42b5886e8097217c7d38dc1146601a442983e907ce466443181030a8228ec109826b0ef621740258856947712547734a338026005c908886e94630f9c2044a23925a48ac43f4a1980260fa4505c10523b9282644889050662249a503c027017a2e72502ce3b256d28061658eec80ff010c03f49ff8e8a3e5a4c8c0190419047608b83510239259e252900c92cb12943ed490b99263aa42ee47078e0e26ea484cdb30426368a43dc0dd171e46923a6c2170e9a08ec0008e9c8f1b3bdc7b2869d207a3fe23c0cc25005e319a14ac301052a3bc2395c19f1ee500d601a89c28d231a3435f468f858e0b2416282cd05964542344c8f30dce23c226fc4ab08ae3ef226dc4d709dd03ae07580e909cd133e31b82b7220a46ca20ed23d104d0f0e0c480a3018d0dfe3848ece86b316cc7b1432b86ca376217bc0271eb90ba617c835707a50aee3208ef482bf069438a918c823341ec05640fd852e0e443808d0302320c8c1ae835f01fa057c11681a514060aec4ff8a2314ae28c417b92430ef10aee08c822d034a057c07e829707221c04501835f0646340c15d8a0114ce29bc43d82f70d0229943bc837f0f1a0c4215dc29707221c045018d0302320d7406d8473045a06940b980fd06be0c8c1c082bb14322b244b3896501c60ba43ab8791029605341c1844b094a1a2420e42e985d21df415b832b0c622cb46018b34857703f414b83910e02280c6818119045a06941918af90f221df41ac8a050c6e0aea1acc77d01fa1a041c0829707221c046818119064608b41e181a502e60a9c0718b4b097e28cc5458b030c1a176417b8ac5156206f48c18677158d0bde174923a845b046411082970e02057c08c80c70ba617644c8415f82be0e4438082971a0604641a2835d1406176497980d6839b18ec60e415f87220a5c3808a0302320d7468186d70962057a07ec22d01fa0e4414b8701140604641ae8345039a1b6426b84dd1412126456a422d87220a5c38080fd031e0f6c1828119068a08b436c84d715b108b608c834506ba0736348811a82bf1a3c34882970e022c0c26f8d6481fb04641af835d068a0c8c14b83910e02340c0e682f7099e2b045368a3b15c20a94174817501c648ec3bc87810e5603f402784db0c361a44347887b15720d6456e85d51516382416481cf0c023bc40af822d018921ee08c8701052e17642e9c2230c01136e7e686d71572175456e83598cb20d62267c2f7052e0e443808119068a340c1828ef1034a133c26d86290c1a19047e686d70b8629a455e8297060a3bc40d28119068a0c8c2e9887b12121de43f987e9037a2aca484c2e9056d21ee38085411cc5174e17482a50cb22ad415b81bd1215136e38083050ced133e1828701072219dc30686d70baa2b5a17bc70102320d1414b839114060734505867b140d073614b83910e02280c08c83451a0607347e686d70baa133c0d28a0906460bdc26d887a899f0e4438082971406073436b85d51f9a1b6408c83450646340c1ed82e30602174c43d8cdd099e1264484487b957a18c41528655056e1de443d8a7f14c629d41acc1bd06b121ee31882b70ef20a9432a887b14d62adc0dc835890f718c415b8779054a195453481bb06b22aca2e9c87b1412133e2e984cf011226440634a03833e39ea0e6c119068a0a5c1c887011a06073417582f71405073638081cd14fb069427941cd82320d1414b81cd09b72b44033918a839b1a3c348861b0caa04641a28323052e0e443808d0309b62b5c55e8a69141238241528631036e073415b8ab312170d643bc44db82320d14534868f0d22195408c835f068a0c8c14b83910e02340c55e8a7d1216282456d82a5037648ec24c877915aa0d6455985d91606180426d85b1086512c600980d682330a5c38084b10d223ba48c6818f1a220462704c5d5151614fc1f3844f1acb10cc2d8860089630a5c38083911dd246340cf8fcd0dae063c68885d30722) (ReplayFast.packedGroup 6 0x234446685e9111a233c37088d3118a0e4436b86db230e19f434984bf09a2229445d88c301ce2304181849910f123061c88ef107aa05cc1918b4a911b2b6419788cd11a210bc210855f060a16fc56b830506ba223425a8bc711812cd60cd8870965b1b9c4b14b25910e1b9c43e4af98a0e428c3f84ad984aa106256bc42f00322a2e0c1870707a925d611183d491fb0954025842f0032082411186a11c0523c6217801904460822383c38b041d095619783eb07ce150412a8a8b0e0e23f42d788f112ea2b5c2a489331d8a22fa478c3eb07ce25e446f85391d8a175c46788f104ca365256bca8b11fa16bc16882550a820cbc1f583e712ea152456b865f0d5a2b64570c5d50a712b6621080131192236c0fb89a900ce023a56bc2d100962b643728ad715c2232457c83130c052be61808d6695c30fac1f386610a7a1ab456ec2c91d552b661f583e712fa3b144694ad787d60f9c4908ec5117925d62d582d100960fac1f3896d0cc214e429e85d50d5a0b2416a897507aa1b9448f48fd8e0e2a2c12a8541065e012c1f583e711fa074c56b85390a7a175c2ea8ad91466103456e854912e61b844ba4add85aa0b2402580190026005c4c289870dc624944b183db034a3b8256cc42f00320f9c2a083eb04aa2a2c38388fd15ae14e42eb85ad04112b5e1f389790a9225b4655893291fb1c1c54582550a820cbc02588fd12f2298c4bd88c90dc20c044be895b1de2069443448fd87d60f9c29c83eb07ce3b142ea88cf11a21b8446947078a820fac1f387070a7a0b24768484591a21b8c46947078a82206c32e8a8b05a2095447e8ad70b5e18fc35688db0e0e21144904ad78a820954025897b15ae25f43718e6312412b5e12a854107d20f9c4ad8ea124a2220c4a08497129e2b46268848c958b068c06b4a8b8a8209541f583e712ee14f41648a8b15892ac6558897e84ab09542a0842f084249d45684ad58a8a2332568c255158b25fc333804a9583197c3458f788fcb0b943f24ab9885e108435682230b7d09561978541157207dc12a8ac1156e019c433854310e12ade55b893095833a9455cc2550a820f9c55c48458666369212ac54104aa2b1c42282550a822b1c1f5801307ce146c327864d15822ad4206806501b92b060258667119d2ad62a3893694eb0f9c033840c93532fc465f4255865e26a42a083eb0a36193432785ad085e0064009820904aa39f406e4a33926e24e4370893a9353150419786028ebf0f9c5fa8525180d1a2634488e6865f006455a8ac515a22ad456085ab0b5a0f9c4d483eb14ea14e4519804b158e1d7c5378ad51c060cbc56b8ad911aa1b9c4704ad987d60fa456e8913124e0ccc372890315b2262256ec3eb07d20cec19b86e111ea24144948ad98c9e3af256bcad711bd2b5653f8ad50a8e2b5a537ca6f11a12b5e4c283371249211642288528ebf00643af4ad587ce38042928e0695a32ad456085ab07ce26a41f58a750a7200645689036958f0fac5634ad180960fac1428a63158f190428d4ac187ce26a41f58a750a721064560840912652b161409036958310bc2108ac1043e16fa560c9a9156a10bc00c83e70b5e08241408ab9957210244984ab987ce151420488be956f150c49b4ab59352087c30a4ab392fe25dc558c54711992a2e21784211d7e19d432085b694eb26a42f683e7081224d2519c9a9009610bc2138a33180229d460385ed228129d61f38bf50cbe197416f8661085a109c292897912fa1b8437286c712f624845fe83c506920d847968e0b16d128ce4d4842f003228cc53a82811729298e531897a94eb08a4217842114660b4435685bf07d6146c32083e70bda14e42048a7494ff237c46d8547116d27fe217801907ce387c714868721b227fc3e24a75917e24dc4998547083129be45e86e7119d298e4bc86e71241296e48b89370dce24e2519c2631422298a4d4c04b0bee28cc52d89a914c5296e2178421045216f432e865f14b629b64c1897f0dca248a52dc34914b528ce2fb804b085e10b42138a33059a0b6432e865f2282301c4c1897f0d8e1b945fe896112463cb40c983d694d70a344374a69930225fc3738922946717dc217842114662e1a533c873033625a2519c263142228ca532c9830dca25fa519ca3314b710bc00c821f041928ce2fb842107d21a3476b903a9323260c371898080970f9c6e68dd700964cc46e0494b8032004c00b88648097012c666411d885a0472422c54710e10d56279891c8097012c6eb406386aa0832025c04b1b46018c00987b382622c92031c04b1b46211405e87b3085e00641f3894b1322389463f8d490066018a4c8c04b1b46211405e894b0f6610bc00c8209050e0a0c6948c6b00424cea4a5c04b043a368a197c32f064e0ca4470432f91aa0cbc4934859885e2642422c04b14651ece2108013002e109c05980a9011e09dc0ff822710ba21646d983290d7a21ca031c20904624472025c04b1ada37041f38dcd0f66211413186050c02170c52d8db3085e108400c801300c6252c5ed8363085a021c1a2811a86c71084009808f06ba0232031c7b3108a098c30286010b86296c6d984210026018c047808d10be0da41b191eb0ade15ac439885710ce214c8e1887080c7211413180cd009603245338a65117e018c43f8179242a34a2532c43b08be1f143a28263019a)) (q (ReplayFast.packedGroup 6 0x8d647883d8844b078c19783e9044a0b442f482bb058608d41b5838d04c2088c28582dd0ace182a1b5c8f1058508d616182bb046a089416881e3065e012c1f583e90aba0d141c5860b0a263af4283836b07b60b342b3c31b1dad1576161850b885e0064111820c8a0f258c4b586e112d10dae00b8427034a0daa26fc34304190b0e0f1832f085e006416182f915150c9e130820885870b0c28982250ac216b415d8235009610bc1f5801907d22082161c2250bd20fac1f3832f03c62b7429f82350656074c2bc842f07b20b4400c8013002e0b0c107838b07aa0b2c1668303058a460477480d6858b0f9c20542c3857610bc21085bf042222cc193823107ce36d46db826f1e6220ca15dc2250bd20b440f18327065e012c2178019002e1a5c2d78bb91b6e36fc35683d915ba444c3e687e70dd61b0c3638db904120e3413084df034a395211ac22505a210bc00c865d046a16bc35686bb041908d611281e305761974168832f085e108400985bf046a3de432186450586488c06f42c3844a078c2b582c3034a24ba161c2250ad6217a11ac22503c60aec21784210b7e0cbc1118305085e10b477e8b9f07a908962178421044a16dc28985bd03c60cbc1f482c30a0e08d476b82d912e908d64b082c507b20b040d182348a0f166445242c5885e10842de834506ba0d5c4b0842d00261a541c88ac507b50b0e21784210b7a078c197801306060be411a835d01ad08d64b080131dd6035a112c1e3065e10840098225046a0b3416286ad11ba0f644d4825581260664047423583c622cc195832f11ba09944778bb717721ab40c1422583c60cbc217801906be08941828a8a844b0cbc0f1835f15ba0cac0e985b304aa16641f5842707ce15d411a853f218e0e340c18d0305c623fc112896e846b078c1af832f00260e443458d0307aa0c0c7f580dc83c7078c11181e311660c9c1958255065e012c46a826511ce248c168823518021ab43058927158e24943708567125108d649182d1085e0064106823517722ae20f1c1e3065e0c9c46a8b01135108d61f583e90abe16ac2898925124e3af43e841e383c608d48d2850b064e012c4938925123a18ac19582f50caa157448f868514d209542cc81ff05720e642ec890512421b6c45b82a7037613d426888a70a0e246c1c087ef01ce0b0a285c327009608d449381e3234a1a14534842f0032083c1ca85e911f90ae61f583e70bae2cea11ac3271185078e193832b04aa166447a82e703c616cc48f82258c76142c3f8872d0571078e19388f5064e249c19582e7044a22cc12a8599085e10841f3855d123e16dc20c8db51b4a32fc28585e9065a0cf43f88dbf1b6e241441a876903fe078c11a88e68abb0c9c02583eb0b5a29a4320855d0a3522ce1978d9490432da4519455d922e15742b28a68864f0cbc1938d948abb15842af8a5a864f012c1d78d5f0aba0cac1358327009620844c888c116b615ac45948bb92d21b8c4b548b392721b8c49d48218aba0c9c1ce804b085e108441085b714d2159449a4821864e157419585e91042157c305804b0752088c6d2482180960ebc1d48269073a0fac1f386891cca3f349188a630cfa1a4c25f81bb10422cb437388bb09a22444458895301ce2d2a410c98510e6244c4b4819b0322068445088b3104222222aec04b065609a4193839d065e157448a86890ace29a2532cb2d12d12456750881b24a21b5e00980dc8acf1764301455d80960cac1358327002623045ad881b24a23a8406e432786560cbc025855d0ace0ab432586d714ca3de4345868d15b209ac6f4832712221b9448a4ad99182237c2d7897e91831b9446088e294cb2f941d48bea8daf10bc00c83652671159e2b38bb717721ab22b3cda50aba0cbc02586d707d22e2c00983e907ce037406f9199032e258c49e8563892a2532195c5670656157631f801307d240e476c847f01b90cae2b185670aba2b6412a8599085e10841f583e907ce29945c386c11cca0e642dd8575223207fc1958af912c213444a884951716250a57cc97112f2244448084f505ca0c9431d8af8970f012c56c856314ca2e1c5c788cf0ade24da5c7c6e511a615bc49d4b87885e10842dd88c112fd29962b18567009616ac53285670b662b64289842f07d600641f48b699d7a08322b1c56315b222f4491856f122d230e2d789228acf158c56c804b1186159c534856f14b52d6e4c386e31309230e2b18ad9009629bc466856b117d15762b18ad90aba22f421780190412083c46185af1199230e0258845119a17a41ca455d95b210bc00c820f11e215742b386bb8d1a1aea2aec42f0032083c104856315b2012c2ae8685072a17a44914685924a24a434289228abb2b6421780190412012c2ae88c1130e25fc37185af1309230637386e5131216bc4c1455d885e00641078427072a17a42f0855d126922ee0258b2d0dce1b8c8c38986916f012c49389250dc224a48c3891c8acf10bc210856d0ace16da36bc3a9075635ba2b1c32f085e006436b830115162b6436b88b7044610bc21085bd0ac6182a45bc6d706020cbc217801917760f541a4835f041921e6062886e8daf0cbc36b8879119a0b445dc86ad15ad22965138bf690f31b5c19782cd058a1ab41ec887911992236035840a90f3108400985af116e26a404781a511891b5e56c832f0096) (q (ReplayFast.packedGroup 6 0xa9c187839d0a16136c458837b14d2050491884d112a6039c0cb88df04f60c443c88787029e0ebc2e98d92832f10bc00c8211041905061b18a65032e0a9c458837b073a29a41f5842707ce1a2443882ef11be099c51b87910f261e3c3b787a1076205040db81bd0a7e298a0a0c787028208f21b1ca65032e22c41bd850b073a29a421385c30baa17645318689037a21c417788df04ce28dc3b5823e85df0a44043898c85030ca434082a7073a012c3738a650a16136c0c488b106f629a4177817901c60d8c3c38261829e17542ec8a63037a1a220a7c1b7009629a41f583e70a7e298c0de81bb0d1229bc1cc9231050212fc1308095029e1e5418844db809629a41f583e70cb2196c53189530baa14fc26882d50db50d8e02586e7031222c4194837b0f223aea0c4c04b0a1629940c484da86a3047c0258567023e004c1a887e12072037a1a8c11f002642aa0f1c39b2491043624b892c80c7078c0868063023e004c06f87e101ad078e81c810d821a15e40258351124e078c1b1457980960d44031811f0acf2994285855d885a046c19581168a172d6c37386e5131112c60d0885c86db19241b0c3e908fd0d461f48b8b03c61af4031842f00320d44346836106ca08321b0c11f0026037a1a8c1e300c6047c00986b70c96037a15ac93101530f9c2b5840880c70d84054842f021a0ad4031892681530ad4054430b87d20f9c56842b583c60d8c02540a9885e02a41b0806383c61af41b4801900c502a615a8361009626143728989021a29a42178019061602a4104431b8c9e1472054c42f00323f34349820c814f005c21380a7015217648c3430b8096043453481e3085e00645338873010e0a4411780c70c020d4482042b589620ad418d830b1da224e42b5898086370fa418d834d8c8611fa18dc01310f50ad61b081e307d60c6c15a86410a390c6e2178019069a469215ac4b112e62384086804b085e0064481863b06660ad43bf8da50fde0db44c0820906360ae437c897b09ea143449c85451d462112258c36103c610bc00c86bd0c7e1adc346836904190d86258888f06c240e444f44b19132004c15980d706c2227c0f1804b24fa22841b1c69d1b790d86086889103c6012c37386e5114222644518b110c92225424d887709e622640d0885084ab125c4a8422192fe260c3708980821b088408681e300961af45d08980844308840868361085e00647f88363044209541e2810d0026005c21380d7033e04140c680a710f10d8e217801909bd0d861ab835d0693004c06b81a312c108862178019069208240868221050621ba1a4c221021a29aa189c0191f25088600983d90442488c1ab834506263d7c1ed4313885e00645d84221885e006411083db071a0822110c3d905f20c0c217801900260dd4106410d885e108400c8013021a0d24189829707b22f6c086834906260a5c11083d88693043400983010692034418182f906c2488c06b4361821a0d2406882f90606078c1b1830107b2012c11a88df06c2238437088e306d71764300436180260d821a4c10d03c60d8c18083d90026005c2138349015202b41c783db14060be41b5823511be12c4470836186c2035a258c04b0dc2236426d88e286d710bc00c8345041d0d26086836306020f64025837324460d5c1af80c706910b7614782dc86c704342178019060a03441b1828f04110d8e086830501a210bc00c870707b50c4e210801306c6023c14783d8821b04340f1836b060a15ac2aa856d09620a3c2ae850b0ace0d8c77e8183062618022b3c10d06d615ac2b6855d0a1612c41478555060a078c217842701fa18042f3822103051576009801700de067c038450b89620dac182828f15ae0d142178019021a083c2b581e30c02096c062885e896310bc00c82dd03c604341b5856b09620064182842f03060822258c255078a08d446b436b86d610bc00c82dd06d609540f1823510aa069446c4373885e499a12ac421002609521b5c1e306d61af41b5828f042204340f1804b0842004c1b9850701fa08bc096808c86e736f42108013002e0f9c0d28a4b033a023490888730d3e380466b8da921ae31c21b5c28f03c636f4025835f0c020dac0d2869d10e50dae1a2835f085e006428385d9041d0d26009887110e61b8443a832f81ae0c0c778432b89ae3b0211acde1197d0436086823506030a3c217801905bb0a14104424187d60f9c570423583c61814086c86f021a08d41468ee9085a0b0c8c6423583c608d414b8604846b10bc00c919f021a078c21080131dd223740498e05199e37cc10c8de8821b10bc00c9005021908964b785a11301043620c81e30026043414b829307ba089440d89bb0c86037a112c24112dd043611a8225083210bc00c82dd06560c04086820886030fac1f382c9060214f4559432b83c6181216ec81b060a3afc1b9838b07b50aee025842f00320824106810d0bb20d241828506846b078c146835f06ae004c764898101ae012c7508a0312fe0e443708982844b004c0cc819f1df6004c217801909be035a0f1c32f03c608d41c6822514060aec16e83db05f212c41a3850a85bb10b416e42bb865e078c11a838d044a280c00981831dd20be406b4225844a0cac0e982ba846b078c1978235044a078c19581d3085a0aec16ec1990587063c08b42bb8026005c1f392df25cd) (ReplayFast.packedGroup 6 0x38402e842f003219dc3068983072228a46428ad281c703941aa80e181ca038448e80e101ca038c0db805d12520c2c48d84b11232125c43e40e181c603840ce81b70026068c06c40e180ba03841c8896a81c303ac071830507aa055c07080e3068a03ac02e842f0032083c111867b06d624ea070c05d085e006410680e112d5055e07580e3060a0f54217801902ae08341a3842f0032137c1a4415781d6038c18283d506ba340c1a440eb80ba0c044c183bb01c60c1407585c115a503ae217831304ee103c02e83011306038c21680190026005c21383e71d820e540ab859d1f26045c1468289032a01ac49a855b0819038e075805d01ca064c494891d01c63b04268891b093212c443e40e381ca064c48e80e303222172071c0e5032603ac48e817301c6066c42e40e381ca229c4828681112228241c187910efa12d448c80e310fa034c47a82eb2475038e1c082a700ba0394494804b14d2038c1309182832710b400c8013002e088408f8193058621920c9c221023e10b40c98116844308840ce81a510a1088600c8013002e22640cc886483c30e2c17c834307a903ae0728925047a258a070c42f00321a4c1a28fcd04110176072804b0d860384283822100ba1b8449280eb03c208f60d2887083c3012c37081e1047a0e2c00983d907b60d1c7af423d80961b8421681e107b221641ae811a81d70384072804b00ba1b8449286c30442141c217801905f203ac0688197041d078614b8870832f0be41c5834307ad03ae17c804b0dc210bc00c81730326068c0ce88b1110e227c07180eb12220e2c1a182dd07a903ae33f83e907ce0cc45a584bf098a12344a9405d80960384361850701ca249c4c2819703c2251c02e849b1111017621684270346017407584f083c30384072892700961b0c11081e1052e21ca0f0c6c30096038411082d101ca249c0cb865103c6141c17c81e107b5078e217842d05b20e2c17e41e1834a21ca0cbc0e100961b0c110819703c215bc51941e18096038436181e0832f038402586c3032e07865188a32832f23440708985120618c417580e5124e012c361822107ce15040cb89731466155c4bd840b09ea013c89587630eca1fcc3f68b551026142447985c30b320a14300419781c2012c36182210ac228ca0c4c2d505920a5c0a0c1a507b503860a080e112c206dc4a19039032e240c31e8e631dc615040c48938832f03844b081b7128618d40a08e631dc6150449a81899d46156c02589810cae19fc47f896f119a25dc15282e709ea0624915895108ce1cbc3bc87eb056e1a7c284418988e61b5a070c1410cf624e411e82b5028219ec0708183836e24aa070c141060a195c1f483e7125e398c2a085550ada24cc45f81bb207223dc15282e7030624b4248922b1362038443f88a9180a0e2473b418385ce06ec49786330cfe119c0c1872d0ed2125c15b81e110fe0c8c1318a4a830713d432b87fb0c122d5415282a711d223dc48382850686060a0a0c0e5124602a448b40e58096039436186e30a162644054893881cb0e7402580e5131206245348985032e25cc0a085410a860904531414181ca26240258189073a2614178819712e6296c53483e7028217640f186890ff61da4204856f168629ba0a0c0e51312012c0c48a65073a2614178819712e6296c185895514d20f9c1ca89130932125420584091112251c02785570ade034c5318a6f0282240a0f1ca690b8617642ea868914c606f43f4419780960e740c4819714b506e62a78240832f0624025839d14d20f9c655418981ca062449c856514610626072898101ca06242b58938831303944c4818912f624e47518973134223420c4c555048105062a281bb064a0732072c04b06a205040c480e5117625847e6860d1de6065a072c18906a205040db81b903c602a415c893b06163f34306867d0d2649c477988bf125624c443f892d120e24cc17681bb0c6a039432d8467054e0de473c41e38372012c1f583e71322250c4b7830b1cca18d449a895112ee3a8c32d846715aa13d481c88ff054a1f943bc877f0e5e1fbc34c85088373012c3209271047a26444a18885061609520c4c3510282012c0c481b9036e09ec0f18991015224ea0f1c42f084e0f9c185832b230e078c33e82ef0502154411e85e085df109c51880a90ab6492a140c5c3126a22fc4958931125a241c2ea863508ce0a9c235893284f73a8c49d81e30c1a3bcc49a41b98372012a0c4c3510282012c0c481b99176258475281978372065c11e8958837325842b5892e832f231412089a112b506261a88141032e3a941a88141032e062411e8337015209ec2a08555037223ac46382ed099e40e447d41b98c66168445f88e91266099c17681b909ea440213dc351032e06240a0823d0152206c4988337127622fc47488f704820bb42678545126508f62af8ac6832f0504025899111de22bc18589510cb6039c49a8ea3119a40e417681b9146a23fa0c4c351028202a44498351028202a400b8427015a062446b819710bd06de1f4834c83130d440a080a90336217a0a7c3eb07ce24cc76188be8283012c373839d002e109c44f8a6914ca142c0c4814112221a4c7e680ad029e237c59a8871032f0a4404380c6829f10bc00c90ba82830624025839d0dce1a041948281164a050417280cf12010506025836314ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e2152c0131e4109e60098b8c83730a944b1414f8aca02a2035c06b0a9215144bc40cf8c8e0bba025c0a900d20f9c189804b019e0bf2025c0a900260cbc1b680d900960d7c0a782ad00d2066c04381b9059a09e40c941b986be053c1b2923480970d7c0548727029e0db419780cf00d2004c02580d9033606e41a88a6c86230c44034414f829e02a4197801306da0362188c56f14e90bbe1f58310829f053c384835f0c960d9c217801905de0ab421784210d5e16ec16690c486c7249413588ce86bf02a4197801306da03721aac06907ce102420580670ae90d461af918c829f053c034434d87d64c6a1a4c8f5117209a447243478152004c181c32f01ad033e1818613019d0cbe034831b87ce0c4a181c0a900d20f9c181831380ca102a181c65f0d16064c36b42ed885a109c36784e084f301a421780190d5e1a344cb8279041d0b3e09a8d5885731c5412641d1859e074213fc23b004641720e6c2e70399065645584c512990506034814101c9064e1f583e90605060e13f820882af18ac17886a70cd5053e0cd84f281ab0354034410d8506055a06ac283032601a2054c92f126a02a445f814f032a24dc06a87150e121bfc48b893912760bb40c140d5815222fc0ca893705a2012c053893901aa245c372893b1582192408641958e1e3a920c1c37d0cfe0bc405386df0cca01a41f483e712622adc11088270fe620f45aa91cd0d9223a425f85c3091a065449684c5115103563848a7d00d102a603480a9126e03540c182b912721c24025831314fa245a189c6e504d224ec36088e8857302a449b893107d20f9c05386df0e2a1bfc92089171276209c13487f3107a23a48e682b9097e24cc2468f43236d060e0c18939014e1c5448b826904d623a446b82b90b5a24cc14485471d0623da06ac0a9126e0354176c10d05bb0fa4326847e8307191c16e40d5815224dc498818301aa0db449c40d585ea00640098017014e1b7c38a86ff2482245c49d883123860df43d288f70766035419c8376830702a449b810d9256125424d8a2281530fa41f3870f0306029c49c927d1d0221fc1658491021901a643780a900d2217c43783e70812004c00b840b242248ac17643118b56158428a4303855a192c31343018d1618fc80d42fd81de0db411642ef8d220832176c87110c2125443142dd87d616ac28e42d9842a35a2152c255127a48ac2b142218c5a150c33540d1859a0b641e9406986da01a2067c649158102a6054885e80df260c2e4897680d725c42a3896c80d321cc06882210026005c034806b00de013c43782dd019e1c3c38882a50ad60bfc28f8629118a256447c891d0376151419a8fa8819f033c43842dd90de0884009801700d201bc43482b587ce155c20440d387ce17d420440cf92960884009801700d201ac91580d100de21bc1f38715195610242a082b510ba034443982210026005c034806b10c6219c06991c310a2033c42b40d386721b7c25a849910c2213c3bd80d310ad0b0e4678543118d0aee1f4865108fd0ade21784211a450ad611088528347068c73d42a7930223fc19a8922854b1904009801700de01ac2b2851e84c3029c36f83eb07ce23fc4bf877b0a823b14130428f91ba0cec47f428987d60c6a142c3eb07d20ab43df42818cba197c38c427b833a254213bc97f04c325dc2a1896e844308844374255927a220424d8962845b2534116893c849b1c4438080ef047b220411e894c81df10b41f4842707ce123424880ef09c9090631b862b120108f624c8962845b125c44042219f4e15bc42f40e581ca029c493405d814e01744c441e3844a2372074c0e91691038e16980e283a30e440f141898e2a06220dcc36906fd065e01492ee832b09fc6ef400d801a284208ec47109b1029e34b80a681fb004481540eb888e44ca071c2cb1e4500c60b9803081c30f8c7e940d190e6029e07180a712c2034414b894a81a3034402580eb014e258428380e301c210bc00c83d901fa0aec1ca820c81fb029c4a540d181c6012c07580a70a0e0e444b080e100260a3c9118d03065d029e0ca80e301c2029c18180d101fa0f9c8bb8017003210242ab81d10816019427883e923320b4402e88750cbe0e4426b916f05c1029e0ca80e301c2017400980a703720f6408e819706e9047602e80e101c608840538195037221641ec813f0239029e110813f01fa065407180e1045a0f6408e80e101c6065407e822d014e0dca116c2950026005c1f3823c844303f40ca80e301c2004c00b83e704420a54116823d852e2232116c55d07b2029c1a3873a8443065407580e301c201744c3888b116a06e41c783db045a0884605422d82d213c2110c4d30932255a0dcc29710e9065607e83e70816065444280fd00ca21ba0cac19500ba260c1858f50833b1264442419581d625fa0c9c42f0032055e146820881fb24d407580e301c2012c07e8295146503f607580e301c2055c0c988bf037224dc49982f5156a217c14b80fd1de20f6405388d705f20c8c47484cf11ed029e77882c9085e00647e685d90d264a44106822d014d064e0758a330095055e02e893b0326004c00b80e301c2055c181807100c6217c07e80cb0c1609320c9c30101c503ae07180e100ba0c1407580a91276055e778829710bd03ae071830501c2017407583d70722260a075c0e3060a) (ReplayFast.packedGroup 6 0x2f44ff419380d6033c34b819304c606f411283c9036d072e06785210096018c03485fb11ba0a2c2ba419381aa01ac290804b00c610bc21381cb0326380c70385ef0bba1bd44b0419383961a5c06a806b0b32033c29080a90096018c36f83e7032606f418886f30e1606740d181af229e117c1d1839f0f8e1f3477b8f130b4e16a4136858510261fcc3fb88271082088436489868327012c031842f084e38a45fc8e2d0bde177436685e111ba1bdc0ff81930d72248a0e5c697019e012c1e48db6837b148412040d580d603540de81ca8373184c0dc4235809610bc2139141180d072e02580630646033c36f897f11ba0d9412641bd8096018c21683eb07be0fa421382d10e121aac6008bf91e5617bc5fe8c07094a212c40341a380d6068c0e588ce8347012c03186df0346247c48488bc834706f402580630dbe09a417888c70442216c3f440f586fa19fc02580630dbe1b2c0d1883f110e03d43c342258096018c71485fb1bd907ce02583e72226117c21d8e22826b012c031870100d20a5c1ce8599085e109c1f38e1f0bfe38a46f885e7087608c42da40d5864601ac29080a900d210bc00c80d503c610642ba828b00ce04d417d834b03e6070410741358096018c36f8261130a1dec48140d580d6012c03180d50bf6106206ac0a906220c8c03580cf0096018c217801907ce04d420c8db51b6e36542f7843b08be36fc3e385291dee16944e18209041e18cc1a2834b0a1a0d243f880d52145060e4698269125104d603580cf0462196402580630dbe0f9c20c8db5176a36dc6ca85ef087636fc22f85290a561f1c3e687c51dee3c4c40a87b50b4a270c13792191f4218cc33f837d0a1a1fac41e87850d9600ec24383f8819f012c034842f084200640098211019e07340c1826b044a08241438235012604d413dc04b04ef365410a8da484d7012c6de424186aa02a20c1c0cf00d608440e685210096106412085751b7a09ac0348211085e00640c1827a84d70854025806307d60fa45db8da517721aaa120c0cf00d61064054804b00c60c4438585fb04ee09ec1b1826b0482247a13dc04b1b29090602580630dbe18b492084f5048109de067806b0096018c36f88c7119e22f431684f505e219ac120c82f0fde1432035c521015209dc0358311058507360258063085e10842cc85bf0b7622942f585f50d5e1d7c60040cf842202a40258063085e10840e68241039a012c03186a90152033c10883e90c2a2e245dc8ed68483034c2de41cd84aa073412081bb0096018c36f83eb0a3a0a24314897f247e20bc3b3827b170608546de427b8096018c36f897f049b1dec47f42418482093412ad1eb015109360548069119a15a453a424184820844054804b00c610bc210824d0b7a23342b48bff18021aba126c0a90096034c0314241842202a40258063039a034c0e8c5410c2907362a083dc8243048410c8080839709a449241a38c56068a0dbc04b00c617ec2f98e34833b012c0318df10bde37d20a0c0b51a8d01be03788ee81cb06744bf40d585ca0b9c45e405d8d9e12441698f788097035402580a700ba03940a0866d07d211fc23d8942829f10ec8c7414181aa012c02e80e502821c6206ac0a701aa15ac05440d587ce02a420480d5029e13b4034819b01520f9c50c840a829f053c0dc40d5829e06e425f814f0096017407285410dfe11ec06a804b00ba039436f8947123224fc4a289490c66068e178866b107647320ccc45f164244da0a7c0a9065e004c1f4847f20b204ac025805d01ca17d42fd80690262265a06ac0a701aa158405440d5814e03540a781418096017407280a90e4225fc197830b04f50356053804b00ba03940a78718814f0f9c20480a880bb03540a080a701520174197824c831310bc1f583570395035605480d500260aec1818421085e012c06a81a30c9a16dc02e8141014e062438b839100d200640db919f003206dc0348199085e3fc403483e70e560bbc678823c836f01a4146835d1cc1068e1b080d4831306dc06a4141809601744b4410d87d20f9c26e848c80bb035415d804b01520f9c03484090816013c033805d11fe012c06a871301520f9c03484090816013c033805d021a06240a0828d051d06264bf80a70dbe0f9c20485410ef5050602580d50e2602a41f380690812102c027806700ba043405386df048215040d2833d067605041759190828301a4025842f0842227c46f82dd010e16dc4cb410d87ce01a4204840b009e019c4c0805d8a8201a40d282970e2a06242ab856114020f64053805d12f625cc59c832311a206ec0e6890281ab012c0e88391021a03540a0870303460c2c0538955130a12644444141821a095406a81d1072201a421780190026067c3958141054a137c06f42a580d2067c06a842f03a20e44395814100323fc20a0c01305d20d7406f410d83a2012c034842f0032043437e80a7060a0e440a0896884f30e4418286fd07ad07461f380a9081209e40548069034a035419781d1071a004c06e82a51f150746025805d04f201a40e881a501aa265c17e871506e6021c44e42fd81520cbc009811f01b1074613c806900960174054832f0e2a06942178421002616dc2de8513051a074417480dc84f302a4034831b04f20952177c2cb1a9909e6025801301ba1974217842d055a19147bc86950686)) (q (ReplayFast.packedGroup 6 0x1984259400fa4ae003c22c80b30be201140478425228105e674884fd142d055e2f884590b122e8a0a1c43b253244dc4198be91746438c27a86390f9206ec39a910105e649ea0a0d299226e18e42964135933a32c2086c10d0042357a086cd5f265e358207ac1271f0503be35285a70eea47ea072ce0b1ac1034e12d87990b2a211c00a931c81a304ac08a40cf85520aac39140a9802600a408b909f02e23edc80340a78dc61b944fb4087a1d6497a037c0130392073c00d406b991a1c92034c3e3094a3ec2031c44723ca42d473981431f39017688a8fa28097012458584530462269c202401983ba366a00bd04b0411004e00980a90096018c217842107d20f9c00c805d0e1e10242b285b700d212fc246801713de388200bc0690096018c009805d0e1e10bc37d842701520f9c204855b0bba0f7c00b84851c46386c42689830982201a034c04b00c6004c05483e7081219b41f4847f00d2012c031801300ba1c3c054832f110a125c4a140698096018c009805d0e1e10bc37d842701520f9c204855b0bba108400c85650b6e0b1400b8e211c6238e4715844509d201ac22e8d8119ce1f1c3e281231c321ed4241807c802f012c031801300ba1c3c21786fb084e02a41f384090ab6177433685650032197421683e9002e078c03489b109220b4c7bc869503fe01bc0568e231a8e4a1c71640698026017402580630e1e254202ec0130152012c03180a70ad619b402e8069010d0176009865d0096018c1f483e7091a0174077408780261974025806307ce19b47bc82ed1b6a27bc6dc406980962eda00cc0130152012c03187050de203bc03483e706da0c4c1164013815210bc21083e70032033c00980870b6e154c204408780260064025806307d60f9c2f585f50a71004e0678087003202a402580630026034c3904013803202a4025806301a6004c054832f110625e404380cf0096018c38c830b0932253a067c013019e25e400c804b00c616641b688a512821abc3318495129d033e00c804b00c6166433088a50d5d021e00c804b00c6021c38680cf0cc20342067c04b00c6021c37b80190e1a1c2c03480cf050601bc0dc82350d5d033e0258063010e1bdc009897d00321acc38680cf01a306e435740cf809601a421684270cc63cac0688bfd031e0652043c0a9065e00640258063010e033c2fa80a6819f0be421784210b7a0d5c15b40878032012c031842f08421b5c05385f50281006605480cf056a012c067806900260f9c00c88db0522021c6f58ded08762e8c22f8c6d0f8a1ed483f83fb1a56000405790d5199d021e00980cf0096018c043871512b5021e009897901ca25ec3158069019e006446d829101520c44464804b00c61b7c490826911da021c0ff85d9121a17fc19483790a82107491f4087802624844bd897901520c4446482f50096018c36f83e712fa1c6c1be832f1106021c0bd8339076a1e8c655882b248225b2043c0a9065e220c03488db0522012c1f3889b010e066c1e188ad02f235ec6bc92211965039606780130096018c384895a8033012c6de82d100c601a421783eb00320fa4108825512da16841048bb912f60a1c355827a81ab42bc6dc40cf819e012c6db40cf81520f9c20580cf00960f9c6da40cf887602a40348065002611743e287b501ca0fda035c3e7009638840318069085e02ec05e80af1b0237cc6a28039215e29c471880eb1c71004e09a80cf002602a4217842107d601ac0e685bd0ac2193c28d406b80d6012c03180d50bea106206ac06b019e004c0258063085e10841f583e90b6e193c07a82850cfa043415b82f90e323af44c08923121e0ca406a410d8026108421780cf0b6e03d4142867d00d60c8c1ab80d5819e035402580630dbe25fc4c08157124503d6210842f0b6e193c0258063059a0a040c482b6819f004c156804b00c604d435986af059a48d2009c35f068e047c067804b00c601a41f3810d010e04d403580130bea38a470f922119c9004e09a80a9002603d4210842f02830b742db413581aa09aa086c0d5009636f4054804b00c601a4217842100260f9c0e685bd0ac2103403283b90c9a0372035c06b019e1484054810d062216b453f410d8a8202a403481d115620a2c03381f681ab02a41f380d5195603542cc80cf0096018c36f897f11ba0a2447f810d15620d343bd898111fe01a419182a7067a0a34730889c821b02a42b483dc81eb0cbc06e40d5837a02a41f3840b036e035403580cf01ea364c112819d0d4a0f2207ac0a900d201940258193019e05042c081a301ea1a9449383c9074e35ec05d8e6f19c103d60258063026a17bc054806900ca050406780d5034604342c083e70b3206bc03586590dbe38045f38da90a5607cc1e4914f0f9a1f1478988150f6a48642e7862f1a6202bc05a8cd71ae6435455380f4821b02a4188819301aa012c0318017084e08c42e4823b03061bfc0e586a51a6208f408680ac8397234413489268347012c15c8062828302a40348065026a012c03185ef062203547038e2d03e61f343e28f130e8a050415c81a282830f9c0258e2300d212a473981411b0504d60db80a9062201a406a806b0b32033c290804b07ce387c7018df1026a38a420685ff035e170c22f81a30f8a2c743a283a71ce635fc05a8d42836f02a4034806b00960f9c0e58291081a) (ReplayFast.packedGroup 6 0x1d143e387ab06060c4403c90b501c20c4e09f84a31fc50c468648d2a8607444c3e287450f8e3bdc2c0843b1c263a6489f92591a610c0617e830106063f3c182c0cd1b790c0e03d83f50a82025c09b802906060c14185c0bf1fdd0c1621d92591be50c0e88987c50e8a3a643298d4486030bf43298e3885fb00a403d83f50a823fec04b414182822e8a179c45718a10bc61328aba85db17cc736417582ea127a174c437039d0b76623906524290506010843b21c606ec0a042b7824a3dea152c6a517020a92107c45903a106161738c5c815b0a046d183ab1b25025e07e8097030a02b415b820e8573106c99942b7883242bc86c8cc50f8a115425587450f6a138c739907f09e608c429089c0841f02b407e82b7012e06146658cbf22261f1c7b28039232a3314255920708f60e9465e420b8416139a056c0ad0831055e24b83f8815b025c0c28c9f012e06140568a1b197d02b604b8185193e03f415b8097030a10ec15c820f197617c40ab845d0f8a1ed43e180ad185a129474d802b175502b6128845902d202b4015858907f5083e21d82631eda032c65e859504b63c5400a8319041d0ae615c8e0b19950ae665d843b1eda118465e87c50f6a34ec61242b7812e061466442279eda0b120c2c419044e03f40c282dd05da0ba46ca819d01320ae415b8db8857312ac05e9095043a107c15c42e9807220cc90a91950f8e04fc7b282ef033a0ba2177d0fd1b350ba6174809885db03f4175c43b08c21f143a290b5027e00e48ca8f6d227e43f46d542dd85ba0baa0cec0bd03390bae1738a1b1066345c3e380bd1eca34e468c82e988f60e92173cd1b00be3652172c2bb100244fc69842dd88763db41628a1b05b344fc6d242d39b72286c69042c5a27e3462113c0fd059a0b120cec22703390b3601c9215232a04fc15442c5830a0b0e6928a1b1b790aee89f8daa857307bc01c843b223a117c3e2823109c60a742fd84f2856b04fc4234239991a0f7420689d4830b03f40c28239056a317215bc051213246c215ac03921ce4654156c13f055743f46dc42a9a1fa376a11cc18504723172153c25100890a963528f48849b3f3c68d423990661f143da8d1b248e494c6dc418581fa08e407e818504990a367e78c46830b20cc3e387ab1f9e0612126c8330f8e093411cc039232a2cf409f8239050f43f4631424d8f5603340c2cc390042432c70680f3050d025e12682a50832017c84e80fd0bee025c65181850b1a436414687c4830b017c84e8ca31b5a2dbc2fb81ef01fa07f467490af21b22cf467187c70f8a1f3c09f84ab1eca1d143da87611ce646841188481043e3c3c81b829b19ae06cc1ce8125030a125c8b785110ffe33aa04bc1ef00be427441987c50f6a1f1c3d585f7193e11ec01c9215232a41fc8c483ef027e3314290848109fe12ac10f92070aea025c2dc830109cd0a9620c824d054e0a9465f42558f6a327c74d8254854b09342fb82a7087620cc20582a518490a9e7e78b66854b1f2439a803300423f1c3e387c50f561ed41f986dd07f5003e21a822b0166003c81f428f894a121426383f70d861484287428da15e412422a8ce2851304fc50e410d815e0432143c473032d0a0e01282ce849b09345808cbe849b10ec141858d10661f143da824d227200040a78e9b0832148466285e908aa41242f0825b193d09368138419086a03f441987c50f6a1f1c3d58f650b1a10ec2f4913908f600041f78e9b049a04940f18daa8507106421d828310661f143da90272272000474d8ccb197633148a591c5193d0a160c28181093604fc37686c313b50a0e14180fd160220cc3e787610f8e1eac7b2843b199632ec65e914b024a471c23d9261193e04fc1f78511132633147a784ff199a1a5c5e785f503fe16e2141c285204e0a0a142c40b0196274c27985f513b10a0e07e828304723162141c0fd08160a0c2fa8285024a04c452642858472316a141c4f307b22b8c140c3a71e8109ee0928341222d0906014824084d71a5c7434261993e00e48ca8255a0921154662424d89fe0fb425e8afc84832bfc11ec0c9205508d60cb925b1f2908b618b8114844b030c4ec4221a1b2115413a420b8da213cc27141f384762692009c0130b0d06fe00981be83c7004c83641d180263d4a0e7c01320cd07360098f188397004c74241c9802610ca00dc013003503f64ce80fc838f0c5412b820a802f091c00b418384b646d207eccb1030606e407e41bd8be61ec20dcc21d140d067609e8a1e832b3c4c40a862e81fb44fc6ad8b01032a03f46b08d5d1ad21a9416c844108be06743e38ef7249e16a20cec5c30882117c3e28745216a1ed48c480e720fe39cc11983850f8e3bdc16c8d690d4a16a43f487f90eb236740a640fd81fa34120cac1951b1235d41de8d86832b03f40ca88330f8a1d1474c819c832b422c6838d15032a344a0dbc231029e148484140eb8b1a03aa0d1c5030f3a117a075c5eb01d5067668a914b1ad506261068397038d03f67e78189225a03f2086c013205210d474681111f3503f60ce8189021a313c07e80cc833b062408680af189e2bfc0664195a3f6271a0c9c4a5225e12ea0c4c1930b3203340c4810d1ade360c6278fe9227e35f46b989c710161f3423141938306294c50d8d80831302bc0c1c10d189505ee2908faa81fb096c07e8a5e808b))) (q (q (ReplayFast.packedGroup 6 0x17a416e8c9f0072095460742dd81320b72182c0992296327c16ed057060a3312113c2ab047a02640668c9f0132332441987c50f6a462483f85210e8a42d409f914b19961f343f387c70072447420c83f5012e212411342cd8d86431a155d331047b3654166823d1b7e444c3e287451d32346c04c843b07ea0b746dc82ab18ba415c07e926f238a26a2155c09908760fd423b82aa85bb0d6c21d845d0f8a0f8c5d292cc859b026465f423d847a365215ad05701f90a3e12d8e6a847b0b3411e841908b210ec1fa845d0f8e1f1470c87b50f860b7415a858d0bd20a3c6dc905701fa43d4000904707f50ad621d83f51b7a0ad490580fc85bb026421d83f518ba0b7423b8db905570aac07e4313a0a603f2188c21724350b7621d854b259a117400087c518261ed43e1828f18cd08f611e8d1a859b08f4166845907ea025c04c843b08ba1f143da87c305ba0bae75a8cc485bb12949238a55184a04fc7a342cd8132327a15acdbb24dd0aae00f8f031f0a26a2152c03d17550a362ca825b08b212fc2f085e70bde1b0c76082b5099509d60938b40847b08f420c425f8b1a28f211ecd9d047a09366dc8dbd08aa43642c685e904e908f604c8599086e073c6dc4227846233142ca84550d62179c66686c30d3a1ba4375849504ce1e320d4c2171b09068e6ce8cc482bf3f3c61e40e19d6a03f204cc0e10132068c126413d80521eca070c15f034602640708b010352365421d83f510661f347898d1b044e03f411e813d1b7a3db46d2423d807a02bc0148ff508124552113c0af005204dc8a98ff50622022a0d4cd9507ea10340fb83dd18ba07745d18a8915061484302870f150d068e12f815f160202640709215027e06a401c83f5228a068a0d4c039221a0fd490a9111029e04fc1188521034604dc80081050176107c21281a9034e267c2f08dbe834703f48ca82aa820f00a483081370479026608380e116020a340d180bd1a72286c21d83f5230a0b4c07e845d0f8e02641618f651dee0a920d1c15f051a041c58080e107ea068c07e8a1b08760b0c1138d16834704dc05d8a1f042210ec50d83dd0586461441981a313361f1c25a90f2851b041c580843b07ea057c14680bd1a720b4c07e845d0f8e3d9477b82cd0132140c15242d3826e498a146c03902be2c0408380e107ea0a3407e8b3d232a04fc16682eb05dd0a3609b9001020a02ec20f842507ba00e4886843b08ba48543e2813f0352069c4cf90491e5227b211cc6c31aed041e169807b07ea08e404b8107087611743e387ab061601ec1fa80970876117496e828d087601ec1fa809701fa117496e809505b90c2e28192fc85bb0b7401c9195192908e608380e107ea10ec0af82d3017e08e46338eb525ba118c6ed42d382be041c1698be905fb033461c42d382be041c0708be900720fd420683dd03ee319c62c8503223a053c5868a8504d214843028ae50e222a1a0afc0e10831041e80e8029020e2f440598b66820f01ec1fa901d012e03f421d845d25ba03842068131204e00a48a48f1118b6316409283a7149229340af8a4081c301ec1fa8541012e0b4c8008435020e36f403d83f50a82025c1699001086a109420f80bb020e038409b802914360bf41828eb51aa50c1623187c50f6a10ec1d642fd85fa484a181c13720050b4e03d83f50a82025c09b802920c20b4c083865318cd0b4e03d83f50a82025c09b802920c236f4083c07b07ea150404b81072002109420f80bb026e0384014843b05a6439417ec1050e8a1ed482490b51ce641fc908813f0462148401f8041034e179c59c80d685a701ec1fa8541012e041c2cc82fd1d6a212416942fd80f60fd42a08097020e4004211841f01c210ec22f87c50f863ad47b38d41094a420452a41f1a0aa07c48a9410781c201ec1fa8541012e04dc801810704bf10ec22f87c50e8a42d409f825f05fa367463142fd897e0a1a12fc43b08be1f143a290b5027e194c12f8d9d1b71097e25f82aa820f01ec1fa8541012e1664083825f18760334636425f887649649148d2a820f00a403d83f50a82025c09b8b7b0b32038421d845f0f8e3d9477b8303060a041c06688491885041e09b8029169a30fc058825f2392041c63882fd01b10c168b38c38860701ec1fa8541012e194c180d2291a350bf6239817c84e74a94231417d8d4a40f470940e180f60fd42a0809702fa09cc0709001086a3792070c27302fa038417e8c9a84e701ec1fa8541012e04dc014830b00f60fd42a0809704e6400421a817d06020c0c8a58d9e8607400421a8d24860310d4182427382fa038417e8c7b18de03348a58c4682fb05f4014807b07ea150404b8137061505f6180859901c201ec1fa8541012e04dc0148b7b02fa02c40668eb318fa301c20f9153215a07c40f4846c82fb0c046938da1005201ec1fa8541012e04dc5bd830101c210ec22f87cd0f8a3c4c3a287b5216a462409f848118d2400408280bb143e45bc0d381a904220e7413981d318e649ac020861701ae0efc0be8a2109d50c0603d83f50a82025c09b8029061601ec1fa8541012e0c0c91483008623084480b43038b0210ec88987c50e8a1f1c1f18079216a0c4c3c543019a2e444c3e38ef7138e0b12070c07b07ea150404b813700520c2c2a0830101c2194c6df40e180f60fd404b922900f60fd404b91130f8a) (ReplayFast.packedGroup 6 0x51c1d783a7199a32f42f5825f0da208c4485826d0422070a0a3c05f029a32ea07bc1210132018c01d8cc508aa16345b18b5f20ae327c01c80eb199a11949439111029e1f343e28481046214843f387452092179c85a85ed0d8604fc65d921d01ee32f201dc1210b1a02640318b5d16c2025c21d84630f9a1f143f387450f6a0614666820b007630948d7913b03b2077c0ee85210a8e121c65d8e910bda327c13090b5029213143c386ed0dd21e8c35083b08077082c0318099030a333404b84630f921f4c3e287c30f6a1d142528b5d16c210ec1fa81b701fa014464f805f1976076c0eb92cd090a199c52a803b07ee131c24e81470e52148c362847d08ea203a105c0630132118c3e287b50416491c612420b812e018c04c8185199a118c3e287c30e8a1f3478984a5024216342a0843b07ea06dc07e8051193e017c01e845919760ebc13882311cd204fc26586c30bce009c037c06f0c0d06de03180990242414c6ce8c9e830b118c3e287b5248e018c04c8c25024217ac23187c50b1a018c04c8185193e00e412a4185824217ac23187c50f86129421d82a4829b09c411890da8243026403180971996443421d810f800244e465f40f78b1e088c91780f681f7163c06740f7841200540d9810f02724452067c223236901f622a84e70862179a004c8330f8a1ed43e68815087614942c0910d20a2172c260800880c7025c031807d08ee007c019807708760f8c2a5845d21961f1407d80f70e8a033c8e78ba3222242d40ec86590f0501f604b8063106a047c86b8211003e39d488783f508ee03f403e81210a963ad46cd80ed1a41048603183f508ee03f475a8063003e025c86b8e7507ea11dc07e854b1b360aac6ed407d9a4e152c7998ddc80c7053403e812100c617b42c68221030905360c290d91b3a1f1c3d58fd91b71018e04b81851f9231a486c87c50f6a46242408745216a04fc8b7907f0a4e39cc11887c71c3236746ee8bdf17ba2f64090807d1732098c1fa8eb501fa486c108923900c605ac0d982e305c1048604b818521b21f143da907f0a4e1d1473990b5070a3f2403e8263047e1dc43ac818521b21f143a28e73216a0e143da918901ce048411981b7029a05cc25587b5231212043a290b5027e11541054121846606dc04b81851f9200e403e82631bb6436490a911d0f8e4a1c0a780e7070a3864293823f217a1dc46d5875902420532119cd9d030906de04b81851f920fd46f290d91b3a48543e38ddd027e38642558eb51e1e03f40908db0830b01f4131843b08ba1f1c3d58fd9030901f621d807d08ba1f1c3d58fd91b2901f60db8097013210ec1fa88330f8a1d143da807d012a3f248889287216a41fc1188233046e196c09f80e70a423674139858d24d2093422a90490bce0ad40b9926f018e28fc1328267135a0a544e242b585ba03f2126cbc518c60ad493782110426093215ac027027e03f40a681050256441c3ab8fcb05c61e1a139cddd09563ad478780fd1b62052e109926e80fb06dc139843b07ea20cc03e92690f8a1ed415a814b00020fe424082dd1a36096c51f8c1a856b10ec03e92691b7109ce03e843b24d2025c21d83f51b72052c000910d1b7d052e88480e080fb025c41987c50f861ed40db859900ee10ec252827300fa170c966848514aa000401d83f7098e442429186830712162c3aa814a80fb12943e287c30f8e386404b92cd0f722954000813f00fa047c09392091b6106de04b8541056a00e47e483131b42367488e81b71b350c4e04b82b51f9200e42a088332222053c3e282310a421d1485a813f1b3a0c4c94088330f8e386421d83f51bb6318c10b80272436361407e811f024e04140688dab26460932189c8330f8e38641fa83150626379215ac2b518b20c4668b8a1b1b290c165e782051e9d0ad604b88330f8e38642a083f5060a0ad418883170002053c290831b1a4a165412d9082863720cc3e38e1907ea0c4e10b921b01c10c466ed8d2118c60c4418942b5812e20cc3e38e1907ea0c5418b8001221a37946348d2706220ad218bd0f501c10c5604b843b1bb6377421c8c12860b20cc3e287c30876129418292cd14aa00ac000813f18261e646924305812e10ec3dc92cd1bca000460941b78b2a06da11eceb51b5505060608140838717ac83841418bda091c10f8f9321ba0a7c27e83bb07a216742ef84550d261b6206ac4fd0bc1025e06a814107ea3ad404b414181320354662854b0281050e27589e48283026406a8141184a017c64f83f5012e3674175410f9ce21d4206ac0d50282098c017810f0046050a087c0d507ea070c08780fc838710640a080d51e3600bc63385f700a60fd405c81c281ab050420c80d5047909367358daa81ab05cc0fe826308762ee423b845d030a31743e387cd0f8a03546ce81ef1c321f9c3a287b51ce642d483f9189046204fc24084ab22de3c3c90d8da5042209246de824d0bee40dc6df829b036617243ff8d771b810aae10c830526ae0aaa182c2191a423e1468c423d87ea03f40a0823d1b3a0b7675a8db8847b098c1fa80fd1a36061486b823d044e36f211ec0b9047a0922155cdab017208f61e2935f1531089e05c8a17048a00542fe4141813205041558cba828308f404c82ab044e166416e8c250282026416e87dd18490b7620c83f5012e02641828ccb0b1a)) (q (ReplayFast.packedGroup 6 0x1f1c7b2928508f632f4000812522fa1444118825f1999055e07b81351eb6055a0dbc0270035055e6628145029d03de09a8157036e163486c87c50e8a423409f80f6836f16340e18123088206da0e1cce321b205143e2874501ef03dc8b5415782ae04d465f81c3024643640df87c70f9a1f3c1188f650fce1d8412f8da503c637041d582850a21070e0408a3f046206fe22090d922121f1400085e482af04d42208157024606de6dc90d9028a3a520abc135088243643e387c50f9e3d943e1876119ae338c092814502ae403a0c2c2991d6e1c6209ac081026905e6964913482ef13fc5a94157a10a1322040d02d0101051e1098b7e8103055c0408147177e033a0abc0811b52330c2a68db70103055c04093251a35033e0978027020a47841e08fd120b205540a882bd0c2e4aec02682e0810302042c690d90f8a033c8838745046204fc8b5408182ae02047e884731f863ab43e4881f08c6018a0a6c12721bd02060ab8147029a26a468d926d0102049c6d2414d808605320abccbf004e04148f0813f029f2c8c64f414d804e041434781408293365c1098da6828f003c6e1800f198236d401192851a390436109927e81ef08c406740eb887a11046a540e78f8e3d9499a4099837e07d201dd11503e9005e85880e6801f026400b803b04c6003484e800f16cd026600b810f0075005e0048cc3001203ac00b85410076098c006809901ee05a410f857081ef17b4123821f206e011486e801503661e9c3cc8ec11eae07b483440eb8012025400b85410076014c6db4099994e014c69f403b8076407404c82410075026600b85e90b1a00ec21a90272002043409881e31752263c05484af095a458c76b8afd171608d201dc03b013103567ab8a1c807700ec06a80170bd201ec1fa8149081603ac06289d881d7002412d8825214a4cac08f8da904224752068c15301a100ee00b80f701d617a42c680091b6e3f643d4803b1a3d03ae00480ea828304ac7e54121824e0cfa07bc027002e17a42c6800908b200f48a081cd03e203ae6db90771339039e11180a3202212b42578ed6814704bc898409788b204fc05182cd0995005e073809500120fd404b80170282103407b8009024236dc00480eb1b52049c51d8c6081d717b409c8a4d0452163475a8e8b00761ea47e18fe1096a13fc5828b15203203ac3a4412180f617b40904141802e025c07383f50282051c0a4c0091b6d051e2f680390b1a00240a38da9024e44d4827873909fe412422a90190422358c8268dce828f17b42c681470e8a412485a8429211d051e004873922ae358a00bc097002e0264087c43521d1005e1fa810f081a025c2f680e70b1a048421a822b20263044323801682430254112410f812e002484e8cc281ef014c71440978012025c6cc40e7812e002406a80e71a3d03560048d98812f025c0048b01013236dc004932b0422084c7ec8da90f521d1477c40978012347c1fa80f70b32025c06a8009265636da06ac4590b1a084412d80d5247103de20c80091a3e17ac2cc80970b1a00241fa8409021e385463080f720ae02d49ae410f8422084c0c18da881ef347c6eb8db71ac6455c09183af0e7e1d74144818081d71bd488c4097812e03ac0048dd281d72bfc04c40e787ea05e2069cc6122e2366204cc0091985025e0048d1e80fb008484383f280c7049c11e405188124b3a01dc745209242d421490808013026421d809700c600ec66488330f8e1f343e28f651dee1f9c3a287b501ce00246128033221e2e8c89d8ccb0a4212040698c9f242a4474028813f046201f466240d38132018c0048c25012e20cc07387c50f6a10ec89d8481174614848878ccb0f9a1f9c0698cc508b203ac12882ed199a12ac0b491c509ce08e465e40eb984a434465d40d38132018c075800981ce025c04c80630076332441987c50f6a1f343f387c71dee3d9400480f7198a034c64f8039242a4474943907f027e08c4240852100fb01f436186d1199a1a7437486eb0a8605dc15c85a281a7018c04c805f01ee3314004803b02d2034a07bc0630132025c01d8cc910661f143a280e700a2327c00484590f861f1c7b2854108760fd48d884a50b2a287412d8cbd027e0c6426585970c3a1b0c4ca4009812e0264031803b199220cc3e287b50f9a205466580090b9a47cc662823121b6327a073c09900c60fd407e82eb0132018c07380eb8a963092073c0970132018c01d8cc910661f143da87cd0fce1f1c77b8b5d16c203ac66581b7198a415c64f8039242a4474943907f027e0e14073823109021484293807d0d861b44666869d0dd21bac2a186690b521e1c133876c81d7025c04c80630076332441987c50f6a00248f98cc520ae327a01dc09900c6025c01d8be9197d00ee090809900c600ec66284550b1a10ec1fa8c2501ee03f422e87cd0f8a1f9c3a287b5021e327c13080eb1ce641fc66682310a42078c2f385b10d8635dc8da8cbc821f025c21d83f500c6026461280f701fa11743e68f13024200ec662854100be32ec0a3810f199a32fc1d78097087611743e787610f8a1ed43e687e70f8e1eac0a485470a8a1bbc1f983ef096a00040ab931e829310ec22e87c50f6a1f1c3d583fb00023f5a087c063013210ec22e87c50f6a048401d8cc508aa16342f586d10bba148408783fa828f017c65d84550b1a) (q (ReplayFast.packedGroup 6 0x4d1c6aa417781824aa46df815380464b2a078c0c10dbe2c0c36a8ed324623f7c30681531dde0a82076c0cb0dbe2e140bb40cb83b603b406583c5030636a2065c0ed03b6032c36f8263055e003c1038c2b194e33f467b8b75094a113401686c7043e163c98887450f862f3404d84c7027e08c4240829f24aa082414d8395063e00545998e5d034203c2097c12f074103b60ed80ed045636a20edc0cb0a82003c0ed83e1044210fc0298c9f184a33145b08b5d00f2008469b913708f24a62119c4eb166508860298cca83b7003c8dd822103372ee494640cb8dbe05dc065839d0336003c119841908ca1f1c3e687c91c321eac3f3873503b6327c65e8c25199633140109023251e1b1c35085490dd1076e8bf91351fc2084427f85b90d2e1bac0938dab0d8e36c20cdcda901da060e6308dcf198600840bac1270d42259a076cce11c4e1a84252822503b5032e36f800f0306032c0ba81528197060c36f800f02ee032c36d901f0daa3b4c16a82c703f2183430d9015183e14ec160819b112e03b42be40cb83061b7c0654233a376088623087c71eca06d66d28db904ea32fa0c1c00f0dbe088491986df030505de00781771da60f140da80ca84572fe494641b582ee1ad4339418389d6060a0bbc00f02ee08ac0a98b03036905de007822b044616e480a86d515ea06940bb422b8456088c00785b90c82146c33a84fb09f20b2416383268457003c11483c50b72405436a8e9f15e905d67698174844b007c0118c76819713ac06541d796fe393a076c0ed03ad088636d86d5058e183433a420ba5c64c12090c2130241038e22780e2831b17cc2bd40eb887603aa074c18d01d107c622485d0801701e400541ed801e420a0f1c6df1741077e3108d9083b7049c80641d994ee0bc454041d795ee29141988ace838747d42634177965e05dc59841b593e227d437089f283072ccc59886e315d905de3708b3282eb272c4f886e513e9054e4f989f10dce272a0a7c9fd1486291a053c9f9014e273c4e6414980463b7a083c6630c3103fe07f8b3715b503fe07f8335065a2b3207fcabd06522b0a076cabf15960c9456f40e78c463dfa065cb33165e1b9457640c59456296452e408194a228b419b8a4080fb01f40408ac906662bc2040c33b066e2b0a03eca9d155a0cd454f400f801e020403e409781ce118a040c13d001d01f603e8081020d023e01484351e222f4c047407d95fe003a00bc4730469003e04b8db7012e330c040807d02a62f0c2cc89d70b1a003c68f80c50196209409180171ac5032e630802d1986366400f8bc30b32275c20c80d303ee05243d687330cf212d470c89b31e6a1ad410881b4801f025c040807d001e032c6e1407d812e36dc04b80ed1a3e02046308153045217b4661801f178616644eb8175023e048c6b183c51d6a3a2c6e7844b00fa074c14d823104963c2c3a387ab07e63f0c27f8473220616e408d834f01fe036a03ec02d0e6201f409f814e82eb025c0eb40ed82a608a404b8cc301da0c346b14153812e36dc04b8cc30a9a36a20a4cc6101a6408a09ac73f0eba34ca070c4131355025e04080e118ba02040708c25001e317c04b8023026a4b2c6314135984a008c5838148812f31746128023026a025c0a4414f89fe440c7f14135984a008c09a8149a50a30e209ac14f18c503860708bed197d0386007815302ea04d40a9800f1b6a003c00f80e11b8a10f47818211051e0522070cf5b01c104d60078153026a05d66da8d1d003e4a1209ac153001e36d422c85ed04a2431c361801f02ea371421e84a5026a43e409f8f6b01f905d62f692db21a6373407e90f502461cfc70c904f1d1e1f1c5be81770452369a0a9c1830386054c0ec84191b2a474468d41538386054a065c45104b62c2c0ba80ca8387060c00f80810bda070c0ed843d08c63c0c3e387c50f92084470c87450e6a3f140938d1b16ee408c11881d3053a0a6c06183c51b49076e0c181c30bda114400f808103b210640ed8fb91a36110486c8f030f8e1f343e287c9042238643f387450e6a3f145bb9023024e08c40e9829d218e0a6c06186c3073a0f145c98db283b7060c6dc41d99f7e08c45948d1a838717b422882511dca431c09f86c30386129409a41c380923c9c79b90f714c23f120a9c25b01022c2c77281530195060e00f8c0c82eb012481a414f84a205a47724135887a3b7207bc481098d025e252843d009217b41288f251dca2aa404b40d588821d143e18b0f22d502060408a53029e04d407b80d50102455c39f8e8f02ea442c6e74175824649820a7c0d5198504d606a8db681ef035404090531ac503560408a5301ee020409a8599144e4c9423287c70f8a1f247b287c30fa603548858cc481ab10f4252905319624b8c23d8e4b023e049465e9115029e120402680d4829f05d4264413580be16348298d5f1e6e32fc90d8211030626a207bc00f010233046da90531eb603f2040c14f213a10d409a808101ee0a0c0f18da9024a347c6cc8dcf028a3e3c3ad8f6524c1053e09a808101ee053c0e181d7904a330a0e1c4ab01ee047c09291311b51055e26e85e6829f04d404080f71986429c6e7413581ee36da040c0f70102358a07bcb01026a03dc0408d051eb603dc64f41359a3603de09a80f70386055c7ad909b029d070e07b813502ae3d6c86c87c50e8a) (ReplayFast.packedGroup 6 0x1f14252843d00161d140fb8dbf07ba165411a845118ba45c40168a91151e232c04d8a390462166c2f18dc10dea2a5a00bc0250176472425284630f8a02ec4368a39047e27ec23187c71dee3d940048e010d4a05f400b89f2847f279423187c71eca0f744f6859b13e64cd435e870513e2126c082898a847b11444e44227844e076a11cc6bd13e508ce2ca825b1f81076e6db81db019a347a0edc00725ee00640ed8233094a112c03c83e11c8e08e46308dd5005a16547e08231175e026a11cc6a50456370a119c0d303ee0f746468a9083b7076c6db41f3894a0f84352905f1006202451c8e8f082d076e11980cd000e006411c913f004a36a410a86a503e634341d38eaf03b609ea0f9cda903e6358a11cc0bb00864d2c0bb42339b86006406680071a3e4bdc352822b807201e42218ed500d21f6420b40078456001c1198234846f002466f4235801236d2119c2270457001c00c8db7019a08ac6768ca70072112c03c82330f521f5423d80692062105a119cca7269233b2115d32d1b6d0896238811a800f001c112822790920062003ccbf044e089400c821700ee10f4252846324de304c3e38d5f176e001c70c8807242e36fc0678da4844f089400c8849197e0064112843d1826007c62e4225844a00646db82272246330c06680eb22fe1ce42528d1f0896002c6ea4227998636dc075806a844b330c6db8225235a1cf47569312844300246e441ab8e3e40841cd81aa8007000c0038d36841313b44ae895f223d081e0048cc0838f160469b40df838e037a101c1271ea907ce0a287d683e3129435284b683b703cc1598f76838f3ae406b406d807a02d403640eb842e330a00ccd9b01d6373c0e380191cb238c40f88c948033071c07584190032076a0e3c1c701d607cc6ed80bb02ee36e20f9cddb01d6051e20c81471989071e0e38dda83e303340108a951aa5076e1ee81f703b62a420e3c0eb038e0f740ed84ed1655076e2818db8839302bc98641c781d610620dac20303fe2ecc0e4418389da2a3a00cc01918c505de6469178828f49746dc40eb81d6366a090c105161103ae09080eb1b9e051c0aecc6308ca1f1c3d590c91b710536942800114e1051e05d814d01ed04866ed8dcf0242051c0ae8ce317da30b20a3cdcf024203346718fa518f104866ed8dcf01d604840bb8147030506863a681d30341051e8918146834308ec10b874309fe15dc29092eb1022205c70c874f1db5060e654932d1a8105de20380cd016a2c2c67a92e317f6095c1299158828f11046628ddd042e07ca01ac7cd006a1f12075c0eb1b35048607b8dce81d704840bb8dcf028e04840c180ea832b08ec9754183880e4be20bbc0c9261903ae07e80eb0012390c7b682ba82eb009420380af1071051e6cd8ddb1b9e04840638147029a05d201ac195006905d60ae8cb919c632a47f38c2c82bb085c02b8d411d2631e20a6c40713b1051e09080091c3a03ac677812f8046304a090c0cd1b7103de0048dc481a3085c79b921a814b1f343e288150f8607c2048c465011f114c02486c7087a1f1407b914d0f8608c42908ee5099a1012031c091011e48a40318e2719ee008c9638dab024e089c6fd821301061d043cd8121061e0342031c08f24520244662800f011e024403180a51b56008c3508127029a105480640a5a58e023a031d22919c604bc6d58063028e37bc90b8eff0149051e9148ce300be3eec63c88351c3904be5fe8599144e03c2052d1bb08b502460a380a502ba36a41d480910d8e1b7c00784eb025d0576048808f0dbe1b1c0ae4147814a051c6cc415d801e163c11181c70db608ca052c08f0dbe003c0ba86db16063b4c91880a502ba3b94894840b16262c543738ae682eb0244363808f1666060c0ba81768307012422991bf0462119407bc4530092112436387cd0f8a453440a87c30a423eb4202841b01ed05de2058b16814b02d40524175816a27d2052c6db246205740524091834205d4047800f012236fc21e81770276332a0bbc4610f8e38648bf82131b610246007808f087a36fc04886df24d2487c61980b5028505d60078da1028f089c04740cb801e36fa047c08f1b9e407406540ed842605d2065c0ed0196023c0bb8da9028e330a0bbc59913ae2f0c07840ed811e36da065c0cb1b32023e0bb8d210306003c06580ed02ee37748138dab075240b4889823b0f9a3c4c5a2808e8307032c6cd817782ee03b40c181b5204e1b1c21e843508c21f343f38d19075209ac37541b58d8e10f481384610f9a1f143f387451fda48748168c5a830705dc07680cb204e364c252905b23d905de076800f02ee003c693417780f236fc1f084631a6e1f1c7b290271b621a8420b41759c2245fa097cb3316062bb2076c00f01da04bc6ee843f0b32289c6628bcb004605340788daa825f032c2cc8a2701da04bc363843d02ea11843e687e702a62d8c90e80f1197905d621e9269197504be0079325199503b600791bb019636fc23087c50e8a03b43e340f18446163c09783fe81db3d946ca81b51a3642a409f91068197043c06580ed02ee003c67b8cfd0d8e03c2076c1771b9e05dc0c180ed02ea36a2078c0c101e227d20bac02302e906860078dd4830736dc0bbc0cb001e05dc0788cc501824aa466541778196003c07680f102ee36ac0c1843f1b72008c0a641839c66))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac6a88e3d25063932075c6a51a3e370c1158dce80d7019c01280bb2392018c2ff859501de0b447598105026e093420f84230812010c083806b09d21b444ed84e10362056c1fe83cf04b207b2035cda91a3e374c6e78c8d03e5019e6db806300d61b7c077806701b700f405a8027020a4842033ccc301d6003c031806b0dbe03bc03382131b52036c203815481b7347c12f8d5680cf347c075800f00c601ac36f80ef01b6019c0a98121804e04820a9d17f0e823c4c0e9815304d9019e6d48eb500cd036e00780da82ab441c05180fb02aa10a491291d882a708c407d4067a2fe1d0478981d70476019a075c0eb265503be302800f0c0501ae6db8cc300d6018c99580eb0bea375a035ccc300d6018c30185ff265608441098da9237a1acc09c92ec80d7003c03540eb81d6374a035cdd3042e01aa06dcdc31a3e09fc6ea40cf991a417a033c3a904de084c661406380ce036c75a8062815f03bc3ba841b1e99019e06d8067019e02bc0d780db00ce02ec36f822113f611ec4ee841924a23eca057c067015e036a067c0bb004a472436f81e3047102be05d802523921b7c35e815280cf019c6ca80671976286c0d78067014b4d1c68b408f9d5a1f2486c8d1680cf019c0d78dbd015e0b0a033c08f00ce32fa047c067035e023c0528235080e346c82b84c30381029611a9123080e06846df408f835e019c06d80a5011e415c68d408f846a010c0a38d1b087a02d4230808f1e2a36fa052c1af00ce060c11a8441042e11845db8b590476033c6df4067835e036c50d81ab040e019c64f91230562101c052844f23b2148422d87cd199620540ca40a5a246101c0524067835606bc50d8c8d07ba106464f8177161a42dc0338b2b152206941348af2814b2a946628ccb0476029423041ab835e015e10b8056830706ac6d281ab1c0a036c1d4818283c3199c3fe8464830708bc0c18aa1034a2aaa0d5c1af105a015c65e80db0d3e06aa0d7cd99035e009405d8eb30846041406d91c90dbe36a435e83a90d422bdc1e081e10fc507a601291c8835f374c06d869d035e036c36f8027020a04e475a831d09d6416435b8b30835f036c6d4869f042a06ae06d86df0d7a08bc5574153a17227ca0a4c127029104360868dae82a300246528b2319bd050e7008cd9035e49a206dceb501b5037e737841b0405036e00c902d01b6037c0a18cd516ca04140a88ca1016a06ac66d4151894a04140138b65175a319409f815502a21eec7a28b0919a1050e06d814301be054c082802716de002466f8b09035707a40d5415381b6331406d80190286037c0078aa50b32289c0a981c108b61f143da913900023a6c660415382a6332a0e6c46504761f143a2826722d5037e00c80db199a003c06f4153a27200045388c9e8287330c06dc0190b320984513815301b607040048db504c200640a980db0046166451381c1001e050a0e0c03d016a101c971853482871e7c89c40db82a6006405a800f01b6050a0c8c441106d054e1308019001e06440e081531b2906ae0828027035503c60788140838337fc9608dee8323098400c800f032236e401192d5250a35520c8c2610032064423187c71c3216645138bb9242e03c46d241ab98ca0f040aa81511ba106460a9826081bf04140138c6502563f441e0905905fe4aec4ef818f032206aa06dc03d016a009c08292cf19b6073420492e308a62c2c67a84d5038205646e883bf0f2e470406d80df0c1e397c2024261803209946fd8ded08f6129401190bf0fb6049c1304267827e3192132cdcf094a36dc011847b26561f6c10982618d2e293c6d4425f9b6e370c011809a83eb457c8894019800e00646cf4181808604141e08f6f18e60bec13e81f4816f112c25291b1016e1f542c09126816f051425291b1024a1f543ef87450f86449c3b0906f23ca02742658585030200dc8928387016d006600c80071b3221246ca424d817604dc08282f68007048c21e926f21be064c2cf800283eb101c0fa4233894a080a113c027141508269718bf483b7085c65f41c3801234720c1c22f105a26da0b8c13f0331035608b909f1e7a05c200bc2db091e0132003c0071b7a03340038019002e10f406a81830386118c3e387ab21922c8c0a28c548307001c16180d50032005c00392771ad1021e043846481ab006400b800701aa060a0e1d259188d060e23187c70f56432463340d581aa005c003802505862c8c09f810523c1035600380cd0032005c21e80af24d232b2057d3471991026e23d900b1da9005e6e980078032076c1138007002e118c3e2809b015e08d406a82331b7d03562528208815f002412684630f8a1f0c3a284a5087a346c0e1825e8137026c0fb8c5d22e2060a04dc0d508c61f1400484a504c20254057817510da21ac88f809a84c3118c3e28009094a10f412691231a36097e0058d831eda095689f8e06849b10f407e81c9a27e3db470040d58392346c23187c507ba129421e800b049a36fc2ca845101aa051427681df16550936004843d01fa44fc7b68da6849700948e492291a62118c3e38f6504834a2c0f84017844e001c00b8300847f05d48918d468137388c8968d3c802f076c00c8009044e001c00b8db50032118c3e284a5087a002c3e18745013636fc0e1c4a5087a16547e0853108a208c42ee917d0d8600ac0e1409b88c6) (ReplayFast.packedGroup 6 0x56c05a806102a601ac75a8c8300d90316114811d0d6617e40c28a7880db00249348c2880c3000c0ad80b50006056c0a9806b00da003c7dd806080db01b45a3928c80db3eec75a806d24d101861518c24802b30a40178c868007000c087815b002a3f3c055401580d6054c0ad810f00060054006821d048e1ddc18f8fff0366004422a859522e6003c0de86bd18963f3c87e8131027e05941708d0108e601840af84410331018609881bd024a018435284f314ad018609290fd027e003c623844100c10056001810f02b63f3c00a80ab805204c484b842321f6427c8594015802a01ac0a9815b021e000c6258fcf015631d46248441024a43f409f806081570054035815302b6043c0018c4b1f9e43f409f80c5024a02aa062cb2302bd02ae87e813f087e018622e87c70f9e3d943d5876102fe03cc0cb8473074a0fc46238001167900560ad813d0007043c0ad815300d600340018015189a309c5de8c3c802b0054092882518490056611802302a1000e0048179002a003c2ca8459086e072c0e880ab00c2309c0018dae80c3128c0928061185203646434061894611640b68595048a342c99b8167022604441ee90dd0b2e1874145829125a2082c030866f018a30bc06c8c98802b05e40818015184e31d4091843f02f9040e04a80090206455c0858d0b259205a464b80311929042e0858031190d00561228a17002a0bcc0c0843f028506060bc812502fb11743e38e19226a30920bccc23189a03f40938d0b02d2308c0bc8c5282ef07d46248bbd18ad043e0ad9145021e01ac0a9878102b5043e0ad810f00d6054c75a8c25001e05dc0938c5a82ef44d40fa8e19258a325a0b8cc3300462de20adc15318b1055601481312406022c21180a882a72fb40354151824e2de20a4c9bf2329050e21e8c96820730840818c328283047438e412b80623722025d3630095047680f92450d660dc2086c0bf241901ae0358d94816f049406d80b6817f1d1405f410b80123222001c0031b55040e6188031184502fe0a28103017d028e18c858f0146441c1068429023a005483e41038b8e45aa077d0df0f8a084408f87451e1608c48ea40df8432037a06dc69d0325036610c820280e71a841d581e080d73174035914500d601cc7e78d1b005a10fc6af845d232a1f143a282ad1f3d01ce0398c5c817f129489340b5817e34e2052c435013f163c831407380d63f3c0398d1b097e023e15690e680e73f3c0398db91a3600b48ca8d5e80e70c0c6df406b997e3174039808f087e01ac6d24073811e027c6df800f1b7a0924039409f811e00246df8db51b4a003c1288dbd1dca092411981691b71023e62e808f087e43e40cd8d5e811f42f46df40739e6a38643e390d91a3501ae0938f9880c70c640998115222a3d5a028c0ef09de2792020c9c7047620343b984a880331b7c2f78018807f00f40b48305036d00ee227920100fd00ae01580db005602d40318027020a01aa015c0d9011e40b404780bb03d2023c05d803b13f601cc047803b0056018c30080511b2602ec01282d1020a04dc9088041007e49ac2398617077e06c42748df708b61f1c7b28d9f03e2366a015c051011e364c031803b0bde368c35086bd00e602ec0128eb3020a04dc126841f084a48442ab802b02a60e740d881a709d6135c09f85e70462345c22090ff013d023e0288cbb264a01ca01dc0511b2a00ec81680a500a232ea01dc03b00a21064047830b1b3d00ee02880a519a6009405d8eb3030200ea052c051014a365206cc0511b29029602880a500e701446cc406d887a0642033c44118260432028c05101760094815806680d700f4908840900d9019e03180731b7a01ac82b803d012a014405d802500ce0b4478a85ff2422092c0858103030e2ff469a407380a220a4035c06b00a202ec01281811d6501ae02880bb004a40ac028806700d60094082813701b201cc21d8d1c80e7009405d91c908e6116c3e38f651dee34940be8d1880d7019c035805100c6002422080bb004a041409b9211011600ac10880d908e6117c53887c71b9637243c685ef1b9901ae028803b8176041409b84091f22093403980410075014603580db00a103ae0048e1c81b7114c905405180d6018c06d805100d5002e2208463094a002c3e2406b80d632fc0358d1b01d601ac03381cd1b7d03ae0358d1b00d6003c0338437020a009c6de8441046a11440e881a9023e477a035c06701d601ac007812a80d703ac0358139020a009c03380630286050410380430242101c2ac84030912187c06c4143998e45a42208c9e828300248918cc080d701ac007806701d604ae1588c9f1fa23194239817081d74c94033406b80d6041401380eb0086101c40c814081d7019c004814300ce3194075813f024e0542075c0091b92002466086a500463c740d4406ba2da01ac6d78c8d0e4a32f2035c0630bfe165421b80671fa204ac239806b1f6a12b4113406b8012081c79c814880cf019c0358063027604dc06d91f91fe901ae03380bb004a40ac6db8067017600948e480eb1b521a841d486df0d7a01ac03186012246019c0a9c0bb004a041409b824d242215ac01f926b1f96035c67882f915d6283c24c8afa81d7375c035806700c602ec01282d1020a04dc9088043008200fc06c8617077e06c40d384e9027e009405d91c91b52)) (q (ReplayFast.packedGroup 6 0x2fc07e4037812244fc00a8035003a023c00180af2246366c5e48bc5006e3772057c01501ed023e6d58003005637bc0338d7c806b0074048808f000602f401285c50069023e048801d002a023c42480af000602f401285c503de002458f8e44815f023c1f080790b0234dc00180bd004a171407b408f800602f401285c5015e02c407e91950072023a058c003017a00942e2915b1b3a38040588240815f000c05e80250b8a03aa048c003197e286c64f8091003a32fc03c83e1038e000c103912319950076067801c81230054662408f8006017c07e8d3d17de2fcc05b819d1c01007600a801d197e01ac6dc843d020501ae001806184c602d200eccbf0122365200ac06b015e00540668003005607f400e8061011e036c22780030086041c01d40db838611047b68009227e369a047c06100d602bc00a80cd0006081c021844f2246101c20082b10a4211743e68815193e0654665406180d602bc00a80cd00c2023c22780030086041c01581fd0075023e0048d2d00ff4194591406180d632ea00ec06b015e00540668003005603f48918055003a018468a401d81fa113c0018407008610042909123088211843e68815032a35aa00ac003005607f400e88010012082422b800319be01fc2458014803b000c01584bf1b2a007406d808f0086113c891840708021484070823f087e3db4172800281c311047b684610f9a20540ca825481b7000c07e8d090086113c8918407088210046c184610a42036a00ec00316d6328c11b84412246076c230801d19d1036e9588194811f002404781c8815f02bc067d301083102be0358cbf227e033c13b80af1b49033e00180b58056357a057c6a5024a02ba058c003017a00942e28e8f0f9620cc6da406b80d602460dc8002811f10ec2208d3c80d701ac0018207089e010c0838263144a00ea035ccbf198e01ac97f90d880d7000c98086868097098c5128027009501866828b9b172e00da02ec02b1ad10156001802b1ab5012e06083c50ae604e4082816100ba409201ac05f038500b68398572803b2f5c01a4015a19e05bc12b8ee48007000c62e8015000601ac7d28091011e012c001806b00c22a5400e800300d600b48b8844108be1f2439a805501e61f143a2915d027e478401680150b320f74001806b22e2098c0fb80c9135e465c0ef408f8096000c0168d4300d6077400a82630b3207dc1ee9185174d012e030800300d607740168263009602c40fb80e08097000c6af804b00c1019e10a811c80c300b420c404b80064344035402d805a03b2024c0cf153500b605a8049011e000c0358263002a16640338531003211440ae843d08c21f143a2815d00ce000c00a8d1b1b8200b48be915d01b61654118813f023e475c08a4049816a000c0358263002a1664047804b003213ac72485310a82002402480b113c627948f5856b0ade27844f389ad0c5a03ba024c00300d6098c00a8599011e012c23287c90fa61f143e18049047a14c400c8061011e000c6be84a5087a0a32030c4810006005407c849f1b72370423980db023e00a40fd404b800600246da800300120824047801500c2042c0588cf51616012c0ac82530c4a123c786846f005204dc680408f81da043c25f8003011e346a033c00300ce01aa087c0b5089e01240878531022608f208ecf8d1ed9044e2ca825b02ae1e62087c0b5234e0184085c43f002a000c0358d5f02073db416c40ef83aa0dbc29740ed800601ac00a8fa5197d03662318e32816b000c11a4015802a02d2067ca73153d02d60018c5c812f114c0da4015802a033a033c0971a350056580800300d6005405a8cc900ce007c220927f01de1182033ccc9003e019a05ac00f012f483c6df40158006025c05a8014819f000c6de40b58006346c0018cbf016a000c00f91bb08be1f1c70c90f5258e267205ac003197e000c05a843f1b7d02d600184bf21f20b744ce40158006005404bc00f1b7902460018cbe802b005421f8061800636fa00ac00300d6098c4d4845f0f8e386479a8cbe800703645f68091016a000c1318a8d01da00542a08103003213bc55189e50aae15842b5856f13c627844f389ad10260bd40dd8a7a802b01840018441012e117c3e38ef7002a2fb406789d0820712fc00a806117da0a1c09f8b22800703b400190bd02b503b65f6809118d1036604b8eb517da2124631409797da02d4633401581b200540768097016a0ba2076c06108822fb422f87c71c3231144248c2c81b301845f680b5268e30c2030c061016a2fb4076406197da056c0018015001201848f18c4080c32fb40ad80910006005403091f1187101868f18c48802b00245f6815b00c202d400a409181220362076c26305f902460a6809081b3024405a8263019a128461c4091800644fc0484037847642dc03c8009087e0f848898a71100e4d943e68001006e205494c91371cb61414280852f08d23f92061c3a701d902d6580800f012f2fb46348091a5822fb4612406d801e332a030c0b500c2000c0ad815300d61e0400780910186025c6118c21185a0514036409789da014c4e985410825024627680d908f630b40078c330452024404b84b9186a1a5c08f83c70bf2050206cc023001e03640119109024610fc0b840d9a5aa315a05ac101000501b60368b23184101b6011817702464a1461b40618006) (ReplayFast.packedGroup 6 0x374a05ac0011c7902c60008e4c815f000472b40ad80023632052c0011bf9028e0008dec813f000467b409d80023942048c0011915023e0008c76810f0004715407f8002386a03ac0011c5d01ce0008d7a80db0004648406b800237ea031c0011b1501860008e3e80bb000464040578002370a02ac00119d9014e0008c0880970004720404980022d4201fc0011b6d00f60008dce807700046cc40378002375201ac001178500be0008ce0805b00046694023800233e200ec0011a3d006e169802a801700046b1400980023182001ccc30003000400580090006017c7ad801b00050026004802c800300240058001001e0124665400b80120004007800b1a4d002621f801d006a002401191090006098c00dc02b13390026001802f007a00dc0048035000216645138a530076444c01387c71eca11ec01f801b198a06cc8078063024a32f2017c02f1602000201dd2e316e500de00e8263000600ac0008cb114a6002c6824035806a00dc00e843f001200ec10480010b32289c001804b04462db4031404b8296369201bc00300c2007201ac003000232fc529803a803b10fc01b801d00ea0004001804b14a600d465d404b806a002c68b40498002294c001403b8016346a01bc055006b00740018001213a017c21f9269005f002c64f401d8006002c173401583b20122005c015005e002c00e8037006a00ec000800f24ee377201dc001001e000c6748e3301b200940a287cf0ec20b3c8e38e068017002c01ac015088201d401a400b805e00ec03f800a807700bc0048001001e33a40528e22806f00040078da0806b00b4017c02f0882005403a802f003a00546ca823b037d00be017844108c21f143a2803522c23a2201ac015005e110423087c5017e007465d8b23027e0bba017c01d002a00240008cbf1b6a365421a8087013e36e200ec02f268e000c000909d00da005400e844100ea00ba00ec02f0006000484e801508821664513800f16c6081c22e80430f8a1d1405f8cc5095600ec0db8b230832146409f8f0f197a01cc00e8ccc805f00040078dbf005e00540048441000216645138003177236d423087c5017e00ec6dc402f806a00540008419005e37040df8073046203ec6d2402f802a43643e287450006009c0048db500862ee4000800f017e36e4017801a806b000400a8003213a00d400a8b6f046e11040008599144e000c23087c5017e00ec67140358006000484e8ce5006a33ac23287c5017e01cc671810119ad00d60018001213a08dc0218b6f0882003c22e87c50e8a02fc67181b7005f146400ec003008606dc00085f908821664513821f02d606cc0718a050462081404e813f1eb1005600a93471abe000c0158015012a00742a08053000600ac0f78009024236d200ec01508820074934802d8196000200ec0150882007493480030056030401684eb0002003c6dc84191b821b1c913912913d500b6001802b000217e4001802b001200042cc8a27177236d40218027020a1a3c078401d802a4d1c25f82dc802b00bc00e802d002a357a017c01d005a000c000909d196100b600180010056087c001800100564274016844108b61f1c3d58cc51eca0f840608079228e0414930847b082e047c1f78697079606c427f8c1509d500b6016800300564d3c0018001005642740078ce919ca444c3e687e719c600b410f802f19d61b1c33386e90d42028c66b402f8002000c015821f213a338c5b780c10b32289c00785f907a243bc14f81eb03ca090c738802f02720312017c001001e33a488987c71eca000c215802701ba035c23991a8805b000c000802b213a068c660401d8006000475a801d1962427400ac001001e356c0a68d6a801701b4000c00300020b0c0168441001601d400a402d8002000c161802d002b0004001801504c6017200ac0030016286c000802f1a5e4d1c00a402f8016000c50d82a3002b00046cf8001002a00bc6d7402d80160004591813f028a00b2017c003033a00ba00ac0150006000409282c3001611ec0008b23097204fc016c2a919910056001800b143600b41518015005900be0008cc8805b0004001802b1ae1005600080031ad20b4c664400b9b7a0006000800b00ae0052000c00b002a00040178036802b0054035800b01a2005600082e7000500060058001088204bc001800104c600ac220800b042e49bc6af400180164d1c6ca800b012a0a8c01a8015001600040a48db88003002c00a80350006357c060804b078a11040018db908c649fc3e280010e8a00b2033c6d31c75012e6d282331b7100d600a800b049236e40cd8d5f232a00044114015803a0054005804b043600d2025c4411bc6369200eceb51abd005600a800b0422092400e8d5f006b43643e287451046000474b917c803b000c021844f020e012a00ac0091b2e002c04a82a30469002e00a801d012200d4005808f015a000c01580af0006286c03382c4815b002405640af800603f40ba8d091092343a056c0031a3605d46da408f806a002c01bc3110005002e048913f006e00d400e8003011e448c005810d1b42019c6d8400b800600ac6b5800b00a9023e00a801d006a00dc2208003005603f423080090f8e3d9477b808f015e00641ec80ad09de1af457880b1136a369a058cd930d42368a057c003005603f470780671bf1023e3e280030056))) (q (q (ReplayFast.packedGroup 6 0x4ac030401b818a034401880d88017002c0024011800e004400d8019002e048c412801f21ee1cf439a8f6900fd0046003800b018a394c5e080db024a017c065809f094a4304017400b8022385c003800a8037036470580548033017c0368e0b00b9005e07280ce8023017c004400781723f72002c007002200140058073204e000a002c0110076001400b8a530005005e005803f01b6002415b8cb52191005639e87351f02015a008c0cd007d001e963800700220334914802e8023036c79780370056002400f801123720292008c127003e020c3a0880b01d9001e002813b0005001606d803b214a00fa000c01b006e003c05b80150002004400b8019000e009406d84eb0d7a1a9400280a300ea08541d489e9155a2bc4042818f033e4782002c005004a036c352803d004211ec4b24025a27e0042000c005009e104c0008011002f0c0c003400187ba07dc0008a85191a00fa002c01100f6001c00b8025011e024402480dd00ba00e40024025825a400c0154017800e00440048451025a00ac80080bb1a9e00940218423084a041c34791cb049e00a427581ad05c214dc02680170bce3b0411240298be6210c03385e2804f1a9410c80e11e2e1cfc20d8e8f01e9005675a80068027086401a400588f6001c0b98079094a026c115928900d23b5424280050d4a1a8c34d81290b061edc1f287530f81004601f80b700060044996803a8023000c04a82a3007d001e005802d001e00b4013801104c6025400380c9002a036c1d38013005204c40aa9203011612ac21287e300b23d82009c011074e004c03580bd011e1a949614015804e15040088263012a001c064832302660054014815521fa480c04582bf084a0d4c1a5834500b23e5406b84f30fc226f40539316802b0254099801104c6001c06484370026048c00a8998804f00441318095000e034a00ac1cf09d9004e07580ca800f009c0088263012a001c22a84ab008204c487e8ba9213e0594025805100ca016c2798f2b1e8a073c04480130212340488a905901ae183c67883d90a3a40e427085db0029004e1318ea70026005202dd0fd02ca12ac098909f0fc6115401386d10bde073c21285dd0bc645046578f45021219c4102905909ee016c0db406582622ea40258409095604c484f8263039e022489f832101b60e9c03283d3024a2902032c0db0812009c0848d0101ae285417c8125010101460988ba9009643f40b284ab213e1f8c22a802704c6023450f842500a201642798f2b1e8a26b403282811b8d01960139115068a004c04340598bde07fc5ab40518262009c0468425143e427c3f18409227e3edc0ff82f7036e45cc83a404ba1fa05942558131213e11540138043020e06dc89f81b301b60b841d381091a02416406b92bb05f24694092814e80830ba4003c01104c60254276800702620104028804b075e0164211811701aa427c60590891d4e2f1c9498ae915de12645064059812a01440aa813109da009c04980a923be042402c8065036e02747538ae280a301040988ba9004e006420480510126108c08b80d5213e302c30b92931f4602640384051808205540988027015210a421891df00b206dc0378051013b0804974405183164a4c36985e6808305540988027008606dc02080a9022e427c08d809318164a4c1028425072501060218027095a477c03280e6800f13b40088263012a031c00380412246012c1d789c507b228040999115169208b41ed404184c60142003c4370022098c04a80c709da1b7c00c80070082027420489d2813b0b442768095028a268c6058043036e1144083802704c607440d981110132477c4d680e90fea021a025c09d215e012a053c0a706563062043c9b904d22712020c1470161004601d803f008206e4008801b01b200fc23d8011008210dc06881cf013e42bc02a912300460c2c3d78e8f074a00d2020c737001100d685e80da802302dc01d809501be004406d402d806e006e00d800b00822c0402080350b8602540438003005a00fc11d80c301b5021e099858f04460c6407d8189241100b601f8035061a00b2020c0b70156021c02080ee815700d401f801b132e021c02080db0156040427640ab826626640918002810f00d401d406b81f233ca008c21b0632481c099843117520834008821b240e2c6418e8133063210c425682431526045410682df076d00d601a806b00e70c3401f406b80d600d601a813d000500d601a801b00e602b439b808680e7000c01a801b089a01cc07c8095227e036c055812521fa04fc07140738b02000c01a801b089a01e403983e121921ea43a287890946428487d40eb805e1cdc06240e38e963e7a01ac0090372000a00dc035203a006a035c07b01c5006e01a803f003603ac03580bd21860292035ceb500d611ec1f080790b022cfc35280efa27e036a035c06b21860242076c9c7016d03ae8a28034803705cc00d80e2815304c40544019801e0062003c263000d01a6221806881c7002c01ac003006a00ac00480e30e8e1eac864803e806b03ac06d8035251903ae0938825007d038e01d8fed0011038610c808281a707dc0008413019226aa000c00101a503760008b4e81b700046d440d9800233f2068c00119f5033e0008d8e8197000461540c5800232da060c00119fd02fe0008c16817b000464740b78002) (ReplayFast.packedGroup 4 0x1ffc0d98f92805f000400882510be6008c0108031053609e401740318002008c8d280210022036c00285f308b213b429986d304f228bc07f80038002006c008800f0422000c21b80968007006c00885f3000a000a017c0010f4e0042016c00108b21b342c985e28057000422c881d0a6219c42ba83590e41008e85e80108027479c12e8012802f008c00b806280370004131800d002217cc128804508b20054010800509da017c059925723e23e2412e801b2112059c0148e5d060e0c242084021800e000200dc001008e02843de401580020b2c16b81630231004e000802104a2116400d8263001a00a41e680130422000e001800100be002403b8f350e721ed401e8057249a00cc22183fb0afe05ea009c00104a2003c02f80090536074c01580030002017c0048013002a3cd2015c0d1015a02d482190f6805300047ab81188043000416a88050042063200dc0010036382c15380be804f049400fc01f004d00160008005095605a47c4800f086e083a012c16908ae3f6a00bc123002d00862c8853c803b3f3c000401ba5c6014a000c0010039006602f80091f9e002c068801f21ee1cf439a8f69002e129c05a4017826a43da005c001001e002a008c00100170074002c0051f9e001400380110036002c00b8019003e43dc39e87351ed2)) (q (ReplayFast.packedGroup 3 0x7c0624005824e049406240038002098c0068005004200442768459001e09442f98045002a008c016800300261ffc76386d31cba00a414d867100561c842498a15165e2c9c24a8b1a802700040f3804716e1000e000801104a217cc016802301b600140108263001a011422c8015001e13b402f8003060e07e4009828b0526005c0e2859c802f00540148dd1061201f450a86bf0c22284a009c0010042004400d85f3000a004a001c0010022006c007802104c600342f98251008a116400a800500621654017805f09da002400188470c3a165c09f87ff002e1c8428b8413227900c600085f304a20114131800d0536) (q (ReplayFast.packedGroup 2 0x33400080070016000400e802301b6000c02f8009000a003400780270181003e000805f0012000c01180db003a003c002800d0d4a1af41d584f315e20a5c59840058002008c06d801d000a0064056400f8046000c35e80db001e41e4057400f8002000c007802509dd003e001802301b61a948ed400d800a) (ReplayFast.packedGroup 0 0x1f800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30542 : (runProg 6 (evenMask 217) (s30542,get4 s30542 0) p30542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h46 h48 h56 h74 h77 h82 h85 h98 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s30542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1073 85),(R Z4930 u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1814,(R Z6556 u98 98),Z1814,Z1814⟩,⟨(R Z2909 u104 104),(R Z7688 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4096 u48 48),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1234,(R Z5366 u48 48),Z1234,Z1234⟩,⟨Z2170,(R Z6848 u104 104),Z2170,Z2170⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z593 74),Z4460,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1425 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2547,Z7029,Z2547,Z2547⟩,Z3299⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4716 u56 56),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u27 Z1565 27),(R (R Z6114 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2703 37),(R Z7450 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1129 85),(R Z5063 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1890 101),Z6713,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2942 121),(R Z7738 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z331,Z4184,Z331,Z331⟩,⟨Z1252,(R Z5460 u56 56),Z1252,Z1252⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6889,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u46 Z3174 46)⟩,⟨⟨Z685,Z4536,Z685,Z685⟩,⟨(R u85 (R u77 Z1493 77) 85),(R Z5811 u56 56),(R u85 (R u77 Z1493 77) 85),(R u85 (R u77 Z1493 77) 85)⟩,⟨Z2594,(R (R Z7090 u18 18) u82 82),Z2594,Z2594⟩,Z3316⟩,⟨⟨Z821,(R Z4773 u8 8),Z821,Z821⟩,⟨Z1609,Z6308,Z1609,Z1609⟩,⟨Z2771,(R (R Z7510 u18 18) u82 82),Z2771,Z2771⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1175 85),(R Z5138 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1962 37),Z6739,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2974 121),(R Z7775 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z396,Z4280,Z396,Z396⟩,⟨(R Z1355 u82 82),Z5595,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2394,(R (R Z6950 u18 18) u82 82),Z2394,Z2394⟩,(R Z3210 u110 110)⟩,⟨⟨Z729,Z4604,Z729,Z729⟩,⟨Z1526,(R Z5870 u56 56),Z1526,Z1526⟩,⟨Z2647,(R Z7132 u98 98),Z2647,Z2647⟩,Z3378⟩,⟨⟨(R u91 Z967 91),(R (R Z4849 u8 8) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,(R (R (R Z6371 u18 18) u82 82) u104 104),Z1643,Z1643⟩,⟨Z2805,(R (R (R Z7530 u18 18) u82 82) u98 98),Z2805,Z2805⟩,Z3663⟩⟩,⟨⟨⟨Z183,(R Z4016 u8 8),Z183,Z183⟩,⟨Z1199,(R Z5189 u56 56),Z1199,Z1199⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R Z6798 u18 18) u82 82) u104 104),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨(R u91 Z1393 91),Z5705,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R (R Z6993 u98 98) u104 104),Z2429,Z2429⟩,Z3265⟩,⟨⟨Z760,(R (R Z4660 u48 48) u56 56),Z760,Z760⟩,⟨Z1542,(R (R Z6047 u18 18) u82 82),Z1542,Z1542⟩,⟨Z2685,(R (R Z7402 u18 18) u82 82),Z2685,Z2685⟩,Z3475⟩,⟨⟨(R Z1011 u18 18),(R (R Z4883 u8 8) u48 48),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6398 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2855,(R (R Z7562 u18 18) u82 82),Z2855,Z2855⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3814,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4995 u48 48),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6572 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u57 Z2929 57),(R Z7696 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,⟨Z1238,(R (R Z5378 u36 36) u56 56),Z1238,Z1238⟩,⟨Z2211,Z6854,Z2211,Z2211⟩,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z605 74),Z4484,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1429 91),(R (R Z5772 u36 36) u48 48),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2563 u18 18),(R Z7072 u98 98),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3304⟩,⟨⟨Z807,Z4732,Z807,Z807⟩,⟨(R u27 Z1572 27),(R Z6130 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2714 37),Z7459,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3859,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1136,(R Z5078 u36 36),Z1136,Z1136⟩,⟨(R u101 Z1895 101),Z6722,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2946,(R (R Z7744 u98 98) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z349 u69 69),(R Z4216 u36 36),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5472 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),Z6896,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4552,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1504,(R Z5820 u48 48),Z1504,Z1504⟩,⟨Z2606,(R (R Z7094 u18 18) u82 82),Z2606,Z2606⟩,Z3327⟩,⟨⟨Z825,(R Z4788 u8 8),Z825,Z825⟩,⟨Z1621,Z6338,Z1621,Z1621⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7514 u18 18) u82 82) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R (R Z5150 u36 36) u48 48),Z1180,Z1180⟩,⟨(R u37 Z1972 37),Z6746,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2978 121),Z7794,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z404 u104 104),Z4296,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1380 91),(R Z5636 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2404 u48 48),(R (R Z6956 u18 18) u82 82),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3233⟩,⟨⟨Z744,Z4620,Z744,Z744⟩,⟨Z1530,(R (R Z5974 u18 18) u82 82),Z1530,Z1530⟩,⟨Z2662,(R Z7136 u98 98),Z2662,Z2662⟩,Z3385⟩,⟨⟨(R u91 Z977 91),(R Z4854 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,(R (R Z6383 u18 18) u82 82),Z1648,Z1648⟩,⟨Z2824,(R (R Z7536 u18 18) u82 82),Z2824,Z2824⟩,Z3691⟩⟩,⟨⟨⟨Z187,(R Z4032 u8 8),Z187,Z187⟩,⟨Z1206,(R Z5251 u48 48),Z1206,Z1206⟩,⟨(R u57 Z2070 57),(R (R Z6804 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3070⟩,⟨⟨(R u91 Z544 91),(R Z4384 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R Z5725 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2471,(R Z6999 u98 98),Z2471,Z2471⟩,(R (R Z3285 u48 48) u56 56)⟩,⟨⟨(R u77 Z765 77),(R Z4668 u48 48),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1546,Z6060,Z1546,Z1546⟩,⟨Z2689,(R (R Z7408 u18 18) u82 82),Z2689,Z2689⟩,Z3515⟩,⟨⟨Z1025,(R (R Z4887 u8 8) u48 48),Z1025,Z1025⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6494 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2886,(R Z7633 u98 98),Z2886,Z2886⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5014 u36 36) u48 48),Z1095,Z1095⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6616 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2933 121),(R Z7707 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4148,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1243,(R Z5404 u56 56),Z1243,Z1243⟩,⟨(R Z2220 u108 108),(R Z6861 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u77 Z648 77),Z4504,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1469 u21 21),(R Z5780 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2568,Z7078,Z2568,Z2568⟩,Z3308⟩,⟨⟨Z812,(R Z4755 u8 8),Z812,Z812⟩,⟨(R u91 Z1586 91),Z6158,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2738 101),Z7483,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z5120 u48 48),Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z6728,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2950 57),(R Z7760 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z381,Z4244,Z381,Z381⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5514 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2336 46),(R (R Z6932 u18 18) u82 82),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3197⟩,⟨⟨(R u77 (R u74 Z702 74) 77),(R Z4568 u36 36),(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1510,(R (R Z5848 u48 48) u56 56),Z1510,Z1510⟩,⟨Z2626,(R Z7118 u98 98),Z2626,Z2626⟩,Z3351⟩,⟨⟨Z829,(R (R Z4795 u8 8) u56 56),Z829,Z829⟩,⟨Z1627,(R (R Z6358 u18 18) u82 82),Z1627,Z1627⟩,⟨Z2795,(R (R Z7520 u18 18) u82 82),Z2795,Z2795⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3980 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1184,(R Z5155 u36 36),Z1184,Z1184⟩,⟨(R u101 Z1996 101),(R Z6785 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2982 121),(R Z7811 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4308,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1384 91),(R (R Z5665 u36 36) u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z6973,Z2414,Z2414⟩,Z3245⟩,⟨⟨(R u77 Z751 77),(R Z4636 u56 56),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1534,(R Z5999 u104 104),Z1534,Z1534⟩,⟨Z2675,(R Z7149 u104 104),Z2675,Z2675⟩,Z3437⟩,⟨⟨Z985,(R Z4858 u8 8),Z985,Z985⟩,⟨Z1652,(R (R Z6389 u18 18) u82 82),Z1652,Z1652⟩,⟨(R Z2831 u56 56),(R (R (R Z7542 u18 18) u82 82) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3699⟩⟩,⟨⟨⟨Z191,(R Z4040 u8 8),Z191,Z191⟩,⟨(R (R Z1226 u8 8) u56 56),Z5316,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),(R Z6829 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3096⟩,⟨⟨(R Z560 u73 73),Z4412,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u27 Z1401 27),(R Z5736 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7006,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3291⟩,⟨⟨Z775,Z4684,Z775,Z775⟩,⟨Z1550,Z6066,Z1550,Z1550⟩,⟨Z2693,Z7431,Z2693,Z2693⟩,Z3542⟩,⟨⟨Z1035,(R (R Z4898 u8 8) u56 56),Z1035,Z1035⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6534 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2892,(R Z7648 u98 98),Z2892,Z2892⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5040 u48 48),Z1115,Z1115⟩,⟨(R u37 Z1881 37),Z6695,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2938 121),(R Z7711 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4164 u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1248,(R Z5421 u36 36),Z1248,Z1248⟩,⟨(R u44 Z2233 44),Z6878,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3160⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4520,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u85 (R u77 Z1481 77) 85),(R Z5789 u48 48),(R u85 (R u77 Z1481 77) 85),(R u85 (R u77 Z1481 77) 85)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7084 u18 18) u82 82),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3312⟩,⟨⟨Z817,(R (R Z4761 u8 8) u48 48),Z817,Z817⟩,⟨(R u91 Z1597 91),(R (R Z6294 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2753,(R (R (R Z7504 u18 18) u82 82) u104 104),Z2753,Z2753⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1157,(R Z5134 u56 56),Z1157,Z1157⟩,⟨Z1958,(R (R Z6734 u18 18) u82 82),Z1958,Z1958⟩,⟨(R u57 Z2954 57),(R Z7766 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z387,Z4264,Z387,Z387⟩,⟨(R (R Z1331 u10 10) u18 18),Z5529,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),Z6941,(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,Z3206⟩,⟨⟨(R u74 Z709 74),(R Z4584 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1516,(R Z5857 u56 56),Z1516,Z1516⟩,⟨Z2641,Z7124,Z2641,Z2641⟩,Z3372⟩,⟨⟨(R u27 Z941 27),(R (R Z4819 u8 8) u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1636,(R (R (R Z6364 u18 18) u82 82) u98 98),Z1636,Z1636⟩,⟨Z2801,(R (R (R Z7526 u18 18) u82 82) u98 98),Z2801,Z2801⟩,Z3645⟩⟩,⟨⟨⟨Z172,(R Z4004 u8 8),Z172,Z172⟩,⟨(R u85 Z1189 85),(R Z5179 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2000 101),(R (R Z6794 u18 18) u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7843,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z4344 u48 48),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u91 Z1389 91),(R Z5690 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,Z6983,Z2421,Z2421⟩,Z3260⟩,⟨⟨Z755,(R Z4652 u48 48),Z755,Z755⟩,⟨Z1538,Z6042,Z1538,Z1538⟩,⟨Z2680,Z7170,Z2680,Z2680⟩,Z3465⟩,⟨⟨Z999,(R (R (R Z4864 u8 8) u36 36) u56 56),Z999,Z999⟩,⟨Z1656,(R (R Z6393 u18 18) u82 82),Z1656,Z1656⟩,⟨Z2841,(R (R Z7557 u18 18) u82 82),Z2841,Z2841⟩,Z3745⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4060,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1230,Z5341,Z1230,Z1230⟩,⟨(R u46 Z2122 46),(R Z6843 u98 98),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u44 Z583 44),(R Z4444 u48 48),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),(R Z5749 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),(R Z7012 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3295⟩,⟨⟨Z783,Z4700,Z783,Z783⟩,⟨(R u27 Z1554 27),Z6090,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2697,(R Z7444 u98 98),Z2697,Z2697⟩,Z3563⟩,⟨⟨(R Z1039 u82 82),(R Z4902 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1787 u36 36),(R (R Z6540 u98 98) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2900,Z7658,Z2900,Z2900⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1077 85),Z4979,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1815,(R Z6558 u98 98),Z1815,Z1815⟩,⟨(R Z2910 u104 104),(R Z7693 u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z272 u38 38),Z4104,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R (R Z5375 u36 36) u48 48),Z1235,Z1235⟩,⟨(R u44 Z2172 44),Z6851,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z3116 57)⟩,⟨⟨Z596,Z4464,Z596,Z596⟩,⟨(R u91 Z1426 91),(R (R Z5761 u36 36) u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2553,Z7033,Z2553,Z2553⟩,Z3300⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4720 u56 56),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1566 27),(R (R Z6116 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2706 37),(R Z7451 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1130 85),(R Z5066 u48 48),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1891 101),Z6716,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2943 121),(R Z7739 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,Z4188,Z334,Z334⟩,⟨Z1253,(R Z5467 u36 36),Z1253,Z1253⟩,⟨Z2276,(R Z6891 u98 98),Z2276,Z2276⟩,(R u46 Z3175 46)⟩,⟨⟨(R u46 Z686 46),(R Z4540 u56 56),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1500,(R Z5812 u56 56),Z1500,Z1500⟩,⟨Z2597,(R (R Z7091 u18 18) u82 82),Z2597,Z2597⟩,Z3317⟩,⟨⟨Z822,(R (R Z4777 u8 8) u48 48),Z822,Z822⟩,⟨Z1617,(R Z6310 u98 98),Z1617,Z1617⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7511 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1176 85),Z5140,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1969 37),Z6743,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2975 121),Z7788,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z401 u104 104),Z4284,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u27 Z1377 27),(R Z5601 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2398,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2398,Z2398⟩,Z3211⟩,⟨⟨Z732,(R Z4608 u56 56),Z732,Z732⟩,⟨Z1527,(R Z5871 u56 56),Z1527,Z1527⟩,⟨Z2649,(R Z7133 u98 98),Z2649,Z2649⟩,Z3380⟩,⟨⟨(R u91 Z970 91),(R Z4851 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,(R (R (R Z6372 u18 18) u82 82) u104 104),Z1644,Z1644⟩,⟨Z2806,(R (R (R Z7531 u18 18) u82 82) u104 104),Z2806,Z2806⟩,Z3666⟩⟩,⟨⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨Z1201,Z5196,Z1201,Z1201⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R Z6801 u18 18) u82 82),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4368,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,(R (R Z5710 u36 36) u48 48),Z1394,Z1394⟩,⟨Z2430,(R Z6996 u98 98),Z2430,Z2430⟩,Z3268⟩,⟨⟨(R u77 Z761 77),(R Z4664 u48 48),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1543,(R (R Z6048 u18 18) u82 82),Z1543,Z1543⟩,⟨Z2686,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2686,Z2686⟩,Z3508⟩,⟨⟨(R Z1013 u18 18),(R (R Z4884 u8 8) u48 48),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6400 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2856,(R (R Z7563 u18 18) u82 82),Z2856,Z2856⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4999,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6590,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7697 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4120,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1239,(R Z5379 u36 36),Z1239,Z1239⟩,⟨Z2214,(R Z6858 u104 104),Z2214,Z2214⟩,(R u121 Z3132 121)⟩,⟨⟨Z608,(R Z4488 u48 48),Z608,Z608⟩,⟨(R u91 Z1430 91),(R Z5774 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2564 u18 18),Z7073,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3305⟩,⟨⟨Z808,(R (R Z4747 u8 8) u56 56),Z808,Z808⟩,⟨(R u91 Z1580 91),(R Z6138 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2722 u21 21),(R Z7464 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3577⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z1137,(R Z5084 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1896 101),(R Z6723 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2947 57),(R (R Z7745 u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4228 u48 48),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5490 u48 48) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z6897,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,Z3188⟩,⟨⟨(R u77 (R u74 Z698 74) 77),(R Z4556 u36 36),(R u77 (R u74 Z698 74) 77),(R u77 (R u74 Z698 74) 77)⟩,⟨Z1506,(R (R Z5839 u48 48) u56 56),Z1506,Z1506⟩,⟨Z2613,(R Z7108 u98 98),Z2613,Z2613⟩,Z3337⟩,⟨⟨Z826,(R (R Z4789 u8 8) u36 36),Z826,Z826⟩,⟨Z1622,Z6340,Z1622,Z1622⟩,⟨Z2790,(R (R Z7517 u18 18) u82 82),Z2790,Z2790⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3946 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5151 u36 36),Z1181,Z1181⟩,⟨(R u37 Z1973 37),(R (R Z6779 u18 18) u82 82),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2979 121),Z7795,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4299 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1381 91),(R Z5648 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2406 u48 48),(R (R Z6957 u18 18) u82 82),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3234⟩,⟨⟨(R Z745 u13 13),(R Z4621 u48 48),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1531,Z5986,Z1531,Z1531⟩,⟨(R (R Z2670 u36 36) u56 56),Z7140,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3386⟩,⟨⟨(R u91 Z979 91),(R (R Z4855 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,(R (R Z6384 u18 18) u82 82),Z1649,Z1649⟩,⟨(R Z2827 u56 56),(R (R Z7537 u18 18) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3692⟩⟩,⟨⟨⟨Z188,(R (R Z4033 u8 8) u56 56),Z188,Z188⟩,⟨Z1212,Z5253,Z1212,Z1212⟩,⟨(R u57 Z2076 57),(R (R Z6805 u18 18) u82 82),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3074⟩,⟨⟨(R u91 Z548 91),Z4400,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5730,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7000 u98 98),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u77 Z766 77),(R Z4672 u48 48),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1547,(R Z6061 u98 98),Z1547,Z1547⟩,⟨Z2690,(R (R Z7409 u18 18) u82 82),Z2690,Z2690⟩,Z3538⟩,⟨⟨Z1032,(R (R Z4888 u8 8) u48 48),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6496 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2887,(R Z7643 u98 98),Z2887,Z2887⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,(R Z5022 u48 48),Z1109,Z1109⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6618 u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2934 121),(R Z7708 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4152 u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1244,(R Z5408 u56 56),Z1244,Z1244⟩,⟨(R Z2221 u108 108),Z6874,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z660 77),Z4508,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R Z1473 u13 13) u21 21),(R (R Z5783 u36 36) u56 56),(R (R Z1473 u13 13) u21 21),(R (R Z1473 u13 13) u21 21)⟩,⟨Z2578,Z7079,Z2578,Z2578⟩,Z3309⟩,⟨⟨Z813,(R Z4756 u8 8),Z813,Z813⟩,⟨(R u91 Z1591 91),Z6160,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),(R (R Z7501 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R Z5128 u36 36),Z1154,Z1154⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6729,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2951 57),(R Z7761 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z382,Z4248,Z382,Z382⟩,⟨Z1307,(R Z5525 u48 48),Z1307,Z1307⟩,⟨(R u46 Z2339 46),(R Z6936 u98 98),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3199⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R Z4572 u36 36),(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1511,(R (R Z5849 u48 48) u56 56),Z1511,Z1511⟩,⟨Z2627,Z7119,Z2627,Z2627⟩,Z3352⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4797 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1628,(R (R Z6360 u18 18) u82 82),Z1628,Z1628⟩,⟨Z2797,(R (R Z7521 u18 18) u82 82),Z2797,Z2797⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3988 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1186 85),(R Z5156 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1997 101),Z6788,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2999,(R Z7812 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z501 74),Z4312,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1385 91),(R Z5676 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R Z6974 u104 104),Z2415,Z2415⟩,Z3246⟩,⟨⟨(R u77 Z752 77),Z4640,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1535,(R Z6000 u104 104),Z1535,Z1535⟩,⟨Z2676,Z7164,Z2676,Z2676⟩,Z3456⟩,⟨⟨Z989,(R (R (R Z4861 u8 8) u36 36) u48 48),Z989,Z989⟩,⟨Z1653,(R (R Z6390 u18 18) u82 82),Z1653,Z1653⟩,⟨Z2834,(R (R (R Z7543 u18 18) u82 82) u104 104),Z2834,Z2834⟩,Z3727⟩⟩,⟨⟨⟨Z192,(R Z4044 u8 8),Z192,Z192⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5320 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2117,(R Z6831 u104 104),Z2117,Z2117⟩,(R Z3099 u108 108)⟩,⟨⟨Z565,Z4416,Z565,Z565⟩,⟨(R u27 Z1402 27),(R Z5739 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z7007,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3292⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨Z1551,Z6068,Z1551,Z1551⟩,⟨Z2694,(R Z7434 u98 98),Z2694,Z2694⟩,Z3546⟩,⟨⟨(R Z1036 u82 82),(R (R Z4899 u8 8) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6535 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2894,(R Z7649 u98 98),Z2894,Z2894⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3833,(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨(R u85 Z1123 85),(R Z5043 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1885 37),Z6696,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2939 121),(R (R Z7733 u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4172,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1249,(R Z5424 u48 48),Z1249,Z1249⟩,⟨(R u44 Z2239 44),Z6881,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4524,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u85 Z1482 85),(R (R Z5798 u48 48) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R (R Z7085 u18 18) u82 82) u98 98),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3313⟩,⟨⟨Z818,(R Z4762 u8 8),Z818,Z818⟩,⟨(R u91 Z1598 91),(R (R Z6295 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2758,(R (R Z7507 u18 18) u82 82),Z2758,Z2758⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,Z5135,Z1158,Z1158⟩,⟨(R u37 Z1959 37),Z6736,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2955 57),(R Z7771 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z390,Z4268,Z390,Z390⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z5535 u48 48),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R Z6947 u18 18) u82 82),(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,(R Z3207 u110 110)⟩,⟨⟨Z711,(R Z4588 u36 36),Z711,Z711⟩,⟨Z1518,(R Z5863 u56 56),Z1518,Z1518⟩,⟨Z2642,Z7125,Z2642,Z2642⟩,Z3373⟩,⟨⟨(R u27 Z945 27),(R Z4827 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,(R (R Z6366 u18 18) u82 82),Z1640,Z1640⟩,⟨Z2802,(R (R (R Z7527 u18 18) u82 82) u98 98),Z2802,Z2802⟩,Z3647⟩⟩,⟨⟨⟨Z174,(R Z4005 u8 8),Z174,Z174⟩,⟨(R u85 Z1190 85),(R Z5183 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6795 u18 18) u82 82),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4352,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u91 Z1390 91),(R Z5691 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2425,(R Z6984 u104 104),Z2425,Z2425⟩,Z3262⟩,⟨⟨Z757,(R Z4656 u48 48),Z757,Z757⟩,⟨Z1539,Z6044,Z1539,Z1539⟩,⟨Z2681,(R (R Z7399 u18 18) u82 82),Z2681,Z2681⟩,Z3470⟩,⟨⟨Z1007,(R (R Z4869 u8 8) u48 48),Z1007,Z1007⟩,⟨Z1657,(R (R Z6394 u18 18) u82 82),Z1657,Z1657⟩,⟨Z2850,(R (R Z7558 u18 18) u82 82),Z2850,Z2850⟩,Z3746⟩⟩,⟨⟨⟨Z247,Z4076,Z247,Z247⟩,⟨Z1231,Z5352,Z1231,Z1231⟩,⟨(R u46 (R u44 Z2128 44) 46),(R Z6845 u98 98),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u44 Z585 44),Z4448,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1422 91),Z5750,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),(R Z7013 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3296⟩,⟨⟨Z789,Z4704,Z789,Z789⟩,⟨(R u27 Z1559 27),Z6094,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2698,(R (R Z7445 u98 98) u104 104),Z2698,Z2698⟩,Z3564⟩,⟨⟨(R Z1041 u82 82),(R Z4903 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1788 u36 36),(R Z6550 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2903,(R Z7662 u104 104),Z2903,Z2903⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1079 85),(R Z4984 u48 48),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1817,(R Z6562 u98 98),Z1817,Z1817⟩,⟨(R Z2911 u104 104),(R Z7694 u98 98),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z285,(R Z4108 u56 56),Z285,Z285⟩,⟨Z1236,(R Z5376 u36 36),Z1236,Z1236⟩,⟨(R u44 Z2175 44),Z6852,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u74 Z602 74),Z4472,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1427 91),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2558,(R (R Z7068 u18 18) u82 82),Z2558,Z2558⟩,Z3302⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4724,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1570 27),Z6126,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2708 37),(R Z7453 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1131 85),Z5076,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1892 101),(R (R Z6717 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2944 121),(R Z7740 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4192,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5468 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6892,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u46 Z687 46),Z4544,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1501,(R Z5813 u56 56),Z1501,Z1501⟩,⟨Z2600,(R (R Z7092 u18 18) u82 82),Z2600,Z2600⟩,Z3322⟩,⟨⟨Z823,(R Z4786 u8 8),Z823,Z823⟩,⟨Z1618,Z6314,Z1618,Z1618⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7512 u18 18) u82 82) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3890,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1177 85),(R Z5144 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1970 37),Z6744,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2976 121),Z7789,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4288 u48 48),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1378 91),(R Z5633 u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,(R (R Z6954 u18 18) u82 82),Z2401,Z2401⟩,Z3214⟩,⟨⟨Z733,Z4612,Z733,Z733⟩,⟨Z1528,Z5942,Z1528,Z1528⟩,⟨Z2651,(R Z7134 u98 98),Z2651,Z2651⟩,Z3382⟩,⟨⟨(R u91 Z971 91),(R (R Z4852 u8 8) u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R (R Z6381 u18 18) u82 82),Z1646,Z1646⟩,⟨Z2817,(R (R Z7534 u18 18) u82 82),Z2817,Z2817⟩,Z3689⟩⟩,⟨⟨⟨Z185,(R (R Z4024 u8 8) u48 48),Z185,Z185⟩,⟨Z1202,(R Z5228 u48 48),Z1202,Z1202⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z6802 u18 18) u82 82),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,Z3052⟩,⟨⟨(R u27 Z522 27),Z4372,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R Z5711 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,(R Z6997 u98 98),Z2432,Z2432⟩,Z3271⟩,⟨⟨(R u77 Z763 77),(R Z4665 u48 48),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1544,Z6056,Z1544,Z1544⟩,⟨Z2687,(R (R Z7406 u18 18) u82 82),Z2687,Z2687⟩,Z3509⟩,⟨⟨Z1021,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6456 u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2857,(R (R Z7564 u18 18) u82 82),Z2857,Z2857⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5005 u48 48),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6592,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2931 121),Z7700,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4128,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1241,(R Z5386 u56 56),Z1241,Z1241⟩,⟨(R Z2217 u108 108),(R Z6859 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z616 u108 108),Z4496,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1446,(R (R Z5775 u36 36) u56 56),Z1446,Z1446⟩,⟨(R Z2565 u18 18),(R Z7074 u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3306⟩,⟨⟨Z809,(R Z4751 u8 8),Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z6140 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),(R Z7465 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R Z5092 u36 36),Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z6726,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2948 57),(R (R Z7746 u98 98) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4236,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5492 u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6898,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,Z3193⟩,⟨⟨(R u77 Z699 77),(R Z4560 u36 36),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1507,(R Z5841 u48 48),Z1507,Z1507⟩,⟨Z2616,Z7109,Z2616,Z2616⟩,Z3339⟩,⟨⟨Z827,(R (R Z4792 u8 8) u48 48),Z827,Z827⟩,⟨Z1623,(R (R Z6354 u18 18) u82 82),Z1623,Z1623⟩,⟨Z2792,(R (R Z7518 u18 18) u82 82),Z2792,Z2792⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3958 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,(R (R Z5153 u36 36) u56 56),Z1182,Z1182⟩,⟨(R u37 Z1974 37),Z6782,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2980 121),(R Z7809 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4300 u56 56),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1382 91),(R Z5656 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2407 u48 48),(R (R Z6958 u18 18) u82 82),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3239⟩,⟨⟨(R Z747 u13 13),(R Z4624 u48 48),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1532,(R Z5992 u98 98),Z1532,Z1532⟩,⟨(R (R Z2673 u36 36) u56 56),Z7142,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3388⟩,⟨⟨(R u91 Z980 91),(R Z4856 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,(R (R Z6386 u18 18) u82 82),Z1650,Z1650⟩,⟨(R Z2829 u56 56),(R (R Z7538 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨Z189,(R (R Z4035 u8 8) u56 56),Z189,Z189⟩,⟨(R (R Z1224 u8 8) u56 56),Z5255,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2086,(R Z6819 u98 98),Z2086,Z2086⟩,Z3089⟩,⟨⟨(R u91 Z555 91),Z4404,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),(R (R Z5734 u48 48) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R Z7001 u104 104),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨Z768,Z4676,Z768,Z768⟩,⟨Z1548,(R Z6062 u98 98),Z1548,Z1548⟩,⟨Z2691,(R (R Z7410 u18 18) u82 82),Z2691,Z2691⟩,Z3539⟩,⟨⟨Z1033,(R (R Z4890 u8 8) u56 56),Z1033,Z1033⟩,⟨Z1732,Z6524,Z1732,Z1732⟩,⟨Z2889,(R (R Z7644 u98 98) u104 104),Z2889,Z2889⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,(R Z5029 u48 48),Z1110,Z1110⟩,⟨(R u37 Z1879 37),(R Z6620 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2936 121),(R Z7709 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,⟨Z1245,(R Z5412 u56 56),Z1245,Z1245⟩,⟨(R u44 Z2226 44),Z6875,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3155⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4512,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u85 Z1475 85),(R (R Z5784 u36 36) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2588 u98 98),Z7080,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3310⟩,⟨⟨Z815,(R Z4757 u8 8),Z815,Z815⟩,⟨(R u91 Z1592 91),Z6164,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7502 u18 18) u82 82) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,Z5130,Z1155,Z1155⟩,⟨(R u101 Z1941 101),Z6730,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2952 57),(R Z7764 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z384,Z4252,Z384,Z384⟩,⟨(R Z1329 u18 18),Z5526,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u46 Z2348 46),Z6937,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3202⟩,⟨⟨(R u77 Z705 77),(R (R Z4576 u36 36) u56 56),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1513,(R Z5850 u48 48),Z1513,Z1513⟩,⟨Z2630,(R Z7120 u104 104),Z2630,Z2630⟩,Z3353⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4802 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1629,(R (R (R Z6361 u18 18) u82 82) u98 98),Z1629,Z1629⟩,⟨Z2799,(R (R (R Z7522 u18 18) u82 82) u98 98),Z2799,Z2799⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3992 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1187 85),(R Z5165 u48 48),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1998 101),Z6790,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7813 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4328,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1387 91),(R Z5680 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2416,Z6977,Z2416,Z2416⟩,Z3258⟩,⟨⟨(R u77 Z753 77),Z4644,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1536,Z6018,Z1536,Z1536⟩,⟨Z2678,Z7165,Z2678,Z2678⟩,Z3462⟩,⟨⟨Z995,(R (R Z4862 u8 8) u36 36),Z995,Z995⟩,⟨Z1654,(R (R Z6391 u18 18) u82 82),Z1654,Z1654⟩,⟨Z2837,(R (R (R Z7544 u18 18) u82 82) u104 104),Z2837,Z2837⟩,Z3742⟩⟩,⟨⟨⟨Z193,(R Z4048 u8 8),Z193,Z193⟩,⟨Z1228,Z5328,Z1228,Z1228⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6837,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,Z3100⟩,⟨⟨(R u44 Z572 44),Z4428,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1403 27),(R Z5747 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2490 57),Z7008,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3293⟩,⟨⟨Z778,Z4692,Z778,Z778⟩,⟨Z1552,(R Z6072 u104 104),Z1552,Z1552⟩,⟨Z2695,Z7435,Z2695,Z2695⟩,Z3550⟩,⟨⟨(R Z1037 u82 82),(R (R Z4900 u8 8) u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1765,(R Z6536 u98 98),Z1765,Z1765⟩,⟨Z2896,(R Z7650 u98 98),Z2896,Z2896⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨(R u85 Z1124 85),(R Z5051 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6702,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7736 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4176 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1250,(R Z5436 u48 48),Z1250,Z1250⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),Z6883,(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z4528 u48 48),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u77 Z1483 77),(R Z5799 u48 48),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7086 u18 18) u82 82),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3314⟩,⟨⟨Z819,(R Z4765 u8 8),Z819,Z819⟩,⟨Z1606,(R (R Z6296 u18 18) u82 82),Z1606,Z1606⟩,⟨Z2760,(R (R Z7508 u18 18) u82 82),Z2760,Z2760⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u21 21),Z5136,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1960 37),Z6737,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2956 57),(R Z7773 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z391,Z4272,Z391,Z391⟩,⟨(R u74 Z1345 74),(R Z5591 u48 48),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R Z6948 u18 18) u82 82),(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u74 Z714 74),(R Z4596 u48 48),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1519,(R Z5864 u56 56),Z1519,Z1519⟩,⟨Z2644,(R Z7128 u98 98),Z2644,Z2644⟩,Z3375⟩,⟨⟨(R u27 Z954 27),(R (R Z4831 u8 8) u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,(R (R (R Z6369 u18 18) u82 82) u104 104),Z1641,Z1641⟩,⟨Z2803,(R (R (R Z7528 u18 18) u82 82) u98 98),Z2803,Z2803⟩,Z3651⟩⟩,⟨⟨⟨Z176,(R Z4008 u8 8),Z176,Z176⟩,⟨Z1193,(R Z5187 u56 56),Z1193,Z1193⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R Z6796 u18 18) u82 82) u98 98),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R Z4356 u56 56),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u91 Z1391 91),Z5699,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z6988,Z2427,Z2427⟩,Z3263⟩,⟨⟨Z758,(R (R Z4657 u48 48) u56 56),Z758,Z758⟩,⟨Z1540,(R (R Z6045 u18 18) u82 82),Z1540,Z1540⟩,⟨Z2683,(R (R Z7400 u18 18) u82 82),Z2683,Z2683⟩,Z3472⟩,⟨⟨Z1008,(R (R Z4872 u8 8) u56 56),Z1008,Z1008⟩,⟨Z1658,(R (R Z6395 u18 18) u82 82),Z1658,Z1658⟩,⟨Z2853,(R (R Z7559 u18 18) u82 82),Z2853,Z2853⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4080,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1232,(R Z5356 u48 48),Z1232,Z1232⟩,⟨(R u46 (R u44 Z2129 44) 46),(R Z6846 u98 98),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,Z3105⟩,⟨⟨(R Z586 u10 10),Z4452,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1423 91),(R (R Z5754 u36 36) u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),(R Z7014 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3297⟩,⟨⟨(R Z798 u8 8),Z4708,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z6110,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2699,(R Z7448 u98 98),Z2699,Z2699⟩,Z3566⟩,⟨⟨(R u85 Z1069 85),Z4910,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1799,(R Z6552 u98 98),Z1799,Z1799⟩,⟨(R Z2906 u104 104),(R Z7664 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4992 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1854,(R Z6564 u98 98),Z1854,Z1854⟩,⟨(R u57 Z2916 57),(R Z7695 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z287,Z4112,Z287,Z287⟩,⟨Z1237,(R Z5377 u36 36),Z1237,Z1237⟩,⟨Z2188,Z6853,Z2188,Z2188⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z603 74),(R Z4476 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1428 91),(R (R Z5771 u36 36) u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2562,Z7071,Z2562,Z2562⟩,Z3303⟩,⟨⟨Z804,Z4728,Z804,Z804⟩,⟨(R u27 Z1571 27),Z6128,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2712 37),Z7458,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3858,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1135,Z5077,Z1135,Z1135⟩,⟨(R u101 Z1894 101),Z6720,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2945 121),(R (R Z7743 u98 98) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4212,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5470 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6893 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3180⟩,⟨⟨(R u46 Z691 46),Z4548,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1502,(R (R Z5819 u48 48) u56 56),Z1502,Z1502⟩,⟨Z2604,(R (R Z7093 u18 18) u82 82),Z2604,Z2604⟩,Z3326⟩,⟨⟨Z824,(R Z4787 u8 8),Z824,Z824⟩,⟨Z1620,Z6330,Z1620,Z1620⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7513 u18 18) u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3891,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1178 85),Z5145,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1971 37),Z6745,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2977 121),Z7791,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4292,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1379 91),(R Z5635 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2403 u48 48),(R (R Z6955 u18 18) u82 82),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3219⟩,⟨⟨Z734,Z4616,Z734,Z734⟩,⟨Z1529,Z5956,Z1529,Z1529⟩,⟨Z2656,(R Z7135 u98 98),Z2656,Z2656⟩,Z3384⟩,⟨⟨(R u91 Z973 91),(R Z4853 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,(R (R Z6382 u18 18) u82 82),Z1647,Z1647⟩,⟨Z2821,(R (R Z7535 u18 18) u82 82),Z2821,Z2821⟩,Z3690⟩⟩,⟨⟨⟨Z186,(R Z4028 u8 8),Z186,Z186⟩,⟨Z1203,(R Z5240 u48 48),Z1203,Z1203⟩,⟨(R u57 Z2067 57),(R (R Z6803 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u27 Z531 27),Z4380,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2434,(R Z6998 u98 98),Z2434,Z2434⟩,Z3277⟩,⟨⟨(R u77 Z764 77),(R Z4667 u48 48),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1545,Z6058,Z1545,Z1545⟩,⟨Z2688,(R (R Z7407 u18 18) u82 82),Z2688,Z2688⟩,Z3512⟩,⟨⟨Z1022,(R (R Z4886 u8 8) u48 48),Z1022,Z1022⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6493 u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2858,(R (R Z7566 u18 18) u82 82),Z2858,Z2858⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5010,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6614 u104 104),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z7703,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1242,(R (R Z5399 u48 48) u56 56),Z1242,Z1242⟩,⟨(R Z2219 u108 108),(R Z6860 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z647 77),(R Z4500 u56 56),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1447,(R Z5776 u36 36),Z1447,Z1447⟩,⟨(R Z2567 u18 18),Z7077,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3307⟩,⟨⟨Z811,(R Z4752 u8 8),Z811,Z811⟩,⟨(R u91 Z1585 91),Z6156,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7466 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u82 82),(R Z5111 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1899 101),Z6727,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2949 57),(R (R Z7747 u98 98) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z380,(R Z4240 u56 56),Z380,Z380⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5504 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6899,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3195⟩,⟨⟨(R u77 Z700 77),(R (R Z4564 u36 36) u48 48),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1509,(R (R Z5847 u48 48) u56 56),Z1509,Z1509⟩,⟨Z2618,Z7115,Z2618,Z2618⟩,Z3341⟩,⟨⟨Z828,(R Z4793 u8 8),Z828,Z828⟩,⟨Z1626,(R (R Z6356 u18 18) u82 82),Z1626,Z1626⟩,⟨Z2794,(R (R Z7519 u18 18) u82 82),Z2794,Z2794⟩,Z3637⟩⟩,⟨⟨⟨Z141,(R Z3976 u8 8),Z141,Z141⟩,⟨Z1183,(R Z5154 u36 36),Z1183,Z1183⟩,⟨(R u101 Z1995 101),(R Z6783 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2981 121),(R Z7810 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4304,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1383 91),(R Z5659 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,(R Z6972 u98 98),Z2411,Z2411⟩,Z3240⟩,⟨⟨Z749,Z4632,Z749,Z749⟩,⟨Z1533,(R Z5997 u104 104),Z1533,Z1533⟩,⟨Z2674,(R Z7148 u104 104),Z2674,Z2674⟩,Z3390⟩,⟨⟨(R u91 Z982 91),(R Z4857 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,(R (R Z6388 u18 18) u82 82),Z1651,Z1651⟩,⟨(R Z2830 u56 56),(R (R (R Z7541 u18 18) u82 82) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3696⟩⟩,⟨⟨⟨Z190,(R (R Z4036 u8 8) u56 56),Z190,Z190⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5296 u48 48),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z6826,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3091⟩,⟨⟨(R u91 Z557 91),(R Z4408 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),(R Z5735 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2485 u104 104) u110 110),Z7004,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨Z770,(R Z4680 u56 56),Z770,Z770⟩,⟨Z1549,(R Z6064 u98 98),Z1549,Z1549⟩,⟨Z2692,(R Z7424 u98 98),Z2692,Z2692⟩,Z3540⟩,⟨⟨Z1034,(R (R Z4894 u8 8) u56 56),Z1034,Z1034⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6533 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2890,(R Z7647 u98 98),Z2890,Z2890⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z5039 u48 48),Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R Z6624 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2937 121),(R Z7710 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4160,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1247,(R Z5413 u56 56),Z1247,Z1247⟩,⟨(R u44 Z2227 44),Z6876,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3158⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z4516 u36 36),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u77 Z1476 77),(R (R Z5785 u36 36) u56 56),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2589 u82 82),(R (R Z7083 u18 18) u82 82),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3311⟩,⟨⟨Z816,(R (R Z4758 u8 8) u36 36),Z816,Z816⟩,⟨(R u91 Z1596 91),(R (R Z6293 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7503 u18 18) u82 82),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1156,Z5132,Z1156,Z1156⟩,⟨(R (R (R Z1957 u98 98) u104 104) u110 110),Z6733,(R (R (R Z1957 u98 98) u104 104) u110 110),(R (R (R Z1957 u98 98) u104 104) u110 110)⟩,⟨(R u57 Z2953 57),(R Z7765 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z385,Z4256,Z385,Z385⟩,⟨(R Z1330 u10 10),Z5527,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),(R Z6938 u104 104),(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u74 Z708 74),(R Z4580 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1515,(R Z5853 u56 56),Z1515,Z1515⟩,⟨Z2639,Z7123,Z2639,Z2639⟩,Z3359⟩,⟨⟨Z936,(R (R Z4809 u8 8) u56 56),Z936,Z936⟩,⟨Z1634,(R (R (R Z6362 u18 18) u82 82) u98 98),Z1634,Z1634⟩,⟨Z2800,(R (R (R (R Z7523 u18 18) u82 82) u98 98) u104 104),Z2800,Z2800⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4000 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1188 85),(R Z5176 u48 48),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1999 101),Z6791,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7816 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R Z4332 u36 36),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u91 Z1388 91),(R Z5688 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R Z6982 u98 98),Z2418,Z2418⟩,Z3259⟩,⟨⟨(R u77 Z754 77),Z4648,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1537,Z6030,Z1537,Z1537⟩,⟨Z2679,Z7168,Z2679,Z2679⟩,Z3463⟩,⟨⟨Z996,(R (R Z4863 u8 8) u36 36),Z996,Z996⟩,⟨Z1655,(R (R Z6392 u18 18) u82 82),Z1655,Z1655⟩,⟨Z2839,(R (R (R Z7545 u18 18) u82 82) u104 104),Z2839,Z2839⟩,Z3743⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4052,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1229,(R Z5333 u48 48),Z1229,Z1229⟩,⟨(R u44 Z2119 44),(R (R Z6840 u98 98) u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u44 Z574 44),(R Z4432 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1404 27),(R Z5748 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R Z7011 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3294⟩,⟨⟨Z780,(R Z4696 u56 56),Z780,Z780⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨Z2696,Z7440,Z2696,Z2696⟩,Z3551⟩,⟨⟨(R Z1038 u82 82),(R Z4901 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1786 u36 36),(R (R Z6538 u98 98) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2898,Z7655,Z2898,Z2898⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1125 85),Z5061,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1889 101),Z6704,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2941 121),(R Z7737 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z326,Z4180,Z326,Z326⟩,⟨Z1251,(R Z5457 u48 48),Z1251,Z1251⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6887 u18 18) u82 82),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,Z3173⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u85 (R u77 Z1487 77) 85),(R Z5807 u56 56),(R u85 (R u77 Z1487 77) 85),(R u85 (R u77 Z1487 77) 85)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R (R Z7087 u18 18) u82 82) u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3315⟩,⟨⟨Z820,(R Z4766 u8 8),Z820,Z820⟩,⟨Z1608,Z6306,Z1608,Z1608⟩,⟨Z2762,(R (R Z7509 u18 18) u82 82),Z2762,Z2762⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u21 21),Z5137,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1961 37),(R Z6738 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2973 121),(R Z7774 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z393,(R Z4276 u36 36),Z393,Z393⟩,⟨(R u74 Z1352 74),(R Z5594 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2382,(R (R (R Z6949 u18 18) u82 82) u98 98),Z2382,Z2382⟩,(R Z3209 u110 110)⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨Z1524,(R Z5869 u56 56),Z1524,Z1524⟩,⟨Z2646,(R (R Z7129 u98 98) u104 104),Z2646,Z2646⟩,Z3376⟩,⟨⟨(R u91 Z964 91),(R Z4838 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1642,Z1642⟩,⟨Z2804,(R (R (R Z7529 u18 18) u82 82) u98 98),Z2804,Z2804⟩,Z3661⟩⟩,⟨⟨⟨Z182,(R (R Z4012 u8 8) u36 36),Z182,Z182⟩,⟨Z1194,(R Z5188 u56 56),Z1194,Z1194⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6797 u18 18) u82 82),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4360,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u91 Z1392 91),(R Z5703 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2428,(R Z6992 u98 98),Z2428,Z2428⟩,Z3264⟩,⟨⟨Z759,(R (R Z4659 u48 48) u56 56),Z759,Z759⟩,⟨Z1541,(R (R Z6046 u18 18) u82 82),Z1541,Z1541⟩,⟨Z2684,(R (R (R Z7401 u18 18) u82 82) u98 98),Z2684,Z2684⟩,Z3473⟩,⟨⟨Z1009,(R (R Z4879 u8 8) u56 56),Z1009,Z1009⟩,⟨Z1659,(R (R Z6396 u18 18) u82 82),Z1659,Z1659⟩,⟨Z2854,(R (R Z7561 u18 18) u82 82),Z2854,Z2854⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4084 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1233,Z5358,Z1233,Z1233⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6847 u98 98),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z592 74),(R Z4456 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1424 91),(R Z5755 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,(R Z7015 u104 104),Z2541,Z2541⟩,Z3298⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4712 u56 56),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1564 27),Z6112,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2700,(R Z7449 u98 98),Z2700,Z2700⟩,Z3568⟩,⟨⟨(R u85 Z1070 85),(R Z4914 u48 48),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1813,(R Z6554 u98 98),Z1813,Z1813⟩,⟨(R Z2908 u104 104),Z7680,(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30542 ok30542)
