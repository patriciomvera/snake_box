import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 120959567364166) (lf 57349)) (node (lf 15503581351) (lf 1026927928967725100) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744801) (lf 6862999530218191224862) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1112497970349654048) (lf 1892455) (lf 1892455))) (node (node (lf 1206988891270258692) (lf 3211553) (lf 8117306070738196004896) (lf 1206988891270258692)) (node (lf 1417357) (lf 1144031966183538774) (lf 1417357) (lf 1417357)) (node (lf 647239) (lf 7822257252446690033710) (lf 647239) (lf 647239)) (node (lf 1941613) (lf 1153057310131617900) (lf 1941613) (lf 1941613))) (node (node (lf 10404369013426501148690) (lf 3244369) (lf 891809488611885104) (lf 10404369013426501148690)) (node (lf 417827) (lf 1008908580776837178) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 131956697792612) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011597586608) (lf 8560280116893024223240) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 106113677910173) (lf 107214464483380) (lf 106113677910173) (lf 106113677910173)) (node (lf 16845856923) (lf 9297942723055982067736) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 806234502648332300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8523833403) (lf 8560181039900245147660) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597603) (lf 141304224555201) (lf 140752253354076) (lf 1597603)) (node (lf 89464347790445215167578120) (lf 109964250480692) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 21743960068) (lf 9298167906335885885470) (lf 21743960068) (lf 21743960068)) (node (lf 9076870068535266164902) (lf 90165322604580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316510998665) (lf 3457327) (lf 9445624766435030515744) (lf 97316510998665)) (node (lf 7449485359) (lf 138554572824700) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 9297996781644673400884) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823917) (lf 90169080578056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506840682651) (lf 3457381) (lf 999907975236288582) (lf 121506840682651)) (node (lf 974887) (lf 138551888052348) (lf 974887) (lf 974887)) (node (lf 68725987057749) (lf 9150621006130030886998) (lf 68725987057749) (lf 68725987057749)) (node (lf 1859763) (lf 90169349013516) (lf 1859763) (lf 1859763))) (node (node (lf 123708011454617) (lf 878296495538143256) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953428125) (lf 7896161310237346398232) (lf 12953428125) (lf 12953428125)) (node (lf 6510321697) (lf 1044933529236733964) (lf 6510321697) (lf 6510321697)) (node (lf 14020102025499227619436) (lf 8707863078881247084556) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 188423) (lf 3326211) (lf 8191093043734633545754) (lf 188423)) (node (lf 101716705222793) (lf 109964250579008) (lf 101716705222793) (lf 101716705222793)) (node (lf 15570903238) (lf 8412724196293774934056) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915977) (lf 108859637760070) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080579607) (lf 3522871) (lf 9445795903220870905888) (lf 2080579607)) (node (lf 35737416605737) (lf 131951865495580) (lf 35737416605737) (lf 35737416605737)) (node (lf 16376307922) (lf 1008916280579457088) (lf 16376307922) (lf 16376307922)) (node (lf 69826438291503) (lf 9445426594857286320136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6375596059) (lf 3342703) (lf 9445795924111591833670) (lf 6375596059)) (node (lf 2023575) (lf 1144037460319125600) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 630578718045208584) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114389) (lf 8559982881516640485388) (lf 16712114389) (lf 16712114389))) (node (node (lf 29140078370853) (lf 954870333855924252) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 6641611578635998052380) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 16577331248) (lf 140752589652128) (lf 140752589652128)) (node (lf 139104664527069) (lf 127553684439066) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110511187370117) (lf 3244303) (lf 1062934181703188506) (lf 110511187370117)) (node (lf 128655344124076) (lf 136352865214584) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925327) (lf 131954818514988) (lf 1925327) (lf 1925327)) (node (lf 9150666052578913616040) (lf 130853897093200) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2214797321) (lf 3293509) (lf 1071946878650286116) (lf 2214797321)) (node (lf 106114751766673) (lf 1008898685172187176) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510272597) (lf 9372081002112122585152) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762097385646) (lf 8117360100739585015816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 999903581552459926) (lf 3391869) (lf 8707863122861712195676) (lf 999903581552459926)) (node (lf 16711622837) (lf 7822122132363240767512) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 990890333439754248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023639) (lf 8117306059743079727116) (lf 2023639) (lf 2023639))) (node (node (lf 125906229502117) (lf 878296496611885096) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 8486466129995403804700) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 15972810803) (lf 7852630117) (lf 7852630117)) (node (lf 140203773386943) (lf 11006509092) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286727) (lf 141304359002337) (lf 130855172161606) (lf 286727)) (node (lf 26940786663461) (lf 1144021519279570988) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953460897) (lf 7822257243650597011486) (lf 12953460897) (lf 12953460897)) (node (lf 108203214782563847118798886) (lf 990879885126164512) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3375401) (lf 8781388857392947822624) (lf 112711552868493)) (node (lf 97318390243469) (lf 1117015865977405536) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 9150422825756193669166) (lf 14966972615) (lf 14966972615)) (node (lf 68726792429613) (lf 6051162634893771505672) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981871590655615122) (lf 3227993) (lf 990888681219424304) (lf 981871590655615122)) (node (lf 1466531) (lf 1008911879311720512) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 1117019164847833190) (lf 14967070931) (lf 14967070931)) (node (lf 111830139851395718072385586) (lf 8560289124092278980616) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123705863954585) (lf 116561319952468) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953542829) (lf 900822190256504856) (lf 12953542829) (lf 12953542829)) (node (lf 6510338141) (lf 891811141905858572) (lf 6510338141) (lf 6510338141)) (node (lf 16980598971) (lf 990868890010124300) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 141303419248833) (lf 140752387571806) (lf 2483101701)) (node (lf 97318121824421) (lf 131954483036212) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468229559387799623) (lf 8264979106917989695528) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 57731273498665) (lf 1112510065246175268) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96766755176584) (lf 3309873) (lf 8191345248612301635616) (lf 96766755176584)) (node (lf 11879702695) (lf 1144052856904466556) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1080989266974900276) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 120955406614536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805813389) (lf 3457383) (lf 1153030364848586822) (lf 10805813389)) (node (lf 1564857) (lf 1026937272937513044) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 1135039062526099552) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389599349) (lf 120955675049996) (lf 8389599349) (lf 8389599349))) (node (node (lf 8265006124671624773784) (lf 954870333587488792) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16980025517) (lf 9150548914451132366872) (lf 16980025517) (lf 16980025517)) (node (lf 8657838161) (lf 1071933685114978316) (lf 8657838161) (lf 8657838161)) (node (lf 14020102025498824900700) (lf 8781695091172493295628) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 7305703371390492999706) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 1026927930309902400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127556839325832) (lf 1080990365681238056) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388457) (lf 999907980940656710) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671562903) (lf 3506491) (lf 8191147092427720228900) (lf 10671562903)) (node (lf 1369129474381414440) (lf 756691608480841758) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376054867) (lf 1144024269400817728) (lf 6376054867) (lf 6376054867)) (node (lf 13503584176538181550126) (lf 8560009900915381501960) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88521357615255) (lf 3424627) (lf 1071977664975962192) (lf 88521357615255)) (node (lf 3825639465) (lf 1117019161089736806) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 9127223304) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549813) (lf 6051252709085342334988) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 1116999920441557020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 6862999529118679597084) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 655411) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513900345131228) (lf 90170691190816) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 110512261177481) (lf 3375385) (lf 8560280126788628873242) (lf 110512261177481)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398220994) (lf 8412724198492798189612) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8255283307) (lf 140746079264848) (lf 8255283307) (lf 8255283307))) (node (node (lf 87971199107208) (lf 3227975) (lf 8707854084876131860516) (lf 87971199107208)) (node (lf 132504104607913) (lf 1116985076229275688) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510272537) (lf 131955624050772) (lf 6510272537) (lf 6510272537)) (node (lf 132507192107185) (lf 8117459179931387346952) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 53328528793629) (lf 3359103) (lf 8781695135152958406748) (lf 53328528793629)) (node (lf 12416524441) (lf 9150287705672744402968) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 1112516660436992008) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956283625) (lf 8781388846397831544844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412490009117514285188) (lf 109964250382376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862534705) (lf 1080987066340999196) (lf 70922862534705) (lf 70922862534705)) (node (lf 128108474425509) (lf 806234503587856410) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881518900173848766) (lf 129753378816036) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 15570108496) (lf 1204357)) (node (lf 31339370061861) (lf 954870335063883822) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695665) (lf 1080969474288910366) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 1044923082466983968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828892453732493) (lf 3522857) (lf 8117360113933724549152) (lf 918828892453732493)) (node (lf 130304007577741) (lf 131956697751652) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580942) (lf 1144024268192858158) (lf 184724396580942) (lf 184724396580942)) (node (lf 13429788191944845590572) (lf 8117197971152999383048) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1286173) (lf 3277149) (lf 8191345257408394657840) (lf 1286173)) (node (lf 1387172460663054386) (lf 1144019868133081152) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16846119067) (lf 1144050658216755320) (lf 16846119067) (lf 16846119067)) (node (lf 2007219) (lf 8707908112678497615880) (lf 2007219) (lf 2007219))) (node (node (lf 88521223381137) (lf 126456924602470) (lf 88521223381137) (lf 88521223381137)) (node (lf 12550840477) (lf 8486340027006813945880) (lf 12550840477) (lf 12550840477)) (node (lf 6510338129) (lf 135799081926668) (lf 6510338129) (lf 6510338129)) (node (lf 16846119099) (lf 1071933684510752780) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 303109) (lf 9482770506746634698944) (lf 130857722298476) (lf 303109)) (node (lf 128104984289447) (lf 878307492936286266) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023060679) (lf 9371810772940340330536) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760168) (lf 1153019921904435236) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1204243) (lf 3424565) (lf 9445723845626832846880) (lf 1204243)) (node (lf 131404458762415) (lf 1008889889079164952) (lf 131404458762415) (lf 131404458762415)) (node (lf 696403) (lf 8486457139288823463994) (lf 696403) (lf 696403)) (node (lf 9298240007368016167084) (lf 130851011411976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990879889489084556) (lf 3195245) (lf 8781641079862801956934) (lf 990879889489084556)) (node (lf 1564851) (lf 1008923973939626070) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 9372081019704308629600) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566565) (lf 130851279847436) (lf 8389566565) (lf 8389566565))) (node (node (lf 1335331) (lf 131954482806808) (lf 1335331) (lf 1335331)) (node (lf 1135012671697354924) (lf 9298167903037351002136) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 141302345490653) (lf 12013748250) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980599021) (lf 9445804899425009385484) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 8560081968405024210970) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 1135014321366990912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876635) (lf 9372080988917983051816) (lf 876635) (lf 876635)) (node (lf 136905372803273) (lf 1153030368271532102) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429642899) (lf 3408193) (lf 8191246171619522560036) (lf 14429642899)) (node (lf 132503030849709) (lf 1008893187614048286) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 9298167925027583557696) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203907735759) (lf 6493992579054663139336) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 122608365609119) (lf 3375481) (lf 1071978764487606352) (lf 122608365609119)) (node (lf 4362543129) (lf 1135043455203901560) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034719) (lf 720650710592782344) (lf 53332690034719) (lf 53332690034719)) (node (lf 9298276040562678857908) (lf 8191075021639542636556) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88255274414894044026257412) (lf 878307491057238046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 8486313007608072929308) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 14764703795) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 120957017227296) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 8781650062872800903194) (lf 7379454313395251101828)) (node (lf 1351139265060642852) (lf 1117009268907638868) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 129757137707148) (lf 9150611975841031946284) (lf 129757137707148) (lf 129757137707148)) (node (lf 15906726115) (lf 1062970470351863900) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165808427144) (lf 3162443) (lf 8707863092075386617892) (lf 101165808427144)) (node (lf 8855301943827497320616) (lf 131952939237420) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120868889) (lf 1035945575461994582) (lf 8120868889) (lf 8120868889)) (node (lf 141303419347177) (lf 9445624753240890982408) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 53328528777241) (lf 3539327) (lf 9445777922907221852254) (lf 53328528777241)) (node (lf 1531963) (lf 6641539518842936737816) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 9395658764) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153058410315284664) (lf 8117360102938608271372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1368103) (lf 131954482937896) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705568800) (lf 9150611967044938924060) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134705812644005) (lf 990890334647713818) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841377) (lf 11811815472) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335431) (lf 141304224751841) (lf 122060555403356) (lf 1335431)) (node (lf 57727112224777) (lf 131954482987054) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 8265105202209998159902) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 1153009474127978528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 148439304617990) (lf 3457325) (lf 8781442900588476366880) (lf 148439304617990)) (node (lf 15906218125) (lf 131956831969382) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 7822257255745224917044) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057873069) (lf 8781280757807751200776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 51129505521677) (lf 3318163) (lf 8560289146082511536176) (lf 51129505521677)) (node (lf 1098979476296319140) (lf 125357748519012) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555816989) (lf 1080987070099095636) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056419) (lf 9445795890026731372552) (lf 2056419) (lf 2056419))) (node (node (lf 123705863938193) (lf 139651064135806) (lf 123705863938193) (lf 123705863938193)) (node (lf 16980074653) (lf 1008916277895102488) (lf 16980074653) (lf 16980074653)) (node (lf 53332689952801) (lf 1112510063635562508) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889558109) (lf 8707854071681992327180) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 90169349832837) (lf 3195139) (lf 6493992588950267789338) (lf 90169349832837)) (node (lf 128104984289445) (lf 1035935129162006586) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 1035937876733116456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 1112511165563125808) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161240211) (lf 3359031) (lf 9445732852826087604256) (lf 14161240211)) (node (lf 1450033) (lf 864776900026302492) (lf 1450033) (lf 1450033)) (node (lf 7852499029) (lf 9150593969139103825978) (lf 7852499029) (lf 7852499029)) (node (lf 9298240007367613317292) (lf 8117261021547782684680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214846487) (lf 3162479) (lf 8781650087062056714310) (lf 2214846487)) (node (lf 1564823) (lf 1035951069262037088) (lf 1564823) (lf 1564823)) (node (lf 123709890928845) (lf 1135043461646352504) (lf 123709890928845) (lf 123709890928845)) (node (lf 7852564533) (lf 7305604284502109274124) (lf 7852564533) (lf 7852564533))) (node (node (lf 1368227) (lf 878288799225069596) (lf 1368227) (lf 1368227)) (node (lf 1135012671294636188) (lf 8264852999531353325596) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 140752589668572) (lf 12013830180) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050869) (lf 108861986488346) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 84122371432583) (lf 3293453) (lf 9445624763136495632410) (lf 84122371432583)) (node (lf 15772016813) (lf 123158725681248) (lf 15772016813) (lf 15772016813)) (node (lf 1794253) (lf 9150449846254446313516) (lf 1794253) (lf 1794253)) (node (lf 9150666052579048063144) (lf 122057803939920) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7895918115861830975622) (lf 3178821) (lf 990882084149657636) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 1134993977180651550) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951382) (lf 1135039060378615872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762366017742) (lf 8707601867903835865096) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 999887088878043286) (lf 3473785) (lf 1071986461069115472) (lf 999887088878043286)) (node (lf 8120639513) (lf 6198808653873847435288) (lf 8120639513) (lf 8120639513)) (node (lf 52232909938719) (lf 98415418146824) (lf 52232909938719) (lf 52232909938719)) (node (lf 974935) (lf 9445453618654073847820) (lf 974935) (lf 974935))) (node (node (lf 125906229436579) (lf 1026927928028200990) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 1144024266984898588) (lf 12819325103) (lf 12819325103)) (node (lf 7315726437) (lf 15838576691) (lf 7315726437) (lf 7315726437)) (node (lf 141304358887647) (lf 130852622024736) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155085) (lf 3359007) (lf 8781713113267584204826) (lf 1155085)) (node (lf 15906250925) (lf 1026938375871692886) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 9298276000423524368428) (lf 7449747535) (lf 7449747535)) (node (lf 16846282987) (lf 1071984262649856104) (lf 16846282987) (lf 16846282987))) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 9445777891021384646692) (lf 10404224882845128286226)) (node (lf 8855301943827363070096) (lf 131953073455150) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376104027) (lf 1117015866312949856) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011731837160) (lf 1062924286098538504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10625756967207516225560) (lf 107212988088350) (lf 8781713156148537688168) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 9150296712871999160344) (lf 12819325083) (lf 12819325083)) (node (lf 140202699514015) (lf 1112473779751305228) (lf 140202699514015) (lf 140202699514015)) (node (lf 8523849851) (lf 8781442889593360089100) (lf 8523849851) (lf 8523849851))) (node (node (lf 11342766243) (lf 878300894926897196) (lf 11342766243) (lf 11342766243)) (node (lf 12953575601) (lf 1080956280149180446) (lf 12953575601) (lf 12953575601)) (node (lf 1062977070778040484) (lf 1062934182441615386) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023611969) (lf 129754184122416) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 14167680482238152835136) (lf 122059079008326) (lf 155653)) (node (lf 15503515783) (lf 1035935128222482476) (lf 15503515783) (lf 15503515783)) (node (lf 12953526449) (lf 7896017198347805163550) (lf 12953526449) (lf 12953526449)) (node (lf 61029942616135) (lf 87966299349024) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86321394720901) (lf 3326241) (lf 8191093047033168429088) (lf 86321394720901)) (node (lf 1941677) (lf 1026943873429831776) (lf 1941677) (lf 1941677)) (node (lf 7449862223) (lf 8264979110216524578862) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 76974940848136) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 102815008792731) (lf 3260753) (lf 8117459201921619902512) (lf 102815008792731)) (node (lf 417811) (lf 1116994971833925690) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 1117018065336205412) (lf 14832853203) (lf 14832853203)) (node (lf 1007733) (lf 8707854069482969071624) (lf 1007733) (lf 1007733))) (node (node (lf 123705863954589) (lf 107214867136570) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325083) (lf 6862999526919656341528) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918370892693662) (lf 738667312688955404) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114833147) (lf 8707754992490189996044) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 873787397950718084) (lf 141303956250849) (lf 127558247841886) (lf 873787397950718084)) (node (lf 89464347826474012186542088) (lf 954870335466537012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 21744091140) (lf 8412490009113151242280) (lf 21744091140) (lf 21744091140)) (node (lf 9076870067985174806694) (lf 98417297195044) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 97317584773261) (lf 3522863) (lf 990879885126402080) (lf 97317584773261)) (node (lf 7449468967) (lf 139654084452478) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 1144024268595511348) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091597) (lf 96766150443016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537361549) (lf 3359079) (lf 1044943972181082182) (lf 10537361549)) (node (lf 974871) (lf 139651399680126) (lf 974871) (lf 974871)) (node (lf 53332555767837) (lf 1080989269927690336) (lf 53332555767837) (lf 53332555767837)) (node (lf 1728691) (lf 96766418878476) (lf 1728691) (lf 1728691))) (node (node (lf 123708011454609) (lf 878304192119652376) (lf 123708011454609) (lf 123708011454609)) (node (lf 16980123821) (lf 8265096191712208519192) (lf 16980123821) (lf 16980123821)) (node (lf 70925010313297) (lf 1044912087350706188) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020102025499227619420) (lf 8781650055176219508748) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 319495) (lf 3514795) (lf 8707601877799440515098) (lf 319495)) (node (lf 128105521225897) (lf 954870336271843392) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490503816) (lf 1080987067146305576) (lf 13490503816) (lf 13490503816)) (node (lf 136904835915945) (lf 135802974240838) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838675991) (lf 3359035) (lf 9445804910420125663264) (lf 5838675991)) (node (lf 1369121227842879528) (lf 1116978479159509020) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134155184283858) (lf 131954818678848) (lf 134155184283858) (lf 134155184283858)) (node (lf 13503584176538450182222) (lf 6051252706886319079432) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6375596055) (lf 3482023) (lf 999920069864292432) (lf 6375596055)) (node (lf 9076653869361316282518) (lf 131956697333860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 806221308240166920) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16712114357) (lf 8707556834106585333772) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528357437477) (lf 963877533110681628) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 7895990175650529263644) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 13288128563) (lf 6913040483) (lf 6913040483)) (node (lf 16980549869) (lf 129752707727386) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 110512261111941) (lf 3293455) (lf 1071941381092147226) (lf 110512261111941)) (node (lf 128655344107682) (lf 138551888470140) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794243) (lf 1144024268058640428) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 135805658841168) (lf 1925227) (lf 1925227))) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 1153011673150914596) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 1026913083681701928) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120885333) (lf 1008922878186094676) (lf 8120885333) (lf 8120885333)) (node (lf 9372022478413690945710) (lf 8560081958509419560968) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1318945) (lf 3416479) (lf 8781650099156684619868) (lf 1318945)) (node (lf 12953526441) (lf 7895909108658213191704) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 1112510063367127048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2039929) (lf 8191093036038052151308) (lf 2039929) (lf 2039929))) (node (node (lf 125906229436549) (lf 878297596123529256) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 9150548916650155622428) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 15973376110) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099734106334) (lf 120957285662756) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 286739) (lf 141304359002305) (lf 140750776959046) (lf 286739)) (node (lf 22542605918217) (lf 878300895061114926) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559281) (lf 8264979101420431556638) (lf 17248559281) (lf 17248559281)) (node (lf 108203214755541699262988326) (lf 990879886938439712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 774704907479523460) (lf 3408169) (lf 9445471644047699640352) (lf 774704907479523460)) (node (lf 130304007577765) (lf 1135030264486920288) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1008916279371497518) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517284) (lf 6493884492663606050824) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 981886983952629915) (lf 3391835) (lf 999895880608383024) (lf 981886983952629915)) (node (lf 1466515) (lf 131954281414720) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 1144040762612105318) (lf 16846151899) (lf 16846151899)) (node (lf 2056437) (lf 8707863076682223829000) (lf 2056437) (lf 2056437))) (node (node (lf 106113677910161) (lf 117660831580246) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953542813) (lf 7822257240352062128152) (lf 12953542813) (lf 12953542813)) (node (lf 53332690051153) (lf 891789700019830796) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816747) (lf 999876089399083020) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 73733) (lf 9482770506747171700960) (lf 129757942218856) (lf 73733)) (node (lf 92919941079177) (lf 1116999922052169780) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757849094) (lf 8486340035802906968104) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 66527500754985) (lf 999889283538378788) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96767761850508) (lf 3326257) (lf 8560280130087163756576) (lf 96767761850508)) (node (lf 12819243183) (lf 711652313672171544) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 9298276004821570879540) (lf 14698569875) (lf 14698569875)) (node (lf 139104127590573) (lf 122054918258696) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506840682637) (lf 3539303) (lf 8191345269503022563398) (lf 121506840682637)) (node (lf 1515687) (lf 131955623592020) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 1144046261780856928) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131109) (lf 122055186694156) (lf 8121131109) (lf 8121131109))) (node (node (lf 8265006124671624773776) (lf 963877532842246168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16980025501) (lf 9298122867041077215256) (lf 16980025501) (lf 16980025501)) (node (lf 6510223393) (lf 1153019920293822476) (lf 6510223393) (lf 6510223393)) (node (lf 141304224768237) (lf 9445777877827245113356) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 792718202181648410) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 1035935129564659776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15570903176) (lf 1117024660258488360) (lf 15570903176) (lf 15570903176)) (node (lf 136904835899593) (lf 1112511167039520838) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893319) (lf 3522875) (lf 8781442902787499622436) (lf 10268893319)) (node (lf 97318524526761) (lf 109961767157790) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376054855) (lf 8412724209487914467392) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735787) (lf 8707583853505326350344) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 105014166282395) (lf 3473779) (lf 1153042459476590672) (lf 105014166282395)) (node (lf 3825639449) (lf 136355549151352) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 12013600776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16443547861) (lf 6493974566855176880140) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274414894044227608610) (lf 1135014318951071772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 7896017197248293535772) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 1466448) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 96767761055776) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261243017) (lf 3408153) (lf 9445723842328297963546) (lf 110512261243017)) (node (lf 59926672416805) (lf 1026937276360065108) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 1080987067414741036) (lf 15906611405) (lf 15906611405)) (node (lf 7449960547) (lf 140754065293392) (lf 7449960547) (lf 7449960547))) (node (node (lf 101165808427158) (lf 3260743) (lf 8781641061171104284708) (lf 101165808427158)) (node (lf 132503030800529) (lf 109962706681900) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120885273) (lf 1117009269243183188) (lf 8120885273) (lf 8120885273)) (node (lf 141303419363561) (lf 8191246156226359771144) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 35736342749209) (lf 3383707) (lf 8781713149551467921500) (lf 35736342749209)) (node (lf 16711622825) (lf 9297861658262689251352) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 1112518859460280328) (lf 140202833862863) (lf 140202833862863)) (node (lf 141303956185273) (lf 9445471633052583362572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8412526037914533249156) (lf 954870334661230632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862469153) (lf 9150593952646429409308) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681061) (lf 1112497969947000858) (lf 130307497681061) (lf 130307497681061)) (node (lf 9408965512754617893054) (lf 130852890460196) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 15838576720) (lf 1335429)) (node (lf 26940786647049) (lf 1008913530592428078) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695649) (lf 1008916278297755678) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 1071955128343183392) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828892453707908) (lf 3375405) (lf 8191147090228696973344) (lf 918828892453707908)) (node (lf 11611185293) (lf 1117018065000661092) (lf 11611185293) (lf 11611185293)) (node (lf 184724396580942) (lf 1080987067548958766) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399468076) (lf 8190984947447971807240) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 18143888236557) (lf 3342685) (lf 8560280138883256778800) (lf 18143888236557)) (node (lf 11363716797751741530148) (lf 116561655496788) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675162) (lf 1144052857240010876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023651) (lf 8781695088973470040072) (lf 2023651) (lf 2023651))) (node (node (lf 106113677893785) (lf 16107724944) (lf 106113677893785) (lf 106113677893785)) (node (lf 16980074677) (lf 9150422813661565763608) (lf 16980074677) (lf 16980074677)) (node (lf 8657838175) (lf 990868890009886732) (lf 8657838175) (lf 8657838175)) (node (lf 9372081034554964132026) (lf 1152998479011381260) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9463472261) (lf 9482770504547611443392) (lf 140753327095916) (lf 9463472261)) (node (lf 128104447402121) (lf 109964250529850) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 954873083440300072) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598295080) (lf 1153057305299779620) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 10109185075051814371347) (lf 3473717) (lf 8560289137286418513952) (lf 10109185075051814371347)) (node (lf 16040452263) (lf 131951597060120) (lf 16040452263) (lf 16040452263)) (node (lf 6241820755) (lf 8265105217603160948794) (lf 6241820755) (lf 6241820755)) (node (lf 8855504637150434525356) (lf 140746616209416) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302559) (lf 3244397) (lf 9445723866517553774662) (lf 1302559)) (node (lf 1466535) (lf 131955757809750) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 1080990369707769956) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566549) (lf 140746884644876) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 1116999920173121560) (lf 11208532131) (lf 11208532131)) (node (lf 1135012671697354908) (lf 9298194924635115274264) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 123710025212065) (lf 12013797408) (lf 123710025212065) (lf 123710025212065)) (node (lf 16980599005) (lf 87971265249306) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1122313) (lf 3195149) (lf 8781442897289941483546) (lf 1122313)) (node (lf 8560118009301034107016) (lf 1144021520621748288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 181426532859982) (lf 1080959579623637036) (lf 181426532859982) (lf 181426532859982)) (node (lf 136905372803241) (lf 1153057307581481030) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546503) (lf 3440961) (lf 8560181053094384680996) (lf 10671546503)) (node (lf 106114751783081) (lf 1026907586123563038) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 9371954901322555981888) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735727) (lf 738665111048454152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122606218076311) (lf 3408249) (lf 1153043558988234832) (lf 122606218076311)) (node (lf 8120705081) (lf 1144050654458658936) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 806234502379896840) (lf 69825498701911) (lf 69825498701911)) (node (lf 991351) (lf 8560009903114404757516) (lf 991351) (lf 991351))) (node (node (lf 88255274414894044227608580) (lf 109964250300446) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575599) (lf 9150395794262824747036) (lf 12953575599) (lf 12953575599)) (node (lf 7047258211) (lf 14765416540) (lf 7047258211) (lf 7047258211)) (node (lf 115457138711704186634616894) (lf 122056528871456) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7379454317793297612932) (lf 3440925) (lf 9445732849527552720922) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 1135023667417153620) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1117024660526923820) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1062970466325332060) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 3195211) (lf 8781650068370359042084) (lf 1269787)) (node (lf 8855234388183685070992) (lf 1116987275252531244) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120967193) (lf 1117010368754810966) (lf 8120967193) (lf 8120967193)) (node (lf 132507057856689) (lf 990866690986868744) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 53330676293661) (lf 3309953) (lf 8781713150650979549278) (lf 53330676293661)) (node (lf 1414197357364863026) (lf 6862900447727854010392) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 140202699612319) (lf 12013633548) (lf 140202699612319) (lf 140202699612319)) (node (lf 1121531563521933496) (lf 8191147079233580695564) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154452519) (lf 1116999921246863400) (lf 3154452519) (lf 3154452519)) (node (lf 11806492703664705503264) (lf 9150620974244193681436) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 134706081079461) (lf 1112511164086730778) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841345) (lf 120958090969136) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597575) (lf 141304224751809) (lf 127558113624156) (lf 1597575)) (node (lf 31339370061833) (lf 1116999921649516590) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 9298122870339612098590) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 1153057305031344160) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 148439304618014) (lf 3359023) (lf 8117459193125526880288) (lf 148439304618014)) (node (lf 1433647) (lf 1117019164512288870) (lf 1433647) (lf 1433647)) (node (lf 22549364817) (lf 8264979113515059462196) (lf 22549364817) (lf 22549364817)) (node (lf 139104127639781) (lf 9445363544462503018504) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1279072873855819802) (lf 3342687) (lf 8781650074967428808752) (lf 1279072873855819802)) (node (lf 516153) (lf 126457260146790) (lf 516153) (lf 516153)) (node (lf 68725718605909) (lf 9150593983432754987092) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056403) (lf 9445804897225986129928) (lf 2056403) (lf 2056403))) (node (node (lf 123708011454621) (lf 878287699444989976) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953493677) (lf 131954818351128) (lf 12953493677) (lf 12953493677)) (node (lf 70925010329633) (lf 999876089398845452) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492573) (lf 8781641047976964751372) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1105927) (lf 3227907) (lf 7305649328194964455450) (lf 1105927)) (node (lf 101716168319113) (lf 131954483085370) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 131954818482216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 1044933531652653104) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 945853788618670227) (lf 3408183) (lf 8707908125872637149216) (lf 945853788618670227)) (node (lf 26941189365801) (lf 954848892573876252) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184283858) (lf 9298167921729048674362) (lf 134155184283858) (lf 134155184283858)) (node (lf 1957999) (lf 8191047997842755108872) (lf 1957999) (lf 1957999))) (node (node (lf 4228128799) (lf 3211631) (lf 9445732873716808532038) (lf 4228128799)) (node (lf 2023615) (lf 131956428898400) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 1144050660901109880) (lf 139103322218709) (lf 139103322218709)) (node (lf 7852433461) (lf 693631313797922828) (lf 7852433461) (lf 7852433461))) (node (node (lf 1859747) (lf 878300893853155356) (lf 1859747) (lf 1859747)) (node (lf 1564735) (lf 9150296715071022415900) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 16577232932) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224653533) (lf 10335420442) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110511187370119) (lf 3326221) (lf 990876586591518746) (lf 110511187370119)) (node (lf 12550774947) (lf 125357748936804) (lf 12550774947) (lf 12550774947)) (node (lf 1925325) (lf 9298023798844391161900) (lf 1925325) (lf 1925325)) (node (lf 8855486620552901755048) (lf 135804584968272) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1253401) (lf 3195205) (lf 999889283538616356) (lf 1253401)) (node (lf 132504104607919) (lf 1144001176435408926) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108003719927611542) (lf 1144046259633373248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017710) (lf 9445471630853560107016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 1153051255569743952) (lf 8191210140627843104918)) (node (lf 12953526453) (lf 6420169582758764707864) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 74774777298952) (lf 69825364451359) (lf 69825364451359)) (node (lf 2040055) (lf 6493992581253686394892) (lf 2040055) (lf 2040055))) (node (node (lf 125905692598437) (lf 131954482855966) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 8265096193911231774748) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971941) (lf 15839158380) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358887615) (lf 140748226822176) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 147336437276676) (lf 3440927) (lf 9445795899922336022554) (lf 147336437276676)) (node (lf 1417381) (lf 131955758227542) (lf 1417381) (lf 1417381)) (node (lf 663631) (lf 9372062976718496792620) (lf 663631) (lf 663631)) (node (lf 1958123) (lf 1153049059969204328) (lf 1958123) (lf 1958123))) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 8781713118765142343716) (lf 10404368998033204142098)) (node (lf 1466419) (lf 109963243552820) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 1135030264822464608) (lf 6241869851) (lf 6241869851)) (node (lf 1085498367919587504) (lf 1071931485487497224) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10625756967207516209176) (lf 107213659177000) (lf 9445795942803289505896) (lf 10625756967207516209176)) (node (lf 16845889723) (lf 9297870665461944008728) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161194702) (lf 720652909616037900) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389615707) (lf 891789697402585100) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745435815) (lf 109964250415148) (lf 11745435815) (lf 11745435815)) (node (lf 12953575585) (lf 1080958479172468766) (lf 12953575585) (lf 12953575585)) (node (lf 1099005867797004452) (lf 1071955127940530202) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889590881) (lf 130853695766576) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286725) (lf 141304359002361) (lf 127556637229126) (lf 286725)) (node (lf 8486285992611741450374) (lf 131954482970668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526433) (lf 8264952079822667284510) (lf 12953526433) (lf 12953526433)) (node (lf 57731273252903) (lf 98417028759584) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95117487743109) (lf 3195173) (lf 8560027928508030550048) (lf 95117487743109)) (node (lf 15906218125) (lf 1035951072684589152) (lf 15906218125) (lf 15906218125)) (node (lf 778319) (lf 8412553062806469427246) (lf 778319) (lf 778319)) (node (lf 59930565189677) (lf 5682227753418909384712) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 102814874558611) (lf 3293521) (lf 8191246178216592326704) (lf 102814874558611)) (node (lf 1482931) (lf 1135009370343440442) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 1144039663100477540) (lf 16846135515) (lf 16846135515)) (node (lf 1007715) (lf 8781641045777941495816) (lf 1007715) (lf 1007715))) (node (node (lf 88521357598865) (lf 107215269789760) (lf 88521357598865) (lf 88521357598865)) (node (lf 16845856923) (lf 9150395792063801491480) (lf 16845856923) (lf 16845856923)) (node (lf 9371950412022486253726) (lf 1112479277309526028) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599019) (lf 8781541968785162420236) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 141303956250817) (lf 129757271130206) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 1008913530995081268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178127595274244) (lf 6862972514117985091624) (lf 178127595274244) (lf 178127595274244)) (node (lf 1908841) (lf 90167940087844) (lf 1908841) (lf 1908841))) (node (node (lf 97317584773257) (lf 3178801) (lf 999887084515360800) (lf 97317584773257)) (node (lf 7449600047) (lf 1135043458626453624) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1080987067951611956) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 108860778528776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121506572230797) (lf 3408231) (lf 1062958370958999622) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 963886878154211412) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 1080990369439334496) (lf 68725987057693) (lf 68725987057693)) (node (lf 9224480056518695862450) (lf 108861046964236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7084274890716363292816) (lf 878307490654584856) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16980123805) (lf 9150539907251877609496) (lf 16980123805) (lf 16980123805)) (node (lf 53332555735073) (lf 1112516660705427468) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020102025499227553884) (lf 9445732841830971326476) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 581639) (lf 3547567) (lf 8781388854094412939290) (lf 581639)) (node (lf 128104984289417) (lf 963877535526600768) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325832) (lf 9298167911833444024360) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803301) (lf 1112510067527876678) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5838725143) (lf 3391803) (lf 792723699739787300) (lf 5838725143)) (node (lf 1369129474381430828) (lf 1134992877669023772) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16376365269) (lf 1117002671636545600) (lf 16376365269) (lf 16376365269)) (node (lf 13503516619794991923246) (lf 8117288043145546956808) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6375858207) (lf 3359091) (lf 1044956066809086032) (lf 6375858207)) (node (lf 1515577) (lf 1117018061578109028) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 630578722608611336) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549861) (lf 8781343810401557757964) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894308389) (lf 1008913529384468508) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 8264925057125391384604) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 13288529990) (lf 7181492323) (lf 7181492323)) (node (lf 16980549853) (lf 130852219371546) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 92919001391241) (lf 3326223) (lf 1153006175592775706) (lf 92919001391241)) (node (lf 128655344124066) (lf 139651400097918) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925315) (lf 8265096202707324796972) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 140746078945331) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520954929289) (lf 3162439) (lf 8191345250811324891172) (lf 88520954929289)) (node (lf 132503030833297) (lf 1035920282936459304) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167513) (lf 1026937276695609428) (lf 5839167513) (lf 5839167513)) (node (lf 132507192107241) (lf 8707655911099364409352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18144022470681) (lf 3473789) (lf 9445732885811436437596) (lf 18144022470681)) (node (lf 12953526425) (lf 8264843990133075312664) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 999873890375589896) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658034793) (lf 8560027917512914272268) (lf 8658034793) (lf 8658034793))) (node (node (lf 6641602578041397330052) (lf 878300894658461736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 8412724189696705167388) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 15972884590) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106302) (lf 122056797306916) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1161947396767268868) (lf 141304358969585) (lf 14764703824) (lf 1161947396767268868)) (node (lf 26940786663433) (lf 878307492130979886) (lf 26940786663433) (lf 26940786663433)) (node (lf 17248559265) (lf 8486340030305348829214) (lf 17248559265) (lf 17248559265)) (node (lf 131407277777123) (lf 999887084515123232) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 918820095555379332) (lf 3424553) (lf 7305703374689027883040) (lf 918820095555379332)) (node (lf 11879686285) (lf 1144037463741677664) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 131954818531374) (lf 16040845519) (lf 16040845519)) (node (lf 1639370194860933164) (lf 7305541231908302716936) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 981886983818403986) (lf 3178845) (lf 1044931877553176624) (lf 981886983818403986)) (node (lf 1482805) (lf 1116998270368809024) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 136355549610104) (lf 14967070875) (lf 14967070875)) (node (lf 2007267) (lf 8781650052977196253192) (lf 2007267) (lf 2007267))) (node (node (lf 123705863954577) (lf 123158389719136) (lf 123705863954577) (lf 123705863954577)) (node (lf 16980123835) (lf 7896044216647034552344) (lf 16980123835) (lf 16980123835)) (node (lf 70925010329693) (lf 1112497969007476748) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816731) (lf 1044912086343876620) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2483134469) (lf 9482770506747171700928) (lf 130857453863016) (lf 2483134469)) (node (lf 128104447402149) (lf 1135014320561684532) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468229558850871302) (lf 8265006128515753967656) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 66527500738601) (lf 1112511164757819428) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96767761850504) (lf 3375413) (lf 8707854082677108604960) (lf 96767761850504)) (node (lf 16040468655) (lf 774702708455473176) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 1008916280176803898) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 130307497500845) (lf 127552476479496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14832378013) (lf 3309929) (lf 8560280150977884684358) (lf 14832378013)) (node (lf 1515671) (lf 1117009265485086804) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 9298276029010826690656) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131093) (lf 127552744914956) (lf 8121131093) (lf 8121131093))) (node (node (lf 8265006124671624741008) (lf 1008913529116033048) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16979959965) (lf 1080987066072563736) (lf 16979959965) (lf 16979959965)) (node (lf 8657838113) (lf 1153057303689166860) (lf 8657838113) (lf 8657838113)) (node (lf 17249050875) (lf 8781713105571002810380) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 8117360110635189665818) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 131954483134528) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 745551) (lf 1144046258022760488) (lf 745551) (lf 745551)) (node (lf 136904835899561) (lf 1044943977214443590) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429659287) (lf 3350935) (lf 891802891542118436) (lf 14429659287)) (node (lf 106114751783085) (lf 954849992085504030) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839052823) (lf 1080987068756918336) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735783) (lf 8781370829800298774536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 122606352326811) (lf 3539315) (lf 1044957166320730192) (lf 122606352326811)) (node (lf 8120639541) (lf 138554572406908) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 16577003528) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16443547829) (lf 720652911562194956) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 1144021518205829148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 8264952078723155656732) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 974928) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 108862389141536) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 6198790635083801870468) (lf 3490073) (lf 8560289133987883630618) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 1035944475614822484) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 8486529189186280128556) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 999920069864292403) (lf 8255299691) (lf 8255299691))) (node (node (lf 101165338640520) (lf 3293511) (lf 9445723847825856102436) (lf 101165338640520)) (node (lf 132504104607889) (lf 954857688666898476) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967253) (lf 1144030867007455316) (lf 8120967253) (lf 8120967253)) (node (lf 132507192074417) (lf 8707754990291166740488) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 53330676293663) (lf 3408255) (lf 8707908159957497610334) (lf 53330676293663)) (node (lf 16711622809) (lf 6198817661073102192664) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1153019920025387016) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315284712) (lf 7305703363693911605260) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8412526040113556504708) (lf 1008913530189774888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238511067168) (lf 9298167905236374257692) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 134706081112293) (lf 84667764465690) (lf 134706081112293) (lf 134706081112293)) (node (lf 2105473) (lf 140748495257636) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 141304358772929) (lf 15972810832) (lf 1597573)) (node (lf 57727649128485) (lf 1026927929101942830) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197630113) (lf 131954818400286) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 1071944680231256096) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 148437157003270) (lf 3391789) (lf 8560081971703559094304) (lf 148437157003270)) (node (lf 15906218149) (lf 1135032463510175844) (lf 15906218149) (lf 15906218149)) (node (lf 22549241934) (lf 9150593962542034059310) (lf 22549241934) (lf 22549241934)) (node (lf 132507057873125) (lf 8559919828922833928200) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 51129505521691) (lf 3162463) (lf 8707854091473201627184) (lf 51129505521691)) (node (lf 12416622757) (lf 117661167124566) (lf 12416622757) (lf 12416622757)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 2023635) (lf 9445777875628221857800) (lf 2023635) (lf 2023635))) (node (node (lf 123705863938201) (lf 136352529252472) (lf 123705863938201) (lf 123705863938201)) (node (lf 12550774941) (lf 9297996766251510611992) (lf 12550774941) (lf 12550774941)) (node (lf 6510338081) (lf 990890333708189708) (lf 6510338081) (lf 6510338081)) (node (lf 2072701) (lf 8191345237617185357836) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 9482761497348356702400) (lf 140753461313646) (lf 11074084997)) (node (lf 101716705222821) (lf 963877535123947578) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 1008916278968844328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404901) (lf 891811144321777712) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3506485) (lf 8707863089876363362336) (lf 10403111059)) (node (lf 16040583343) (lf 711654512695427100) (lf 16040583343) (lf 16040583343)) (node (lf 761941) (lf 9150548933142830039098) (lf 761941) (lf 761941)) (node (lf 9298240007368015970476) (lf 6051225685288554807304) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2214846491) (lf 3309933) (lf 8560289158177139441734) (lf 2214846491)) (node (lf 1466519) (lf 1117010364996714582) (lf 1466519) (lf 1466519)) (node (lf 121510733455517) (lf 1117024664285020260) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389566517) (lf 6051225687487578062860) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351843) (lf 1135014318682636312) (lf 1351843) (lf 1351843)) (node (lf 1135012671697289372) (lf 6641539521041959993372) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 141302345490593) (lf 16577200160) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224719085) (lf 90170288537626) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1188963496369373188) (lf 3244301) (lf 891797393983979546) (lf 1188963496369373188)) (node (lf 11745468579) (lf 116561655914580) (lf 11745468579) (lf 11745468579)) (node (lf 1695949) (lf 7822284272944942678060) (lf 1695949) (lf 1695949)) (node (lf 132506789159081) (lf 120958292295760) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429708439) (lf 3522881) (lf 8707755005684329529380) (lf 14429708439)) (node (lf 97318524493969) (lf 131951999713310) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976533143) (lf 1080989267780206656) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191861423) (lf 8117306057544056471560) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 122608365592731) (lf 3424633) (lf 1062977062656868432) (lf 122608365592731)) (node (lf 3825541145) (lf 1144052853481914492) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 806241099449761800) (lf 53332690001951) (lf 53332690001951)) (node (lf 1040503) (lf 8707583855704349605900) (lf 1040503) (lf 1040503))) (node (node (lf 99517145063587) (lf 954870333990141982) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575583) (lf 9150422815860589019164) (lf 12953575583) (lf 12953575583)) (node (lf 7315693667) (lf 14764925020) (lf 7315693667) (lf 7315693667)) (node (lf 141304358985967) (lf 127554087092256) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7379454317793767399558) (lf 3473693) (lf 8707908122574102265882) (lf 7379454317793767399558)) (node (lf 1450157) (lf 1144030866671910996) (lf 1450157) (lf 1450157)) (node (lf 5436465223) (lf 1135039059036438572) (lf 5436465223) (lf 5436465223)) (node (lf 1941739) (lf 1153042459476811868) (lf 1941739) (lf 1941739))) (node (node (lf 32437673631771) (lf 3244363) (lf 9445732855025110859812) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 109962840899630) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1549291054145634328) (lf 1144031966519083094) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141303419347121) (lf 999873890375827464) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 53330676293657) (lf 107212585435160) (lf 9445795937305731367006) (lf 53330676293657)) (node (lf 11585104751532957909018) (lf 8264852997332330070040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699579599) (lf 16577036300) (lf 140202699579599) (lf 140202699579599)) (node (lf 1153058410315186360) (lf 8560081960708442816524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6912548903) (lf 1135014319756378152) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268019740704) (lf 9372062967922403770396) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099008067021611234) (lf 1062934181702950938) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808609) (lf 122057602613296) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335443) (lf 141304224686305) (lf 129757136912476) (lf 1335443)) (node (lf 57727649128457) (lf 1135014320159031342) (lf 57727649128457) (lf 57727649128457)) (node (lf 1859779) (lf 8486511167091189219358) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 891811143516471332) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1216014783430770694) (lf 3408175) (lf 8707755003485306273824) (lf 1216014783430770694)) (node (lf 3288719399) (lf 1135033563021803622) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8486340042399976734772) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 84671522357256) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1279072873855819788) (lf 3514795) (lf 8707908134668730171440) (lf 1279072873855819788)) (node (lf 974905) (lf 16107765904) (lf 974905) (lf 974905)) (node (lf 51133398294557) (lf 1080987070233313366) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056371) (lf 84671790792716) (lf 2056371) (lf 2056371))) (node (node (lf 106113677861009) (lf 878288798956634136) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953493661) (lf 1117002668952191000) (lf 12953493661) (lf 12953493661)) (node (lf 6510321745) (lf 999897532962947084) (lf 6510321745) (lf 6510321745)) (node (lf 68727329366109) (lf 9445723834631716569100) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 73735) (lf 3252619) (lf 738675006653104154) (lf 73735)) (node (lf 128105521160357) (lf 1116999922454822970) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 1117002670025932840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 108857020432435) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237015) (lf 3424567) (lf 8781695102167609573408) (lf 1237015)) (node (lf 35737416622125) (lf 1008892088102420508) (lf 35737416622125) (lf 35737416622125)) (node (lf 14765695186) (lf 9150620990736868098106) (lf 14765695186) (lf 14765695186)) (node (lf 69826438324327) (lf 8707556831907562078216) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6375612447) (lf 3285391) (lf 8707908146763358076998) (lf 6375612447)) (node (lf 1368215) (lf 1117015862554853472) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 1144052859924365436) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980582645) (lf 8117261023746805940236) (lf 16980582645) (lf 16980582645))) (node (node (lf 1351717) (lf 878307490923020316) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 6641584557038233780252) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 11811577904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050861) (lf 120956614574106) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 110510650499205) (lf 3162383) (lf 999883785980477466) (lf 110510650499205)) (node (lf 102266259734690) (lf 126457260564582) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695939) (lf 9371810775139363586092) (lf 1695939) (lf 1695939)) (node (lf 9150634525732254580904) (lf 127555362160720) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1677910025) (lf 3227973) (lf 1044925280483409956) (lf 1677910025)) (node (lf 132503030849681) (lf 774711504548495400) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568553853078) (lf 9298276011418640646208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8855513644349823500462) (lf 7305703361494888349704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 999903581619609754) (lf 3187075) (lf 1153052355081388112) (lf 999903581619609754)) (node (lf 12416622761) (lf 6641530511643681980440) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 135798813491208) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089207) (lf 7305649320498383061004) (lf 2089207) (lf 2089207))) (node (node (lf 125906229469349) (lf 1116999920575774750) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 9150539909450900865052) (lf 17114325179) (lf 17114325179)) (node (lf 7852597349) (lf 15838666860) (lf 7852597349) (lf 7852597349)) (node (lf 141304358756543) (lf 96768029491236) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 147337511018500) (lf 3490079) (lf 6493992592248802672672) (lf 147337511018500)) (node (lf 11611185293) (lf 1117010368419266646) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 9372080991117006307372) (lf 6375989319) (lf 6375989319)) (node (lf 1925347) (lf 1153057309863182440) (lf 1925347) (lf 1925347))) (node (node (lf 10404369013426501156891) (lf 3178833) (lf 9445795905419894161444) (lf 10404369013426501156891)) (node (lf 434227) (lf 109963646206010) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 1144037464077221984) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011731837104) (lf 1152996279988125704) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521357631641) (lf 107213927612460) (lf 9445804952201567518828) (lf 88521357631641)) (node (lf 1532059) (lf 6862945483724127797272) (lf 1532059) (lf 1532059)) (node (lf 8265145767599913156766) (lf 806232303625043980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389615675) (lf 8117459182130410602508) (lf 8389615675) (lf 8389615675))) (node (node (lf 15503532199) (lf 954870334929666092) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 7895990176750040891422) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260004) (lf 738678303241830432) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590849) (lf 140749300564016) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 155655) (lf 141304359002353) (lf 129755660517446) (lf 155655)) (node (lf 1384489) (lf 1116999921515298860) (lf 1384489) (lf 1384489)) (node (lf 17248559289) (lf 9150395795362336374814) (lf 17248559289) (lf 17248559289)) (node (lf 108203214782563847118798918) (lf 87968916832288) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293082253) (lf 3309861) (lf 8707601881097975398432) (lf 95118293082253)) (node (lf 11879686309) (lf 131956429316192) (lf 11879686309) (lf 11879686309)) (node (lf 909391) (lf 8486340039101441851438) (lf 909391) (lf 909391)) (node (lf 68726792478765) (lf 5903588682303826657288) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 837756402579759250) (lf 3342673) (lf 8560181059691454447664) (lf 837756402579759250)) (node (lf 1532083) (lf 109964048859200) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 131956832010342) (lf 14832853147) (lf 14832853147)) (node (lf 1007667) (lf 9445723832432693313544) (lf 1007667) (lf 1007667))) (node (node (lf 106113677910169) (lf 13423370384) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953542837) (lf 9297969744653746339864) (lf 12953542837) (lf 12953542837)) (node (lf 1843297) (lf 806241099718197260) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 9445624755439914237964) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 872488965) (lf 141303956119745) (lf 130856782774366) (lf 872488965)) (node (lf 89464347826477860678565896) (lf 1026927929504596020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 6862999535715749363752) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 135800692539428) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 87970662154376) (lf 3211569) (lf 1071944679627030560) (lf 87970662154376)) (node (lf 11142328850567662002214) (lf 1144050657881211000) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698602707) (lf 9298167918430513791028) (lf 14698602707) (lf 14698602707)) (node (lf 132507057627309) (lf 9127460872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14832345243) (lf 3424615) (lf 1071965570347958342) (lf 14832345243)) (node (lf 1515699) (lf 1008922874427998292) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 1117024664016584800) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007157) (lf 9395896332) (lf 2007157) (lf 2007157))) (node (node (lf 8264866511433774596240) (lf 109964250251288) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12148121757) (lf 8265105198911463276568) (lf 12148121757) (lf 12148121757)) (node (lf 70925010313249) (lf 1071955127001006092) (lf 70925010313249) (lf 70925010313249)) (node (lf 14020088513050675347548) (lf 8707908114877520871436) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 9445471640749164757018) (lf 4764917767)) (node (lf 128105521160329) (lf 1008913531800387648) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839325832) (lf 1080989266169593896) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388489) (lf 999907975236206643) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268893331) (lf 3440955) (lf 8117360116132747804708) (lf 10268893331)) (node (lf 1369129474381430824) (lf 1144000076923781148) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 1135017070146060352) (lf 1761367) (lf 1761367)) (node (lf 13503584176538449985582) (lf 8191075019440519381000) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86441664369572614550798358) (lf 3391859) (lf 1062970465587003472) (lf 86441664369572614550798358)) (node (lf 4362543157) (lf 131956831551590) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 1112466082901360648) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549845) (lf 9445426597056309575692) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528894341157) (lf 131954482839580) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 9150368772665060474908) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 16577511494) (lf 15504023779) (lf 15504023779)) (node (lf 16980484317) (lf 140747824168986) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 110511187435657) (lf 3391763) (lf 8191345245313766752282) (lf 110511187435657)) (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 9150539918246993887276) (lf 1925339) (lf 1925339)) (node (lf 7315742819) (lf 140749501890640) (lf 7315742819) (lf 7315742819))) (node (node (lf 101715631349897) (lf 3211591) (lf 8560280132286187012132) (lf 101715631349897)) (node (lf 106114751733905) (lf 131952670801960) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967255) (lf 1035944475950366804) (lf 8120967255) (lf 8120967255)) (node (lf 141303419363565) (lf 891787498379329544) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 35736342749213) (lf 3539325) (lf 8707908158857985982556) (lf 35736342749213)) (node (lf 16711688377) (lf 8486204919017992585240) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 1044933528968298504) (lf 140202833862871) (lf 140202833862871)) (node (lf 113643749955258445950943288) (lf 8707601870102859120652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8412526040113757855906) (lf 878307491728326696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862583857) (lf 8486511165991677591580) (lf 70922862583857) (lf 70922862583857)) (node (lf 130307766132963) (lf 17181892736) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099733975230) (lf 127554355527716) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 14898937936) (lf 1106053)) (node (lf 57727649128487) (lf 109964250431534) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115288670369) (lf 9150422816960100646942) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643271) (lf 1044923081459916832) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 918828891648401540) (lf 3457321) (lf 792721500716531744) (lf 918828891648401540)) (node (lf 15906250925) (lf 1035953271707844708) (lf 15906250925) (lf 15906250925)) (node (lf 130856783569094) (lf 1117002670428586030) (lf 130856783569094) (lf 130856783569094)) (node (lf 1639378441399517228) (lf 630578719991365640) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 981886983952621714) (lf 3195229) (lf 1062946276331094064) (lf 981886983952621714)) (node (lf 11363716797751741530148) (lf 1135012668878323776) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 139654084493438) (lf 14698569883) (lf 14698569883)) (node (lf 2007251) (lf 9445732839631948070920) (lf 2007251) (lf 2007251))) (node (node (lf 123708011454623) (lf 125357412974692) (lf 123708011454623) (lf 123708011454623)) (node (lf 12550840493) (lf 8264979098121896673304) (lf 12550840493) (lf 12550840493)) (node (lf 53332690051105) (lf 98415686582284) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114816699) (lf 1062926485121794060) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 106501) (lf 9482770506747171569856) (lf 140753058660456) (lf 106501)) (node (lf 97318121824393) (lf 1144021519816441908) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504854511622) (lf 9150449844055423057960) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621361843598311524) (lf 1071946879254511652) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 792721505079361672) (lf 3391797) (lf 8781641058972081029152) (lf 792721505079361672)) (node (lf 131403519221927) (lf 109961364504600) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1144024268998164538) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167116) (lf 129751499767816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345229) (lf 3178861) (lf 8707854103567829532742) (lf 14832345229)) (node (lf 2023609) (lf 1135023663994601556) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 9372063005305799114848) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131061) (lf 129751768203276) (lf 8121131061) (lf 8121131061))) (node (node (lf 8265006124671490523280) (lf 1026927927625547800) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 864793395117523100) (lf 9150593950447406153752) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 70925010214945) (lf 10335182874) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180253) (lf 9445795892225754628108) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3326217) (lf 8191147086930162090010) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 1116999922857476160) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876623) (lf 9298275998224501112872) (lf 876623) (lf 876623)) (node (lf 128108474212521) (lf 1062958375723958342) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546515) (lf 3375425) (lf 8117459195324550135844) (lf 10671546515)) (node (lf 97318524526737) (lf 963857191340261406) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976631495) (lf 9150593972437638709312) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192058031) (lf 9445453616455050592264) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122606352326807) (lf 3252619) (lf 1062971565098647632) (lf 122606352326807)) (node (lf 4362543145) (lf 139654084034686) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 693629112828510216) (lf 1826911) (lf 1826911)) (node (lf 16443416757) (lf 8117288045344570212364) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274414891845003001860) (lf 878300893987373086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 8412526031313100505116) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 2023504) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023726655) (lf 10738073632) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 7379382255801213173892) (lf 3162395) (lf 8707863086577828479002) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 131955624009812) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 1080989266438029356) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 999920075568562268) (lf 16040960235) (lf 16040960235))) (node (node (lf 828750302635278472) (lf 3342663) (lf 8560289139485441769508) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 1008900884195442732) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510256153) (lf 1008923977697722454) (lf 6510256153) (lf 6510256153)) (node (lf 141303419363505) (lf 8781541966586139164680) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 35736342732825) (lf 3441023) (lf 8781695136252470034526) (lf 35736342732825)) (node (lf 9150449853405299277976) (lf 6420178589958019465240) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 1153057303420731400) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854497302812360888) (lf 792710505600253964) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412526040113757855876) (lf 1026927928699289640) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806492703664705568816) (lf 9371954881531346681884) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 130307766132901) (lf 98416626106394) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841401) (lf 108863462883376) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204359) (lf 141304224751857) (lf 17180917840) (lf 1204359)) (node (lf 31338833158153) (lf 1035935128356700206) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933327044768) (lf 1144024267119116318) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 1153009474127421472) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 148439304486918) (lf 3440941) (lf 8707655924293503942688) (lf 148439304486918)) (node (lf 130303739076749) (lf 1144039662764933220) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580942) (lf 1144046258425413678) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51129237069837) (lf 3277151) (lf 8781641067768174051376) (lf 51129237069837)) (node (lf 16443154597) (lf 123158725263456) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057755) (lf 9150548947436481200212) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023603) (lf 8781713103371979554824) (lf 2023603) (lf 2023603))) (node (node (lf 106113677893777) (lf 138551552508028) (lf 106113677893777) (lf 106113677893777)) (node (lf 16980074669) (lf 963880281621315608) (lf 16980074669) (lf 16980074669)) (node (lf 70925010329681) (lf 990868891822161932) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889607277) (lf 8560280119092047478796) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 8560009910810986151962) (lf 11074117765)) (node (lf 97318121808009) (lf 1008913531397734458) (lf 97318121808009) (lf 97318121808009)) (node (lf 7896134315035445444742) (lf 1026930677478359080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 98418102501424) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3522869) (lf 8781650066171335786528) (lf 14161207443)) (node (lf 1071961176731410598) (lf 756690508969213980) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 958549) (lf 8486511182484352008250) (lf 958549) (lf 958549)) (node (lf 9298226494919463764140) (lf 693629114774667272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 52229017165851) (lf 3342701) (lf 8707863110767084290118) (lf 52229017165851)) (node (lf 1564839) (lf 1144031962760986710) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 1117024664419237990) (lf 139103053766813) (lf 139103053766813)) (node (lf 7852564565) (lf 6493947545257412608012) (lf 7852564565) (lf 7852564565))) (node (node (lf 15235063971) (lf 1144021517937393688) (lf 15235063971) (lf 15235063971)) (node (lf 1135009372759752860) (lf 7895918118056491204636) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 141302345474209) (lf 11006271524) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719069) (lf 96767358402586) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1188972292462395396) (lf 3260685) (lf 8191246166121964421146) (lf 1188972292462395396)) (node (lf 12550791341) (lf 117661167542358) (lf 12550791341) (lf 12550791341)) (node (lf 1679555) (lf 1080969475228434476) (lf 1679555) (lf 1679555)) (node (lf 136904835670185) (lf 135804450734160) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3547567) (lf 9445624768634053771300) (lf 14429642887)) (node (lf 132503030849705) (lf 1116979578671136798) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951430) (lf 1117024661869101120) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773452463) (lf 8191093033839028895752) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 855771900802187414) (lf 3449251) (lf 1153049056546455632) (lf 855771900802187414)) (node (lf 8120639529) (lf 5829873772398985314328) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 74772159815688) (lf 69825498701855) (lf 69825498701855)) (node (lf 974951) (lf 8781370831999322030092) (lf 974951) (lf 974951))) (node (node (lf 125905424130211) (lf 1008913529518686238) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 1008916278163537948) (lf 17114341567) (lf 17114341567)) (node (lf 6778806309) (lf 15570108467) (lf 6778806309) (lf 6778806309)) (node (lf 141304358985951) (lf 129753110380576) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 7379454317793767399556) (lf 3490077) (lf 8781695098869074690074) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 1008923977362178134) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 1144046258291195948) (lf 6376005711) (lf 6376005711)) (node (lf 16040943843) (lf 1153057309192093790) (lf 16040943843) (lf 16040943843))) (node (node (lf 50029859676187) (lf 3260747) (lf 8781695104366632828964) (lf 50029859676187)) (node (lf 8855301943827497287824) (lf 1008901983707070510) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794139) (lf 131956429357152) (lf 1794139) (lf 1794139)) (node (lf 141303419314353) (lf 1044909887320621064) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10625756967207516225564) (lf 107212853870620) (lf 9445804944504986124382) (lf 10625756967207516225564)) (node (lf 1564859) (lf 8486213926217247342616) (lf 1564859) (lf 1564859)) (node (lf 140202699579551) (lf 806229005090111500) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056315) (lf 8707655913298387664908) (lf 2056315) (lf 2056315))) (node (node (lf 6912598055) (lf 1144021519011135528) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664302850080) (lf 6862945487022662680606) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 9003074085041039229092) (lf 1062947928685772826) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023808577) (lf 127555160834096) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597587) (lf 141304224686273) (lf 130856648556636) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 878307492533633076) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 21744091220) (lf 1080987066475216926) (lf 21744091220) (lf 21744091220)) (node (lf 9076843046387410583718) (lf 1112497970618089508) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 88520417976457) (lf 3440943) (lf 8781541979780278698016) (lf 88520417976457)) (node (lf 4228259887) (lf 136355549569144) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 9150422829054728552500) (lf 6107603027) (lf 6107603027)) (node (lf 132507057823949) (lf 87970057289736) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805813403) (lf 3391845) (lf 990900775847329862) (lf 10805813403)) (node (lf 974911) (lf 136352864796792) (lf 974911) (lf 974911)) (node (lf 68725718605853) (lf 9150593984532266614870) (lf 68725718605853) (lf 68725718605853)) (node (lf 1859795) (lf 87970325725196) (lf 1859795) (lf 1859795))) (node (node (lf 123705863905425) (lf 878294296514854936) (lf 123705863905425) (lf 123705863905425)) (node (lf 16980123829) (lf 1144024266716463128) (lf 16980123829) (lf 16980123829)) (node (lf 8657838173) (lf 1044912086343639052) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419804) (lf 8560289126291302236172) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 8117306067439661121562) (lf 4764803079)) (node (lf 128104447385737) (lf 1144021520219095098) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 1144024267790204968) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 108863664291910) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1677910035) (lf 3473719) (lf 9445777888822361391136) (lf 1677910035)) (node (lf 35737416622121) (lf 1026906486611935260) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 9298276008120105762874) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826438324271) (lf 8781343808202534502408) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 4228112411) (lf 3309935) (lf 9445777909713082318918) (lf 4228112411)) (node (lf 2023591) (lf 1135030261064368224) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 2023475) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114405) (lf 8191048000041778364428) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528088969251) (lf 109964250284060) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 8264898035527627112476) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668512) (lf 12013928496) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050845) (lf 122056126218266) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 92919001325701) (lf 3211535) (lf 1044919782925271066) (lf 92919001325701)) (node (lf 128654538801314) (lf 16107765955) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794255) (lf 1008916279237279788) (lf 1794255) (lf 1794255)) (node (lf 9150666052579047833768) (lf 135805524607056) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 31338296188937) (lf 3260741) (lf 1062939679261327396) (lf 31338296188937)) (node (lf 97318390276241) (lf 109962438246440) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 9372062987713613070400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762365821102) (lf 792708306576998408) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 999903581619609750) (lf 3219847) (lf 8560289170271767347292) (lf 999903581619609750)) (node (lf 12416622745) (lf 6862891440528599253016) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 990866690986631176) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2023655) (lf 738667310071709708) (lf 2023655) (lf 2023655))) (node (node (lf 125905424130181) (lf 1144021518340046878) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 8265105201110486532124) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 16577822828) (lf 7047258149) (lf 7047258149)) (node (lf 140204578824415) (lf 108862657576996) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 147337511141389) (lf 3178785) (lf 738678305187987488) (lf 147337511141389)) (node (lf 15906218149) (lf 1135024766928781398) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 6862999539014284247086) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 1071986465699643500) (lf 2056427) (lf 2056427))) (node (node (lf 10404369013426366930962) (lf 3211601) (lf 9445804912619148918820) (lf 10404369013426366930962)) (node (lf 483379) (lf 954865385248292922) (lf 483379) (lf 483379)) (node (lf 104576584825608357357961242) (lf 1035953272043389028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153054011731804336) (lf 8191345235418162102280) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 88521357631633) (lf 107214061830190) (lf 88521357631633) (lf 88521357631633)) (node (lf 2056379) (lf 6862972505321892069400) (lf 2056379) (lf 2056379)) (node (lf 9371954918371161194654) (lf 738667308125552652) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523833435) (lf 8191246158425383026700) (lf 8523833435) (lf 8523833435))) (node (node (lf 15503515811) (lf 963877534184423468) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744817) (lf 8264925058224903012382) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611172) (lf 738678307805233184) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889394241) (lf 13288210502) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p40808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a988c67d0e494a0e28092829107233444152558ec24952987c40106861dac41a530d8b3e14a2985c50d02154c260dd8264a56716d495953078fc21602982c03501ce08ec03b53038fb21b7a975c03725d54c0620e8724a5ff19ec97ec27d24054bee0da825ca5f306d40f252f78022043297ac46704c94bce23d8ffea5e300dc0da92e0a5df143408752ed919a216a975c27d0125243e4af890ea5d319ec36f52e78cf609940108468a5cb16ac24d52e38cf611a2970c27d03c94b7e2808580a5b714043ec92daa5bb140496dc5b10b014b6633d9202a5af16bc24d52d586e24b4e33d8264a5a316a424d52cf90b62334483849aa59b04ac04652cb804e01f2964c44f25494b1e3b0875d0b094b1622c845525871d843ae857aa58306d401152bf86661c8430e492d925a108a95ec6a70d460ee295dc12d035d4ae60138056a56f0df408552b5836a0992959c7d90b011ee63d687b90e494ac63a08d3aa55f08548ee52ad84f64aae0da81e8a54b4a9403e4413850e0bba200c40108260d0a954c457254f0c2c1848022a54b466c34752a38b3a16ac85452a18b3a3e528edc027043a476a94fc8350da620ba454c91911514a763ec882aa5334a6494d85910b3a459294dd299229616248a952998b2616a42cf9142a52f11bc04952958832464c1a18439087607e42448023095213628e2c46b23894a4e038806f06d203aa948c1f522fd4a3e2d2849a926b246449a458386d203ba2bfc58308be15fa946c46108ce15f2945c6d10d9611a2944c0d109b1487e3ae83dd243d1f9e3ae87e6a50f015442ec85d12ba2122942c32d06520582941c5b30a9123ee47d8452a50300bc93fc49324fb108493dc8db11fd49e6017927780fa49d6249927390b6233448351ed8eb647b2426c94f10991dd63ad83670ca21dd2938c75b0ee948d6257854292d348d44b4526f90be49b64af8930a3671d6c8d95221a4420c42935c36d236549a63299260a4cf0f5c409841686eb0bfc07a8374a4cb0bfc1ba526392d625a2930c75b06d61dba92fc4fd028203ea92ec339082d4946928807ca4b7217c46dc95f11b549664378850a4af00bc929807aa3db195c8f652558946136a929c42124a3216c46688e2a49f23a44a78860a49b24544ae88fc91ab235446b89669163255c45848c392d6230a925c63f249307f430f486b90d60c42923c8d107d949162f38724a48748b418852198eb60dac90c52418eb619343b7523f8eb6486291ec75b06d61cf4329876ea4770f8436e51a9843e0c948d48888916f1d2418c4845908a22da188c2fd062148e63ae87830fc548de0a08fb2a46b25ac4a8488f9286223a919c523246303d47de495592ae2552917c6470e0148b6457895282bb07047e4415982b20ce40ae522b85ca1c02914c84511a9489e8348f97022642aa494c943125148963ad873f24460cac3b749458eb61d0c1b0876e908f211c4a2870890d722bc43552238b8e187a910c8d1115f258c457521f8f1e1f9a45cc84711720c92446c9571119248e4b58922a43b0c948d48868a43708043678620a4331cf43b7521782323eca90ac74d0631484e46783ec90db045c0898fd09087210c4365211860e1d743c7872486330c1418c520f878a48363be8372a417070c10f5209924625ac44452078f061f92902c675240706d412f520186d247fe06680eca3cb06cc1024d3b8946130269cc507021130c63b080cd094613625d4c75b0e7e2ea2617c75b1a710fd61fa83252352233a2ffc75b23c917e63af81ff0b9a1872078c5f90e1a17fa074c0f1065a03a2616cc31185a1fd46174d3986d61d043b94cd799ae34e43f98d3aa3fb1d2c2fa51fb86d20942208c41107fe0d0a8fcd1d70bb224b64708631107f20fc49651f7852e11bc01b808ea3eb47448eb91f3926623764a788dca3e30d9c3ba4439883210e28f7c75b23db0dac3ba51eb86c60da40d644c58ec21b2c23484a70ade1e3426c83390fcd12f625e870f098947a6385871b0975478e144808e9143250c4504baf8616033c8c9425383fa1882126c24d0656094a5d4c36b0ee52e968f18ba5175213845d751e786da1dd28f2c36d0ee5478e5d08ba709c62e8a5d0c4e709da2e828f0c2010b8e18728efc73f0ed94776016826923b701f4453c2c310a6257c45351d9855a1b728ebc5d90056108a8eac07d23a7215441ec83d11ba108a8e8c5d90d19473e42b91cd927a24428e5c5e3084547262f180310845471e014821900ad471633a8468a3870a1435951c191c2221e48c8886a37f142439251bd808a46ee1508098a373143423451b78062084c8dac03f00ad46ce39e8770a3630064009824500e146be1b28416a35b258c4a348e592ba23928d5c325115a46a64b588b8a34f011404c51a5847e01c28cbc3e30f06465a8d1c8512343257442e519f81ca0d0a437c95d10dd4676438895f10bd466e49a891910b1466629087330f450dce17f8372a32f1d742b688090fcd465624686e0a3271d7c0fe8342a323075c0ef8022a31f0da406684db230a03b4244804d00d610e28c6c3c102da0fd28c5c365033a03ba8c4c75d0dae34de1008622989734dc3148c4aa30f07f430e430f868e0bf40e3830ea30b033426c4231848608c41a14d218eae1d646905183877a0efc6445181868e0fba8bfc5c30c112e161a383511709) (ReplayFast.packedGroup 6 0x1bcc179540da346469aa05c97300d950263da8724a80f11aca02c7bb0d5d4dae145936aa80700f402b540187ba1e3c3f552458bda49129ffc5c70c3923ce2f2892111e54ff622a84610d654fee4948324a7f319bc9fbc6e90d654fd637985faa767121c9d953718cde1b9435940ff89f603fa9b5c0350dd2029411b82f326d60be4157919f26e14fce27c852aa33f039c8cf53f189aa03629f7c8e325da01ea9f6d3eb08414f962ef93e4a7d7239446c53e98bbe108a9f3c1c308454f96211860311b2239421653e38eca346a9f0c6f30bde1aca9efc29b240923ae2b0891711d54f7647393dba68201ea9ecc8e510914f5e01588dd274924ce01b8289011520f6346883d12654f5611f806ca7a71f642bd53d186864f3e06780d300454f3609988d92797468404b53c98f361a4a9e3c0a304ee4f14009808aa78b09dc9a853c38c2210d28dcc48d23714f0614d8098a77f013401153bd8f361a3a8ced33324060a6c1b88099233a03fa9ddc0290426015a9dcd38108454ed601b93b4a76f4d8c03653b584fa022a9d9c03d23754ec615682f68c1b06dc30653af814a10540d253ad923e24929d5c2ab06854ea6052824505ed4e9e01793a5896a10829d1c29b27094e864658970a73f18648f2539d8a1a25329cdc7d910614e6627d88baa72f180c2165393806a4e4a9cac20700ad4e4e11b806ca723009c03d538f805e10829c6c67b2717122c9c4c6110db94e1e01e8096a6e34dc4036535f891610da306c5e90c1a173a990c03d00a94c1e01e8098a5b7019c21b52c18c26081295fc07d00020262959c0452523132c215525f8542469a8c7c14124be46060038096a2ff199415086c69743184421c4973845e09041a1496b808a10aa4b1c03d10a2468404c4961809a1064960495f804e4d7a262c6d1098925762ce932092af128c8c7494f88ea12524a6c48d2565252e246930692931d5c94849478e9e13024a1c4f3174124e63ab917e8c171d5c30546078eae181a304c7570c111d9e3a987668fa71d543e947d18eaa1f4248ec6271a190c4e17e831291eb0ef48c048d7891a4b6a465c8d71195228e46b88a29123235c44848cd92ae23d2433c95710cd2106466884090cb233443248bf92be22fa006c95f001922164af888490ef247443b49219286248244cc9431131247e4b1894689ff258c27f40b392c602ca48cc96312c124564b1891e918b258c462489592c6225244dc96b113521e64b58878921724644b9483b929e20ea484c94f121123a64a788e89177257445d483792ba20da47cc95d127123de4ae89148e13253438448f592921c22479c94b0e1113fe48584fe88a723dc22948f191ea114a45fc8f308a522f647c8452917723c42294325917e0c92433c8bd064920e645d83248167219c059400d90720032420c841001920ee41d800c906f20dc00651a78902469a935c75b24d51dd64128774a4931d7c924524b8ebe492a944c4a92511481e3ae9206a4830dac920521b8ebe486a912c6372449488e3af9222a3cf1d6c8f351df8eb6477a8f8c75b23e147863af91e084a71d7c129443d883210f221ac41908691f8e3ae87e2970b0d4c5c247eb8eba1faa3f2c75d0fc912b620d84ac8ee71d6c3b9476f8eb61dba3b6c75b0ed91fa63ae87e881770c2c05d47718eb61dc230fc75f0c3d34de3af8d368c471d7c311461b8ebe186a187c739061d461e3af91868c3b1d7c30e46218ebe188221dc419087510de20c84368b9f10742e751858ec2461226bc76109ad137e3b084de89b31d8426c44dd8ec2137238bc717257d48f640b923ca40b09fc9024ba98c9a2ea2690c7531a4124f62578544922f24f448b538584e6480a9c1c7650c654e0646d884aa6ff09cc0f4533d847207a2429c07d10a6257c99e537d891611a29a6c50526994dee2e881e8a58300d496053798996114c21588f312be239a9bbc45508be151249fc919127d4dd613981e6a6e71f343635371881e4d8a9b7c02f04de178c8ea536d9096217c02a809701b604cc0d3536380924d8a9b5c3fd05620bda9b4c6010cb54d9e051846d02564d9613b8090a6b3027c9ac536380960d0a966c46d25994d8633286c6a6bf4ae402a835523514d7619288bd12ae227c153535b891a14042d9857ca413482410f535988da04ac9abc0330119213e466884e90b7216c466890709294d560908d38a6a7165c24b4077848a01d603a800f00ed4d4633d82ad04bd4d3e01f9336a35b0c9438491ad117507be11e834283cf07bc00981e6a69b140c392534b805e4752123c2470685230619288d7118121c64af8870a61319f498453498ed220d29a3c4430cb54d1601a823f03dd4d0e425934192be214a99fc0e101d22aca973c41b08d12446488893d11bd314636992e6989f1e343f34c45989e31143fa8c50a67b212c02a533b96222c243fa8b0c89b71d8426d533990a6257c425933781c2015299ac67f0e494bce24092f2a66709f4998c1b504c5249e4ab8926a65f19ec13048ab919a22aa996c21d23694ad633d92b4928f251c384532b803207a2994c01903c921f648e887ca64f00bc2ec91d4a64b12d425e8b2aa6471684295529381924a4a990c44d096a4c7e24d852b263b243c47f49319262257c47f531b90b62334483928ea63300bc967d2cf00f94c5e25a9256a62b19fc98853138376)) (q (ReplayFast.packedGroup 6 0x56d69b18072ab6730ec680862d1a1956c63328479117556be08f9582aa23544424b55ad84da1a3aad5c1330af956a68c080faab4f473c29555a591fe1252ad1c26304be0f641598342ab4313e423b88beab3f49ccabb559d90aa4d0446e88ff0842124c25785870a8d226e10f82a711362222acdc0450859566647f854d8b22124a2a3c54708b21532acbc59d09255656089826d00fd564e06980c900dd56460179528a97f00cca5f558f8f9a158a9b2c12f26c9563647b88d8a817467ca05558b850a562633a8262ab0f1084488852aab0b009c01e9307012e4ae402a83cb01820aec0f9895ea8170294a05558388b611641be9581821a55fe00e8262aafb12d4294557b807e10aa93fc59d096a49faabcc1172aef00bc03d557586fa0432a5fc46f297d55ce0fa862904451e1e0f281e90c8a251235cc7e90fc60ca438587708d631ac422d86b88c3b080430e47858f0a1e1c23443cd879a1f42ab8c627127155be007801903d92e8621f804d174155b6236812b0a8953f601685db29f955ae33d9384aad31e0c40487c8aacf1ccc29387a2aacb1ccc1a88310aac7201c1f086d3240d55863f98d0987860fc2681c6cd0fd133fe1e083f0987b4a2c3f24c3999fe30f461c8627186d33fe681862d0c5633fa681cd090c52340aaafc87910d1557623b8491249a157aaadc44f12021252aacc47b092a544c04c55578cde1ad2aaac7830fcd554e0078438a397028c04848e790aa4d0446e91cb11ce108a44ac21f04e2225444555518a02553e2468468aa9b00b4137807caa9711e424a5549929e544c8d351958fb24652aa3c03f2a8b4e5caa1d501129d55063e68d2aaa7f0464a7f950aaa7b168c248553b8cc61e5435a54938a8a153427b8795117624bc34751e3806e478a946c461251a15ec1f187e491cf00fc42588e700aa015c216835529254b9e33792e708d154e644788b2aa67087ca9985e4aa6f119c35955358a0e1512a99c915111554c62338544aa5f16c49e9552daa5649cca85552b804e54a608c807aaa4f21349a75525aa0e124aa32c12b28c94f4e24693d2a7974f2c424445388a6473429455238eb61962a90c83b10a9547e3dd85b70a92119c357551d882a0be2a8dd3cb11f954662d29517826a545623d950f0925544e4328906aa2322ec47e550f91fa46849c3550d826a025aa85c5a50925542647e8490a8f700a4a3d894f2a0f213c483400d801a02ce0598838a9eb53d421655058f76150aa81c4912a0323a448054ffa4e601eaa7ec68d233601f2a7dc94f29f349cc03e54f789f622faa7ac629236922968d088a4a9e7122421c54f18a1a057a499c0a112654e9601593a4a9df217ca76c8db084153ae33786dea4b700ac240938724b6108aa74c00900ad534e01594d2a7e712d49f948bd84d622f2a08c46f282122f633288bd2955539e8e081cca9cb12d4a71d32312221082a70c20705e5537e4278056a9a7534c8db54bb8a1652ea45ec93511795376460895aa9b700c42f18424a9b301142408096a9af473499154d590be243c99154d39096178c46d8422a9a30a8404d53f3a7e61082a57c033295d46ee24391baa99f11b4092808ca7e724449f954cd869a1d9aa65c5490a8a1d1c3c28724a99321044718422a98f211418954c58f1e0f743f254c38a0e057c1ed810ca98324643d054bf814252f6148808e9227219448954bb8cfe11a2a5cc93f10c552de2678724a5274a4c03754b589c210aaa59c135270d52c613b8092a95f0284a56c277011d4c8e25a9322a957178ca3f54a989e2293aa53c46b0d65091e06a84dc846708cc12354a58a024712a51c483117552868e6852aa84b06d4a1253f38b1e4fcaa4fc84b26824e42a4ec4d10959526e26784aca93307640115497826e13f407d54958bf210f29cbc47f272d524e0fa920912914ce601e9338a92300640f548a191420a9aa47c4d3095950ce20c9432a91b04cc04b548b806a01bc0398237015552260288342a90f121409e8096a90b19d413c86f30d654b9e20e92e6a907011424081350226520604b91a300f551fe332868ca6ff06d49bf547d8cde46e2a3dc219236903be1af80eea8f300bc2ec9477a3a601eaa3ac67b237151ce12f826303f651c61ec82b69743122c5d0546f8b1a14a2a34c46f28d151b612f8013012551ae2378297006e024aa34c2850125519e42e8056a8cb11bc05182910121518e134807ca8c30a84a2b545f8376173aa2ec743286d516ea2991a680ef029403b53d5806a4f52a2cc2a904bd515e2428141013551562db8548a89b00bc134944ca8a7217ca28d34100f9513e33986710e4950fe235943ea89b49449f4544b837617eaa24c6f5288f1eec35a5445885a0a6c30086dca88720fc3195441a69a1c943398468a87f1acc35b87bb0dfd4f9623f93e4a87b488c36e543b890a4c1aa1cc2790d654e26337848b0dca4e22a0ac485282950de1b08770a86b00740f454338cde4df2a18c487285f4f7c04c542da34250ae9ef91a6a85310b4a13d24f234d509613f81e8a84709a410992cb26864ae2a10c67504f2097aa0fc26700f95076013821927d24e0495c541b8a1e1c92a0cc925122a1792973c46b0d5e1ebe3e087af269a4b9c39253f78cde0a2c9fb541784d246dc9a192caa82b050404b541388de00cc04f9411850a023aa07c279048a) (q (ReplayFast.packedGroup 6 0x49c95b56c58a1215eab61c13301295b0618a823d03c95afe14d92fead7b084cb485611890a5842b5dc0292d21229645282c2ad730a0404856b788ca1b8ab5ad50709355a3e01f968ead670cf4124568fad1e253ab51d6a301315ac60268070ad5f01149cb56ad88b6098a98ed31d0a595aae32380f0ad53242448053cba7960152b53c03d004e125447f88fd12024d048d0884d2722025c02a81110266036c0d456a58ff23312995c00f26555a8e431893f0d8d5a8600c85f908715a7e01a937ead3b121c04c569b809a10e2b4cc5c70c355a5e3b28b1ead2b0974b49c01d02195a4623d803d092a5a3ea838056ad1b1254a8392b8a7b3043c00e825ca36b00fc8da93d9272d4aee20492baad1704a4146808aad1311b4092935681f7001c07d5687816a0524084519d84fa4672b42c2812d0704a4045568184f6480ab3fc22b03660792b3ec11701f559ee11b80a505f159e614a86752c9d59de2f985eb0e4959d61c981e6ab9b162cae65673881a102437f553788b254dab38c34d062559be17f83c7118159b61af80ecacd707d4b34c5c30c1504ee09d9386a9eb00ac47f88fd1202236c472884d29ea108ab33c479092d59968fb819928d5598e1be826092d712044b556238b560384b11566184fe4cc2b2fc6650cda23cab2ec66f08d655446278468acb725bc3e955e1ab965782b2cc5ef08de0a5c9b85445808a468447294450131595e0f481e7036e0c5c392565588de0a64048565389f6045407d55ab805610824b5c8e5234201144b58097098e56aab28c03d2b0a070c95c541d807a5072b27c1b506fa098a34bc46b08ce1a5c2a5564d807e10b2b25c26d00f924f6088893cac9311ec80a564788422444294564581aa1362b21c5ef0d61478631a91e0ac83143426780b9095958fe08b9316ac7b237420f563b8f7a1ac2a82c5010b625412ad3d5a700fd58e62d59318ac6f11e48135635803a02d45cecb9d02bd52260279488ac6749cc4a75535824a54d22c1c0650b0558c68c78850ac5f03242be44998b521262b16c76519d558ae0ce806701d158a609a906ea9f3124c13394f8a83f4d04a0f537d88324df28d6c5c32359589e0899576a787122c9e15625819a136ab11c03d08f65496a928054ac43003ca484b498c5a18a45a4405f807a017ab0fc42d2a021252b0ec4752c3716ac2495619a92201b2b0bc65504995856240896aac2711ec249561182824e1a3e0c03704fa023a3dbc7c10f6e40cab06c46d02560242b03c53b0e8e1f22afec56d07c61fa2afac2ed01561704af7c46d025e024aa79c4db29e61362af6c75306b20304433534980d619542244f6589b2250a5cbc28b2aad214e01e93cb00ad14d618383052be914ce3db934884b704b41da405f804e214a01cc7bf0071017601593b92c0100e622c95dd0a6a00e49758b9701a61034b054039972e5774afe95ed00ba119c2068835105e4a7c37386eb0eba1f6c366853300724d347b2945f04be09ec07840398a6a140c28384630e9e0ee413d825b007203948cf93630176081402f8022807300e4b0380ec8a6714d41d9874f0a652e5eaee8535095e57b402e85030a02117c1b2836901ce0d7c8c28835105e1b9c37586cd089610d4af7870d23fa30e4b068501172e583e1dc82672b81583602e835f06ca577429a960b85020ee2451c8a3125558261408092ac0f118c065c0cb018e008ab02d3630045580e93d8492ac0300ac02a55ff805e01f2afec7112bdd57ee23d8098a50f00f49438098abf300f46a955f7864e0cd407655dd825a5772afac12d081a1efc1d955f3842a311aaf8c5f504fe17eaaf6d5ed2bdf140c09687bf0982151aaf6c7b70e8257ae0968546abd34d0447f95b6955b2bb455684f115e5579e47e8494abcb463caf1c5912a11463e43791a1090a463a42dc85b00f957862ec8422abbf1b9caab51c1884647040e955db842a084c75655d98ba251daaeac5e7269951de0179476aba3192c4a1531381a2008a7b2c30903764d325d2c1b5006a07aa299c53317490176096805c9a2b185c21e4b9788923e7c7c084cb1a2a3e32299c46708be09563af875d0dc5034e3a7831880bb5744283850108c601745cb80d307b6096c9e7816081a72e5c02e95d101a61edc299854681a7141c28084632bb205841a080d3019e2e9412a80228a6714cc206874f07652e5e02e95d10a0e1404231840d0f7e0ee41da8547060a1d3c1ed81610682034c06793132699017628085072ba24a14009805d26a210343df83b9035e151c3a795d52bb60c6202ec27505025744280850700262e740b080d5081a1efc0d785470a0602a402e8b97098133ce7b285e31f4d2e5e3a08b9699df1edc3a58546812b00f404a4b9d87be0f6c9694b97972e33bc5cc84e7173933be27584e919f12e5e6778b9709e633caaeec7bf0a8d576e01a80a8abb30cec1ef8ba4abaf11ec04d55d588b24bac04283190771574e02284810139574620681a8ab9f1644ae6c4770931572e93d8494ab931254ae3d27b083d57169b78fdca99b1cbca6655c3908a259aae0c02f24a21082adfc75f0eba1b62adec029280556ee2338459012656e60098262ab6f11ec24a4d1f807a556268bc503098134562c88cee974b4b4c98483092699250e5d289431a2a13a42728d1a9a2b345c2778d1e928713c44a184eb1a29) (ReplayFast.packedGroup 6 0x4dcabd0c7450bf55e7e0179783129d5e76211979ba4f65732bccc0c901d55e5e3ca86b0af13113cbc454e78062539a46ac7f311a95ca691c9728ae4b1cc4b9252bf88f64afa92cc11724b15c463fe9710ac6b58d40ac579588ea542aa8fc46b2a3d53f613794fcaa7b11e4a9e53e580624f924abc76112ad49ae145926aa45b0d3491656e38b6a5b8a959c481256500e62db8038af2700c49f4576d80524fa29f8c04f27e14f8614593e0aed309fcbb4570385065db2b3fc0352cfd5b661e19702ad17028cb45559b8902566ab35c6292cd559c63979670ac9f09ecb274d1589163452aeec5b72bb94d962369364a73b05349ce49498c522522b30c46d2db1517e33a9660a4ab19f4a2f40d386be034a33bc0cd24a9183633b860ca5131d8494452418e7e4902bc8c4610d695e3e93d95b696ab161c2a44b1196a62c443fe8b54af1b5e0c24a578785520aac8cf56f188d65bc2bc2c0a508120be24b2c88f12c95e0e93d8422a4d711ac12286f3006a17bc0f393f703d206cc0db86b10f765e0c00c926aaf0710fc3119777a8ba1962935c07324d61982b8ec47b0b524a02a64c48908325292a31c2670ba21ada8f2c507024215226ebc3eb058936f61e982b69b6f23fc9724d498f8e5dc217dd7831ba2372417d8d491bc220ee235802f2a9623fc9a088db00fa108c13385d10cea20ea6a4d7831ba20bec69fc46b005e19bcadb88ff2682236c03e842304ce174441dc7c70d6d0bee41d8d4928c636dc01a802f06060c046ec971d04ce09b46de82372ad606d4b70837703d237842e8848705f6370c02294c885f7376469f82fb23ca375caf08dc8a3cb25849b18237006a10fc03980c70686185415491e4ae3b00bc03e934111fe56dc6e45463805e518c6ec85e304de5c74bc254638cea5e0c6e8846b005e1f1c14186b50d6e1744bc38dbd28c609a442c88872eed5e1e01786e91bc23724bbac4232a4349ecaa5483baf0637440178303060200f441b88512596099cbba8dbd107636dca0e826f1bae3764379943188d61f1c6d7c6750d6920eebba8dbd005e0c0c180803d10762184a9097831ba250c46ec956b1bc2121c332809711e204cc07b92b71b5d50c6a18956b1bc150c601e9430aeeb00bc1818301007a20dc42892cb04ce20ec43097872eea518c6f08dd91b6e19bc901829b260e11ec6e4578b8cca1b12abfc37d2afe041abc4c4f90b161afcae6924da49a158abc3c303060200f49d9883b10c15e161379776af0700bcbbf8dc8af030ab4b31577f88f649faa90c303060200bca909576a47748ec36c5709806a5c22bbec50112795dee9b1806eaef30a6cb31577786020bf401681d0927b4e3c49e9576908311ec1818301007a00ac24a8841120d5dd618183012a42592abb9c81924d5580601f9600ac9b11d4b2654ab84d652aabb8c507024e152abb7c14d2edd0dde13a837705560972bb7c50d023e0422bb6c67506ee09829cbc5df28ed46f60228481272e46f2bb5c675240a0f64b305769806a08fc0da85ef03d1477615091dcaecf0db43b8576585365522bb1c47b2b2d5d86017927eaebf008412f575d891211a2badc5c119ed5d6646c88e32342213cac2536d807a4db2babc055079607cc060895ea7af4f5c42a54a78cea529abaac4af2b815c3623b970caea700f4a43575184da4c9a980c41b26015d3e471884f269d5d3610e94a323ad5d2e015927eae930a5c35b57478052084cb475745956213ac59857438e821db2ba0d6f51091538614d94e0ae7f19ec37691d8ae7b13e423e88ba8cf31b7436d83e30cf25cee2b687e6ae7314042d9848d12d55cde01f9290ab4f13ec08b95a6ae6b19d412f573384325aeaa87c47b2a1e542aa9ac46d2a69539ea738422ae63099c12f570d8b32124aa6fc485012d528ea6f88e2a74313e4a5147818912123430d45398a7212f2370c3c90f020dcc9d087d08db71b8423086daa45b5c3491694cca52311f4948572f814647dab96c5f508d6130ab95c0cd01d55ca63f4921f07ae0ed2ab5c2ad2ad523563bc88d52ac15c9e3be87a2ae4b1a243d057238e5618b4b90c3570ecd5c7e06a8160ae3b221c42c807cae37230c9065719918622b2b8bc53f075d21ae43580e2ae2b07cc10f57138e6a0c42b88c3530e521df41f888d591aa1e82b87c65323dd5c3639783129037206c1b391b2ae1714fc2e05709846e07a2b83c73d0ed95c161f087e8ae071fcc3e9c7790fa55c063d1891912a55a8e24396a2adff16cc0d4567d892e23fc47e934123424afa92cc4fb2cfa496403f56fd8f7e1522a4fc027007a527c02b4b978dd22e5ab7dc35d0e9a077418c56f78e865bdab7cc0410086219ab7bc3610ee55bd62409444ade71bd43de86b4ade31f1c35a56ef91ba23c2b76c41908365892b75c98d0045564e40291b2846701c4ac98232add31d9459e56e78e8217fab72c201056d5b8e3ee81510b014e5e92793969237219448d41fd83fa092a07cc1350226026c42f934110e201ec00180f8adc300d418a823b03c95b7e019809f2d055b76161834f05895b6e14095eeadb304bc97556d7824a024ab6ac8fd129d5aa6b5484f4ada701bc32a806cada300b4a3156cf88f600f410e968cad9b4ecc8d088fd2a9555d62839574ad9701f49a088ff2a955b263e28724ad8f12140a08852a8cf519c9d952b78a0e)))) (q (q (ReplayFast.packedGroup 6 0x4bb4abc9062b217217c46d988cb20b00f411c83dd0dee105401792cb2b82214442a93412342213447f8055320263f6c7e84b5229163fe25a95c087bb63fc13782670b6e1bdc20a802f007a0f74b6187eb007204b43df82ad0a9220d417884550c865cfab61c267005e347c14d82f1279b081cb4847eb8b6e1054870812d0f7e5774bfb8487095e034c21093cd03510f7613385b70dee1054299802f04720bc414d956b0b6e105409687bf2bba096c41884af07ba1e3c3f58d3b0842140494188d908aa4684b61857ca9db23fc25794eca747198c9d19306b1ff00bc03e936f2b8263fcab5802f10aa213401e8055268223fcc8259098266641e14d8094b1ff2154426802f007a01549b7934111fe1bdc20a98ff320b64047f05903826606a24afc0c107960a8c4af58ff805e2154426803d00ae081c02a934111fe2144c7f990189de584ac7fd1a1202a63f62439307053663ea473c02f11cd63ee13982f0b1f3122c308973eb1ef4d0446d893cb1eb00bc47192ed0102236433298890a3e624a929c02f0a861524257811124a563ce25a8fd08d871d543ab86c2b1e3141c0938548a66b09949849334b1df53a47f058eda6de3b4ac75c45b2c9d63a647f93412da23fa2c73c4770b2249e2c72c66523a15f4e80797d31f75638e0909802b1c306d413d812d04be116c2a458dfb1b64d2ac6ec59b07d605e2c6dc5e30bb24372c6cc507021d635e3a285fc914f229cb2558d588f25e2ac69c4792fd1634601795e091cf11d447358cf8dae15eac66c26921a9597e335965eb19719fc12f58c986b60d0aa73c5df29cd631e46d91c8b18b17449a5541f805e5e7c4a785d111fe507c0f458c3860e0c2496951a5806a4692c60c1131fad5a0e01b9682b17f23649d257d389065f4ac5ec5b30a02252ac5dc1ef255562e6b27837d023e119c08558b78da61b5c32c4401880206aac5ac47924fd61062ce9841316711e4a8458b192621242c57c0f1168562b623c8f0cad070a4cb4158ab8ec21d742bf58a98c0618c2c53c5a919ed629649085e4b14704842a35857896a1674ae788ff30ae5682c50c9012b9d627e1dc8257076562762c88b3ab1374a2421e57c7806a039cbe3589992621a4ac4bc7150175625693f8f98b127108c8f98690b12319949d0588f8f2a151ac46d3a52019622ec2e8422b113199423f88bab10f199423f88bea9d300ac8e485e304d6084c47194e7109e53a2c42c4cb14ad48261eb87e881bf25240fa80df2411620e25a9114b103186421e587faab63f22c3ec94f2c0311d447f88fd1202236c472884d2c0256aac3dc44b087161e646d93a4b0b71744c2d58779182127c3845875a5ee40eac39d2f71f8561c622d92fcb0df06dc2e7586da74a4072c35c7ef19b561a61069418b0cf162c7635865aab63a82c31c61108796186332868eb0bf4bdc74e585d8ba24aaac2dc207255700dc13e92aab0b3198c97e585788a2236c4879855883e1a0c29458538fbe1e4ac28c5d1083d50662e194190c11613eb91984d92522562b00d57b09ca5802c25c44b1639612648f89251291611e0159527929e549c48058458cca405296ac01d01624b52c21c00310de594aa71c4b509f60454a71584189f656c2c1fc665306560f62758a7ab07724d434958398bc6539a842c5e30bb24212b01d603239160de3ec85b1106560562f19814b06b02d401158338062178c135883cb0630c1418481eab05f1694888582d806249fac15c441163960a618283090e221c842fa81eab04f253cc12d27b2f254dee133937ab04708ec1158342b043472446e89012c39607e0648342b03b00c4af055cba39211d4ae5581b896a1674c0cd603083d605e93d91c8aab7472401885e304d62374aad883cb02b199441e581391fe236cc08d1c91e41603e2cc92a2b01b00740f252d5a5aa0402c04c4fb3011602e2f1898ea8db11b4097828128d9602608a852aadaf11b4b6b52c183724b020bbc3eb0b3605dac03c01325a556ee0da95ba845b56c447e41ef845a07baaddc37d04f6097297bc28106fa048cac195bb25ee024ac02c1253007141c08558018bc609ac34657ffa512258290bc8f9125d21b643692171f7952660f19498affb079c1cf82f8a86b0044a1a57fb860a0c240f651cf805e045cbfd91cf01015fee27d81170a595fe620c8445130d5fde20483b8afeb116423386b4afe711ac35886970d6d5fc623c8498a4a7494c04057ef8b16168c7874243881e090c17c57ed896a374abf5c28f294d5fa6017885a9d9f3b3c2d18ec4a87319d4a1c57e788f211d484f57e58b3a3f42bf1d0c30b2e42dabf0c58b0b4642e2befc75f08795f762208070afb70a3cb78544188d65102bc8c4552f215f6601f94f4afaf5e0cb8657d588ee5f4e27e88baafa31bccb2157cf846a5ec2be6c4fb09f24172be5c30b060e0432be4c4792c9145962cc85af22c94d4e23b9352af8f08ec036541b8a22506abe2c47724fd5f0e21097c1a4f6126aabfc6752afd5efe33a86b6af7b1164bddc4670d6d2576ac88119268223fc4ae950aaf7323fcae657b788f25d82bdad27500f55ece00a802103c95ec618a81e6af5f115423086b6af5b1c2c38c85faaf571d8406a8342af530ec408183b8aa471d7ca9157a78bbe5dd2bd2c11328ed512e33a826328be512abd1c46b0f8e04b494153738906) (q (ReplayFast.packedGroup 6 0x20cc37690172d463a9a662c7ef19895a8e01e826708120bbc14d802f3072405404c96a310c2642c3e6884d201e4c842d980db2575353611c8267005e11eca1d95b711fe23f49a088db234201ec21185d10d0a22ec27b81e7060a04446a681b508125f3c1bb82ef05360aa404d834301ee5a1c74e543b84ce347c14d840905dd47568ea93b1b2024ebe9b78fe0a7471234b9f534389de4c828ead90123a94b2696593432641475611c90e70dda3a9c9658851202a46842438409050e4c1c14d82eea1cf08e441950dda5964b2442c8851126a46849d1868e9c4b257c9654e218b524c62419c4091c491c4e46e89012fe1145e2e891d487bb10c44a141d18eb61d74419408187ba02940e8802f0a2e1bbc0408e2104ce09bc86e98db21c2108c332848711c2236445d89350d161e5438990d9274213ec86d98f520791c4e2db92bb025a1c4caee50dd805e11ecadb95e111fe23f487b934111b656c403d8421095e1474aee90e69c4300bc73c98db0fd7611441e471381a65fda040c5170dde0f7405281d1082a1a0401a82370102099c17787eb036a0aac15492ad03ca0c143a6919f0e2617d23f5c0a5046e4e4c03a804d08810206052802f2eb21a442ec8423107a2364471844f0cc619948d092ed010209cc90182ab02220a6cbc39393275e00ec099809c8d2300bcbac90108a2f0f7405281d1082a00bc28b851f04ce09bc17c82f5040e0a6c34898db21ba108c15688e121c224d449f883f0cca121c9b0868b0c661f2c3ca876310591a46137868101e200bc23d95e1055a43dc33295b7168623fc344934111b622fc5a6807b08421efc28e90e68a3f39e4c6f451787ba105471043dd83a21a441ee802f31b6108c47089350a2e1bbc28f8ef71da64ec477d451f805e108c47192ed11c224d446c803d25964dbca3b826721c21fac332848721b222ec28f868a8a2f63b401798db0846238c42792ed11b2468420a803d25964dbc02b826721ba081cc4982f10b6a0a6ca1d90da87bb1a440e885170dde00bc80885d90846238446c893507ba5d5cc488efb107a1a2c24382670f2a22ec27b98e11de64e8427d8ef51d6e63d60a6811f31cb0df498558e1882a638409682dd2fee4aec987966c87bb00bc2ec842311c6213c97688d92342238449a86ef082a00f4965805528f2099c06d811107ba55e4c1c8097026606a440e83b506fa3eeac1cc4872c910f7601e86ef082a0f742db900c87bb06a40d7813305ba025c2278487090a1a2c8a491510f2a0f724afc487007a214442a91a1109a025c04c895f00a94c3e98781aea73f0abc9cf451783a21a4480885d9005e108c471884f11b21054c1c8515264e099c28b98e52ad66242c72c02f31e9145e2ec802f0846238449a88d9312655ac77d8665090e22ec34584fb0a2e147c75b811f17d160e680885d9005e108c471884f082a60e413398e50b6e3bccc7ad56b007a4e54c7e58e58bb200bc21188e1127e1054c498ef30f7e55ac418825b1df61f2ca00848726c2140414d98e0b1271764017842311c6213c46c91a1007a0154a3c805701b6044410381a932120bc2c1cd32720215d5e332956b1df54ec613798e4a61f03240d551f58cca47d2348c69103a239e6017847b2bc225969b78fe68d2307440de956b0d2200bc23d95e10f463c4c33295b711fe4d0446d88bf00f6108428e84af2bba3c023d1c02f08f65784adb884111fe241447e890111b624fc8d0884d0846561434286c31cf11a460e8956b037a00bc23d95e1057201f442a884d10a2468423d96cb1bc23c4c73c803d260e025cbab805687bb1404c7041d187ba4c3cc8d992527623f842f18415014a1bdc12282f904ce4ea414d86250fda0ae401791c911c22364471888723424bb404081110d2214542db82ab035e06ac09997870cca121cc4988bb013a1dec0048043307207441a48735044a25943d157879cc2398cc934691805e105405286f7048a0be413388e325da020408888d911ca46849d4829b0d2264a4ae99615026606ac2da9015311263d42ac91428d230914052802f087e01d480a8665090e1a4472a8e572f0d64a6893911f0cca121c3485925882a646c05286f7048a0be413393a9261e4dbc1569924b24f0aa48cf5925805e5b2c7f559238f2a1f2c418592188ea5d829d8c415014a1bdc12293b0b23f4c24392469191c22364471893511764bb4348851f010162462da85b71df63bd4c488ef2b23b2394959591ba61e0f74c8cd36f1d41644e017977eb21b506c087530f84721bdc20a990d3226099c178956b05560aa42db8533025a1efcaee8535106a20c41da875b28024c3c69d85012506053c22a857ca75b1dfc9d65917895e49f693e8494b22b218447492b2b2276434c88d5c1321f12bcaee590d87ba1bdc20a802f321a099cb3d8ea92efe3a9ac86c3dd0dee1054710990cad6310fcb58590db2026416c7f8ef2b20300bcbacc47b10b54ede8cf93b69c4b0a1c17c4e2184e659ea1eec3dd0dee189420a802f320a4dbcc8082672d8643647108e25321a438424384b52eb21082c86c2ad0cf60bc4bc08207207a045ca4f5901a6de00f401792cb2b8221549a0884d11fe0154c8084b521b16416ab5823907ba1bdc20a990504ce5b0cc7e56a3807a1994b5158fd85e20a6c017990b31fa4c1c04a8421090e04cc47191493172) (ReplayFast.packedGroup 6 0x4b2c42a884d00ae081c9b786250572347c6f680e1259137b67018e071c4a429a68fc6ed050e0bca446c08130750fe69b7862504ce4ebc11c8d1f05e60bbc37683f9270a06d433f825d0fca0e1c1c681e70c8e19145908b2315f62c7c3f7922c8d0b0884017888d2eb211ec9b7802f04ce3a8411c95b711fe4d0446d807b0846108408885d10d0a12bc0f38ded117d2236017847b111a4b249edd5c121bb13bc93c488d88f64dbc11080790102029c312802f04ce223411c82f30dda56dc42088ff120a23f44808dfd11b624fc8d0884d0846561434286c31c2922369b78081005e18944468dffab6e37f623d88ff11fa24049a091a1109a4e449c381652641223623d8dfd1bfe4372110d86b04420a6cbe99559008a3a92110c88d1d4e223414d803d04424b2c4288855234221349838487010200bc1569844844301e404080a70442223468f93ae911b088403c8081014e00bcbe9847b111a5b2c93c82ad0b563b32446c02f01021bdc9b7888d1a3f099c4afc40b2f0d2236761829b08162c2cadb943b11fe059c9ed422184423a9cc1c82219a3e5f4c0408079014e00bcbc5975904722b7c9b7829b0c4a0ae4017895f05b656dcaac943b160e23fc02183c1069e4d04110807b111a059c46983ec9a3f347cc35d8391d4d611699b90a6b0730a6c1569838b07700bc964936f01c241fa68fcd1f053600bcbc597d32eb2257e11c802f2b6e23fc46d84230ba2257abc5c29b01026404be9826f1d863b6cb8e943b274604cc09a92b71d69347e14d86ed05a20b5c16d86470c7a1944bc58d1f1d4e60e6040802f202a121c94380e11f9d347e14d98391a3e3acac1cd43526560a6c04097d300f2029c758802f0cca11e424a88ff120a4d0449f807b0d8e0444be785c10b7e122421e85691a723a740898e9eafa70a6c68f57cf8f964cec3fb87f916795e2e376978b31da0204017936f21c241fc0708487250d5e2ec80826f1a3e3a829d4c4150dee4ea2bc3c2390dee0be2bbbc79507615d5e14397cead87635449f969f920a552a209c4090825491e4579246ad3b09d4b4e48b7876a22dc1d755d3890a22eaa5cd83b10b14f2e11c80a5006a5ac221dc04d0875495614d95ba8d230e4c13143778c1e4952040c081264e0dda27fc2372d3d0dde04084ff0d21020627f93cb01025d5c0da83772ad6099ca5c86810df200bc2ec842311ba2404adb88e1126a5ddcae996c3202d5dde01785d90846237448095b720295b0e20487952fee5b0c1da5757a79613fc0409757202135a66b48d6706855d5eab5840904ce06f434087a30df259ec756573fa912135421e56c386fe25143f28cd70ffa61aab4ec2a905dd574e332868aa79713fc9e5851ea763178c9d854b9822251e29e5ce7904de3f829d8c5d91fcd439e01e93ca924b1d7436d422d845a552a3f5c60131a913fe3f584ff0102249286ed5b711fa24048d0884d2b0938beab59838924b4dbc0528625005e24949d7847b32321024b6186ed2b6e210447f890511fa240446d893f2342213421195850d0a1b0c7174de591b623f4480842323422134b284d4d9096217cac24925814a1894017892508f610246a696c30dda56dc42088ff120a23f448088db127e468442684232ca21a143618de49a9b11ec11c8267005e56dc47f88fd2682236c03d8423084204442e88685095e079c6a688bb05ba37b627b851d1d5206d4901825d08b60e4c2a54d4d805e56dc47f88db0846174411c826705e20a6c4afc47b04ce079ca2e86610cb2110c30086112b6e241449f978b1d61249613380a5124a1bb405282dd1d4e00f480a84870cca099c9b78625005e56ec6a6895f0ba2108ca3b88e111b2238c49f91a11176213c36180972b0a03dc6f6495f825a06d412e920308ce116cadd823903ce0e4c4af4d4d890e19949b7988d32162384471893f109e1b0c6e4958492bf1994017854b250612bc21097d311b124962048239005e0bc414d956b1d4e40543328487260e2194471894108461b142e886012eee079a3f5d3b109fe02940408409050e08e49a585d103ce00bca2e9759047200bc03e88512342216449f934b0ba24dbc31282b91d4e1fac37690dd202a1a0c24386c31b92257a3f5cea705e2198432c829b088618449838487202913fe3f5808121ce35341378267005e091427f84092f0a0bbc376892508f656dc47f934111b601ec21184210d0a22fc28e8fe2924b102471390e31c46436487084b50b3e1e6c15482ab0cca121c229919f09f613e481e90db023e05340d244ff848a09bc1338625005e1454204978505de1bb414d94b908f656dca1d955911fe241402180452682236c49f807b0846108434288bf093e03dc7f5978b26c259a4492877f0ab613faa5cc29b025a102471390e31c46438415482ab0cca467c03b92bb034a10fc2d98133219a436cae994b926e5439e8738d4ca87711ecadb95130135439e11c87eb04ce439c20482ef053655ac01793cd0ba2191c21191a511b2237401d91a1120256dcb4e9014a74712d476a47eba74650ec01797591fc2178c3f553a3a87635345d0802f2eb23f847ff91c911b22394acd92b30c024e8c80756a3896a4002a1dc2391a9a00bc87397590dda4f342e887eaa79b00d495651d588ea12426a6d1d504de35347f0826f1d4200bc9e6943a9a9b475404082391a9a))) (q (ReplayFast.packedGroup 6 0x5946aec81690442404c0889651046e08846ed8ddf014a18940178409082620cc14d95492876401c099804d034a06acbe380e50d0a1be4bbf85b7203959461108fe92f26237448095b720255766110901304425764b288eaf02e23f5ab28c02f2ca201ec9a088ff2b6e5a52b28c2211d5e5944b4ac221202559460888221005e5944bbf901caca300bc20496510846174423d803d04425a44adb820711fa24048d0884d012e4c8409980db1c0e06a47e185b302824092b29c23504520d0aaecc16904423abca0e8fe8a30304d48c09652a9c35f04bc94321ab5e646c359416982d20c84808802f16ab5dfc80d4321864205a401790112eb256dc13388ff268201ec0888b54a6d3108c2108dd98ba212bcbf9432182d2088481541699bb205a49b483212b823794ae0963931e50c86190900d1f9e04646f29256864300bc19085d10846237448096130b565f92190c2670de600bcc9594e112ba40842d79613287223fc9a0832100f55386bbf8fd0a6d3624c6ec431d85160c720b4cdd9325a05a26a6c0b9021905a66a6802f02d201f442a88dd08461744ae08dd9290a11ac6f2c4b5201935360b48dd926d204ec44ac02f2efe3aa2190c1112b0621b218ec6f3047217bcbfe97d082d3376403c9695014e05a47e79893323240320b4c6f304ce22540b48e9f12ba3aa20b4c267112a11ec17d8221005e0ae4a7084230ba264ac18e961302d225742d18fda82d311ec6ea8fd102d20c8244ad7eb2bb22d52190c02f1a990c7601788ff1202379446d884d063a0c84211940303862252b4ad89304ce1bcc01784092d2a3a9c80693a5262e23644718111022e46844278fbb312204ccabf569588f6102417d802f2efe3aa46ea8de509324084c9585d1084651dc08896509bcb00bc6f288fea8f311ac35897f52bb21522a28c7370966597a6eccdd9044200bc7eb901308f6257480e92e511fe51441338221005e23fc47e9341234201ec08881131f864ea628392b728f246c61be96949bb33764110802f2026377c6ed847b2efe40748d8927921ba639c2d49007204a40cc21f84890a024ea4b71992700ed46c612282672f0a099c110802f2efe407405282450dee56dc81988ff11fa5c742d488db11ca108c2e8993923622b7cb8481c31fd164e621f8651200e4accb0a902509c616cc59e593781c23f5a6eccdd90442404c110813b1d5d636e09992b6aca300f446c88e311ba4684427890131b537661108dd8a62346846eec8fd09313766809847b005e56dc47f88fd1202236c8d0884d08463abc6ec8ddd2ca11f16283812d06fa096c08687b30f8a007405c931104c5646e33a991ab26b045c8c75933851e6112c98c6f30d621acc9fc82f905e619c440d8d370cb164be379990aafdf5fbc77f85971e0d64b612286f3051e5e12557cb1f09e22abac95c28f2c75637e233854aa6d300bc03e885511ba637c21152c98ba24da286ec02f29f504eeae0802f259211ec86e40b3a96604ec0595929837209929bfc23926fd638611c98e0b24b121487355d982225762c8dc37d0d6a1f0ca25591982324c5ac85c5d128716426284858496ab00bcac88b54b20f237448092e4b20710fc21b58fd85565c0a99bd7c108453536a3b807b293e4d040e18d4c82d311ec0178dfd02d2124a6ffc84f266d05c60178dfe82d305a40b890e6b1db54dc2879244b1c317bc9bf54e191b2238c8d0884f29c1637e2e886f32fd5636e990847b2c26025c06d858732052d563e3846b31a6611423384af16aa5f0ac69c7c708d61adaa70d40329c24c1ac64c4d10af9624e37986752fb5624601e809500ae0a6c10382f0b11b4684983586b92021262ac7c48709fa0504ac758458f8e5fcac1dc5d109fd60e609e94d8afa71384b0a544587ae1b7a87cc481091a5112342c2af21f10fe61b6979884431a1411083f9318a13fabc5c7110ee1197e3af875b0cbd4ebe2d592788d0b1a149d783f92c7136de9a08db6af0f102c17c55e9860a0c240f251d98cf64762717c53d09790fe61fc8e2f2bd15a4e25784ac9c5f088401784ff0ba2108ca3b88d9022604648d097871c5e3eecb49900caf0f00bcaba55e987f20204af48fcead2756eca3c92b6abd300bc11084ff2b231744abad78f084551e6099829b013543e6158834287f309bc1fc94791bda43e47f0547984de3f84137826721f204440898fb50a0e4adc1be8133021a0074a3c825c87f309bc1fc5479853650ea87cc02f2bd201ea87bc6ed055a0bca877d2732b21434e0939574a14f51740f350859d3e04647544f1386fa598c12e84672d2539e68d987710e82152a6f6c1191fc5239e18298c88f470ab496942218f463a9c11091d711c6213c46c91a10f4600bc9b794791bda044c7f08fbb264256ec0b2990684431e8c11090108f4708843d188e71cf24c9c473802f2d9655ac78948e791ce3ab4ab590a691cf09bc75047a384421e8c473932731a655ac81648e7805e01f49a088ff0572634c99388e726964dbc04090f7210a434c96b970d091643e487786ef2c931f64974c2ad25d11e8e1108e792ad64dbc3d150a7805e1764af097752c9139e61108e789c4b11ecaf04e07850e049ca1a8d389c0723944284ded81023f3a68fc81928b9223620582f08d0b4dbc1fcc0811f9108863428ea70d0a01e404080a704420fe4446802f007a) (q (ReplayFast.packedGroup 6 0x4acaa2ac7bb28a962868e698a0b34f5fd42a459a58056588acd1c48d0dc61b743ec8700aebb143420c975cb3430a64af7518190e246848c0599fa34246eaccec02f09f622ec4289970ad7304bcb5c5649891a59229cdc5b5273537fe9d2802b007a37fc471599b853266663de95deb32f00cca085995822e4e42cc9c4792b2d66462e882830d61663e09192eaaa0b11aca8245cd83fe173430f598d826a5362475c485099623acb0a598b904a19143b7598986ce1cfc4138770b30f1ff49165985862654e4111598386960c4acc0c64523bd61263ab85c330911c8e3918711097565fe94c8b31167a138c5934b0f8fde2c3acbed7cf1681173e33885cea9eb00fc23a94f5092965ee8dd9513093565e67ea901b02323cb2a48c035292201ca2b5c56b0aca11a2cbbc03503d20d74c119363306965d623587bb2bbd65ce67b8c150aae343acb8c11700f565be25480d1017565b613b91caa9bf00f4a6f596b8e821dc2aa1d5432c9965a607980811bf5562e14d8309060e09cc12e471d9bf61a04079871d0e220c1c18284092b160a1c09687c90761659e094946ab2c711ec983595f891a4c0aca8c28b047217bc0f3594f86120c1401b829703c9352e14a8d4ab18704a4b2a561b8242653aacac66f08d65542ac5c307060a102414383ae9b6f0c1c182828d1b6d39fe47e95969c270c1ca2f4ddb86660cc419383351bb537ee1998331064e0cd4c6c8dda9b6f10241d74d778536630a6a5c307060a1f1c09683b681e7562c0798309060e35dc14d8d4b05424b4c6d34d4b9aee0a6cc6c80f306120c1c1508e7f04da4b4c7098db700fa56540008d4b1bf539fe184830725a639fa6bbc0f305724bd41338d7d1aed393647f88fd2682468495f4d7daab20004bac4d77ab1635f423d8d770136468447e961a9aef04d46bb4e1d9c9a085470e559d805e51dc03e81112b39646e1339588889b1134ac358d98506562618483072b114d1614a85ef2689602e13e92f4abd3023c22d9332ab1703cc15c94f185024bd6199833106120c1c12e82630cf60ada737c21d2d1d393e15095589bef0a6caac4df1a34257ea6f4c309060e562a6d9c7210e220c241828289006e36742fa81ec81e736fc6d9995f01e5367614480372bd1352e23d94f1022201fc4289341234223fc04b94870266352ca858e6e81e70e040794d4b860e0c2cc6c40f38e421c440798d731b3a65446a580a100664efcc8d8de9007601149538e4f1c3a17f4c054de988f6468404b813332364bd46fb8df111fe236c8e48de8b2370a24c8d52f5860e0c2c0878459295d352eca8847b32c64bd401e8d4aa5eb468418483070616025c04c813305364bd4087596381e636c2ca8cd9d32c537c69478df09b3b35cc07999511b61365623694ae81e711ec6ce80f31b2a6576cae951991fa4a3a079c331066a03cc0ab9518b2cb00cc9df5519826a11ec184830b2a3202840198979004600ec04b91a132c723f49478dd2aa33374ca8c8d4ab2c3468447e92e4a6cb468447e950a9b3b36741848307060a4d94097828d075e0b6412e47a386120c1c3d14d9d86620cd40798157026a11ec184830704ea4d4412e82631b4e0a6c230866308ce026c43191a1127e23f436384972e1a1f2c2c385811b39657ecac8dbeb2bb468443791809aef04cc183830b1aee04f4087850d1b3953c61988335060e0c2c08394f12f954bbe145991a9cdf0c1c1858df125de39baaf4c2392bd1656e015977eb2b30c2418382792b11655e139991ab2ab0a6c969541da83a05a2c8dc2373235654e2359432a9af215c27d94d6a77f0c241858419277d6546092994f8a0e5f2aa20c5ed2881466e137954d233651faaa0c5bf2a8165362dd8830b2975784796594984ea46c2ca3d5211e9157562f695d4a68f17bc33881e90366188c9a3425384a65a642fc81e8b28b117c2a55931847217bcc9857b9ab425ee2b4fc9352d3d650637a9940b2871f1c6ec495f850e257ab9bc5b109795b2623596c891d323a4b9b59418f761ac2a5ec46f297946d60148219236964fe13a9662a363141c09391b0b143240cae654498dea50e29ccd399121928062308455289123a647498a093f327e40e28a00b27b033426e4ddf8b7e34aa498c93128fd376e6ef8ddb06855e9e01897a6aa4354848e45815806260526bccd791aee0d0abd0c41d08ae119435a97a10d65646e01a95e8aee35dc43a5991ab2771084c9cc4b51e51649ebc98f2c98e311e423b8fa298db31b4611862b18e1646e35a86b10ce217eac78c3b92f5204c2c60c0db09e9624e0898fc29bb300bc9a088db00f6108c21081111bb1624633987e4affb48541d85787851e5e1a877d0ef2f295fce08c9018af0f1bd4bc356c98f8e63c23d9c7b32d9145962d291648b4f169c8a157e582324032be0c27504bd30ee6868d070c5630eaaf3d1a12bcd0e061c0802f04425d648095695a3fa594638f84c0abb353c408653e5808a4f929d4d30f01d90e060b482212bb259441c096949c0f12d480e43818442630408882671fae3f0c08c901d27523fa480982211bb6377c23d8237006a141c01792e50b5623fc94088db095e108c2e88e072e125d5ca1a81b3021a0e041ed96572f5612b29d4c50704ce0884bc988d923424ea48d88487055a40c2b28d5d902d20884b289695a8ee17442ef84ff1fd1) (ReplayFast.packedGroup 6 0x2c0c56c8abb347e408256ccad9160a03d455e87fb15892c1658287fb16012b6656887fb15b12c0e5618b0301ea2b5a597d06b1f7a68fc5978abd0ff62b0a835d06b20ca644c7a35a69873e0e6c1af97bb01d659cc358597f88ae119435b57bb873a0d7c1cf839b0d620cdcd3381f9067e0c1437886e5082e061cd349a5301a66114b36936300e210fc3ba83190e1e1c2cb1287e532fe5ebebd78adb2f761602d34c38728be0e7c1cd835f066e1ac43788417030e1b941ce9a6703f2034c18c98450e1e1c2c3a187e501da018432e86152c4a15fccbf41f9873607ec0fc838704b9699e0d08829082d0dd61e383748fa7155c1e787d2b4bf697c55e5a65937e008ab5bc45d2d6d2aee55e84ed1575697ed2f8abab4c72b1456387ef158569861ab81f30445697e2768ac297eb1fec3f88bf4b4bb00741325a4d8b1e162c8474ab5957a2ad42ab8ac697cb2fac5f2862d177d247648e8d00b28b1154ca252a38b224a8a0dbc1b70e4957a601b95e8b47f0444d1f8b2e966f41a43b2906a95b7115422c8580959f693459b8adb0aa62b3a59bc5550aae2cdad2dc3d502b569561af9a54b10301442459880b4b305a47d55a57924e1822d2ac1a101d5694e0d981e8b4a3115c2318544b49f20944a258df88b6637ad26cb41166215745685a4b84e64bead24c75b0eba20aad23c5ef0cc169161ea8d06abb31d741eb88e69a0f57640ab491d923a341a8c5c0672315312e6258a9eb4870d7c07555d9abb2041a69ac46500420992625c62d13e131266248c4b1a696906293852514d168fe2938525164d68f6270898a8a432cbc55e852115752cbe5628b2f0a462cfacd9c1fb33655ace1b4858300ca5aca44ec8c5113968ee0a09514b473253cc9ed5012c2933c6213860309961884c9e8cf0b04b6094ae74dfd804e37f299cc027267168be0179a2eb46f19eccd15a3580625dfad19d77f34630004cfc56a9896a5aa4acb5a2f82321132d16c56f0db168060a09a00b4570494a345925827a6492a43c0452a89514e0179453290d68a691d9554b44f00bc08c93f2b44b1db48ef873d0d5d688e00993c4aa3311ec09a809723425462d10c13d29a1687e46183f2b43b11ec46c88dd2342239448094d92c2a15542495a1ba43e1b6ab6ad6f52da94cbe156932eb43314ec25e55e984fa57a2d0bc78b0fc5113625a844d24fd681623585010f7654142a484af340954c60889468a98307ec15b426188b654c20e9c72f299a53044a941cb8cea0982002c1d3000a072ad0ada152226084c7805a15842a086477053eba5664fac8e442478ad2091ad09c71f0e32144ad08c70b0e3217f2d07c56d02b5683609e813520d93126d068c470c4e3122d06c62d0c5634ca26ed289004610cc06b84dcb41707147f34249866e0ca4124574d80565d32d03c47b32b94c762d2931d251d488692b93412442681ad04d4d92a264752d03c8ff23a968160889256b407053c0a89822a7bb009c9ee959ab4031644a8a57d382265f4acffc0012bc162cead898b2afa7463c4289626926324c4b335525807e5492921c96b08ce5bd28cdc5e323354886be98850a417007408747a9a806212c46d976c8f4b18b40e299868e0707cc15d920a87ef1e9438187a887eb1d5c1a781f507e90fce1e3920c86370fdc18d83f29a130d1c9108d089a7b1cbc92194cc99b3153c94c4cd799b2335c69e8cdab3fb0114cfc59fba3ee51ac09580acb3f3521ca89970cb3eb084c10e8fe699b31f2c66c4cd18fee3342a2ac46b28a94b0615992c0b01f058cc07557f850655fabf0c5a52fc15c461de9710a2ff121c8bf599b8b6667d22e7c5eb0b9d662e1b3998a9b6f04a46db4db3a3ee36cacc1c73b330564ae237999ab17b1bd4c95583182a262f2bc0c67b2f015f4614597d09c0b03cc70252e788d64b9a94ad4892529595ec189656abeb068cafa54cb88ce532acfbc78b08d1324e64997051a55610e366857aaa57217c9a096d0a64704d42d084b509f64c8cac3984312194ce699c952aa6cb11d49b2925eb3eb1404ab657d391ca5f4aa14c0450fb2123436f86d905361804a1459f385364e32cd4c47b335149ce9399762b3e311eca1759ef84f219d42359446b3db11e4cf5c26910b567a602691a4b3cf5afcaa4518191fe460447e59e5b04a1252a20c5e72881678e14286b69223108c488852c8b9f06dc30b85ceb3c31bd43dd97f528a9677e23699dd82564baaadec2132b79622e10388db31154c8624a95072641676eaac92fd85364bf29f3c02b109a23749f39402b3b300a4b11552588ea5492cebc2970d65675636c923b189d674e9d99879b0f2217aad6c6652b59674615092aea9a3121ca6851e18d9e4782ce7c02b339b11d493f578184ea5e02ce5c47b2bc267260009558b19b09b4c66533184f64cc2ce3c1171f7123ae27d8589028223aa341c683083d67161d099c38716098ace0c6d307c21f92cdfc349330966f6008801700e166ee00c801300e166e6a0696d0b36f13e424288bcb36b09a413690e899b3335c69e8cd8b3670f7c15b4d3d8fee34f266cc7ef19b134f63fe8d3cb3631fc46674cd18fde1fd46684c7598ae31d43f98c76916f0ca41fd83d9116d33cecd88cf2a7df00bc9f78424b36317642ef8f66b35f4a148f548a5914a0262cd6c85511ba4e9acd5c5d131a566a62c884932a02))))) (q (q (q (ReplayFast.packedGroup 6 0x5ddc9524095869a34f2042cb2b1bd2376c3d1824b16560254199832706120c1c12880851c76359c72e803d08f617dc57f8b368bef0c149784085864e0ccc125809504a22cac3908711010a36fc56e8ae916622bfc2fb8ae295bb2cac1258095010a36fc193833304a2087456e8b3505261c8438885f717be388a598c3072bd102161848307010a35545988e36810b0c9c1998251060a4bc4193833304a22bfc38887210bee354c22285d90832308c04292a700765d346ac8d772ab1354e2ec8c3697bf176c571424b84962cac6a9830706121204caa8bde9aa765940198e351c7e5a2c0794bdfa34e468447e84950f4638da125cb2b012a65940198309060a092c04f80f31c7e35dc022848117be229410392e084970ae4cb2803306660c9c18392f31aee19ec999824b1aa600ec02292a71c3a25ea6a9d55917bf39746bb8e23042a2292595c09517be35a459582b90616354c72e8d7725ea361c71f8961255e388a6c3c0450902229410a827b1c45354e04a8bdf1ad2354c595c30b1b1e368423d8d772a92362424a890511520b0c4b08b2a9ad30c241838d691b1e2cc46a14d6997be02546a98e5d1aee476c6ac4d539aee35f25efd8d91bb602543d18e371c76361c5edc47b31a12cae10a8d8095d30ccc1988327066a17646b44ae595d22b943138ae295ff67d41998331064e0cd46b482151aa5025637686e50dd62bfc5958ddb012a36fcaad8b353016354a59bd95511492cd61848307166300f4caa9558965b57e4aac409595fe356437586ed1c6e1b945958309060a35dc01e8095114a081c1098e23006e4b8204ac6ed1c6e35dc57f8d590dd6399c3728b2b1bb62cb447093a510c6395404a8133090238fc20c84851cb211cc183846d300a14049458def25be04d42d98e04965b113c1838305126a22a434793bd058a1e5472a83e5025e0eca595cddb01522cac71b8d8f1cce3564965803d10b2214449a88a923422cb42278485277a396472a8d771bae0b1404a8e0507ca04cc2d9812d03552cb6184830732aa0262595cb2b1b56350c01e8b2d234223f49684b2d86120c1ccaa95fa96570c2418392d305362cac6b6847b1c9a1262595d2cb10a24684cb14aff95fe00d411f8309060a09ec0f24aff8dda53c437686e50dd62bfc5d08ddb06120c1c969829b0daa1b4c5958b2d2a923622596cb2d268223fc42891a106120c2ca068e5108f657ec04d8497007604cc2c385972f7616047244b2daa9a36e2595ce371b1e38fccdc8e2295ff2e846ed8309060e0094969829b15fe38dc6c78e3f281a592a592c85924a224d4257988f0d252bfe6be8d872ab63602381c57707c603543f3871b09bd1486015803d08f61254aac88e72d2223f40f9835523421c0c04b8889094b0f2c06088b880bb00f402e41078ade313a030cb3d167e1fbc5a0405bacda6954030839d070e0e7c1af9a43033a061c1fd840d242a5bec0f18521094a016c08344a58a8e1d34260841b094a5262290c4bd0a412b3e5ed8bdf09c62faa290c06126426954d21819d081a0d7c90a81d903c65bec1fd8187073a0e1c1cf8521020e2bfcd2f4107860a01c4cde804b26c6041caec8ace95ff016c5988acd165626245968b2715fe03d4323802309ce2cdcd378b2496632cd459e96eb16022cec56884e30c8e03d45989a6f166d2cd627084ed132a2cd4011996f34df12a49859184b49b424cd269090a4a300bc9288424b4db106c22b8549098569ae3c99300a7eb4fd42fe5a6987a60b6420b5a5387a60b6c20b5a4f878a0dcad1fc3d70fcd41ae1eb880f082d2bb64368aed1e5137ce3c691be80c359b41cd806101a61d3c6f9835f060a2b6407583fb233e1c5425f4ad9806a2b625a2cf990bc63d82576cf1f022a3c72045c033011501861af906b34aa4c841cd8aed073a0e7c290806081df5f948634061a64201841cf8b17164203bc3449a53168903be6f980ef203966d6344901ca6431d0c1af932080c30d7c0308743264368fc3b8518b89121112473c47b264101860309a4f231637cc1cd8aed03421702030d66d11ce6954cda918b1be603bc1cd839d00d601840459a69222a3dc413792ad218d69a61af840901d5694e2768b28a7cb3d847be93e51f3566d68c5839d073e1482473c35f01da690c1fd81870342693c8c5839b073a0e1c1cf806b00c266d4a1a9a53020e576456788e6b36b0e6cd2196df0342462c6f980ef073a0e7c57685212fcb66d4bf25a4f86be68fe20680eaafcb3e641358f6095db2bbc57984ed15d95eee2318022a44f09a4c735037806657ba6f9da55073a0e7c2a380d3073a0e7c1c38df30a92116c9984df388ce4cc256cc22b34a52b3ec558ace83f300cc94b40ef860a0d7c1cf8387073a0e6c0fc95d901de2b640754abba44e2aec7a08119206d2aee55d9226960700d4995807095b35ef40d0819d030e0fec8cf840d02165ebc56740ef83f257641cf839b2f7a0e741c380ef034206740c383fb081a042cbd788e7159f1d6c3b08acf1be639dc56c8b0283f30e7c1cd81f90d620e1c16d81ca83f30d7c0fc906b833a03aa597d7e51f9d2aee08a81171ea51486d1f852083f359b40fc839b1576034c0d9803503d12aee1cf839b0d625eecd27839d2caa0d7c19b9a67070e6114d3486e70cde105c35b818708b2042c55d4b05a042045c7994abb965e) (q (ReplayFast.packedGroup 6 0xa0cb9a56458cca22eab02d7bd0a9157e614d92d984f64b62ac5c6752aff0a0cb78557d8ec21d7c21a4b15962a139c58f5441850619d48e2944131a534c647f82671bb1334e6978d310ffa334aaa6c6e92aad31f646d934108d616ccbbe4c7b8f7a1bc43584c79865a0ca40af4c5b8d361aa42344c5998f2316c3f78c5898f31fdc3f98c7898bb31f462e87fd18f55106281845f288154ee3de82832bbd549ece18092aa37119422b82992a0351fc35a54fd80565e32a78d47f052a65faa3fc7b10f864c02a37c4f90f3651baa33c2130052375aa23c12f3089510e19b832904a1244635a86b30f2a17444884517805e1f1cb7886af04ce145aa06c5712c8949960fb86c1127121f61e39265028e21f446453d187aa057a9e0c1f3057e087a9dec11f2afd4dce3e693730d921144300855f098e10ea229c4f90906114a9dcc3952f7d4d7648788bf2a7614b294bc291252d4c8623d977f2b2e4c4e000951aa6071fb491652f58052549a979c24525c309dc87b52a78cca53f249bc26d28fe24bc49b91a125da46ec000964aa47b013421f8072a3eb09e450091c49bd311bc6f451db8cea11bc2344e61901e1f926c0c77d06e92b1e10e96909587236446e896b157f24042c391d4956f0a84aa440b184da02c47eb467f8cfe0dfc99840b181623f3c017959090db133c21e40b19b02099c730867500f20ae490181b528be59e443681310162079c0f68035156e1ef41c68abf2ac648f403c80af158e2ae456187f71fb52afe03c82b9015e2b0255bc1fb0d620ee41b19a530de20942058c07904ce09b4730967902623ecca2f837f0cea480c1ec886d2b120ae418a8393070e65fc35880b1015e2afc5628ab90e620b0455b81fb04a21bc437286530fca2b0c563835311a902c6a2f8371036a00d4abb885110de3f4407f8db501625812730c67531a539662d89a049c9b00f49f388612bf5392633a945f08de51ac2f783990d6d137601984dc9c77121415087cd0d91186601586189c6f00f4ba64619a772500a028c0510c3210e271ac29b1c3b0a14b9a4e058ba2501a6f7c4230ba237a614293709bc71bc4a23466b8cd6182a6ebc03d28cd22ae150892f126e24d456e88f9115624148bf82c50ff2599a6e9c48d23b136fe06580ea9b6f5a44aac849511ce082c10b88fd2342025c1e580c126b936ce33786e92fb5369ea2188e09b3b00fcba080569b1300bc08b84fb2b0d361e3d887249b0309a47e44d778cde16ec2e08d69891a1b9c9814d67851664c26aac0370119354e17e83c123562f7a6a1c8052aa934f60b38cfe9a670d9c3b74ca986ce209ccb54c6d87ae313a622c46b2b2a62442b54c2d87be4f42611c3df303d2f7e39a8312966f1d04bb34b3586d25acc0328583037a0cf4916862504a12cc63a183610631035e06b9312965b032c02d4b2b894653ca57fda1724721ad248bc2452d61240e14c812f0f8e669a47dc12f2ca91e8e00881088d7b11442c4957c889f132c228844f0b221e8c48b855f0d7a573ca8084288f47240cae7424f9b7e65641278dda8e4318940b4471d8a7a12ea29dc53b09751c5e332848711f50c265768ac084bb08e40f3424f9b961e8c6df80f30102018c1278d43007a5484aac958b1b01093e07980631b7e0c24183824f04ee097414d95211659018e6df8309060e018c13b871c80c736fc031816900c636fccab99591b4209143d18ddb010a1c8438883050bfa36042f18b351952070462340638f4636fccac8ddb0d76021439087110c4a176457f85fb0e2e34cc30183811b1e36246c080f3166a4efc1338d0100c65e123d1c7a31bc52bfe6df92ef046e00d4c1447a38f4636fa4b1d1a329bd093e0518db2810b0214127826725e9093ecac824f1656372a127c24f1bb602144b18aff32d2360257fc0851bb609bc6b949639c4609bc6c7471dad5a52ba127c24f0dee1bcc6ce8ddb0e3a08846c7424fb2b2021413387210e220c2418383050bea093c0f34519ad3e6182125c6293415021659885190496363c13b8519010a2cc41258d8f014200cc18483072d5a023a125cb31010a146412599571c45092e57f851932b2376c3328309060e0c14016827504ba0b6c125408596622bfc28c80851ab2363c243827506120c1c12e829b12c64b2a127c2d704b902165988aff0a320c2418380850de636746ac8ddb1c46121c01e86650bc61a3449791a104ee4f0412e4085810a1c5c28c87210e220ccc1938b370ede2f7c0de93f5049e308c1488e5d0bbe31b2611cb37010a1be25efcb370a32021437c8e2323ee0bacca74b3795fe146437a8d591cba47d46ed4b318a322cac5984b35b02a37ea598cdfb01e614640408d72965736dc0794aff810a3984079851932d236dc6d34ae9985a31143f987fd0ffe34ba448c72934c21fbc448895b2e412296150848711492b8e015969095bb11e4332892f11f21b0c49b88ab23420a848bf91bb01360b14b6e83c32b62156cb7c877f2cb517de23c86650d864684150917f2376026c16296dd0ef20f0cad8855b2df2596a29ac045333d14666e5808501e637ec34086fd0a6a37ec0798de31ba62b745718d730bee1e54c30892f126e24d497689052b6201fc28c966695c703cc1838305081a0a041d74add9ba603cc56e81291ae52b76088807f268223fccc945f7860e0c1420683b28497) (ReplayFast.packedGroup 6 0x1b2c36986cd0d762ed45ae8bc117a207dc94587570d4e668c3128b932cde13cc4958bd3127219145e74b9386b20d545e9970f17792e3e1c483a107461c1c2bc89a3133a1e2c0448b8f16c2204c1768701347e1c6c36586d3134610142bc83d7188a0e243ae808504ca64a400e801901520d0c06c8ba109ad2e3e1c4857913461e2c36886d303461d7404287df0afa2e3c251991e811302249454b8f8af2268c0d1878b07120e841d18707133a151c5b0928b011211c25bfd92906852d86353928a8f172d9417683d710260e241d083a30e0e15e44d1899d188a48243f2871b0e161e2c5bf86fd0d4e5e8c234857516c612ec2708b6096ff0f5c40987e50f161c2c9048b6505da0e241d083a30e0e15e44d1899d080a1bf435384690aea13cc274877117c52d9617683d710260e6c1d083a30e0e15e44d181a3188a2dfc5b28bb917da2e3c5e64b918e361c2c2604b8f9716687c4564b8b86965c4a5bfcb8b16fd2e36b8c831096ff1c1c5bf80f505da0f5c409838907420e8c2bc89a3133a042c0d18163188a2ec43be8d81119221dc5c686a71f8e046c3cd8fc2971b204c1eb928b187a48243c5854f08d221f42ba80c5174d2e2e3838b7f01ea0f5c409838907420e8c2bc89a3133a042c0d1816301822e2c5c6928b24121f942a7877710f92e3604486a708e12e2e07a82670a9202247dd93191e392dfe17683d710260e6c1d187070af2268c0d18c4516ea3014610834b2e2622b4461920f16e62ffa5bec5271f79267608581a305da0f5c4098c4508ae15245be92090fca1c2c3bb9a6d133a275c4e28a8b01ea69047de499d8a9e115c2a4810b02c62dfc5c5923309de26725c5c9d513522e2607a993096ff266c27789c096fb115c22e8c5093470a044d14a35884200c47e48fdf331a3ed24d1c2ed015515e61d0838910260f5c176818b082e0cb42bc8d0727a2007c2b98cad25151c6639c81c5330915e60c583d705da204c20b8367188a0e8c1d092090fca57f42bc85730aee1c2cd3689428e0f204c1eb82ed0e0e062c20b832b0e321b4c15b47198e321c1c0c583d705da204c20b832d188a0e841c48a350f1a268c904815b021a007496949a385da0f5c40987070e3231141c4856d0fbe15e451b84f3134528d63f3856d0aee28d45c784e7171928d627584f319651c661eb82ed10261c1c0c5841706ce31141c48b930e321f9c2b68577197213a465a471987ae0bb440987070316105c1b38389147a0cb42bc87df02bd15e63c5878d05da204c904857931611c1e1d183a107120bb4409839b0e0e1c6451a8c9f181e2f5465f82fd069605940609713115a22d442180e300a62dcc6448b5f197a1b3437e829901512dce40982ed0da60a0c37e4b5f8eae303251ac71905da0f5c409838907360d9c93381a3146a2d7c393870b0e821cfcce087e50d762dcc5be8c9b09de32625bec2ed06ce499c0d1838916fa2dfc5c188ad124624e40fb8c8309de32025c1c34b06212dfe409862523e12df61a582fd0eae321418881f72e012dce3a08c0b09de30225afc81306ce1dc251ac36710260f5c3b8870b0e821f943668cb709de32c238cc81307120bb41eb8c450e0e2e4c3ba8b888e0f0bb41eb8813188a0e8c1d0838907361c64ce087e50d761b3451a81a30e0e2e0c5af8b9516fe2e445c7834d0ff607dc5c48c2916fa2e2c31593348e0f0d643838c29312128d61eb881305da311438c87e50d9a67043f383a307420e241cd8417068a0d8cb0b8707303e32ec2758a348e0f1d4c5b98c2718022f246508c7f193a326c060872903e60f2c3158b8b0ff61c1c5fbd4dd0ecd2dce39782fd0ea60c444568b7318562fdc6128c0d83ee12925b9c72f062222b417e875316e6303464381f309492dce3978311115a0bf43a9876316e607d425284f31905585e36686bb1706268c5af8b9516fe2e445be81f30c5632ec5c78b8b0ff64cd638294cd309a182265dc6cb0ad632b604480aa988b06748d7471987120e6c38c834d06b22e0a38cc38905da0f5c4098719034632b44d185c10b7e31143ef86fc995b13ac2e085bf0ace1f7c51a8c450df92e2e2798cbb17211c661c482ed10261c645c58cad185301a432a9617052a1c025c5c70b0e3613cc27684c117151c663c5878d0e321d4c1c482ed07ae204c1cd8c29266a32dc64d8c0b171e637417e872f03e208041888c832e03129445653358f161e3438c870b0e361d7404284f31722637410081ff266930a63bb876307460e841c4839b16e630a4ca78cbb89e62df45c18b950c561cbc3fd85252e021d9a614c78b0f1a1d4c1d1838905da204c1cd8c9b185228dc5c78cbb05fa07d4b8984eb115a32cc2528c830da6482437e85750d4e11a2ca7c4f316bd64c6060887cacdf0304b3758dd8d9a340c3118419091262c623486a70df962462798cac96e7303c60584f316e559c64579670b11f00c493e4bcb979613a45e6571bae3622b2c0fc567347d60563238440b0171b6410086de8c3f173430f841d0045601623d9181092d5efe33786e50db1317606d98dc98b3316462e53c98b4662c49e457bb855a5f02bc2c2950d615df66d38424aeef00bcb2557418cfe59dab7ecd271a521ff466656b38b6e5bf2a8fd4550de2547a93ad2752da15ab62c8966cad3f09b442d566da4ea592ab2dc40d2735547eaea951eacab))) (q (ReplayFast.packedGroup 6 0xd4c0fe8d1302e62f641c88caf077a48320b9c1730a4a0c6c1fb82c10d1230fcb7d8d0483fb0eac5ec817307e20ef41c98cae82fb33f41688cc919fa20042768ced0e9e29941af80d302fa30fcb9186cb1a0a318c0ec81e30582032c273847f1b7e33d40c28191094630c41fa8adb250612fa0bec4e7040233d2081cd1119fa040c2768cec8207344467e8cc91002040c2738cf509e62e7c0be81fd187e08069008065164507f668894cd0c4a1cbc1868353040218ac6828d0f1a161d2c2e391e11922089c46988b1062606f42fd417d9a22332467e84f3173e200408184e719ea0334a66872f06a607f4457884511a2259c0be816302e616845ec8b23059a160c6898c3f2e4e0b04657839518c507f615c862514ca0c4c0de8215187e0da40fe895682fb33242798b9f10020d4c67f83f1182e0efc1de8c91195e2c8c0c2825906d230fc12b82c118c5040e6888cc919fa13cc5cf872f10020d4c4a9895b115e48a4189810317b205cc69e83f1182e0efc1de8c91195e2c8c06481850b0630fc0e086368207256c9148d1109e62e7c400835302fa463418d83ef11ea305c0b183bb020505f668883530e5e254c457831312b648a42798b9f10020ae40be816316462cd461f81c118c6021c055417d99fe0fc460b83bb077a05f4081c0c9195e040c0ab42cd89da33b427385410e8e0b32365c4ed2e4633b468281e101a511fe27380ed19ea01c4026867685a313cc5cf42cd897e128c67a425989e6139c5cf972b19e9089e1df83ee8403344465187a51a260714316872b06ae0c4c91688b30fda223c687847f2782342c64886cf0402318c16886a50df90806688862d194607149168d0f0f4a11fc68583570e560c4c459888f2782324436788990fda0b0410082710d021bf2100c2011992328c0e28d110c5a1cac1ab83131166223c68793c119220b74591420199460714688862d06ae080464881f30e72087a100cca30ba2081c100825903cd08061e981c51a2218b42e882071fce198432e808505b61d7c10082cd0e0e41f41138b9e859b1b2c5cf83650342467c166425999460714688862d04b21b2c5cf81a119fa0e8c91687fb1a251b2e59181a309e633f2166d1ff19fa139c67a42599a2218b42e88207059a0f4c65181c50e0e2e7c11386cb29222c8c12b8259266602ba113c1c50c5a0d5c07082270e7359c4445470786ca4c0c20b46cba0fa3f9c16d86608c6f095c631455583ea08921fac74717b20f942c38163182e06a41e086cb19ea155406284e71a222cdc2ff87ed0636234c46788b110f2051c07a8caf072e0e4c6318ca305fa0c3c6828ba90c6e30fc1fa8d0a8d971d1c33b8c310946122496f84be8d330aecb8a45798e7e662a23fc34f0b8607d40e28739062622b445989231242223c4a4860b0bca087c9e0866508fe0b049b092170d1d0fce280854881130f5c4d18089102631b42b7878d0fca1b342bc99c10a9e0e841d18459250614340d181630e0e0bb4622839b10f6014c04f83f30d321b2c5ba8b7b0a4a3ef458285a920191b2e07a8fbd0d962e9c2928baa8d9703d40628b930efa20e45d846998d321b2c41c80f509d2300a41ccfbd1f8e168c7dd46cb980a329c07a80c110f91a6617f834b0d321b2c1e288391832308460e875901862e2c0fb91aa90730f142748c1b2e362e2a365cbff09d22ff234cc34b078e03d406081472abe038a1f9c3d7102602243c699c118da15bc4d181a305da31141d083f3178a2d6c2748bc287e70f5c40980890f1a1f943668c6d0ade268c0d182ed188a0e841f98be716ce13a45f043f38e0e0f141d08813011231b42b783d70f1a1f9436688391346068c0b1857905fe0bb462283a3073607dc34c886916d62d8c06283f305da0f5c4098c4507420e6c5ae834d10d61b2a434cbcb01820d2c5af886901c521ee1768281015121ae1a6834916d2194c5ac48398eae1d645f0478ba91210f2365d1f116d10fce41c88c507e51a665dc8bb709d22d5a044cb7305da204c4d1838907420e8c3838579133a022434c80a881130a6404486fc8d330bb4409838907420e8c38385791346267434c967316c21c0234cc9a307ae1e2c5b282ed10260e241d083a30e0e15e44ce81a3188a0f5c409839b07120e8c0b1840510d60e841c4840507460f5c40987710d961a6435386e50a9248243f291e9128615d423446cb8eba021437e86cb0da24c245bf887b0fbe4a645c895ea90f71d743f398c90e4921ae31280530eba1c3c393870b0fce1f942a786bb0d9a1b445d0857d300e136c05e886b10f62db42798b71172a2e1a5b6ccab172a301a43dc0852e1e1944ada486b90f60d2c435487b96ee2dbc1e28b8f03ee0d341a48b6d01ea2e4c0a3870534ae21ea5b6cb792e1e2db25b7cb6f172a2e0243ec77d10f92dde5d98b77172b1df45c9c0f510f92e3e1e282ff0eae07dc46088671256231c304870506e51e2e5b282ed07ae204c1cd838907420e8c3838579134626740d182ff188a1e2c36686d30d961b440448b8f0e1e1c9c38587e70afa2e4c5da8b6b16b62d9c94583c50eae07dc05486a7334618945ca8ba116d2136c1a687fb017a2fda5dacbb50d961b4c3668b6133452ed61a586d30d9a1aec3128b9509e62fcc5e38bbb0eae07dcb37892b09de24e45ee874b17e12e5637280890e82151c238928a9727) (q (ReplayFast.packedGroup 6 0x194452489e71496293cc27894896e3005420c99a128d2048c8058475092a40848c08fc696df0b2c0798b6f1bce546a5b7c2cb08ca10645b790a121820114aad955925fa422a5b7ca5f05720b2c2328021132602b4034806713e226c45b78087140a0b04ce18a4c96df115c00a801f0126271c0b2816f13b629341c488cf34892db622b80152c112dae23d812f024644cccae90588a8b5bd447e42cb96da3ff4165841916d618942a2809f088a2dc4cb3824d16de08544f44b718c4a2db43808a5e96df438c86b94f51db515165b5862516da3ff42a2846508ba10647c98f8708f667948de894f1ed655247d888fd05365bd4902870096d72db47fe854508c611745b78b7116ea36ac6d68fab1f622dac5bc8f6b0062556c2118faf0ba21b94973977f1f392de620c854516ea3e1c0228b7108ca55645bbc29b2d012dd659b804516ea0b2c04f8b7108ca2ddcced8eda96ef2cdcc3e8b7096eb2cdc5b68ffd05962dc4aad8031013e2dd4b5e8f1896eb0b2c04f81bd16f22dd45bb4b7996da3ff420c8f15088a67d412689e896ef00c4165809f16e22dbc5b68ffd2d7a3c6a5bac03108ca115c22e86e52dea23646f74b7196de2db47fe85450596119422e841922523e4c8ab915d013e3bf40158b7121c6534c109915b0dca36725b8c2cb0a8a3e4c04f8efd00561064894846516e6217c43088db109a108ca0185d1040e2dc25b9d2fd234d2dc62a292ab1f252dbe5b68ffd0596115c5b7805328ce4ecc054885f2342236c47e954b21c64e94cee914a96df121c5b68ffd0a8a0b2c59b925f234223f424a8efd013e3e4a5b6c5450596115c00a8419014602947c98f871d362dac01584230ba22db47d58b6f290a3eba5b7d1c926fe3daa10fc4a51112087a5b6c5d1005601142ec95450f523ebc7d893f71ed52da6a4f93dd0c5251da2a2cb37202e15144abc481005e49f22a2cb37202e2d94088846308ae12bc4ab99a90a8a16cc8144b65a44255da4cec5ef29e10b2e4ce8ffd08ae0054a568b692ff210641658b691f5626747fe801500365f7411b8f6b16da5e4a165cb6916ca26747fe80150036106416597f92fba696411b847b005e56dcbc688fd0bbe239486b96af21fd0b2e5b4899d049e3ff41c097f908ba119437495bf083a005400d84192fba4dac92482ca96db2dac5b24b69933a3ff422b8015295a2da25b5c4191f0e118c22e9a1d15863e925b4c625133a3ff40b48f3285971b7416597a096cb10645b286250882261a5b2cb651f2626740b48ffc96cb26747fe8457002a52b24cec01516ca4b344ce4b659e662d945b3c4190886261a5b2cb63130e2d944ca865113252d964c38b6316ca01ac4bd841b083258944c580e50c4a2da45b382c1245a261402d898096d309a45b3c4e32b812d9600a801b2da6264a5b1c98716c310642204b5fa7be55225aece6b08365d04a784b5b843a375a5acd1a325952d5e52b96ed134d2cde20c900a966b3a043d94b159ade3c64a788eda95bb29a45388aaf8836106427984e713525894533499d897a26244abc4b5204123d627184f113551ea610c87a891e303040b580e2919f0cb492e48b1809a640a453c50732a5229633a837d0506482c13143958042098a087c01f02120e54087489986fa0a0cac0487d8bde3cb243dc5eb0be617bcaf88dae8d3300acbce430b861602e4b3b45758bde1a642ba486b89f21634b234781a02e163480746cba042165c80c469bb016488c36c45758bde1b2c80886cb0f8e00dc01280110bde17443408dfb0d3615d480d8781316a3ea23c0d01b28ee65e408b976f1f811a6e80d84232f36408a2bac5750d361a743c0848d0db11b2e2f7869b0d521a7436587bd344920e62ce8ce28d971f1c25e81df0d3a30ec300875f10721b2c67447818ebe00542f585ef0d361aa43c084690f0a1424b3b46cb806a1a046fd87c7004a1aa42e8842311b223744728901096a3aa4aa5964d2b9e407c80090190d9650cc434c50b2ced20e625e8de519d11c1e5578b128d3300d422545758d5656242ba8035002a17ac2f7869b0d521aac3a286990f7a487ca2546998eba37cc8c584688aeb1aacac486a90aea077c2f5869b0d561d1434e87068aeb1e0c2f5869b0d521aac3a285750fc21f64ac486988aeb1a6c35480150ad61d7401a81df006e17ac2f786ab0e8a1a7441c87bd240e0cc41eb83e11be60bc423480a90aea2c5458b4839900a48fc19492068e7312f42564707806a00dc3de87830d3268fc1f082f10e0b02a458e46cb801e122c21b84a728651a66aaa80150eba1f946f9954e8b5b1d942d68cf88c6f697408645c784da22941508001114d160e74482211db10ba61b182e924cd15063f787792acd11fe0e186890e6218b4b91895912a6248448c85e50e0a5c921fbcadd30c10fd60da827b2dc10fc6848859d211d0eee194832b064e0cbc196940a871f1d2cb4a431b943a1ff450d42d1847600d403a99bb06be0792166c04930690966b1e88f0844f0334064858484470d941e98c23068603342c2420181820f0445c41fd86aa088ca9c998282fb0f4c169841682e71cd40e083132a721a62081c17318c6040c65183a902e6318c6888103194605f44a98919199233f44008d130e520e3c1d38caf17b21494b9341739a22040c651817d12b648a44a9891912a2230c6648cfd1002) (ReplayFast.packedGroup 6 0x110263fc4f113492f0e20d841917852dc61d6802116e11d363a685fc98c7021c17280aa98a31d0425d4c4b883a1cfc2fe464d883a17d42fe864d2f6530fe27289c29397022423184570836272c2a587fd139230ae3a084c09853139453d4c27953e2a8c3f78aa0984b1d1c2604c2388c61d04d364b79804200543a28b7898430f4ca224c1d8da61bf260dc19d00e53066232975e811f115c00a808e982f1b4c1324c0f939627243fd89c4981b15b490f4c0b85c6119401082db04bd186e20e84190c3530265028a910d122a82603cc4b1521301604484650042097c1319a690da60e341b38c009807119401099c4980330046018a8d0fde2a2a601c7f50ff62aa2600caa5154e1fc45444bff870e098a5c4c9d7138a28dc5c489ac97fb0adc12f4bf78832110a5f9ca9f136213c4537408f8126065c0474bf1883a10643678d3693f327e40e081c3144d2f9e5f38aa90ff22a2a5f3c7ff0fe62a325e6cbcd154a20045454b9588ca115c20e86b50d5e0a545ca469187521a425f1c4e314ed2f86c6c947e8a771d1c29d4bdf954e1fcc5524bdd81122f343fe87f32bfa2a9a5ecc08914a2293c3f787fb14a657f45234bd588ca00841c683a304c52f4e036844297a3138c5214bcf833226525e6c7fd0ffe2a225e5c9b30ffa26925e4c4e314892f1e3ae947e8c371b3430d4bc38ace135a5e0c62913e12ef63ae878326012eee1a38bde9773119422e82e906c6694c3714b7596ea296a5dbc38728bd2ed63699204976710640348444941b298453187ef14c90c6e18d8a0c966f2cdc4fa4bb1883a008400a8787172b1cfc2fd4b758c4e29825b7d24103c92dae54f8a990c5627c25aec46508ae48fc3b7873f0d5d1c4619387110edd2cd659a8a9c966f279c3fe89f2966b2a6c3fe8a4a962b290453087fd14c52b0e5518a9f0fee2932427c9f1038a28a2301caa1153e1ff45264447950e2a843fd8a9e85972a8c3f98aa081132d748198b75088e2cdc5618b6b01120b2c2328021002a180c3798ffd015e25f44c380b104d22cd432a864721de507cc6990ec8c072dd40178b6b08ca115c35985d123a62dd43018ffd088e11945b584570d6617bc35a96d11c6238cca3f4603888e1c845ba4447958602242238e9b1f562cdca7a8f92888f111c7fe8603205e1c04561944d010a00bc5ae8b3716d6106c427997f162a51fc7378e6a909f513401785d10846238c427932d1ade5d0476d460396ba2dac23284570c0639ec73e950122f5180e56184471ffa00bc59b8b6b08ca115c30186b30d6a174421188e3109e4cb46b78d6d28fd180e56184471ffa2d7478c821d16dd111e301844714bd180e223816908322b0c5ae8b37083a2e54374861b14ba180c8ae94f51e352e568ad94f51e31111e20c8ac3088d2d765ca822116b92e565ae8b6b0112008400a8b950ba217642f18fab267a3daa5cac08915863a6c015842311c6213c0448b3715863a6c01582cb269e3d625aecb37158602241658b5d1eb23a6c0158b950ba25d3c2114b9581122d7459b8ffd15863a6ca698f6b007e00ac5b58021002a07a41038057109a24044a78f9296bb3ff41368b6b1586022416580af12f92b0e20c900b1586405a59ace6704d209b48718b5d22b52b0e5ba802f16d60b2c079847524fe2b0c7fe8b95016209b4b0e85ab11fe4a049a088db095e55dc21181110ba240845b5846308ae107420d854b308a2cd25cac9fb12fa4f6c03389a0958711d41658b75005e49fc079846308ba10640b483810c4a11045ca8a611762386c85880451586551421190c30ba21ba49734bb188ea00bcb0e85ab11fe23f494088db11ca138c2118627085105f61b1817c975729845d3c4e714ad2e7e4d384f314c12e5600a801b23ce47bc0394b91883610644ca84f309ce25d4b12898a971f008400a801b003e5baa5b5c0891e66099c2318457083a106c20c8b8f1ca2394c894847b16d644cc3d992790b0e494a5b5c419171e44a45b58267263657fa5c7cb6b04ce57fc42891a1005e520ca6c8133021e0a0c13d907b26de411a087c463021d2e1e927998c9703118c22e96ed0b092dfe022945296f7009c9434b798e9207aa5bacf330113022480b4b718732098a327c2c114be193c4f84b6f805610648a0846508ba36746eb917c96d70b2c7ed408981123ff400a8b6f16d652f2561c2cb08324284231845d343a2b0c85c4b6f81123ff422b8b6f23c62dae0508b6b0832402cc238eb296df02247fe8021278a40cc7f6952120690e56232839496d70b2c20c90a1008a02247fe8465004209dc6fb825e81130b2c20c82b916de02248508b6b0dfa4304022955b2ab25afc8454b6b8596022420c90a108ea008424a88fd2342011471a95fa933f13ac522408988322dc4044914108ae2dacaad92eb21ad022600a96db16de2dc415c87010dfa1aec23a849511fa239448288a908ca115c0108015133e2dd4a93808d04ce0224162829b2d6e1804acd408d88ae005404783a10119267e5b78b7105721c0422b8015133e023c04687c1130e0eb41d396ab0caa19444cb8981131e25ec3d28994933f0ae416580ad133e2de44f48065134e05ac0ba9a0896f311d424a88fd23422de24cfc2b916e20b2c0568b6f0e0211d424a88fd2342195403385c1133e2de615f91a6933f267c0ba89ec96eb290491786550c7a)))) (q (q (ReplayFast.packedGroup 6 0x29744f481f528ba288417e8349038a0b2c52b84db2dda091c05e89a713a6660c1e791aa859707141a487310ef21274a6385c30eaa1c2417e82ff14420e1c519424b827229346408a408273022409c87cb0fe62f7c1658c8114c504e609c8aa90112092c5e683e5154a0d4c3228a95162a2f0c53f8603083610642718443088229cc029863d0caa251c59a8b3702d628b2322c08907ca092c58a824b01120f9430184193029092e09c824b14c6192c5b0424b8272092c550461b883630aa125c13904961944531424b82722aa430d8a9d128a298c8f68a2d152a008400a89f503d6092a30dc63b0c3505ce328974282d718a40fa8718827302243ff8799027205ac3228be7195a6704385926902e519160b5879902722274322867919022fc45328bc333821c2c3bb878f2ece49a44f48a5514b6269c52b8a3314ba0d3c0fa873301861d6424e82ff077a46b233cc6450112107420c82cb14de2a445e191890e66297c53d8a9923da1d6424e8bc10b8627c4a2e8a2905fa07145dd88ad1166211c49087970bc91916044873f2ece08041658a6f13622f0c614416b8f3204e4044816b0c8a2274462867905963204532467988ca117420c8bc3181a57f445787770cf2267491282010db919e622e8b611902190433c499d8d76297c4f48a5514b6295c51986cd0e66127417f984914b923168f68a65115e1c2c9348a5e8c8b02243ff88c482e719140b9416b8f3204e404487ff02d623165f38cad2e1e26740b9c173150608064628200933b022465686458ca229620b9c5d113da008400a89450c3607ac512824b150905ae3cc813902d65c3c0b943ed94d628544ec8a8f144e26bc1df875703ee0bf41a39565018246aa0b9c799027205ac1f682670402320432286250c76267450a89ef069e05cca2e8a26933b1cc4344899c913b106c3a0889d139612ea4cec9e9141e297415e834f03e6070c2e195328c8b1e640b583ed04ce04e41008c81128a296c53289e9141e288430d834f02e618a452e4201a48219145d8416b8272022420e841b059628644ed8bc3077e29ec3ac80c5133a2a44920873f13e25d9c908834f03e60afc4d88a3b02d60bfc1009212933b297c8f689f128ba0d3c0f98a29038a354a1f6c799027232044df8799027232041f689fb18c6261a462c6a11931227620d853d18a10fb63cc8139190206644c342d7883a106452e924b13d104e604487fd07ca27243018bcd17be04e451e878f33820b5c5038bcf18c6265216bc46500425cc209cc99d01120f943fe846500420dc43be8a6d179604e41a38a2b074e098a09cc089113a2f3417f83e517be2db44ee83c102725c142b38a7d018a0dcc46382d710cd04e644e8bcd032a0bfc4ee83c107ca180c20e8419063626546318a07057a693c46388c511a20fb409c81f103ee188c59a41398272219a44ecbcd032a27741e08bdf07ca180c35d86cd0da62cd418d81f7132a318c50382bd349e22741534a6d85fe0f9404487fd179a2f7c5b6899d13ba0f043018351018229b443382d70d9a1b4c59a81f706350b5e0f880890c06107420c8623166a07dc0fa831b166e0f8416b82b696db0224301841d08321d5c3ac8b3514fa1b343118567066e1fa2536c0890ffa26744ee83c1118e48324cec08917be2f341f286030ffa10641f1818317ba30342b687031a061b4c51e8a7d166a348418d918305fe07dc4ce8089179a2f7c2b683e30192057a4cec9b306a2030c43388c7241d22be1f1973a8f3302241f284190f3222bc4ce8441162922be04487fd097a22bc6518a2a915f04440448bcd17be329c1f286030ffa107420d841905fa0d1cb8988ad115e2f2c33b8a7d09821d64385874b33822a4c18d83bf196a2cdc9258369166a32dc0fb88b8915f0d1cb8988af11a222d443b8089097a14542578bdf07ca180c20d816f023a130438599c106360efc1f682bd2b8126760888089179a2f7c653875d07ca180c04287fd08c6115c2a58a710a4e2db47948aed14da3f8c4ce901d01023fcc136827b140d29b67948419200202241f286030ffa29b480e86f31fe64034642c26921b929b60de808917be0f9430186810102178c7f98a93190a0afcd0899c106351e660888021002a32bc25e945d197a33b43cc864b0ca2195c54881eb14de28a44f881c50a4e3f8a3ccc62528ba044465784bd01120f9452f863b0ca6191467a879b0f32149c5118a6d13d629ac1a397130b860714c5288b299eb582c7944ced822232bc25e8b6119d932f60888caf097a106465e844119db02243ff8a5914aa29948f38bc3134e32fe2728a56997b51740888caf097a32f42938a6f0ca2295265ec111195e0f9420c90010772099c65dd0dd201932e63a784c29947044423184570836328a65bc0bd018a03ac0c489dc996b0efc3ac834705fa07140f982bf177622b445788b911a202f406283ed13ba058c1f19a0e996712f45384cb1864e39e2657c46308ae106c615854a995b2a843ff8a8699574bac5984c1788ca008460b4ca788c6007c0868c0d02112f7e5ef87fd0fee2aa2651c9470a9532860cf8984993f1d743c18085260132763a3841b0975326e4ed80f51475326620e873f0c8a17d25b7c021002a2dbc0f64c8985ba097a643ca8710022a7a642c603166e321454a87fd1525321632480f09907296c640c4190ca2) (q (ReplayFast.packedGroup 6 0x5314ce086bb0d9a0c6c59a83cb03ee0c94494957109c629243a58a4281bb04e40618a530112293c3fd8a470ace29142b680dd1c5e2f4206ec13913a2293c05e8a1f069a1cd425289bc817b04e4a2e8a4f017a29142f28bd0817b106c20e80c30272294c06e921128ba293c04487fb148e02f44de84190ace1c0c8c289d105b605944d240dd8272023ca2e8a4f01121fec52380bd08c6115c3a7854b0b8102f609c80c314a602f45218a4f17862f2205ec41b0a7a32e2047c139017a023c06e8a47149a05841b68a410ca249c20b0ca4d134a05842778a4282c305cc52040dd811e04e405e861b0186294c5e18a451942290c27289a4811f02f4231845706ce023c30d819b0346152c0b0978b01b90586061899881bb0fec0cd801f0c3606840d1818f06ce1d6c00d8bc301b20d0c0f881611306517406e416188ca00841c495a32989037600f8463021203744e789bb144603d45be40dd85fe007c231810902c2061c29389a913aa037453341879f7a03d44bc416185fe26e44cd89c301bb0f1c1a580c117161d648d5408f87f602f41b3978b01ba023c05e83890812030c232802104ca0a0c3ba8c1d14c903be8008cbb1e51023e05e8409011e0804cbf80c308ca118c22b802104c60e1c1c5822716de15244e68a8d141228bc54b8525038e03ba06ec46508c6115c01080dd04c60e2c2a4846500422ffc23284570d6a02f45b78c4b184628144e38a91348266d206ec0bd08c6115c1c483a10a92308c0c980dd030e007c231810d150e28ec0b089c6830f1d6c00a801b030e062c119865700d9064e1b38d3316ba1cfc4e38a913482406c2ec901c82c329bc91989da81bb10642218a5e817b02240c980bd02c203743fd80c303822e3a0b0c2ed0346111a05ec193011203743fd8753018604e420e860314a6291c1cd89a506b20f2451882ff06262f640c183e30ada22bc35d86d30d9a1bb43748ca702c21c2c18d8b350bea02f41e281f714920c944949570862704e406e80890ff6291c1cd89a506260f26061813914a6487c2b3899e8737022406e87fb0272291c0618a530326058c23280210312065416d97bb2989064e04480dd0ff6030c09c819314a6291c1cd921f0ace29142758ca113490e6e04480dd0ff604e40c98a47073606344c2439b8272064c04480dd0ff6291c189c16305b606644c242db82722744518877d137a0dd407a88c910ee046c28a8527097a290a0c9c08901ba1fec0b180c30042005400d801f032604440e08c01088e5bac1eb818b188a275c4d68227146e0bfc3be83c71b022e24463854f2bda482468186d3150a07dc50941c181121fec0c98163031e068c0d0899312f226644ba81c1044e260a0e0c0c107ae264c17f877d078e0dd45c988c70a9e57b49048d030da626440fb897e8327064c0cd81a312ed064e01080150036007c4e281972dd5037609c84650042293c06e839b17fd037609c8a4f1456070406e8193171626ca0c9c089088e2a2409c8a4f01862a9c2318457003e061c0c989dd021227242a48525044e48c451e422788ca008411340dd811204e452780c3154e07042238465004222b446180dd1366061c0c989dd1392360451e82278f1e0e24ce0825e81bb04e452781c11512118c22b8995032e15242778cb2818704e404487cb01ba300461382270fde293c16d80c30383068c4ca40c381121fbc24e877901860f44515873508ae008400a841707120e2c1b18a07012627244f981e5062607044228fdd1f923c844b3811904da1e9a061c0890fde28ac3bc875508ca118c010801f147a0f2424e83950742272408680c313e60d8cd2982648187233c39a83490e12286c0f980c3082e0f544ee84a5971a0dd2061c2fd06520d944d99713115a129406188b88e130d2417e83d317e2694c54d836503ea26ccb8988ad118622e41ba80c38186277453e856902b50c4e1a28363062607044f942db81ba04e404482270fde293c3e58c2718021194010835b05b6694c1c38264893b0bb44ca42db81121fbc0b1818f0342066c4ee89b31392030416d838714790b6e3bc841b08322e4c2a7855d09ae29f2113c08901ba1f2c600813914a22a9416d849d14e6089c33cc4f11369089e231845d0342016c11385be893b037409c8a5101121f2c613849d05da265a24ec7cb0112037461380850272294416d874f0cf230041ad849d082d19e6232846306760f44d3545e58836251a24ec1a3132d0b6e06e80890f96309c16d849d0caa283224ec08901ba1f2c24e42db81ba02243e582db093b2d8450642db93ea03745528a2d0e5e0d3409c8a5101121f2c61384190c4a127454a81c5141a18f454e84430b86014cab988891116248c48a92651292179450e86bb0d020b6c37e449d81ba02243e58c270c8e2832165c33706560bb40fec1a3082d03760448021002a092c16586790c3629bca2e81fd145a1cec8f899890c4a037453141fd81120b2c33c861b14de1ccc1258021002a47c4cc4862514be03768f6864103d6022455087cb08ba119436c87550ef228a454889f115320bf41a481c50b8607d406e96ed14f6127442388ad06250376514834905fa1d544d8998303fa3fac45687cf01ba22e233ccaa10fe22a1a165c24b0eea298c1008c8304961dd416586458c362952165c0890fe2092c3aa841b083229648f8863b0ca6) (ReplayFast.packedGroup 6 0x283a0f0c0dd14c2296c20d8419011a1fb441488112e4629045328951057e248c9318a0f2db22fc42a78a5d09ae6214b3541d38c52298c04687290fda20a44088a4114ca0afc16087790786283c4fd8bf10d4229740f0862b14425c840e9998712a260cc93186650fa10d5e06e8a6106ae008400a801b003e1e643148a63011a20a44088a4114ca0fbcd32864508361d2c38e43ef87861de404687ed0e5210741f788d311a2255448c87670a821e843128a550d0247f2314c08f010a115c40e87450c5202245de8a650fee290417681a3074a4bac055479981ba298452d87990f4e0e9c53147a786ae02343f6882910225c8c5208a6512b60f0c91483ee8f330374530864594aa0ef627184f116ad037620d8419104619140468a632ee646cc4d3832d09b632fa047c99301ba023c3cc8986811f0ef404747999326106422080150036110cb6996ed0f311e9634e86470be914f639e8bbd064e564a29dc3050e921c92274c581193a13a2047c9930a76022404788170a791e664ca898909c6262a360ca0713fa138c4ff4629883a1a742fe453b8a761b044c2862913191e5e6438a4c8d83023c39e86c113191df62328b708eeb0f1456e96ed09da2f8a3a6c7470e7a0f12393c72b0c4e1d9a360c53b130a023c3fc8993193e2662314c801132915b620e841b1aea35cc3d9453b97aa023a273c73d17790ef604783a7883614ea112c7471779071620e841b1b7236ec3d940dd9902261a04acaa30d822a62047c08f0ada005400d8b6700da01c402989932dda037404a88230e9a1944b7b85ff0e4e0894d1e89ed150628940fa8629038a66fa112c56d002a006c5b3806d00e2264c04a86512dce262204ac095132903764c9856d002a006c5b380711322106431e8440812b02542b68b670042007c00a801b2dd601b4b7684e7131502562b6801500362d9c04780711326106441498150882189431e80dd0eea2614047899706ae264c160898f12fa02543d28977074e260206ec56d12f6265c394808f0fda2d9c02983572e4225644ad888f245208940fa80dd14962a3c1de847f1472095c50140958fda1ca43b389531232106c40889990a82262404a894713011cce54f84e314f507860f087328eeb15b44bd4753834246ba132d18904c91d3639f8015003601c4036864b0bfd1cce20e874c8e131d6c3ae882c8403080453d4703952626bc2758a788adb15b44c9433d865a0cf412843c595ba0f1427884ef15110f164d683c5136513a627489ab0e0626a2274c7090e0613a4534470994ee13bc533458188c6106c22e841909ae136c06a858089bf106c20c80d509bd1c0e27284e1135915b62b68b628c9b0f64a2f461b8d820f32301c1fb1b7914f601080150036007c29e456d8caa261a29ecb912dd514962f1910e827304e40468a50818702340618aa8893b04f492d444781924f421dec3bd07dd0f26233928c83270cd40c943c78e7e19321e2c4ed155d0e8633a8898873704b4b5943958532511a1acc27d1c910d2e14796f286371d746f9431388de5d22165c82905950bfe017842285d31fc43e942e388da5ae216dc36720d5092e16a99b28467129ca06405189160142046c795011902ce18180b2844f0c14cbb41f1890250a20cdd61b0f89064e196973e830f20a4afa416588b6532a0aec46b33c1056e08a9322821f1d2cb9640bda5de4daa047c997011b02340448187021e111c60080bd011e1194010815b180a5314131415b8112061c0878021002a006c00f89950ff65baa046c0bd0112061c0878447011e118c22b801f0742268c6078549011a0e240868aec821f02f404781f1021e0d942df815b05c6499cd3383d51701056e0f880bd011e043c1b2819308324d2401084410886019c0468625302a030c00a81e913320f5c93386ed02d21f9438583191e4227e44bd410f83e202f404780c3004200540ad819b136e092c0878a09044e0f441c3838b082e28bc4e6836302ca27dc0f2815c844f030c04780bd02b6066c4db8395021f04cc1d08389021e27341198a3e8337056c09981f1017a023c0cd83a113460e240878975130608cc4bb419b811e02f40f88193044e066c60c422785d2005400d841905fd056e0c981f1017a023c00a801b0832056c11382e905b60bfe1768bd285b7329c0cd838b1a69089e0f88187017a023c0618aa7136e277c12583d5082e0b6c63c415b83e2061c05e808f0186089c55389b713be0f5412588cf02b60b6e2b484eb1501092e1768998844f064c0f880bd011e005400d841905d2092c113819b1a69092e176806d088a25e437695fc8467059407a8fb283e3064c20c844303e226c40c98067132507c60f880c315462f0cc1e420189d626c20f8c187153d071e232802103830b8412f419394be061c05e808f0112064c1748a0c8337499c19586d31b79064e0618a650336005400d80bd011e064c1b28073015a261a0cdcc0b0179061e05e808f01860d9c0c38c8114ca064e93382ed130d061e05e8367011e030c23280210ee21c2c55183d720d65eec730416193f227bc4f281c713c103760f981f5142d02f612580890272023c52787fb148e16fc09c8089149e1fec52380bd143e0d3417e80c314a6159c2b68a4513a20584518877d01b905ce27589a482c3031409c8a4f0ea6022430180c314a6107420d878f2422))) (q (ReplayFast.packedGroup 6 0x1fdc27889b6864f28ac51e873b094909964ee89d10fee277a0e9c08f004200545518a3b145229344d88a6f0e760d1c188816f1a1222b43f68ac3118647b45b0864b06ea14ec0f589db031a3f220e2c265011e07140e98085064e372c6d880f3031a326a193c085138d0b5e1278dcb2ab636e20e9c0dd0832110c0c3801b03a60b5c0448ac3038a0c9c35283ae864f074c16b81c52c0e006c0c380890696023c5618587083212d41d7826705ca0c9c04f833301dd0d2e53a8a710fee290a199c41d08361ecc2b693191b9d0c9e047828101550c1e63f8a4e85af119420e841b08ba207416b95bf0f710b5e20e841b05ae0cfc3dc42d7903a074c0c380dd011e107420d84190c460b5c2da85b7044a135c2218c9d061e01a43a293010676370415b84de85af107420c862303a607140c382d70e8a0c1c3de83af064e17f2183c745083a1ef42fa42d7903a0c3c06e41c588ca00840e28089103a0b5c183839704bd0c3e04784190882110c0348658860f0c1c232841d083611741ec87b9067e56fc15b42d7838a022440e830703a6006c047846508ae107400a841b08ba1064a5892e905ae0b3c16a8d372f662dac1a587b9066205a4a918da485af119401097c0844b023c20c80a50885071618381d3030e006c047846500422b0c0e282e51911071600d830703a6061c56187ed01ba118c22e82d7044a306414d81c528fe1f1c96385b8838b115c00a80930fda03740478021083248bc05481ed00d205847ee8fe11fbe071479099212fca35f2112c08f04ae1a9411242d7811e115c00a818d072e024c055426588c6007c086839704c9089611286fd0c7a5ada132c4632f96107420d82650f72023c231801f0212063413282d7103a115c00a80932f9604343c481d301ba1d7c053806916d605a46ba42d788ae005404980ab011d09960c3801b0112118cbe5801f021a1e240e98ac3011e04240c68457002a024c04784650042097c16e80aa83a71d6c39e9300830f118c00f8187071a04320c3c08f034620841d181870f8e17020c3c08f0346161c22b8015012602ac17397b30662058404780ab08320e04199401b811e115c010801508321d743c1835700361894132830f0b0e202416b81a3074a061c0498ca703a602ac0f682e702c205a4199cf5f1eba3cd47a4813534110b5e06e830f0a7a2024199878304ca006c3ae8357011e1194010841906a21d1416b83af298a097c2218069316d0b5e187880905ad0d463ae878306ae107420d92112e2e55a216bc2d7011d0c3e06e801b06a2195c0478069061e09943ae841d083613cc15c82e7049e1e5c3dc808889e7023c22b8015015202b4094809286a314f4132875d0f060d5c19997b306620c3c00d8465083a008420c83510cb10cc620e98d6861f0c3c132c333011e099440382e50dfa0e5c60b426584ca2014404875d01ba023c20e841b08321ee43df844300ce1c8cbf689a914e213cc534426586661e0c231845704ca1cf45de87c9075a32c2132c0890666006c3c180dd011e119420e8021083216040338069072e0e8c1d68797232e0cc43e4874504ca1962198c75d083a106c3d983311b965554b7f80f28b032fdc06e455d811e154e20c854180ce110a29dc84f15210cce3ae8be08037023c23280210036201cab1825f044b1a94915401b8eba1e0c06e808f083211140338bb30a76006c112930116f2074c6038bc720564ec45358a9309e226ba00dc0150036007c20c8333010a093c30f8b6b1cba37ec340955b30523f9a29dc73d100a1c445de44ed8e6a2eecae187a0864f0a1c19343bd824651a21c4c3890779139e4ff89a109ca27f226fc73313d6290c15f8a10864f023c22b80ab015a4bac149823f09bd061e1938331030d137e1d597b287f327344e487f713790fbe15083c3805e516a1a4c3490e310ef61c5809283fb023c0fe813886af107420d853a86a3462412f430f88ca0084ab1825e85d30af4923830e85af0664b85424ba9b647ccc0041e1819201ca0e9c745177905d63b087b881bb297c04281d301ba05d40f0880d09ce04e20f0c0dd03c229620baca4114b229940ba81e194c22e7c52c841909da295433b8ba682eb1fe4044881714c607844b8922912da24643bc919914aa092cab0816302da05d44e983f9134d092e1a7835113d2269c32996e683c35b64174854f0aa6274c26f8a5683a7037404781d3038e07841eb880b188a297c042874d177907860e980dd14b2299452f881f01121fd440d8a60838f071c04741c185b207020e3c2d9038d074e531808d03a6204c52f41c7838e023a0e9ca63011a037452c85811756209452f40dd81ba297a0c3c24f0572105a06ec0dd13d20b5c1ab8a61030e1fb4414881d102229045318a650ef20784324824b0c36074c507418781ba27a41ab8a61010a02240468a63030e29043fb8a65177a1d1c322435790465c3a125c08d0fda1ca420e841b12da24641de8a550e9612ec8fe85150d021e7a0e9c3c30ef202343f6808f08361064b6c81d30fa107861e1877906a602343f68763011e106c20c8a5b16ea1c9c4a8892324c64994b6c87d1141e074e2a786bb09ae092c52b855d13a5061e40e841d0832492c04782eb034617045dc87c70df90376047801501ba29841ab81d303c2298c40e808907de29041d1818687df1fdc15f8a652ac6) (q (ReplayFast.packedGroup 6 0x6174bc6426586020c0c41b4247802a47d2112c7bb08d651e413392532b3a119c70242038b762cea100c4b51fe507fe3f987f716a107f6a899a2083d753fc96b41c7802a5314aca921e838b228c1534175802a07fc101802282d7005462799f70fcd058623a961e827356cc9118c3a81eb13e49bc40efa4e65b4206ec21d0432432206ac40d1069025628c808f920a23f4454893f0bed02360138d9c8043162c010408784fe1ada010c4f93165007e33288ab0d19006e97b8fb2802b0054047858100d2037200ac0ef002a023400d801f027203d43b4841b02c1005601080870036007c09c8587002a115c232809501de1abc20d8419096a035426b85b1225e451cc9e91d481ab03bc53d4087804212bc00a808d0036007c09c80f50ed2115c232809501de1abc3848463083610644188543096a39c498087d709ae29ea010c0ef01ba157427289b0802b160400a808f00ce037200ac0ef0036023400f813901ea1da4384808f0836117420c816b09ae136c19a80d526021f5c96e84bb01ba2fdc00a822101423ca425a8a6e802b023c04a80ef0036302420d8419011a007c09c80f502d6136c23284630ed21c2419a930109ae1f5c3c9845d10620374320825701aa4b7425d85b508ae008400a80ab010e32ac0f5817514920fb454a417581de178c53784b51fc505ae07789b10036023400f813901ea1da420d8a7b09ca05862608a6e81eb03bc00d801f027205d441640ef811a03bc32880dc81df106406e8441011e03740e280950036007c09c87ed08c6115c20d84190dee1bc40b581c701ea157426b80ef015616ec2a5808709ce058438181fd14e629c423f89ea83fb23d42728a7c81df03742ae801b003e04e404781990b6e03bc0b0c9a91366138c4d540ef81de30fc4e040ef8036058406e841908860254381808f013e03bc53884eb14cd03be70385270d1203ba07ac16b01e9074e01588e6838f05ac07a854f02d6006c00f81390dee1bac3128587102216c40e384b5012a006c00f81390fda29cc5218a6b14e229d439883530ece25a4b6c41c7a01a106424d88fd2342400480f925f1fe5070624a931324f905ae25e808f0036007c09c86f702d620bc2db80ab002a5b6a0b5c08f0036007c09c86f708c6115c4088549025a04bc0554095811a025432380dc812b02340b5809502eb006c00f813901ba20d454f855d178608020b5c08d0036007c09c80951059030e0188f20811b106422080dc803f006c046801f08c6115c60185490979023600f85e50036037420c808f0882110c029806902d628a400d801f1952037420c808f0882110c029806902d6030c54f808d0fda106404784410c4a110c034841b245a13043a5853a818710642ae8ca908362a944da84eb14fe2f0c26b9737018505ae312808f03460bb441482cb0c7a191c467808d01862a7454a95d913ea07d41a48a2c803f006c00f83d702d6071c0ba88150ea62f0c0468a7f154a13ac4da417582d605d41e241878fae49120bac0dd2c56023a0b5c01f0036023c23280210382203c0468a7306ce0f5c04781fd188a05aa0b0c161154905ce0fd86dc82d726d42778a8a803f007c00d80dd0aba030c414882717e5058633c8a72803f03740478553078a006c061841902e6007c3b48440803f006c0618bf7104a023c034816b02c200543ad846508c600840ba801f015607ac0c3879326020b5c6ed418788ae00541c4417588ca115c5ca864b0d5d058600d808f08ca115c010801505c2028435a83c703da30240b083811ecd05ce20680c282d71d6c2328463060a1d0c98083870f2503d620d84190eea2b741e28a8909c2589453e40958c960372044c06905ce094200fc41d0c9617d200dc77d003e106c00d8c2534a1006e06e808f0832150400f801b09d1007e04a8d1f0752025400f818701ba00541d3839f003605cc07a8ac30112115c0498749060a118c20e841b07261ef43df87b9021a1d843af830f0ba217d40b582250d82193c6e0416b95da51dc6ba40f5803e00541cf845701261d24182808f08c61074010841b103a32040ba808907f207140b581e906320e4c197810d0f662bb40c6826503a61fdc51e8a0701ea2a4a0e9ca3f14122a5c07ac0f503863ed20e2c1c5011d05ce04a80dd0aba0e9c1cf8749134a290c0b994372951071632a8bb282eb10743d241738aba0e7c182841d08362064527817302ea29120c3c3ab012905ae4fb89f30fee279a04ac0dd0832110c04a853f011e066406e841900d211042e0881d083a106c1d687bd2f660cc4a9181610f7203cc711409581ba157420c8187012a68644e089bb137a266c39d8347170622d44218bf700a623c427289b9048e270a04ac1c5012a1eb40444095860e0374d0c81c50f121ddc38581870b0e006c20c809502d632041a5832703a668247f741d3811e0b941d7416bb432074a04ac7ed011e119422e84191fe20ebc17282df059e2b0c36f8b610c96405432084430ee20254029834513c62854505816b142d0c1e06e9a19038a1e243bb81870036023c19987ad0112074c640834b064e0c1c13283eb031a3f3a199c0dd343207143c48777030e006c0e980dd343207143c48777030e161c00d808f08322074640808906960c9c132818d060e0facd048fcc864f0c9c5278a1f1462269439683752e322e0a193cb85064e) (ReplayFast.packedGroup 6 0x67e438185d11bd2409229ac04533f214d2394c66f28091c9e23687238cf613aa29acfe908c63f92179c09300360bcc23687232a422adc7ee8535043f2adc33284752a96241449f86c32a4200ac420821e8e4760847f54535a95e3a82179c09308da006c17990311fd214d4a5799d91d5d14d629a8ff885e7024c00d871905e61c8c0188727297e110c07492e511fe23f446d88e5084258542728ead0de62e6a393cab70e3a3a8a391cab71fba52fc75042f38126006c02299f905e61c7601999a085e70bcc7864719b08e006a388d51333191c2623a83968e0700c4bc1961c875315ac03642f385e60ea41f9434186820cec0ab98aa8d831bcc1d6468dad6a4eea324c5af0b3245da1f9c7c705326684097802526d10bce23687c7025e0fca049c01b0d1a1b0404982f30c923c8237bc133053609d41be93d88d83024c1798f288d1b024c79782f385e6006cd1a80452a324bdc7da408b8142022a324c5e30d81022e146812301150bce324801b05e63f9cc1091668ca319ec273c48d09ce192a179d01d0ca2572c02290c701420914cfc90e5295e09dc22a845921ee43acaa5955911fa0a6c4b582f30dee170232ad96133191946aad894f11fa4684cc692f7207d10a63ab87590851192600d86492f2a23fc46d98471d42472475740df807e00aca92964d00ae037c211464980361944324961c843f0114aa588fd2ab2468410f94d88c9323fc46d984723923c0a049c0930d1a1924a5f84750cb9192600d868d0126192432a80930de61a34324847500365e54221842d305a3a22324c01b0c921bcc237847500365e54221842d1d42642c360442d9202213401f802b272a10b2360d79500625e0a346c0930d1a52fc794442d91fe23f446d88e508464b24216468d8036611c7544679891a13cc3254677b3f2457a32bc5d1075919567f392f51d2919267f392f51d5914d629a92e4875b11bc33a91c2812711d400d86550cde0eb4bca88fd11ca024c93f800100624a447f38f630dca43e2049c01b2f2a1694c9580930b8212f422184b519c50eb632a8f2900360eb4b0e88fd234219221d6c46f0036587447f88fd11b60eb4372866f008a67e4b7a848d21c9024e47e91a111fe236c23780330532024c09184b51469195632b86548cbb60b4790465788ea195cc168fdc8caf117455b8fea8cab3fcc55b901e8ca72c5c2e086f116391946c238ed48c9f4684c1c464b891a56fc8df84648a6b14d447e464988de0114cfc998d22be154c8344645850631ea320c0ad282118f624684e68037006c7e646238dd2188a314c27932e9188e14787b12aad186ebb1848d0a8917f6246853a859b1d7c3ad865c802b005416645f7802a51022fac01518b5179600a93ce8b030054616456d802a2cb206bc01501ad15ae00a8dbe8abb00548ed44dd802a1372065c0150195154e00a947c8a8700542b54227802a089a2a0c015293114fe00a94a48a7b0054b2e453b802a4b8a28cc01528e913ce00a878489d70054aa844e9802a30f2273c0152975138e00a91b889c300548e244df802a4a2a262c015098911a600a919088cb00542344023802a008a170c7d90b75006e00d84650442006c23290dd04da3f2a00dc46500360e04232801b005e0a3c17086e908ad136ebf090b085c3119400d8169290e3f6200dcfd708ca006c17084d78f8e135c13390dc89af376447f894e89770a54b2142e1805e0b841c444a5816e59da232c01b1e3d118e00a959488bb00c4ce644578cde11d44a7978d11fa10662e893fd2de90e2684899131e950c3e146808b046e57a41c892f08037006c2368389061e04bc9ab401b9f9a10641c4830f0066006ca5e8fd72ad6572c7e4441d8dde592220cc389061e006c7e68033297a1064146808b02463ecc7eb98411fb1106e6fb93848833011485790ad2a42556484083f985360d5ec3894ae80373f347e5801b07f20d5c187401b861e006c7e543f9861e00cca088389871202841874389871202b41f6c0332db5023e0478494878f50b447e43a991ba2afa1c4c3891f950e5e018978c871302b41d4801b1f9a0d5e97b83891f6601141ab82e530fd0d5e23d83f9072e0fb200dc3a92fce0d5c00d909f213a39fc1e396448037006c1ab84fb1fb2497c42f98871fad0f1e27d801a875300cca3481231f6604441d48fcd08ea125447e918f2342469c14d84750cde3f4c902848d078e1b94b7a43a987523f321fcc47b21766794aa496bf210d0fb6c16908687530ea44a743c79faa0f16cf28fc8875b00c46f743a991fa468492f8fd886af5f9c1ab909a874f167498f41f18cde07c21d1c5d9313212521cbc67b008a11d427d823f25fe4aac14d85d1234e217c8d088db11fa108c20f91d50006148c8ce4389a13642b4022955b2ab25afc84041f18dce07c21bac50924890d5e85795e724bd0d4e27c858b314214b2187c30f1d3d0d462559676869768a4bdf4349851a688caf74335807e140446b85b127a604cc2638097249e55ea173c02908ea0b9a199c75f12490cc6014968f15e2070c5a14327ae663f52187d87d1f99087eaa181f72d1e239c1aa821e859700ac1654307806e11bc14886f327c208e4b2c934686071404a974301af1a49f439b941885cf178cbc642e59bee4bfa170c0b129f50b7ea8395cc85af00f423d80291b6d0b3ec85978c8597)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c095800508da1d9ccb68ff8800b1dc41ac82f3008e0014b308fb486b3106c0238079084e5984049400588ea125447e88e5120a20fc45488ff110a09ac00242f38ee211d4179835916be125447e91a109c50d6602382f30ee2109c20d801b08da0d64cfe8ab720de1c8c83c4359808e109c20d801b0eea2adc1ac90768eeb118cb2c99fd20d90bce3b8841b00f211d421382f30eea679482147758836109c03c82f30036011c23a8045237a67e43ba846333ca41123bad9e520811dc6213841b0caa006a20dc04708da04ac20d877125d65d1c7da4771883611d424a88fd11ca55ec2639747007e4684023812b08da393ca6c961102664bac7f5935b1fc9106e0238475092a23f447291a126b21dc40228e4f29b2585475f8133098e4d6c20d4771a6b211d424a88fd11ca46840228e4f29b25854a0a8133098e3ac49ad8eaa8ed312bc01c956c8ecf011c4a7927b07e51d8e727829b25fe407a3a6c37103951c4605198c28c0b02dcc1144e3a37a469cb5f9078883766a475d42039c3a004c0bdc12928d1011e0bd8427008e080c00d434d87324ee20dbc66f0c7a123435b846507561f0c28481b703d9080e23a8fbd0e2212520bdc34d00f2109c0238057003611d4a8597d908360a2423a950b11fa23948d085a5006e1894213804533f2681cb5782031f7e3a7424680a11266478c088845b02f5106e2138047069a006cd03874c869b0d3403c8427008e015c31284750c090d3603c8427008e015c00d84752a1623fc46d9793340e3ed2023c0470836011c1a684e28e8f080493e44e3808a1d1c172901e808f0d3402395cb1fc50d3602384e3069a1d3420dc0a323c6116c022841a8e9b3edc55b80452ab25afc7e244e389f6011c23a894f11fe243c46d84e2869b11d4ba5834d2b961bbc750434d869a0d5e01983568e33572c7ee434db0ca3a8a023c0470e320d34b97901c869b1c64023834d203a53d480d87472cb2407a39dc09f23ed1cbe01b968a8e33673c1a6c04732ce3abc198c09f2d05011e38c901d069a1c6402380a305223f8c015978f0f52108c80d85d10de60cc21a6c719008e00fc23a8fe3069a3fca38cd9cf008d18c62228ade808f109c02384cd097a028c31886ef80665a2a318c443096a2c4a266d01d297e3aa2023c0471d46027c0198630808f011c04f8033099a504c319da351fd1011e02399a91d5518c6a088ff88c0b3f8ccf2901a899b504480e4047956e11d40238ed51e0a3c0ccf2866f091a3c0437296d488bb027ca08442ba5d63b421a6d1b71096212442688db11ca2404ad594b523a90c4686484632195011e22e8ea0800b176c23a82150c62001431982c905861d5c30282fd0e5e0d3418883bf115a22e402384cd085517a62ec87628973114425c454588b211543f081510b09138ea7b84b98b3a12d4c2a43f98a1611921abc09f2d090c1ec3892ea840766347e241238dde465202bc05700360d5c049812333ce080cbca88fd23420114d0399f9234e3d047cf829b240a0fe2101d7632ad602ac47e91a1234e0a6c47285a52b36180418382030b822c5c3238b3a84071bac36d87d904050c1e11f93cc80af006c049812333ce015cc238e9480af006c1ab80930246679c0de804500ae1a04a8c8471308e3a14cfc85191d25015e02280571d2e681ccfc866f0dca3a14749830709c5015e35d805687f311c428c43578126048ccf38f2882f708dc47e89072342220c8d3829b05de0f940bd80db27260064024804b2656079491195d90dc50c1e22d84550a8a5e5206fc67b2c9d015ebca8901109a23f447288ff11b6169401f80df005656acb26842300ae12e4c3441238126006c079830702460d5c79883f90b4a599c47f88db043e1d9c27f43f98b4a599c47e91a1234e0a6c02293652a3256ec79b421f843e3a0a1abc0451f2e36647cd8ab7043e253caac8f711d2223fc47e829b11b6621c8d088e504e606d427f84f7331a5854c6585d10be217a479e84c7083e02e439241238036048c1fc85a5205a4d94b3388fd2342469c14d871906ae3fda38cc21f1d590fe60229169156e087c8898f0107f25562091c01b0e32048c2d2966711fe236c9b2821f0e7608fc3b4473b9d4612d411c98512555048e38c979511fa468402295191f8a469c14d829302463c4a38cc0f3203e1c64022955905360d5c3a34719808a2adc10f894f2ab23b846b188ff11fa0a6c144823911b6621c8d088e52556480c27b998d2c2a17442f893151d72131c20f80b981725a4a18ec3c72a150c1e049830700363cbc43e831d1f2e3ea49b28f75308e13fc74a431d81260c1c00d87192ed2029c39d9365063a611c745473bb08e3a6238cc73b00350c1e38c874d060e40ac00d902d1d5a52fc9b28ff6860f006c1838eaf047e5e5447f88db0ed34aac3b3c5d10ec712d420f474d8e321d348b391691e0252fc55b91128e9b006c183916b1e062adc88a80a12c3a478c47e845b23422dca183d769060d1d1e55b8ff2860f47dc18380ac8e77611cbb48e908127006c04982f308ea16ac24988fd23426634a6c8133256e3c722d8c5b10df91cceaea84e08e5b11aca428e8a8a6b141c29a47278ba21c0e33a828331a514d609383a085e7024c179801b008a67e43938703304214d4c23916d1e1216ac0199a0934566832381c04533f23f9229ac535008a) (ReplayFast.packedGroup 6 0x4cc8d3829b0cde1ba4b7a86db08be4ff4bc8875d0f060c2c08445b1863615fa209c0571d510c76c90800482c359e474e40f3846e058202bc00501e6088402b421f84ce5d5202bc0f30126001423a802f31a25a7c02b8ff681e700140798381017303cc05c80451c9e3fe202bc23f00ad0586052841281e702e40798005290e05a2079c0b9012603ccbb48ab71fed03cea4380b9863a1e3c8184057812600d400281b5283d011e0028b65008a024c2138957129e12bcd1c954902c223f4263829b0c024684a6c813300ae006caee8701008e4d6c36d921f2569015e002894f11fa4684a6c813302220114cfc989331ca4092002c0050b6202e402b9487043d015e002865502c602e4053861300ae024c213878901e661f474b40f388d6359a05cc789000a16c43c2954b11fa2394b0a84c723421954cc688ff11b60114aac829b045a13dc309816301e6024c78e8d7509fe4e142e885f1083e02e498a47898f1216c23c2c61300ae024c002878524d63cba3c2c0930c2616c402280052a8a3e9c43e84fe8c271e642d8c31d0f0910562358d48878f2c5c2d88b1c863b01143cf955885e7118c795420f841e48720f8c29531a5015e213865502c6015c022800503e2551479841f1812655ac022800503e2109c32a816300ae0c740b086012ab20a6ccfc82f31f290c76049956b084e19540b1805708ea542c47e88e52342469c14d959b008a681c00281f133f2024c18e80df1e7d0c7630082f283e3011432a8093000a0c74cfc8f9503e23e741e392d6863b1954049847506390b9e3aa87592ab9074614a82e6824760c420a81d10606235cc1b814f0ed61a14bd5861302451eae37480a5046e20ca394c46b0dce1ca23d3d5f92ab11e7e14d879e8f4b176425a95c68cab0114aac829b0caa1e7e96c80928f2f16d437c4655800a3cc43c48799084e006c04982390caa02943cb4655aa96580432a4799800a2adc7914789a90e1e223cbd76508251e3e5af80928eeb6544396c39328bd1c262d48f9c8ce74814a2f8ad928e1187e000927e87f319cc1fc45d78ce261ba049c5d701261dd230dc1750c3d182633a8246862348ec0b586d8848f0a0cb3141c78b525ba2049c24706221c2404986e90cde186c0e342478bae66a47f240938126521c30441c7b3520c4404999690bae18942138709038e1ba4156827903625cd487285cd1ba506c6235866f0dd20ab413c94392e6a5534cba87450b9a06ec0d841c78bae024ca43868108ea109c87590f308d6140413c824721fe1264aa49a3911fa0a6c26391a1039653640e381330afe16cc00d998d08591c261c08311b2420c42304c5d71fd50c4638499a90126521c2eb86090622431a304d9a90126521c02285d708ea253caa48161120a0a6c300890b0c1243ac872866f03e2123487686e30b521d943e58803057a5fa2304c0933352521c2eb8feb08c61822384c0930bae521ccd48feb008a0584300954905361894d1b86099fca175ec13809289c716dcb64442d89c63ed219ac0a501890b9e373963a83630ab499786793435031637482ad04f24d4499782f50b9a0ff420a91d90db612343c787e6812718240028709018a175c213809303621cb417386f300a611d42138443085a253a173c029000a11d419a82e731290cd63cc800508ea16cc1738fad0dda0cd43cb8ddd1f5d1e6600295211e5d1e5e24692428e5b175c0028f2b11d206c600281b10e13175c79041b18bae1e242eb80c50362001423a80312b963a5c15c870924fe3a42384c0050e12174439641b18062109c2eb8093018a001423a95cb24fe06c47cc86f3014a09140028475281e09e414d951d234e1cce9888f9c8363572c0d8846b0de61cca3bbc2ad281d1ccec8587088c13001479685d782d2031226bc733294d0c065d48834818b03143bb80c506023f7222bc2012e390c0618080c509ae64847f94301818a4dbc7fc40c5860203143ba43e98b6e6272164d27f1f2906c60028f2e818b11d40188301000a0fa4062927f1f2d031606282670f2e0fa423a8031156e0c0400281b1039349fc7cd41b18dca115a062c797129e23f447291a1120a22a447f888500621c242eb8ab7008a469ca6c959b2c2a099414d829d053e1d5c06286091256230410882c9068e07240d896548f2f0fa423a80310e120c04002927f16890fa638485d1129e23f455b955b084e0c0404983e90e06099c47291a1000a3eb402291a729b2585414d8133098e46c49ad8f43282a3e821f4c94f11fa23948d08905115211d4018927d095e1c242eb85d1156e556c21383010126001402291a729b2566cb0a8265053a0a7c3ab8609018a24ac460821105920fa438195dd1f5d0c0655b8c8508ea00bcb4f8475129e23f48d088e5234e566c14e83008f271eac416442f8c1210ba3c4c0051e591e160028f308efb00b4cf54777800a3c8a3bac0051e411dc613396f08ecf19bc6b4472384d200b42d192ce8e3319eccaf4655800a3a0a048c0ad0121138e7f58fe90aa63f92179c625346d001697b8004808f2adc8184005800a5984023400585e60014271947b1f69001600282f3008e11b4a578e9c89c70014023846d00f2109c049812b32d900160028fb705e719540238427003604ac236996d008e001417996610e31106e2ef97d685e71954179435980561ea2179c4270036)) (q (ReplayFast.packedGroup 6 0xab413c932f284217340dd91d90db61234bc893fd243e1ed42fd4803808e3fba3e4d103340e4122317c44115d503162d594e08017504c40180c517420134005880f1e4e3f846d988a71742122c808944d0bbe5e8c0268ffd2096442c3b284850b2613f40a0979311c2236441f88f70ac2131c21e86010c5d002e40180c51742002c3e488071ebe3e347b78f891f26177c10a84b50eca369c20f400b97421f2400588079fc22e8480881cfa89a3fc2005c7bd081a16b47af8f8d1ede3e247c58031042a12d427c85892f26561c46c811110de0a0c40383b5039e3cec1b8800b0282040240ac5df2f064d4a401c0c5100611ac5d0866f0f8e205440cc02f08f66404a31978c902b11ec45388151fce00c440bc7272f1920563e3812d2f4611ec24a88ff11fa236c8d097931e6a3d8ca0a800105064da2407c7c7025a5e8c45387290dce16dc2068cef106220d42fd85ff0fb63454b8f81a89007200c06287c9101d204e08b96312af1203e017847b1742644c4078fe733d6444a408d88106851d3614d874c848f0a6c123480f9fc6203623d802f1013177cbc641cfaf26238444385df0062539c0e78267061a0ee2403c2832b5e54ea401c0c51742200a402c0312f89200e79080310eee5dfc7cb47f5a6423d823f3c6e904f24cbc90f92e88f93029420486e9055a09e417a40c5818a1f2402385171e491f4e23d8597231e5422062c047018a1f4c3e480471a7e1f123f2d78d04ce66aa3e7c5df2ae91f2602380c50f921f3c86680471ef64404134911f096a1f94894859f0fce569c82a47e7808e390c71f80568fcb011c7bd910104d212d4322d2510ba219123e7c0470fca00bc3e78047018a1f9401780473226440c23d99ea8fcb3df43ebda351eb91f2602380c50f921f4e88090cd1ef6513489147c9808e03143e2802f0f921f3ebbf90ce8f9300bc02387c92efe44b23e4d44d1fdd1f167c08f5d0eef11eccf240c5814a031405287768f7309a496747ad808e3ffa1e6c91f12da0f323cfc2b107fa0bd23ccc73111a91e3e2f283428e8b4d8c05b80228be310342dc45ad8dce1ef4b2d4511852a5ec2213c7b10a250cd628898ec80af0a0cad785f0808f011c15c824f084e015c0d8833480af015c23780470522553437493f90e8a0ae4127866f0bce19e4a5f8005084e110cbed992b0e2216ec25e92991bca338a02bc057008e19bc37497db0e420cd203bd19f00ed1206002834d1f15011e02384812cb20a5c01b95ef066912062d68056808f120402346418c7a49149b84481800a3fc429a846b0b5a19bc3c78799090213ae05688fa890319bc23585ad0f1e1e6427580050256120477a90db0052084ca01884923421902240c66f0b5a11ac3cc812b008a1204a3480131c3a0a6cc8a80988f33001479d834d09d63e2a3c7c5ad0e3a001479d834d08c63e2a3c4c4af0829195609e92368b5b16b4023865504ce1f1c6ec885f285519562d680450902481414d809910be4d04aff45ad8b5a19543c4434d808a0d323c4c005201e0014c8e88512da23f823c2d03d282a436a387c5d10e51195623180468a2f11ac33786e50a2d11768d0942e811b05444a54047800a40340028ff1008e0cd4372866f000a117475394171fc217bc13f945f2c864ff404682072ce91176002804708ba3f84325d9ad2da11176bb48334808f0014806833508ba011c02b4641a34e0a6c70e801328d1011eb2c86e5000a3fc47f08ea704260114023445d80ae00cc00286131f76190422e8fce8c8313ec08a94d53319184e01983bc8be30a0c24e93710a1e1444922449d823e0e8220cc58d1f25011e32b8046866b001419a900c869b6454a0a43358c260d340b48335069a184c2138445051e1ba402280051d4e192c5b48111022e3eec2f8884911b24ae417f82070ba2079cb7b95b2866b0d343098427066a1ba4147866f000a2cbcabb9477083221421a6c613069a093c00286412022015c388849d000a192e7f083591d4d127614786e90cde0014793846f0c464fe42e885f30bd6192c8078ea7093a3f3a320c005297e3c9a309c34d0b5b00147f844ab82f6190223ac1171f7510a61348fe0869b0014806800520220d3402b8005289a3f84902829b234e217c46d93a6869b0d34002829908ea00ccb6f83bd09550d36213844108521b9ca35803708de19bc0029333069a05eccc090170b8216b47e744ab9f76056c7e744758572001402a8427088a093456f80ad02f600940098e1d0536469c430884d265a3a9a214c29708de555ca35866f07324cca209c94525f10c76bd6831c864b31641608cdd3362337a18eda130a261c3c2fd41c5a43e517a07bc54302d502ee404955480ab015477b80551dbe08547694093895602ea02bc0051e4d0156cfa910d04324312023c02b2946108a01fc337244648ea002d633008e11d424a80052596009c01f8093037a11d447e890123422394132884d234e536421492b900aa0aec0f980c1079656141aa83252a8e2282023c78f008e001486e826707022d94088804500ae253c0e288fd1c9e468477291a729b208b414d80f71e263a720e2c005005e024c0de8475129e49f4bcf88fd0e6e468447291a729b2566c1e581f7283224e4b4f81c4808f00143c78381063a015c23a862531a2011c772431db0fa0c7420945f191ca566c30091a129b2) (q (ReplayFast.packedGroup 6 0x46400581b1039e122c7478f8d114e3cec10c80310a7e5b1c7c541cf823206c46d981cf023240420d8c1191e4e06c400581191d4d06c6a0e811903625db447192ed2da23fc20d8d145221a09a49eb92ca8233011c0d88fdf03623c8424581190d0237ec33786510362002c2a78ea08bcf4d34270454f83623f9c08c88a71b66179c231854e8bcf3f9c23b849511fa4684b678247ac2240e20d8c1190016011c0d882471d1a00b423d8db333d63b72123c00b048e06c474142f38202001c04e4247891604643408dfb0cde194408c81b100160bcc123811885e7118c7558477005a1df44048ee283630bcc02381b11e490bce08c86811bf619bc245865105e5145e9a6995285e70bcc23b81b133ca3cb2179c1b105e604620d8c1190a2e179c08c804703625ccc387910683631a046fd81b08bcf04642f386388e1f00f4a1146398232122c3408dfb0cde18e4328c6e50c225efc91d853d8cde1b94adf846b08ca14f4aea87288c73046401484630f52408a2f3c477005219bc3f298e6848f118c12341198016046475081191fc6046418e8f208a9f5b3c864431d804e5dfa08cc00b02320c742a785e7101a18e477f8169244e3b8231cc48b1e021844bdf87d91e0e16a40b487b51dc118be23b924d0925179e18e854f02325ccc01e942302d2444c9c4829b0bcd18a6ccc85b88bcf658c7268b588a9f644c18e45318aee10f218ec11900160c74748847b007a14c47ca83591f2e4e2414d95fb2342578a298c03d08f6122c2988f972712184414d97bf2bf61f643994531807a11ec8e38849109a4684480809905361d9c9688f9c885b02bc2de8ae0878b1f2cac68562863b0c740058e82863b00a4bbf42df889216e461a41198016011c08c82df2da2215442680ef2b7a3ba216fcf7d1d1a11ecacb95072b7905de16f95bc8233002c023811902ee3ba4881973302d105de0238119005a5dfa08cda351ef903160a0858b2a290036014803d0b165734a8a88ff1202050c0a288db109a56ac21194030966085c10581bf0019004ea2691448017046438e831d0026046445380c5001605dc2168463078913ce7c687651f250f164538db3015605641e2442da07a044c7af43c5914e2e841e281132096513482f43c5914e2e847c68f3b1f163dbc2ef8135042a2b4c564995317522b5c2ca8ad1159614c40358acd09e22aaa0bbc11908c60c740098119114e03140bb903d1ebe5f4c86d417780260464453831d018a2e8421685df28ee36cc2358f3b1f163dbc09a84fd090a0f140bb953b1f2510b67c6905f2fa64532123c48b0c521f9a08cc119018a403208cc11900660c7406282472a6210b40ad903c885b00c4009866f023211bc9be84f729ca0c72123c61302330c7406280131742091c08c90d91f12451482d85df2f490466123831d018a004c5d0800b02323f9c7c6905f157600c4a6b95288233091c18e80c5085a00bc08c854f09e640f22a7c119272d13ce27d94e4885b091c18e80c51ebe3cec01894e2848f03140098ba1048e43647c49145289a5e048844247863a03140098ba1048e64647c64247818a091c279842d262e3d7a279c50d02220e82216c5df28ee03147934247863a03141238f5f344e436a123c31d018a10b408c8f8b027a091c46c9792848f121433791a1048e026a216c5df28ee00c418e80c527e63e2a18ec0c500163f3a062c0c50066668418e43c5910221fc43891a12b510c760098ba1063a3f9c0188b54863b0f1423d8013018a00cc5d0804d0d7613cc18e854f33ca3f8c23d99e508de1a04d03842c863b11bc14c831d28d113ce30980c4878b11ec0098ba100160f147f3982d21550f1623d800b07890c76337937d09160c74a9b86b709e60e6428984a7087a1b3c0e5440388f604f42cc8560818b100c69f80c4880703142318013018a229c5d0800b02b2100c2f38fe71f3e683401885991b6602ac56885bf0e1e5f5a2f3c00b00262e8406288a702b2100c6d980ab0eee3d8c09e859915a22b5437385be880711ec7a499e51ea50dfe0039480866700c40f040c580262e8423d833306fe100c2f380c51fce16ac31c40c588f603149d792e504ce23fc9a095772c4e044481f95830aa5100e2d29a2f346a3c821bfc33308f6004c5d0837f080618bc7f3915f0b3218e60b4927904d2444a317c01317420ccc1bf8403301e584c47f934111b655dcbc98dec8bcf3d840628f96883768d47f344039ec23e5c7ca803108350dfe19985a5345e68d47b1813d0fe90cce23d80131742002c199908133ca42aa199da3532263d220f0d79b27d1004e3d6800b0036004c23786811bf618bc3728047075a17442f685e70ca2078486882adb4625f5a0f0c01b008e400c01897d68027011c005862f00263d74017847b00361b9433793af2efe099cb7890ce802711ec023801b0dca19bc393802d00260a0cb7881e104d254fc40141e1aefe440a009c6811bf61b9433782ad04f24cbc122833328420bc400c801303720f44bed888d06fe0e342018d770d625fd4bc88343248a47643f384d10c7207842be4727808e006cd1a88070e4e3df2403c0312f064b92401d3af1ef918be3d680470c5e3f7a3dac47b24e918be005801b008e18bc01996db0c2616ac80098051f711b6e7229a071bd518be00586db008e02ac141862f100609a43e246db8dd2) (ReplayFast.packedGroup 6 0xee41d8836b06d20444087921f100e20d40cc8706821f20b444841078016015cc6c82950d62122c33795bf0b9e213c3a9888918421fc408784070faa59dc22581068e370aec57c42dbb49a1664c174107a9120144083834301d22182087c2db0b7a105c4679a3f06ca1c6c0878f648fe3222423780570ea6002c3f885bb080e0a5435885f30ee620aa3f8c0af0b7a1fc44438b3a911311bc3a9800b052a19bc1dc8807ac9e04c23a9c00b052a213c02b98d90cde22241fd8405081a071424595bf30160d0c450818f0ea6201a450c44b11311fc63f88b3a913b2d2c5a787ef1699226694c8cf69113112c005829507721ac42f9848b0d02222444c920525f21b5caa9489982c620c441681990ee60d145908b23160e2bec39a88d49113002c23788889123335c27b48898b720a541dc81110d621744444488d89160ac4342948901ae10da3f8cb4f0fe22d32445c13107166432444d29923be5bf427b48238da6208a443c029202d0d46245804d0ec200d49df802306a250ca049c541012650ca440c03525f121fe245804d0ec200d4039935f03ae035cc11487d8be6173c33784e685c320d4170882c90ef122c0268761277e18e2430c4d301b1217642592f889ef13dc80b484f80226032425d44306c605ca423c7ef1a551316026848b0d9a131421e435f806a08ec1af806c908b2c2c5a587f7169d210ea2f800a90532d345a587fd16151c1e25e8706904f0f8c5d74825891619bc37395bf1aee16ec2c087d90afd041e02881069047330415e8c8a901f208c6638cc5101d208e15e880f0fee323a410c0352849207e02b80a883ef07dca0c41ff962207fc5878b0c903b122c3b08085034a20241c3850b0e49206e5df8bed17d62fbc5f288911789203e64882bd1991202624584cf0a1210f436685848a17142cc294807a7e216e2298c48b0d9a14c2401cb1f0fde2c8a3facac517ea2af23f3ccd319a234b43f98cce8ec31d84bef47e584a207ec902442d8b7a02bc2168b0905822bba3e7d7cf16211eb65848af7057a2bba3d4d11331fe3dd23c9c793281220b2383c44b0e0d15debd5971f0aee602a3bec8350faa50223b3c1b504fe07b2399c343089601420b9c33d02e60942393c48b07c61f842bf43e387c60f7c36f4173a32605ca0c0c17f03020be220ccf8908323e2a0bbc48b02ed1c7605382f88e1f506c0844679833233da320cd2b1a4e1fdc6664617a0e63c3ccca8fa48aff122c36c84310b0905de005828b02ee0ccc11b80a68a5b112c21b44f7a8ee3e947ce86991d35136e26d85970b1651dc7ce44db89b651dc7ca44db8b4640a2199c6e905620cca25fc5991d890ccea7583d705e105de37482b129d60f5c17a4107af5603dea44935e80af55ac0054029a2ca136a005c047001605dc7ff400b80ae11bc33794330016118c0148727050a378a005c05708de50cc245800b0cde00a437286112f7e48ec14c992b26e21c9c08380f70bda15fc28493c3097e57dcae84029801605dc0148ea683c300f4242940310ba0262014c1771fc205dc01487a9202105de02b81770cde0a64c6985d12bde0094aba4177808e05dc7ef805732560a643408dfb08de50cc0f0857f0e4d07860bb800b1d4205dc7f3805700160784255802506650786237943309ee0a643408dfb0e225534387852d0f2a003ca34811103c23f8a2b9c02b158d0cce5638fdc83c34c747e441778016011c0f08ea500ae1a046fd829902ee15fc00585732e660cca2b9c1e100ae1a046fd829902ee15fc237866f091a002c02386e90e224fe434d801b088a150c80085a519ed15be3e187248a5b11bc337848d08ca0a64374954d0f8619e430b9a2d1a29078600580570d0237ec14c81770afe078429684ab004a1f3c756452d8d0237ec14c846f0cde123423284f70aa664ac37487112a9a1e543e186790c2e1b7436c829b0a8615bc2b9843d001e00ec94b81110a5a3c1c75c8ec50b5e04d460f452d8c7a14b46f8890c8c7b169476741e18d0237ec0bb8057053207842bfc46f0cde123423285090dca56fc32041e183c2153e1ac901a886b112c21a41e18052015c0bb800b03c20ccc10c9690866700a47fb95db2d210786014846f0cde1234232850909ee18f414c86811bf61ba4388954d2b7e1f0c39286170dba1b6414d856f1a2a003c01d9297022207848e38df1109107867ea85a5122105de005804702ee3a9400581771d52002c02b8177325611bca1987272fde07841998eac83c353847844177808e1c74800871d00ae0a64237804702ee4dc42e887330d3215fa0bbc71d0052015c023873303c205dc2a747338e22006c801813d2a1d1c7602b992b08de50cc393870f00161c74d0a96ba8e3b015cc95846f28661c9c38780292d7a00a47fe85a30e391c9e245866f0dca1844cea471da66e177c7fb470f891664ac3f3457f80525af4882454fa20a2b1c89a40c5807a67e2006c0c500190786881910703c2441229ecf15042a3ff20d8c1510fc215fa08cc5a530cd015e02b81191fc1015e08c80471ffe0464337848b03621b9430897bf2476015c6c7853d0232002c02b8e8f007a3e242a78f6f0ca34e949c093ba80af06c4372866f2afe122c33781b10dca56fc08c800b31f2073cc8d826922123b7cb1f904b00ae37fc8474639a83650ca2a7d8f90361073ec7f900c8363)))) (q (q (ReplayFast.packedGroup 6 0x19bcb27800b052a0c543548341077211bc09843418d52002c14a831507720ec434f84590be6054c01485cf091619bc2d6811f032a060c8ef844b06de12f41a0858526be484400b84ac8683122c2b3996f0db210cc234415380ae00a400582950b9e122c337815306821acc35b80850f861ec421a85458a621c9419f876104a2003c95645318a124df221ac08509160cbc18a87252ade133c284853110110d06005829502a6666402b802931b20d0421a8545082e0cec1ea81b112951516005802902a6636443e8435091615ec225957c8683151401481530aa663641a0800b0c4719bc1b145458016659c00585f3052a054cccc8057005219bcc6c85450ede188c34e80a90af61d743659017103236b22bdc00b036202342bd462390fa002a2a2c00b086b19bc1978363a6fa06c6284886882a7015c014800b08b210d40e881b102a6055420b83d5129505561b1851082a706c421a800b08de636401492c508b20a540a986a30a8a15ec4a5815507b604c41da454589160cb419483152ade61ec3668adb02af5ea40ab415388de015c0d880af00160a5421a98d900524b1422c85cf091619bc35887c30f621c9426798810afa0f8c311834302a61512311c02909164b1400598d9086a0a5435887c30b9e1ec439284cf0c4506c6005829500ae10d40e8863908de636401492c508b206c435180a9011a15ec20286d68af7122ca4487330afa14c6298857a8e67135439946d782c6002c14a8681068a144418a91eb2ade14c4225810316422c643cc8b068c7325148f781e68363002c21a98d900524b1422c82950b9e122c35887c30f621c9426798810afa06c40a783430c470c54ab7852c8a8b2bb40988ac08a730c540ec81e30f1d10d6005802931b20c2496287df2cee133c24592050dae10d2184d2c508b2122c2bd84cf2e8103de2a2844b01ed041e1c6945e8053002c14a8107333216e4014410f805600bc74140298612002c3e78028809f013c7538ff1043a4042027c49b11fe21c499b800300563a7475594971d3d00a6184804f00160a540839999091619bcc6c80290d6e1ec41cf9a3f0c72079a014c00b061263640278295091619bc01485750d3a0e7c42e402980160a540839999009e17cc69983090a7202a408781590c4650cc636862915da00a231cc36303f500a63fa8ab50052454a314caed157901865a08b0100c21b82087c3090152002c14a81073332013c2f98d330ba214e424583fb0c4605ac1b487f5021e0182311c04f00160e2e1c5945e8613013c0058295020e66642e7848b0cde0ae4374862327ee2e5c204824f2b7e68fc2f983a50c721b7ca3582d90611013e027800b052a041c3144513a8ee3c8a027c10700ae14e400582950cde013c02b800b0a261f3e01b84aa8a27002c14a81070a72144cccc87158ba20da229cc00b0cde593a289c05700160a54083866f0a72013e35986b7010a1ec4a1985130e2a129c225804e8d974cecbe7997d10022d4a027d35f001e55bc027932b062a510c94a453980ae002c14a81073332122c33785390d3a50cc36599d48e37166c2c690a28d971a740058575052a12ac3658707928a490497c46cb81522114aaa86d728861c6c1828b3a8a73015c005853932ce02a4225861796422c5c3ff8b068a7302b48fb813115da2b1455e87ff15710c962d797e10b2e42a2083c00b020e1ef40e281070f7a16e4192447f88b250d429c84ac885b251493081e686d719040b98be8864b041c35187bd064a4a6459d4325864a11bc05443258cde041c351848b0dbe602cadf86a90f621f0c00585cf05725d5c158824f29120d0c39284d30a59043e94d81730b461b2a083c00b021e2edc083800b176a041c37385b9020e002c14a866f09160214374810f062a07ec373894508de0c947fe842d00160a5408386e90dce043c4a2866f0916021418a81fb08de0dac054847e89ef31a466582c118810c9662c87e715d20c1419282c119a21fec670447fa75206ba1b5c11101521f3c27b90170e0e23fc9a0833d2fde4e447ce858b1f490cf65708aef167e11fc59e410f820e1a7c374800b052a079c08783630fc9043e00581070d3e0a540f386e707720ec41b8921f021e0dac2de410f8cde122c08380850dd2002c34f829503ce1b9c1d8921f03f60ee4237810f100d07eea21833d04a2464c0fd86e286d7047c08881070dce47bc103846f0b0e06640ff9017093623fc9a0887106d6000400186172041043e08386e90d3e11bc00582950772079c08f810e8e0f125423b90288c2f185c07f84771d825a347a3436ba68201ec7994305860a16342d1910a821f02a4cd741078016041c5db810e860b44442cb9108821f002c14a86b1020e078c0ec81dd062a0c142e8848b0cde56fc237845906d6043c38387538faa1f6cb3b9489004602dc25488108e0f19bc005829508b211bc35885d1020e0c540ee836b021e487c4a283b5022216e4383471b95ce1c6c57847078ba213dc94c96fc821f122cadf980b0dbe043cca6894519ae3ff4216d017005210b2087c10f2dee20b2087c305128a335c0878111160a0ed480b83d906865a1c7de8ec10d3241ca1b5c00b052a1ac408381e303b2077418a8305091619bcadf98fb089622321b4c4f702e72c147e3410780160a5435885d1091619bc237805731b2041c425944302e6) (q (ReplayFast.packedGroup 6 0x53c26a93f1086e0074a1a80b703da01a439281a50f6211fa037c00b0052018401a82952ff62b640e8848b009a1d84037810b07f6467cc1185b90306013401a81d5073a035c2f2843700d2069a111cb3d156213c4593410b801601840e885b90215052618b87c30ea1042e00585cf0052122c026876100c201bc1118035052a5fec08f8149062e0754a0d822706f2052c0854149823e00d414a97fb03da0ee41d7801d0f860de438781493045088e07b806f001600a401a848b009a060c0ea802332de10dc03584bd1285060e0058029006a01843b341058d621b343f340f78052002c01a806103a2024e4a2876680df002c0148035255a0186014806f030603dc00580290be601bc14a9999091619bc35d85bd020a34cc0ca8093046e08ec0eb817d082e0f441eb8c210dc61a74030822b047601348fb84dd011210da030c0ab00c1065644383250e36169c852410580de00a4082809283131ec41bd83b0820b002c0eb810500160a540c4409380160a54014806f01ee66648ef8092831b16f40758942826302dc4b040938016173c2f9803510ee0fd414a99990b7a013409881d90126035c25e856b128503de014806f01ee060e00598d9091601343b08622820b1ec41a840f780160a5403799990be600a407b876f020a16e40058195052a66640c684c500160a54ccc929903ae07740ca869d0d76060c1db819700c1065614a866f020e1ad20c6c00b052a055e5db8880820b002c14a806f333216e4082800b052a01bc014869d02ae06260ee81d70762060ea19879106a1055e005829500de666401485f301ee1dbc01a804d0b9e17cc43b8131097a1504049928901ca250a098c29525f10146245804d0ec201448cf8072820b002c14a806f005219bc35a87b1020a075c1a8410580de19bc00582950d6a1ec4ccc8029253217cc07b876f0f565b7c2e881050c820d4490f81d9075e04440a98512820b09447fe40f7a3be0422037c00b0be6122c014804d0ec200d433784590d3e1aa4954810501ee01bc6bb85c10fb2602c098877305c23084111887f036a2092098c105005203dc00584590d3e1aa401a804d255201bc2e087d9052a19bc1968329062a101c170836d10fe055c2bf406f8be6122c0268761006a0a542e7866f0b5a477c084813118420d9c0d1818f00de01b42bf846930461f7c2524131891601343b080350262077423483b1077206540c1819900de15fc3938605242104c6245804d0ec200d4098807100da1c9c0c4919f0afe159cc404131891601343b080350332067c0c683b9076a01cc2bf854124221c9c2b380b71021042611d8315080a039c1b740f780520414354869f001617cc245866f021203dc3b981311842015c94e84168263002c01a804d25521aa434f846f08b217cc14a85cf02ee06cc18481dd02610c26245804d006a01b407582d989aa58ba0d9c46f015505de245804d0ec2002c11b82f102ee1a1426a98cf032504c61dc83b1097a63c40988adb2c824842084c035009a4aa422c848b0ec216b4046830923be1f7cb3b84cf310215f48cf8539029e608c1a1840506dd041608281090be216ea084c00b0be60d8c01487730cde122c34f8105184200d402692a90d5211643b084ad0212105c41587530faa06ca084c00b00520d8c082840b253212b42f98773006a0134954846f08b2122c3b085cf097a0b64223856b01d60074066888b02122bb456742d9801600a41b184bd020a08dc2f987730cde122c34f8035009a4e4c03982d907ba1b72256c00b0be60d8c01487730cde122c34f8105184200d402692a90ec20a54206929906830d041b3c0e500b659fc8cf4363820a0d9c203840506ca0d8a1f1cd27108e34a21b1d2990b7a1a7c1a0c4bd1a4e34642788bac820b002c0148035009a4aa4354869f08b217cc245876101ee1dcc08285b9105a1d4c3ea87db036712f400e81b32cee523c1a14105801600a402686a908de0a541a0836303ba11a41d883b9020a04c21b1c00b0be603dc3b9869f0d5220d494c96fd052a015c0a98ffc8683002c2f980f700521dcc34f86a9106a4a64b7e804d091619bc3d58ffd04a211a49448437087a01a403588270359094614a8153999a31ac1608c4281ef002c1fa802980160a542e7866f0052015c1a080f70d661adc04287c30f62054c245854482a719bc00582950d6e1ec43e186b3010a173c19785310e4903de005834103a2054c128815501ed0946005834103a2054c1b180f78b82122c00585cf052a0d0402b846f31b200a40a983e3086a1a8c337844b01520144abe825101ee079c99584d50ad20c5c076881d0e4a11fe1c8850a886b19bcadf86b108671f0c6c343e3852a133cc40825108fd0d8e005834103a2054c2e0800b052a0c541b186a307624af41a0956f00ae0cac28891fb03a218e40a980290b9e122c0cc8183089612f440484390ea2484436781ff1ffa2ab458382bd15e90d8e1a0800b052a0c54ab7832f31b200a42e7848b0d621f0c3d88725099e14b21a0c44b0cde002c014834131b2122cabe83628683054c014848b0cde1a7c35498d92b7e0d0461083e3086610d21f1c153080a101c2e04341891619bc34f95bf31b21aa422c815300520d0421983e3086b522429643e387c61f842c24433891619bcadf800b0ace133c39986df2cee0f6428543418016) (ReplayFast.packedGroup 6 0x5ea0f6c04f001600d407b81b703d907ee01a83170ecd07b62dc92990fcd06de049800a81ef002c0e28047005203dc337806b23be063422080ba83670e1c97c40f78016071407b4073806a56d4039835b2651065e8808f6d2206257484640f78052110407b418da25220647c3416ba20220647b640f780160a5407b410da25244cc7c3895d214103de02b80ab001600a48ef804702d6077407b81a32532043480540f78772066407b900a82d7011c01485d10016015c0558105009e00d40b5818d033a0d6c1fd95b4831b00a48ef8047201616e407b416b806a079400c8073033a06441dc406b8cde115434f869a809f19bc005804f00ae06340b5806a831b67ec005416b801617cc2f58029009e11142358057037a011c34080890eba4d3426f8704811302a40c189451a660322027c029088a013c90f8842809f02240b5800b0cde013c189802900ae011c0c1c0bb02fb44a47c38ef1227e5b3c7fe417ba53204320bbc35d03f505ae005804f052a18e2064cb2115f62c8c58387790fe613b2044c057001619bc02783130151013e02b800b011247dca35804f032e02b2027c00b0112053c23782972aae51ac0888037008e00a402b85d10216032422285f30bd603dc3ae86d109be05aca0d944325320b7c0bd804e829f59942de40f78206043466896a48113011c01485d10216032422280f70d3e207c0448131817631b426f40bb90062c82044c81f019200a422280570d0204c490f808902c602ea098c81f008e00a42e8810b019207fa086ccfd19f61fbc67c410ba25244cc7788699227504166c68e431c8a018472540f78052015c066c4450e090326005894524824bc402b80c90d42002c2f9876f068a34cc4a28029088a1a040548b21160e2bec05d83b10e6a058c90f88d5164503260058295001617cc6998945005219bcbc8869b243e0ec205dc5bd032a2c5a037c1691f010186017979c8053002c01480611c26122c30897bf0f061b94337923b2b7e17bc2e7806f03261f640f7865928ba1cf4b10886d0e4901be372848b0cde184491d97bf2b7e17bc9c485cf2aaa02ec6a1880b316e1df411e81ef09a61e2a030c0290dca12ec00540298016018401a93bf005101ae23580868053122c030804d0ec2002c014846b0b9e19bc3d7937d0a0a140cb3b808680c300a42318029001619bc0308085052a5bc2030c00b005211ac064800b00520184037848b0cde0a54b78806b065e694c12a406b8cde01ac0f8406f8d0237ec014846b001601bc064c6e70e521eec43d406f80ae0184014800b0b9e19bc0f887c72cc217cc057851709161d6c3ae876103fe00ec70d8e7733f239aa030c06100dd02260548afd160e2c84b888b1e80df002c014866f03e101ae2f985cf0a2d018600580291a9617cc2e7848b089655f42f340298016173c245866f052a00a401a804d0ec201840e897fb00de01ac2e0808902aa032411b841707ae0f5461081832f5e20242b740c9852a19bc0f39435073e0e1c25e97bd0a16526cb2b4089801607442e08035052a5fec245804d0ec2173c04487e10306032439284cf2d89032614a83170f860ec41ed97ae8113002c0e885c1011208ec01a82952ff62b64245804d0ec2173c1a184d5032603243e187b102621c92064d7bd30861ac2044c00b006a0a54bfd848b009a1d842e7851103ce0c5c04480c9015601b4075979909aa16c416c40c9852a5fec23781b728d5022600580352ff61ba4a5f953702ed01ae037800b00c2074401480530b7a0654035808902fa4812044c15503a20a540f38089073e694c358408982aa074414a81bd0cde079ca1a8945073e0e1c1ce83132f7a1ac408686e924ce2bb440d406b801601840e8806f032a16f401480f701920ce40668089167a0414035974509b2128c1114105801601840e8806f032a16f401480cd162e02260058237009a0a54034806526be0414253808902161a8ca19410b809a002c33786b308de522a082c00b006a0a54bfd848b009a1d842e784330113002c3378088819b0324194833900de00a4026800b006a0334075806c819b002c064806106520ce407b81d100de033425e818c819b002c14a848b06660ce433784d9094e06cc9be40c981ee002c03081d100de06542de8029006a0a54bfd848b009a1d842e780c9046e608c06697ff086e10f403581050f861ec439280b710c21ce42878158820b1ac408286cf0f5a3ff2066c00b006a0a54bfd848b009a1d84c1182370cde01a49af84d3015611bccc78313084e50ca064c0f7001601840e8806f032a16f40148035052a5fec56c848b009a1d842e7851103ce50d41a183170216665c03680c9019a10f40a783ab0e1e18a20a7c6b1020a1ba47fe833d09ed042e00582950052018456c848b009a1d8401a97fb0a220d0c08580cd25b5042e005802900c200d414a97fb097a2b64245804d0ec214441a180f703a201bc2de894300c2002c14a806f005200d4bfd848b009a1d842e7866f09a610d4b2b86e90f62022618980aa80df002c0148035052a0184bfd8ad903a2122c02687610b9e19bc03784bd0c7204240a48227233e0d0c085814f09aa4fc421b801d286a02dc04481ed086a0e7c1ce881c844f122c3f0815103061c942679908830719bc3d8837b0a15042e01a82952ff62b64245804d0ec2173c337919f0686))) (q (ReplayFast.packedGroup 6 0x37ec01f800b0cde17ac2f9869d0d52139c02740618052002c02382f1017a0abc222817e809f013c03086811bf600fc043869d00ae1f1c2de819500d601a4ccb808c809f011c01486811bf600fc00580870e7617443e3804f011101860148681008e37ec01f805700c21a7435587c70b7a06540a98fee811b02ac59d40618052110403040899e4a00bc99b8ffe80c3002c0148681008e37ec01f86ab0aea1a742098061066e05da030c04700521a046fd803f0d3a1aac04396df001615d420981090f621f1c2e8955500c2041409c8c3b163a03dcada81750322013c185836a810f00a434080471bf600fc34e8057001615d435585d1010e4864a219555286212ac08580a91089021e01484450d0237ec01f869d00ae021c0568b1c810f002c0148681008e37ec01f86ab0aea015c209869d0ba20714222870523ee51acb32812b0206042c33c87f9198501ae2de819519ed013e805804f0f02447a027c5a30b2e44aa01fc029001619bc027848d0192002c337803f010e00fc0448131009d00fe0148441001600a4027803f011200d40359785030a024c023846f08d60234055810d02aa105c93383d107aa1d9c1ce9a6326162bb2046c06b0112002c014804f007e00d4bc286a715b21164049804708de11ac0c1823b011a052405d875d0fc2467cbbd4149a2523e1cc899132811b1234337818b03464b1cbd7808d0d9a1f7c0bd986f02921c920c1c0352656306c581406b8016022401f804f005201ac356875d0fc21f7cb3b816b110205ac01a81d90ada11040394089801619bc0c18089010d0616374828b0d61060e044846f0052112401f91f10016013c24681bd008e1a0435d81850e0a02a458f8b1903061cac36986cd15ea07b458d41858dd201bc0c695b28113002cab5800b0052013c2f585f3088a02240c28704831b19bc425828b05a608a4a1e86b0807f013c2468029001619bc01f80c98dce1f6434d9784807f00fc0148440807f19bc005803f010e002c0db8047005219bc01f8313031a1ba4064804f08d6076c05581970219076e337920524360ad4c3781fb0cfe371c0bd8724829312f40a44093806a024a0dbc00b007e208406441978b82185a0c6c00b2f0a00fe01484410192013c01f869f026304c42a9800b091a00a4023866f23ee118c232809f0362390c36d8e008263002c027848d0052011c3378465036e06c201fc00b0be617ac064804f091a00a433795bf0d3600fc3ef9677030a05ac09841858cde11bc27341318262013c24680290cde00fcadf800b01920614055827f00e106160058029008e0a2c17882af23be05fe09c806e8263002c027848d0cde56fc014869b0fbe59dc01f80c9026205ee11d822b3046680c9b1919f09a202dc06c4131808e00a4064800b009e123433795bf036204c435684648263123433795bf0d361f7cb3b81b1007e2204038894502620cac0bbc139200904c601a93632b6a15040cf8185095215f2064c029088a002c337817b02621ba4044831301522c64064827f15d50326027800b0052118c5908b070dd212340de80470cde1a040bb80c902fe1b4c0b18af5057a065a0bbc94502ee2c7c36987fd15ea0af47fe417f960e2bec06483470da62bd41df82e881131ba4027848d001619bc34f808923ee51ac23280ad033205fcc5581b081131a7c00585f30bd61ba4014804f037a011c34080888263002c33781310626078a098c17b0016076caab846f026105ee0058029009e1234023866f02f60c4c0f186e9015218c45838b2103ee1a9c0c684650c2e1fcc2b28b2283ef2c640f38aeb128a0b0458f862d220d078e358828b0e0905ee0058029009e06f402386810bd617cc0f1817b0dd21a7c05691f70113022418d84de83c7002c027848d0cde05ec34f81e3067606c423241e382f61a7c374800b0be617ac014804f037a011c340822703c612ac0fb42278d421a7c374800b0be617ac014804f037a011c34083b9025207de04487df063613a20bdc00b0be617ac027866f02f61ab4273417baaae11bc0058131aad61c12027c00b04fe013a07bc03500e204e40cf832b2b69013e005804f0dce1ac4aef866f2f2256fc014803f00d61f54b3b80f702d604c2030d1231f0244b4030913482d700d411d81d70e8a608a038c03500e20b449b14131801603dc01a804f0dce19bcbc895bf0d6200a4aef806b0faa59dc01f92f903b20c549b18023016e0d0c159920481ef013c02b80290dce1114aef846f0e09013e00580f72cc2002c13f80f708d6011c01480570cde0634027816b0cde1adcaab857900521104098416b88d619bc35b80ab0346002c2f985eb08d600a4023812d0a924d346c68d3f1c85013e014805701ee002c027817b088207143378047005211ac00586b702d606342f985eb2aae316440786d508ca4d340dbcd8d1032390a0bdc66f08d6002c0bd86b681ef013c014800b008e19bc07b91f728d60c4c04f85d103ee0e2c0db4223a2021f2484641f7832a44a489d90a134624cda0dbc0f7009e002c8fb809f032a19bc1898297029e00a40bd844119f633043fe8cf882f700d438340f781ee013c005817b038a06da0f6c62703ed06de0058035036e2edc3b341b7808e00a40058035201606dc0ff417b80160714023800b0052015c02780f70156402c01a81ed034650940348767128a) (q (ReplayFast.packedGroup 6 0x5deb94817683030a0c33a81750641036638880d882ff2054796417d92c64b2a0bdc00b202905ce13c84d681b3002c06c87ed0f8e5f6c096828f08125fdcd0b945d19ad05567b49a351f35053e01797c481b3036415c824f0fda64b40a740d9881205cc0aa87ed0572093c00587211d1e10647c48f911f1636440bd84f9090e00f43e68f3b04f219d40be91a111ee537c04c855f02660a6c26382f50396097c17894c50706007400c8d2b0462067c06c417db17e3e220bac11f02e905eeb08891b2b1d05d619a83a082e7055431287ed0572093c014800b02e605d40b4827902f505d66f0817482e705cc23c81691d123d8c7b08d831afe00acbdc927d28a25e320bdc03108f21fb4005978d0ba21ac491c82c90fda165c3e681778b7234aa0bac1691d3236a47cd800d1f4505ce0b48f6882ab1fb415c824f029f002c0aa92390812053c0aa87c30ed905ae1478dae82ab002c0b581551052482444e416b8052002c0aa82830d625eb43f18cd703464a641f1415580520554141800b0d621cfc2fd876f0b961724195832917f90556005828f08121ac4bd687e323be335a014d9670052002c0aa816b006a517c13f920507b253041c992f882d705540058029247202a4a2f827f240a0f64a6082b706560e340b988452862517cb3c839902d505ce13f945f247e17bcb3a4157823e35320aac1550eea00a20aac0290f8e05541458029081259ec0da945f0cea4814b3c86910732055c9ba82d502d705cc5604157acf21c520aac00b005248e420492050cea06d4145869102aa211416a92f90aea079a0aac1b50cea1a443e19219085a15d497c414fa53216e43204029897600a2083cae716160afc57c40cd88d6119c28285032cee1aba064d20501731934a6040618fd21f8c194870b0edd011e026861d31362582014c2952f225fd4014806109c20cfc19d800b020e011a030c02932ce0a5435885f3001602e423596f1025a637c57f944f2e86110406483fb081203340b5806081930a54358844100165a641dc8cd703ba30ec89f91713352455a05cc00b0172053c0649204829f02e414a99670052041c0ab80cc827306cca2f40b9aed6659c0148107019a002c34087e90272335c80580b9202d04e614a9967020e033435885f307ea1dba083c2950d62002cb4c99670be61744204967b088a63f43f4810724c2077466b83b9023e0da2083c7e90812041c66b8c3b34b1041e20488330fd21dbc1b083b9022206040cc8cf709b665cca3b8f8a8053659c14a9791005255f43b0804d0895011e15b920480530a54bfa979109c20a5435885f30052041c69983fb253216e41a08046820f00a414a86b10be617acbc8800b0eda4a642dc96fd1ffa011c0268251230e626c23440478152112c58b4029852a1ac42f985eb2f22002c204967b31fa1fa401498fb0eda112c30e8cd7187640ba014c1d7046a461cb2981df01ae1e2a005c00b0052041c02341318a2a18f2086c6492fc5042e8ef8638821311ac6f1410581420c3a081c489032503de284949a81930b4c30140bd8bd6175a05dc48326e502de35d8cf08127176429040898062470201fc03f334501ce01f943e80d763642fb40578b3a1132014c00b007e5da4014404f847e00d4ada9363233e02ac8d24047801600fc37284ba8053002c01f965900ae02a430685ef0dca1a046fd866f052a12ec0f881d12a6e4ff4adf8435009e01ac01f80290886002c3729a470d02011c6fd84bd00e607bc3f08845201501ce05b949c80d751748d9823d03cd013e01f86e5001617bc023802903a219bc0f8965900ae02a4027806b038a2112038d9c71e4901ae89491331f0e0c74778404f807e1b9400584bb0bde074414a93fd00d6190c027406b8dca19bc1a5404f807e1b9400585ef052a12ec39681e6807f013c3408dfb0f7a00fa027c6811bf600fc0278107001501860388c4500e5013e03086811bf600fc0058037009e51ac1d5876680c30184231804f001601ac04480350ece1a046fd803f0016075433786908113002c027882100d701ac030804f0d02011c0148dfb007e002c337844501522c1c0be80cd0d4a1a8c044809324322c7a049c8010fee2c5c2a18b2280d7013c023802900161ba4145806b046e5c240f385cd128a3124037406b8052011c80580290016013c374828b088a011c037806b0d0237ec01f9219123a4924386871f09865a8cb16406b83ce2514ad940618d0237ec01f87c70016013c049846f27ee1f3c00580930e7606548fb806100d2011c01486811bf600fc3ca946b022219bc0278087017a11bc9fb806b029e0a5c90c80bb1046317a05ed12922760d4c899409381261a046fd87c7007d02ee03480bc81271a046fd803f012619bc005806103aa1a42049c681008e00a46fd803f0016018404980bb006a013c3b340bd99f233043fb8102817748641038445288602a4aaa8b1f160e2c8c3fb912915c63bc2049c02900c2002c11b84450dd216e444c40618016013c955806080d74404882835322050186005804f0d02011c0148dfb007e01ac35280611042022622280a915be07dc583406b8cde002c027808700c200a4035408788de675a035c821019901860278681005237ec01f800b0cde1ba414593f705e24ff40f39435265611bc15895bf128a555403086d90e3a00d430d404f8d02) (ReplayFast.packedGroup 6 0x5b348794195aab611b4095848b25d6065487a41eb800a07b40f741cba01e07547954095a04a0254047900f039607aa0f7ceeb2d9a44e20f6c0051dd600f4a7495592d7e43420f5c1eb1dfe5b3401e94e922c65564b5f90e483d7656c0f5977f2ab600041728ed683d7656c78681e3aefe07660008e4e8397027c0e88005264a44aa04ad00f012a072c7d09161063a3c2a0e5d00f012a07547ca995b1d25025680780951f424584002913717425edc8b94095a01e023c04a81e281df007c7b1409588f62e8421f8095006a08fccf4923d033e03bc0e592a119ed072e150826d126e174432d860131aa24ec4a0934110ca4afa077cfa32ec2458a04ac47b012a3d8c87290f304da1674150967c812b03bc150809525425b4449b85c710b21744103893f0fd6196a04ac26b08f61ed424b8d9b012903be7d180ef22c5023e7fa90251fa6403c0f181d90396023c05680e915660384755408f83ce2e8421f955b03d6598423d8e2b011e0fda0f5d0f304fa31820f3c267206d078e80780052005077647e91a123760004bbf41d9a01e07640ed401f84d6178c00f41d9a01e072c0ee81d883bf0a84c6a41dd887e16ec9518cf683b702b42dd92a31675076600d81d7800a44acd0392f720ad072e7fa9025201e02ac0e581d103aa3d44cd28e9283ab09b4c8041d1887e2c720e5c00508f63dfc0e2c02f2d3d06de13686650542121c49b85c7237645fc92f94d12dba1b140fa966b00820f3c9fd419984da63fa0cbc48b032b00e429d409184da02420bbc02f04da52e4b25409184f62bc2043d3551f890036006900f0fda0364046808702ee0234048800d01b21fb42de85af08de0a647fa83eb199a19d435a83a5071a56e4a34408d801a403cac5808c82ef003406c8fd28123562c00680d90fda002c0ca85bd012252fc0bb900f032e0a4463594bf08de663c96b89011d564f9c7f24197852252fc23790270332065c08a8fbe8333419ca8b8efe832f11e40cb84fb1f7d065e9ae88ff25ad05de06c800d001642dc85290a91d8e04de23c974a81230034807808d801a3cac006808d005e5fcc0f5408d81b200340058f51216e4294bdb90a880c3049423581f901210036ac5800d00c203643f685bd001605ec3e6859b036e34aa030c0d91f9e003606c87ed0016018404680d90fda021c006817707d6023415c859701b21fb400585bd199a233c97b9a5b183e04dc7e24189b42e1f8c3c6846482ef05dc3e680d9001a165c3f6800b0b7e062205dc90511fa24fc47b80ba83131fb41508c9282ef03640058fd8811b003415c80d90b2e1fb42df808c801b03643f6800b001a01840058ffa810f16fc04340618f9a16fc0bb400d801a11ac2cb80d90fda002c030829115fe5504a5f84770b2e3f6424b88fd23425d4c7584061801a018406c818882ef165c3f68176831309e43f6859700163cc43e6846b0311021e2358902801b018406c87ed001616f42cb87ed001a1f340bb400d9ff600342cb8087297e065c758408788ee165c24b88fd23423e6cd0397b9027a575c1478f450cc65de2006cde11eae42bc70a94bf1d9a00ac00697b92aea422433185d1010d065e23b849311fa4684ba9418995fe377a030d58b0b2e03643f6800b0b7a065c3e68d2b0fd248243f192392dfa01842cb8079011a5f443858329051e0c640c4419781b2002c7ec895d203d064625e8d1882ef05dc69583e524721ae4b7e4185806207220bad76121d503660ba900f02ea03640cc8185032e562c3e681910536080a0c8c7ed0016659cc6182990252064404f97290b1a325c77990d9116e084ca608c4c8333562c0cb818502ea06640d98f26836f1fa4b82970283670a8424187cd05f64abc13496d123ba0f0c42c885104220824454893f23420b1471d86c729a20f9c3ab85c50c16050c9fd419982ea1fb434081991bf63d7c86c8e270302204c81e41999c2600a20cbc17501b23fc20c2c17b02eb562c0ba418380625af20bac19700161fb43408dfb005205d40c181852826552c47e91a127663aaa0cbc00b01b21fb43408dfb0052060c0c28479219260b48884185a1e668d48b14183830605d43f686811bf600a406c800b032e06120c8c46f31860a640c88aff1a5631dc0d182bd19b5065e3e685970fda0a840c8c46f31860a640948aff1a5631dc64b81a3116e336ca6082c11899061606c87ed0d0237ec01481751fba11dc01886572f19060e0ba87ed0d0237ec01480d900163facc61809f030a3ac20bad58b02e905de6959209199905d63f686811bf600a406c800b02ee060c0c8803108f205d416480310fda4a643dc4175806211e43408dfb060a38e48888f73259e099cbd397b52232045c0ba904e832311e43408dfb1ec64394716802f0b465ed408b81812081060e88d90f31f461c8c8b14177832200c406c87ed0d0237ec014818308ee165c0bb82a10f72125c47e91a128ae5f1479e8d99030105de0c8803101b21fb43408dfb0052060c3e684770b2e002c0bb927f1ee105de23b97b5259e04441338176832303643f686811bf600a40c184770b2e0644150849711fa4684a2b81971b0a060479a419788ee1a046fd9761207e38a40c0419188ee431cbb08f5a8307002c0c18031001606440c9d77f1f35064601885970f720636bbf9116830b165c01e868d1ff5060e7b4991321d5))))) (q (q (q (ReplayFast.packedGroup 6 0x44949406d811e02ac12581db095e141c95b8c792f321efc1be90d331be18dc00880172c6a66cc036425f815607ba125d07f1ebe2dfc86641db8bc6536c92888d91e9a193c7bd4039a02e016c0ed8023007211b409592eb025611b4c7784850b6e3b4c13593eb1dce065c77d8665292612bc12540398046016c12f81db01523c9c24285b704da00bc03e88512682468401c961126da04847dd4039805e09b403e885111ca468442c893f115212142db8d5d1ab635646ab81b725663bec7738039271a0a6c159945701363adc09981212d0e100212fc1db00b6097c77e8e3722ad097e12f82e108960934078805506274ec461b42e1b3be3a3c71b8f8c84bf16dc03c826d005e01f40548855109a112cba895c1162e4d0c77b41db80b6008c9ac81db1f263994734802f2c96216442888a9127e468447281b722ba5d448ab8ba1256644a20edc1db00b6008c12f82c1047e00d42db82e12d6248f40ce85332bba30c4260830f9162140c22a839a85c300bc136830e84bf076c02d935900460b845d083131ebe3e4424288bd295624bc8d088f904bd0c4e02d935903b60b845d0802f011e01f442a88dd10b224fc2db95dd0f7e1034257883129b61f2c8bf90e085c3016c9ac802305c24d64017808f061f01f442888e506134acc7ff42e19ef64fac7af42d5895e628a160d3591e4d076e02d935905a9016e02d81db203907b6bc7986c83b707b401181db00b668cc7eb41fd83fa126a0f6c02303b6016c0f682c105c2573447f88fd2b424684331977f00024bf4afd42e1ab9a23fc46d93a5346a3b62160c0232b9a23fc46d977f274a00bc74b41ed8046076c0f682c1013e13e425a83a702224ed2160c02303b6016c4028fe883db008c0ed805b08ee5d8479741e1896a4fb495941db80b6404a07ad44d22a9016e0f0802301ea0b840f6830903b60c3c11f803704fa06d49788313247a032c02d92f702b219545fd8bf905823042189c00508ee426cb86813d11fa4684d10809b2d7e44c2187c477061e5784ce5800105360a84cfc92ff215d0c3e23b90ab2e1a04f447e91a13442026cb5f9168861307b417081e1004603d419884771d520c1601594fd30b65a4217ac48b30c50ba6cff99f885c307b40f0955b1fc507c6d03904483db0ba40f0c1f103da008c77980f505c2078414d82a125fe4522170cef329d243620f8c1f1004607b407a8ea7005613e40f084b50b120a6cac38111060d078601e802b090a02640f0988b10bd07c60f680f505c2008c0f892f705ea3b4c81e98792c210bd601184f9090a22f417a803d0ca10bd624284f91df63adc33d8611091612d42c481410db20f14a6d41f1a5ee07c486688eb207907c631291c911b253a40f88ee685c3015412680f12762311a0f6d00d01ea008c1ab8fcf0b1e04f497b81590b76307a0cad3b1163103d607a802303da07e400298571ef903d60f68023032a3dec02284851f120b8446c890d096a03d434186bc85c364747bd419584da07b401195ff10a223940cc819483db0b8479481ed05d3615c01142e183da07e4011421d86fa0eca0fcc477005e5ab20f6c1ed004607e410e8ba105c23d7c7c499b71f210b8604795ff10b2214449a82e121b252ac8a442e189f21214b229014843b07b40fc80f127620b847c68f5f03de08740348d0085c307e4047851e83f307b401181f917423c9c13695ff10b2214449f91a1202a120c16fc25f2c8907e60118f2704da07e416cd327228907e627c826d2bfe2144c9a95d30cc6593c7dd41ed85aa008c16c8e8f1f1262fc7c484f9007a12148d081f9117602647c8866303d90b66136802f2c96214442a88dd05b24e94c8242d9a3423bcc0fc8485260e67cc8a442d5a0225d4479342d3800a401a168d2751fd10af639887a0855f45ec7d796cf1e310a660029000850319540ac8ad484bf45fc2ad94d084ab14f476d42518b1612fa11ec0051e4908ee2db859101522cea11ac59119ed08ae13d8c6a835f16dc096840d01aa5774b7381ae8453497c8ac4227adee30bc5d240d58b6e1efc06a421d8bb657ca101c0e1156507ee070805e83f346849d940ed8b6e04b420687bf261e06bc41a836d01d907c647b88e52342132c23e84f90b125cf4c44855f0ac219a433383cf0fa225bc4938045234e0a7421741eb974240520cad2b3223d03769a6839a811f09ac1368f5e80473fd4047900f032a008c8b685731e15008e0ca808f201e07c40fc80dd006e07ac2ec81fb043a5d34a7e91f9007611cc30081b53136008a0fdd9cb05360a8497f8f0c83f33c24aad8fe72d9a00f4172916e81bb03740fd4195832a023c0fc9025013e5a0c0f741f9a04a07c6807808f03cf07c4ba88f2a832b40940ca808f201e07e40f380ad309507ee078824d0bb2311a0fcd0b32ab6672c84181f785360a8497f90b683cf0654807808f03ee079c2d596610bb2126c47f88db083e12d480c41e781e216ac2ec8d230b76079c1408c6e83ef023c81140dd81ba085476b41f5a5ee41b20cac195204907c60ea8f9e832b403c047819483df4ec4c5741959e5609b4ba896392165025621f99e8811f3fd404a808f201e06548ba85b703de4d64785978f2d9a56ac3b4917283df11ec7d081cb805e643c93e4195a01e02540478195039507b614d938a832b4d640f5846d0256556c0ca92eb1dae) (q (ReplayFast.packedGroup 6 0x1dc4c624145801640540a2804d03062584a2f827f240a4a241ec96e5087a1ef4bc84183854240449578fe0828b002c0c18144831746f48a24183a02246f47ff4143a19a050c86c4145a24e45248a88143805e0782080c2fb206a40a47f684792da2477493a885910a20844104858b127e468473a91bb29a20a8402081450aa2155c46088bb0d9224ac33540ed9b563e4c01487771ed50356acf954a819300bc0c640af8192509204bd063229264d48a8402384d20fba00bc023002e3fe2011c023002e025c0578ff11f96164406a813d01da545475140ed8b2204f403392f702b203b421f8c1481db04f4828970d33f213f447f8007316618bc43886e1020103560488ff0815f008c00b8ffd012e02bc7f8985701aa3fc423b854d005623fc47e890111b6468442691c92b56108c25785d101da4aac103940281db431c12385b72a6903567708591025611b423b849311fe236c8e4842a815f0d5c04bc0170046050c06a80ed1e96060c0578096830700147b68f4b01562c74033843f1ee903b606a801701da02bc7e580e904063a8a076c023002e050c06a8477015602440e898d11fed035600b8f2301aa005c7fe8183015203b20c1c0d50286008c00b8ff30b1611dc75180272b9e49dc47e826f234264d401e8fdd2bf649547db40d58046050c00b8ffd01aa3c8a0bec0051ed903560a7840d0f7e038c06a95dd012212bc09692b111625bdcb07414f829e3fca0a1c0171fe1038e22a845f0735025e99f8e8a812300147f7406788ee0ba2032cb252bfd016e8898ba1222d0166454893f234206da028d82300a1011e0d581a90bfe01648cf80652581005e033805b002e011c0118eaf007a67e47eb405b802e011c03380050046016c048809708da038c78c91412d9a07e48be40e3802e008c02d804700ce025c095846d25d616dc048800501c6050c23b802b15c6125493e821311fa12bc8d095352c22410a0a1c5b71db200c46b5812b1bb611dcc47978d095e1744ab685470a0a140c3db83770e49038e776818321a9025e011805b002e011c03380910c4a0014054823b1e3245047d796cd007a45f4a1186112f1e00ac21195ab0e6e5b345719869168d024604880971e3215cc8bd4097825611b49758477012e038c01596cd158e065c8bc40e39e22679476c4091855e02a40d740678046016c00b80470122019cb308fd71e5e04f4be9943b24aa3f0a033c035000a019c11f80e3228210fc08396b1033e08d2071c5b702fa0b4a033d03308ee4d642db816300a6164411a8491167601a403388ff11fa310c5d6934111b646840ed80e3183e026c0c582bf1999038e1aa81450286050407190751bf237d410741db8a0e3cbc01792cf127a099cad7409183b6008c02d8017008e02440f58ba10b223f5c0fe903083d7005c02382d283b7005c011804708ee40accf28fe8821b16640fe4097800a44f4cf290d481234d640488faf244e43f2048c0910b6e05f49ac80051f066334c734091a6b211dc0488fe7244e3e9a048d9e503963d9a023c09700b60244236804702564bac02d80910046005c04b8047000a11b423b810d03b607ac0fc955b1db65b3487f41f98916184433d831083d7556c86b41db849a03c49d88c4729fa0952086c02300b6005c04880970b6e043423681972ab63a84b668fea83835844822410d888608d204bc05b07da024601180170122025c0fc80ab08ee1644c258497163a23f422191a11e3e04f40fe9753013667cc74c4097802e024400280ab0046025c0868f591f0e166409e81fd15aa3ec4b1a8ba112c207ba086c47704da5d44017807d2cda21644288599115224fc8d0801b1c2e386485f81b71742043204bc017012202ac011847700b61efc5a681f90b22125c47e91a1038208f42c8847704f6258457892890d121a1c599978d2a2200042ac8096838307bc0e88179800a556c7ae40cf89ca05e2048c017019e070405481db01223a6cb66803d0f4e3ec20edc017038202a402d83e900450706067801700b6008c0e081f91e6507062db95dd0f7e03543a081db2bba12bc0fc81c11a761304187815e8383001423b8f39028207020edd8eb23c905f621f823482bf11dc24a88ff11fa21c48d0811b2bc23c74093c0012829046e8d08f4109fa0504a2b89612b620a6c96a8fa8819f005c011805b023602a407680ce8237033caee84af081a16dc09684770a2a07040b18477026605140a08591035206ac24b8be9199a01940698c3111fa046c6218ca51a3a468443982bf069e0bf43ac96f90131033e067955b31ce3daa067c26b04da3daa05acb310439011e05682e2802f005c80940398cc62dda00bd0170072005c056805b0046011c05a846d0f8102d60118039002e02b4140802300b600e400b8047019e099c869837d2b761efc09392b7016a0ed41e9815e819f008c01c80171f9e04f4753817d1e4d011e0568281015a4adc02380cf21a5011e0af93d10492011a00bc02300b600e400b9016820f08fc91e406d83d6404200bc3ed015601b414080ab024e005a023c3df020d005e1408035002e60ac0da964f2b764adc00a8b9d08c219f4023401783b631e4bcc93d5002e0124a6141db847e00d469c9803002e007405a93d501d60d7c1b281e504ae041a036c0ab00da049c140406d81560a0412f80ab00da013421f92b721a6) (ReplayFast.packedGroup 6 0x3e2427985df042a00c425a977c8027004cc7a817a8027004c86c417b82a6215c8e6817b33a203fc98b417b8346417a0a6c17b007101c603880911fe201c6003803901b25e8c01c800b000e03640a68005282601c47be8f85031f0774a9e418b8ba25092038c005282607f480080052a7a23fc9a0957731ea01c20a6c039029a1cec00380d91e4e05ec0c58fff005e497c42f934132e2065a0c5d11f2ed2062a0a6c039000e0364005818f036e008c0a693bc836f43847c8864b2291008e0118f5f1f123dec018925f096a53ba011c1530046214442b91a1239a497c82a81a3822e13ec25a859f0a55063ea0980388047447c86c80232291054eabb96d101fd046e8f3945d23de477cb0c40c9800a3d72034c0051fbd00e61ab80391ff201a401c8f23019200d400381eb047e0244083843f02ae5ac2034c0c9000e00e40348f5b0b5211ecb014069ab8a00e608d803901923cbc01a8007005e01a411f85a9259e099c16981072d62067c0ce815280d300bc01a87ed0b524b3c133810b266e174481592ad0eca34340348b4a823700e4064800702363cba0b2c2691c41046e23d85a905a100e6064800702ca08f401c843f009a046c01a91a5020e055e0cf98a682372e8423d843f02361224b4d86010932556c4828f69127e077a08dcba1087e556c0db4039800e03240b281a308f6125447f88db0236055c01c812d0b663cb42ec99cb083e0a6c25782612d0100e623d8495120a20fc01c81ef1f2d00e623d849511fe49b43cd8f2d0bb2672c01c868a82af055c2d985a90455055e0ab879b1e51046e064800702ca11ec24a8905107e23fc93681a3047a079c0c798571e52046c0f7c5d933960aec9c1418f88f6063c794811b339600e48e8411b9b4a046a0d1d55b276203c47f381ef1a0216a4ce580691a46311c0d182bf19a906de6388f631ed2165c15081218176125a08dc47b1b423e7c2cb8121092e23fc47e88710235063e3cd83a330ae3e7a0bbc0050f890596064800704da38820abc47b092a23fc46d926d121e0e8c34784b91f2d03267f8835720260324793412184f604b428398b906fa055cb27819b0cfa063c0b240c9800e03243cd900d04da57fc090932700db21448d08859127e22a46e48dcd036e01b2090c26d02ee3ffc1e1829b02424b647f0414584da57fc42888e531ea05120bbc12d04da57fc42888e50bc601942d98144808b1e1402290cc819309b401792a50cca05dc2ec806d01910516184900e819309b47ff80c902420336afc83c281933c9c7f085e302ed001e1ab8007019a051406481499e660524244853f08f65d848104149800a5e8c0a440c983f2001c0a2800b019a080c2448f230a7e0324aa588ff11b608049c7420faec2444a101c0051eda11ec0178e59029d07f6002900883f303340038145001607e423d8f3103fa07660ec927c83fb12bca82993883f30514003847b005e5d64bc682670ba258ea0a2c1451ff205140038f2303f211ec7fd81eb233600bc7ee96cb2f1a00d40da823f26f507e60488ba103d72f6c7fb4145800e07ac0a28f2f206611ec0e5901c828b001c0a281d51e650516066800703d607e47948501047a1224b71823d091201340fe99cb1e5a10fc5d08145087107f614d82a10e323cc20fcc1d5000d07ae00380cd03f240cc28a8e07097a16d40f541f983f2066479941f9819a16d428a84bd000e167425a8d1883d7167468c41e1880a0fec1a14003822e4964001837e83b707547c341d19f5a2e847d3413f8536575a003c357000e3fc203fc0db020d001e793807f019a001c088813f0a02515480b413f800e0334c7a8475201903fe86c81172079001e03f80cd2f4601fc0058681019a07448ae914b31ea419427d84872aee667442888570cda468443791cd23765344003813f01fe0dcc25a88cb27de14bc4b382bc83a301fc80687bd096a66449f7407f9fe201fc7934145adca323203fd017202603340a2807f04da6444806407f80fe045c0cbd8f51f7501fe206826d0b6a01fc42c8935127e4054ad6992322fd063642891a110b224fc45491271c7a39040db4145828a0334206939b0f7e40320a2c0cd273a0664b1f9060824340541f78ffe81db44a41e18f92819b005ca0980cd028a005c005818d01da3cac3408dfb1e62573c6ba8f3311fa547c2db8121046a3c7421f97d5089e3c92076c145031a033425e993919d210fc11e40cd828a3c8c0a2818d002e002c63886811bf603b40cb846b0b6e1eecd2481d11f463e7c727877700023d8c93e80cd246907463dd846b0b6e47942c8849311fa468479894611e39065e0a2818d002e002c63881d11f46065c7ca41d1802e05140c6800b18e20742076c0ed1f5507467988f290b2249fc000997a832f076493f418d828a3c9a0a7c00524fe440a0a2c017028a053c0c68ffd0016074423b8196831b053c0a280170d0237ec005802f031a58dc0cb802922ee67b487a41d18b6e58dc11241978b6e08920c6c01708ee1644c73849304ce060eca188fe829f051400b800b0306053c88d97b72221060e0a280170016060c017818d08f249fc80c418daefe458a0c1c02f028a11dc00b800b31ce49fc80f826704d25dd47f185d10ce5051600b90171fe205140c185b70f7669243408dfb025a547a0c1d769201a12d47f082690c8905160a28675280e))) (q (ReplayFast.packedGroup 6 0x104022c6fb08d619d413f920500e6193415b85f30bd60cfc06e4041810a010433d800b0b6e06d401a826704da480c72f82b5056604b41fa840d233e16040d44041801657fc42891a125b20a6c8d391232ea2449201cc5b7087e04b407195dd081a1efc458969b0946096c1dc863b0c1e1d3c908882e802700e40098023000e0114036806b00ca10fc37894c926b211ec79882a11e660104795406b8046004c01c804500da4d640bb806b000a3632036d359029101160118007008a02240388023008a19d403680388113011433a8039000a004c011806d2f4601ac70f92271c9501b6017990104ce564403940458072004c01180070df61bf4022804d087e04b407195dd081a1efc21b84af1a761d3cb074045800a011201cc0130046001c032803900da4d640388d9100d501b69ac8f911ebe60fc7c74039800e01940118013007201b4038c43f0f8e04b438185ed0c6a10ecb4d8d3b328901b600380650046004c01c86f12f4601ac7318e5b1cd606cc7134039a6b201c401c935900e257fc312806d202500e6aff885511ba00e417f406baf46123c0354039abfe21448d080390bc608a489240658026008c00380f50df611ac2db812d0e060e6caee8cef1a2d004e003802326b2002c0098065174203d4aee84af011e022423d81ca811f4ec4bc7841e81133d9c3bb8fa680cb004c002800b00464d6403280451f050196002800b00464d640bc8045805e6334bac4013800e008c9ac800b008a2e8407a85b7025a1efcaee840d095e02d4009800b00e219ec9d880651e763d7c7c6803129b6085446c808929ce24b48d0830d00121804a0a989f007e3e2a009c0131f1d01160119359001601c433d808f008a3e3c83091252bfe21441a69739229d01169ac80451ef63cec7af84810b66123428091c912d62362022d359001601c4aff8851008a4dbc2d9848d0a0225ac866408f825a01c4283837d0c6e0a6c0478f8f07864492047c1451e4d01c604780711f1d02d6283867b06fa18dc3df80b5253d0116066804509023dea022d5ff26de21448d08044819b3cec9b7903c80470d5c0114097a0361ddc7f14023812e008c79440418b2e0482011c0cd00825da40118007008203343788625000a025c08081651fc503360668097005e407c80e8dd51ba20162066c0410046001404b800b1742075489740418046025c00380cd0df611ec0178005203e406c80099e52fd25dd47f182670ba219d44b081b50081033604b800b203a5d4480d40978046025c066800b03c63cc2066c0970046001c06686fb029200d411e843f020e02540cf84bd096a20e20a4cf211e623cbc6b8801e819b025c01180cd047a2e8479780ff9e5a57e4ce540cd800e033407f41018016008c0a4810080fb37146e19009200e0166136805900f9052e10394248287468ca6840ff99e611ecc0d40cd800a2e843758f831f0e3d7423d85e304d64f2204bd91300450106a39943480470d5c793800700821fb407a80cd2ed24034066800b000e01043f680f5012e09a42cf84b5004610fc0a58153207a03fc42b84fb2941008e8708143004663d486d4097819a001c02087ed01ea02140a6843f012e12f46f292510ba20b340aa848911625a6c26a863b0c2a078400387ed01ea10fc00582830296319c62a87fd1002473c7dd41558fda16e494c828318c9025e21f804d2bfe21644548851040e18fc161843b012e133c26a94f2829b002c01c81b70366008c1f798f52241052e9de849d0c12052c22f96e52d35025e005829b0542182404b40cd800e01043f680f50dfa2e840a68155228e447c13680cc82ab0664809414d829a451c9b790d8829b01c4c7f40f58e02002c37f405990b2016442840419e4e03d402081cf04da5da48094139831a4492020c0f5000e010413480710de2438a020c00701ea04e40b1814d0de20bec734915d21c60a848ee95ff0422082442c88511152468416291bb29a201041e0886711a633fa0a6d8ff228e452486c85e3126d04e6375901681eb3c9c00380f50df604e46f29257201a045cb3c8fba827310a40e740f58016404c136800b2b8212d416c914680e3023c13490de807343341f790e0802703d486f400780e200e400380d9091214fc01c94130072001c0058139029a004c0aa8f71346a3d6a0aac013000e115c0a6cff1002701c401c800701b2122429f80392826001c009807100720364005814d027300d43f6920528be06d413f9769017253140f2810b02720e4c66b414d829a05540c78f2882ab00bcc8985a90f723f8a0a6c1551e6200d402684890ec2053421f810702ae02520a6c02f08f61fb442d8267029905560aa802f0b525dfc3dc90ea802701c401c800701b2122429f8039282600e400380d9002600e401a800700e2013424487610fda05ec9a2843f047e5174d23417b852a002c3f6814d82160a543f698d9240a517c0da80b9298a07a409c8cd7036217d2009cf27029a0a842438071000e00e400580d90026122421f969b0c2a180445884d5009a1d843f6817b1caa43640f082692da20a0c62b885918a624fcb7286c906520f843fb8c75236631ca0bdc14d00e200e400380d909125a6c300804d01b212243b0859f096a00bc150848731b20a0c0c0815310b2215442b893f11ba4734362842508a21744bcb852880271fb40098f8d1ebe) (q (ReplayFast.packedGroup 6 0x472430c805d11b2082c10b91a104ca4e1cafd80c107960a9c44f88671b1663e46d440f79ed263e47ae40bf8cca11e4aa58905127e1b0c47e91a100565784a90803d15c6074c4209559270e03041aa82a5054646a2059c44b097a3392049d95b0126002c80e819b0319024ecad80bf08f6024c0ce80b3060a00f409f815506b219da059c0bf007a024c0ce814908f603dc0a980b3027e00dcc704153a15a67e48b040f7807a0c1407b4149a15e67e48b140f7aa4204fa05fc093033a11ec05f80f703460c140028149225a0d64867414988de153c84095e7296619d4bae903e81ef11eca7e8305276102fe0ce824f030202fc11c82890056054c23786f332a217bcbe893e12a461d24a1a944f097a03dc0a441538056054a0d3c46f07f20eb41ba855c817f00ac0cf847b016700f4015927d092a53f457181d311fa174410b820b037e468441b84a1017e1b0473980b32159060623d818104720b2a0c0c19d005606040cfd62321010606a908181215d06760ce819e834711ec8b39733060a43a20cfc7112039067623d819903375e3c8e44199860a3f8a049c09300160e04cad8093001600ac0098f9908f65784c7c8f9682cb3d8cbd38f9e828f23fc46d993a8127024c0a3995b02d20e0423d83592bce05948754147812600ac0c94137aefe004a049c479012600ac09b816905f6552cbd397750ba6177447f97e924fa4d04abb81992a5a55e425985230a3a22fc3368271112e224c4668879063e0c8c17381472a2906660b4954b11fa4684bd3838132c60a6c9028fe2826f04dc7944197abce67c2049c22108f600ac0e4822108f65d2c332954b120a24fc36188fd234223fc936802b2f1a17542f0927d1b2600f457181d301264e1cafd822d06aa1a3c1e580c105461decc3b418f8cf651b20c6d56b1fc50606cec90ea82f73e7c0628f5282f33cacb088f1c82af055c7a09a3b1f3d05ce379817282d71eec37a816a82ef00f423c80272a96239cb5388fd01b60bb48d0948d034d05969ef9962828b10240a2415f800a3e0a0abc5911f3d055684097332155054eb1190ac829b122429f8f2e8293588c00d414584ea066a09fd0e533f2420209cc7bb02d504862c885ab2169040632a94de81db508400e935481c7164495040dd8a2a16941f840d1b40e414a03dd1a100f50336a8196ae816b0014752408f8a2a4212044d7812ad63ad2042c00b1d6101ee09e807b009d00661be8675093a4ef4131845f04660064a4a407baf12575a038c3271f9101ae7c097331eb901966cf8da305ae3f9a027c4f92ba5011e09493c6807f636414186750c120df4131801d037206ec15b8dbd06760ca41ef88a5321a11643e197fd0d6d00e6a55926f29a1008e3f680178dd6005a00ac1b528be00d41c280150616608ca124013800a3df2003c35700263c8c01c80470f8e004c01f8023000e1bc47fe802f2eb216a4698849a8073004c7918047004600fc009800701222e8437e95dd043e00e2023c0131e4600bc0238022807f013ca098013007e3c8a027c023007e001c07a8013009e4d64aee8f751eee12bc028c47b0bb25722027c023007e004c1ab8f751eee3dc4020c47b0f4a125201fc04100263fc401f800701ea002c032802f008f004c022c47b0e8d00fe00386fb007e004c0208ff101ea011c027403f8046004c01f80070026008c0208045001607ac88e4041804600bc00380f500825774257978f084101060098023005e001c07a80410df61ef433a8283007e56dc23d88ff2f1a4d042e885df00f61adc86381172b5e40e2020c0130046002c020804f805e11ec5ed988324f9010603c911d1fce09bc3d4403f88f6083a011cff10027010400980350046001c0428071007e04b40288ba1012a041c21f80e5033e0674035875f0c7618d430a804f233d01469ac823c807f008c00380710082004c0448045000e01444b0867b009a122c005800701ea16dc9ac847b092a23f48d0803f251210f4367920304ce023c797403f8606235c2188133027e00fa047c47b092a23fc46d93591e5a17641d18f2b083e1e5416a815e811301040119359047a01c203ec4fd02820bca038c02300820b02023c1b5006a021496c83f504f61b4c023406d88ee58da027c06d0dfa11ac027406d8f7e038caee882f11621f74618406b809a5a6c21d8b2b26ed019623587bb0b6e021414a97a32ce60e6c12d94010a0a140cbde882f0eb659da020c0410026008c0038065008a5da437e9769000a00bc13d803900f9019633d800b002606d40208005006a008c9ac8007010a4b641fa827b26621b4c02380f5174208fc97c878705a61a441c3826d18b2076a023c2b3056a04b42db87bf081a20bc1dc875b0e861604023405192c20134042935f01a20144c18928880a301342458761006a0142027c2950f8e5812020c0410026008c003804f008a5da437e827b00710116042804501e9013e02080130046001c0058ba101ea16dc96c95dd081a1efc1c78227253d0106009802300825da4027826d2025013e027801300460104bb495ff02720fbc80a404f8026008c0209359000e019433d9769047e06d401a808504ce09b490181e925f2397c15a82b30c8e0c540274065800e008c00980410dd619ec11f81b5006a4d6496c827b26620a6c36992f90f0e03b41c3839318b10106003808501ea) (ReplayFast.packedGroup 6 0x214036811d1d0e02fc0868e92817f532402bc06d00ae021605f806d010902fe03680bf2f460474749808f08f2552c47e91a10542393ca2b80011d0a1e2493e411d907602fe05f806d1d0502fe047954b11fe4d0423c802f24fa5b2c134806d2746068c0b0406d803a0ae400580bf08d6047447d812f07e61f1c05688dd250624040368494827719d4cf1411d824e04740a440bf823a00740058127017e11ec7cd800b15c6084c18290ea824f5b3400e4123a4fa0014b51411f800a49fc867411d803a043e09d847b2b6e2b8c47e82bb311902fe015800b02a502d605a965f117e1b1c362877f0b8623ca05ac7550eae1b22053d3a521d5023e0078071003a02d405380bf011e3a1c74b8e9300ce3a54c7c8e871d2604f42cc81951d32599c47e91a12bae0a6cca440f5853646c2047c08f017f3a0c3e3828f017e03160058dd911fe5c34aa58f0c817f1f1c1478ec708ee3764acc40a7803a01c400780b5014e02fc7438e9134663a4a05fc5bb254605a458b8625089502d6038801d00ba53240bb408f84423aba02ec01d001e015e02b8ea9011e3a0a02bc10f00ae3aa2007c01d016a01c400e824f017e5a2c146812901465a0c9b3871108124bdc00791cb08aa116c0518eaf018a3ac402e86ed05ea0be4121879f240215dc0d240c5aa42057c76a40bf80e2007405f80c5001605da062c0f502ae031408e8d47028904760408d6b028903d6147811f01ea1f1c27197a300da06a447f88db021e4da207ac89502ae3a4205fc01d00e2065c093800b070211ec05f817b0b2203d205fc01d00e2065c093800b0702047408780be823b093c00e8071032e049cc1885b31a8e04b428a840902c6189437686110246040c74d82310b52310c6668be91a4a04741a78555111e21d2093c177025a1f1cbd1828f02ba01b474e81a911fe23f446d8dd923424da40938e928353552c2498f0d0b2e3c6a0cbc071003a065c0d440bf870202fc7128e96835300747588e9d021e552c47f93411d06068ecb88ea8833b641c8e44197801655acc7c81971d1233cc0cdc47b072d065e0058380832b3a147438e991d263a5c27e8599316504c620e956b032a04c4a708ec2831b0634755807b11f9065676498f90035063608c95cd315a124a0bdce9301023c2a0bbc3811d0505c6406816882cb1bccbe887bb0051057ec208e9c81eb3a5c24988ff11b6472407a4157821e5dfa07ad56b0b05031674880811e0502fe0b48e9480e33a8c00ec01d00e211ec0158ff92bc253f424a85e311fa468401e80bf15c6074c9c3955903e60d541e5889a811b03d4c25407180e2023400e815f0056002c0ab927d095e53f42e88394811b0074005815f02ae01c40b280c502ee3ff40b8808c818b3dcc0628f4a82ef1eec01584951a625d620b2c00b02ae05947fe808d1e4605c624a88ff268253f42e8802b24fa12bcabb97590222099c34b98d282cb002c0ab802b322e1eec2db85470222002c0ab802b1e463fd42c897b482bf057c00e807109d61404095999b28aa12bc23d8ffd2b562374c35415f82be01c400e94c9000a3db400d8e591bfa4b5c7fe415f801600747fd80710b6614042358005003a53247b68e5931ee3ff447f97f080e3656c038415788f211dc88d409381263dc20a9d7c924fd024ec5a8f7880e300747f9405d81e2112c0ca401d80ba0074049802b049e054cb11829128ca01c401b96d71f6668047e94071852251946da80710de605cc0068a011fb5054ecd28093003a09dc0af815302ae3f6423d802b2bc2054c00d98f91fa9057e05f827702af3f5c0a9c46d0256472a02ec093003a01749b399a502990176049801d00ba4d9c049813f8a0211b42fe802b2c463f62043d1c91fd5017605f9367326e074a00ec09300ba00741c08169001601b4043846b001600ac01e83590276579c13399632f1e0a6c21185d1328204fccfc81010a0e3f64aa588ff0b7e63da09fc171240a420a043c169027e68041c0800b00da579c9c3813332c604ec13383590c4a112c0a98feb15c653f410385d1286a021a0a9c13b04ce1894005802b2eea552c0a988ff11fa2b8c2db8dd90c5a48e4b838d110ab61afcae9413f82d20e04005806d2bce658c14d813e82a704ec133846b00565dd4aa585d111fe3764c7b853702ee54da09fc359001604fc90290f2827f04ec13381398306552a00ec05d08f6024c015803d003a04e40bd95e12bce04fcafd800b0536055c1ac803d02ca67e49028f48827300f40a9813f0de604e20abcf5733f23e8a09cc08d08d600f40ab846b02723e920abd9f902723d620a9c0bf02a504fe7d099f91ea9007602e8093027e057c01e847b0896060457194fd092a081c2e888fd23424e1cafd8133053611ac00582790cea508435b801d0bf25c1c9aa8c3902ad05969028164830311ac0b5415f8de6023479986f333dd04fe09f815588f600acca58f2e827f04fc0a9c23d31f23cc209fc0bf1e5d0176049805d070204fc0b8814da992006a09fc47b070211ac28085b331ee5692035d6231ea9017602e8093027e01aa0a4c00b1e6101ae002803d08f605340af819700d504fe02e8093027e057c379846b08f600ac167413f829a024a07bc02b2c463d5a032d6231e91017602e80bf044255ac798405d805611ecaf080bf0442019401e847b000a088401580f70bc6)))) (q (q (ReplayFast.packedGroup 6 0x4045d08cf3018711ec061978c820303240ce801a814f035c05340f7aab64222075d099033a432a06bc3ed001d032e15096c2814f3cc4053800f006a020c11e848901ae041c45884d50195035e053847b0106552c78f8f2d11fa57848d080013396543414d95bb1e39032e1fa80ea814f020c0538f57033a3da2053d5211e41023e050846d23c5023602682b900c6029401a82372f8e4e7c9db40838106003c00382b900c602940078007009a12243b085b308124aec09680e5035605448cf89732d390226d0392f71f71021e2ce87088107001400793591e4901c613c800f014a1bd4a24951d0ba2081cc54406d8196690a02ec5f928b24ffa02bc59d0b563d3a00ec90511fa24fc8d082de802f005c7c3400f80ba01b4097805d00da11b402b800f003a4bacc32406d801e015c23d801d092a23fc9a097771d05015e02b801d1d5d003e02e801d00ae01c40078083000a01b2041c00f00e201741a4808e80db0e041a48e8c801f003c02e801d00da3b340028eef011e598400e806d00ae3c5cc83808680bb0074754805d010603dc053408381060234aad810e8107023423d801d01ae0404041849311fe236c8e480a700e23a7cd038088821f00747504101814e01c406b808d003a5e04098956b251e681c47f98c71d69035e00e81011ac2358c00780051dd201b4782808d00ba11ecaad84951daa23fc01b92ff036a236c14d82b533965564780803b00020bd421180d70ba262ea080c08d001e556c053805d003a3a8407bd2ff2efe0a6cce440a780da0074758408d80ae0074781805d003a01b402b8f172efe5d8c000803111fa3b648d096bf2bf5017623d801d014e03dc02e808d0106125c47f93412eee0404748408d80ba03dc053808d00ae11c423d801d021e3b14748802f0b5659b2087c47b003a125447f93412eee3a1cd0385191d09040623d801d092a23fc9a0977730ae3a4a07bc00f014e11ec00e8157038a3a42053c01d00ae3a5cc898f02811b00740368e9932263c12032c7a5093500760368057003a0ae423d803d011a02b40538065027e2b8c24a821311fa4684afd9387053604cc0358101024e00ac97f9623210501ae09285070f46533a032c10f005600f4035955b2ab20a6c07b92d900c9029e00e808d014e11ec5718213060a00acbbf819e814f0074087978f327256aa046c01d00da2b8c10980a7011a11ec24a88fd234200f4afd829b031e047a093c47b092a23f48d08305038243ca08fc47b060a3faa046c0a7003a015c046810f00da08f408782b91e62122c23d849511fa46840aa8611004611ec9c38133007a57ec14d867b0dc6487cc718178814f007423d8ae30426043c015811f00da00745718213021e029c093803d08f6125447e91a12bf60a6c571821300565dfc97f8fe2824f01b400e803d08f6015c046849511fa4684afd8ae30426043c053848b024e4e1c099829b03a6036c0158ac7057202a4238867b0a7604dc7cf98571f2d04de245861100461b8c2dc8c6d03590306bbf8f98811b0074bc795ab095e00ac2118ac7007a11ec15c800500da050cb4f95590baa210457181d3092a0a7414f821b11fa46849c381330182054c2d9999b015208f479888d7011a05143ab93fb0c0d047e08f8305026d054e00e81432ab611ec015969f2f1e56ac0a99938814f00ac053819282a700ac23d977f0331029e23d978f060a029a0a1c01d2f1e56ac2578057000a00ac0a1977f225e666c0878f8282870074bc795ab0056108c39b84af158e11ec15c806d00ae049c2d9999b0152050c57181d3092a084c10688fd283246849c38133028a235c04641458c2213bc59c4143821e3eb2093c05703d90466bbf916a818b11b429d406d82320a8403680c5024e552c11696c3120a23f43ab893f2342010c8bf94d10ab63592036c0c502320ae4093806d028602b40a2846d02a60494a678d55002234e409980391d41054e08c82a102860314093954b2d8623f43ab91a1008653446a881351a9d050e08c806d0286051608c82a1018a049cb6187570086078c6af4143b33612bc08ec47903b1046603681192cc2031409395211d41046603692f7001e03140368071051a049c23c954b2a4223f48d081191d8a3b5475c81352a1a575c000829b2bc25e341839a4b1e0217441c8825c82330314093815e818b015c0938eae8107094408c8efe80db049c02b808300da3a5c6a28d4100870a84ce5800508f2552c727822d2d8624140008043127e5e3493e917f0bc21754b34849f275901b60418479005e5a7c01780570106049c03684791d9654fc1508f03010a3af405fd8db28750216b1381350285020e0028127011e3a92036c00f2d9a3a0c23c802f00ae5a7c7574057800a015c0368ea480af002c02b806d1d61015e02b84790106668401288168107020c03681e31d51020e0368083001e015c038800b0d0202140c684cc810701b40078057010a16ac23c849311fe236c0418025077a3aa48c08e9c810701b40078057010a16ac074846f09120fe4038828d0d0237ec005842108461744c5e85c1017e1bcc22596a1162e317c5cc82ed05d6330461a816f03862f5c9d1808303d102fe24486b10d6654dc3e1867107924b0ca5b408580da3a7a02bc06d0016021408e8e991d9a015c3e380bf1e1a11dc2cc802f00da53e4062411d811e) (q (ReplayFast.packedGroup 6 0x9ac0274039800a003c97b80391742433cd039874807307c48754021803a5c3447e8625001e008497b80511742034402d40218cca01ecbea92f720990076007800700362e84033801d215e4224ae685e304d623fc47e926d11b64bdc34994db1f66149c8c7401d88f6007401080392ccd019e007800721320084848403980724202027c5e330020734a6d8451057e033c20140398072154445e401f808600ec00b8041001e007c5d0804f00fe019c8b19a0725ee41c2033c47b0cca019c24b98b311fe49b446d80690bc6536ca55868b0a364442034d0e5340e01a2033c00f000e1694033407f81ae005a00fc0430082005c01d847b001e00cc00290d11c8e44142f1801f04d644e401196db22764f24895406785b639b400f90e4809f003c00390931c1a420c00f90b68077005c082800f002e02840208033122e010c23d803b009e019c00d8083000a003c0508033122e3f7a033c00f014200cc48b9359000a019cc16800f014200cc48b8245027d019ec2b90ce809f00ec00780a10066245c122800525c244e201dc00f014200cc48b86650076040400d85992cce62cc00297b911fe13f446d91c902865a2481d403b801e02840198917000a54848684017801e013c00380050156010c020806700fe02540be801b2e1a67e409e810d120e00ec7c2888327aa317400b407f80860104027800f000e02ac033847b011201fc007801b17423d5a044c6652f720224b868599027a043447e8f5b1ee24684bea85e301363cdc04689308113003c0038f4b1af6007c7a44067800a003c6cd8f731efe2e8404a80ef1f45013e027808900ce003cc1d82ac811b099c07a4067809e0224020859900ce01fe03f80838bc60ab203fc00f01922e847b44067b026599a032c61505520812027cf1f00863cac0078041014a020c04a99a91e490106020804300fe019404b808d00ce5c3447e91a1027a575c14d80a70196043402792ff22d1032e889804fb0b2013a020c04300fe02340328041014f59840464097811a019405380cb2cc2025a065c065011a029c23d8e25092a000447e91a12a1a4bdc7df40a7801e001c84990b303ee672a046c0a7011a4ec423b83971fcd029e046806500ce11dc00780072bc200c47e4408d80ca003c0038033011a42ccb6d8097a2be681c0fa4069a5ee4102032c105012e040407893b100ca003c0508fd5027a01a2032c0971fce00c4032977f22bd025e0828101011a019423b80970b16580c0338fc8812f11dc7f18fd10b32580a046c5d903363f9203fc00f008611ec03f808d0572001c79580971ea604f4b86810d11fa3ea48d095f90135025e00782b9000e025a046c00f008602340038f731e96019c7ba408d811a010c7958f2d012f019c78f408d808611ec79685d9011a038cc9c9818811b022400780a500fe08dc23d85d9106603cc2c8849111fe236c20f84af1aea5774cd486f91e4a0ac4046408980863caa03fc07f010711ec2c880fe80ff010c23d8f9f303a3d8a034cad301160562032cd95001d0146002800f000e4bdc11140438086003c032807f010601a40198051091222c42638089020e036c2d2809681131224007843f009a10e45d0955b251e241449f8601340e077c97b904480d3020c032807f00d2010c0078007015608f40268489174210fc04a843908f61804a858905127e68d40ef8f68810701fc0418043001e0a640268489174210fc21c847b0c021254482893f03be407a03fc06500d2020c02185ab1fe601fc0488489001e22c426380330112041c06d8097824e4a3a044c47b021e3f7203fc08300d2010c7f9800f000e02ac0be84b5012a11ecc478f5a80cb01a40418043001e001c00d804d09122e8421f88b10872131c30080650112025c019859d00361224007843f009a10e430088b1098e2e8423d8497120a240449f890903be03dc03f811e812f003c0218069000e006c5d080ab1eae0254ca34089801e001c06590ae80cb003c003801b212203741c4847b096a00ccacb80a71202041c48498c080a30014044404380d2025c04180410086014409885a5251e23fc48784b530124bdc7e04043810601a404b804100863fcc80d85d90b564cdc00087633395010e0418069012e0104007800708e2015c7b88d931b2e3e5c24d804308f623f47cd95e123421464000950d1e79010609b814500ca003c00380411c22383cbbf804300020b9485e4145801e001c0208f52826f019400780071e9e42ac7048e0b0086672cb5f90ae80cb003c003909101ba019484a40978106025c020841a814f003c0039a3520f901a6053810500d104c6c8385e880d3003c05380a1006604dc48b80830262006c0a1806923922374480928e8287003c0508033122e067400290ce827f4b848984137814e020c098813701e24ec400780a1097a12d459441379fc6472446e890125ca3f42098c00f0dde029a082c105001d0406377800e814f0404053808300a23ca402b800f006a08f424488b1020e11ec26380db2d51049e4808909023f12d427a4101814e020c080410fb02e542a080c05708f603fec098492818b00143eb40a7800a003c0418051014e4f2c79240a7801e02940029939097a604458988dd087e240423d95971ef90146041993900a23cb2041c501014e123406280a7010608f40078ba101fd020e00780a70106) (ReplayFast.packedGroup 6 0x11ec0a786752eba12242ae800f009a1d842d581630d0237ec93f9113209a10fc0d386f1116204d42e085711825014602080090086014423786750082005c00292e5023a23f425a91a1219e5344bae8135207d01460f18f608087007c7ee401d8f6a5b44134885910a222a48d0801c8083008441d80088043035c020401f804200bc23d80172a7e007c004800b008605c48754043804200ee00b803988f600bc00485ab275e5f0cbc680392f6900860078009297e007c0058f69002e11ec010846b0b56030ca7085d1290a3ea200fc03b02e2002400794bf008600ec00b847b02c6015c24b88ff11b6649c3798013087e5d6c0078245009a016c00482790de610fc32f94bf00ae014400f85bb32720642009c0c5002500ee00b8043007611ec017953f1fc500ee021800f001252fc01d40438086002413c81388087003c00494bf0083030c2e887030011007e0078245087e013400486811bf61224458843909aa133c307841106861dac33081870f25005e00f8017008601e40178041071202c4bac4043808605c400b405b83720192028c3ff05560bc2021c017003e11ec021907d009f02c4bf44043803e005c017847b24fa12bc02197612101010e004800b21120354088802f2eea1744c99401f801e001c00b847b0012002c00f95b711fe236c020802f02d24fa40ba4041801256dc47f934108f600bc93e978d2aee57fc01cc4af0ba204441339844803f005c23d801f00725e9cbb08fe28073003c019c169000d007e23d802f001e001c004977524fa03542e884af022264ca00bc039003e005c01992a3009e00c4c7997c28067007c00b80390082010c7e98009001e00cc33a828528d2018408481111f661f4c7ed404388f6035c02840418072007c00b801b0012002c0078f491eae3d447a580ab0b225e9cae782a11ea610fc05d8b1d0de23d6201cc01f002e003c00494bf1e9200c47a8847b0b22010c248846b11fe236cbc98423325e3d4a00bc0170072003c0048007297e010421f86f3097a64e4674404188f6003c0048007297e005c071849111fe236cc93800f0012001ca5f8017007711ec01d4017801e002400394bf08d6010437980d9002d01060078009000e52fc00580411ed23e8c7d48031102a3ec4004800f000e029437a81ae8083003c0048007297e11ac0b580410062016c0bf98251f55016e7cf8fa50e265e4a020c009001e001ca5f8f208073003c0048007297e00e402080e308f600c40a384908073003c00380090016123c01c86f301b20024235800f297e1a046fd817302d636b2020cf5d33523d8a01cc039001211ac0078007297e05ac0188f331e562054cd48f808073003c0048007297e11ac23d800b1fce3d747b18f692d5e03344768597107e01c47b5401f88f600243408dfb001e007c02684890ec2010421f88b10872133c307805b0072010c23783f90e4a00243408dfb08de0fe492287c30275016e244800f009a10fc21c86150ec200243408dfb000e029412286f300ee0ff415582f68083003c00f847b0012010401c8043297e0146027803124fe1ddc855404f8012002c83e908903c64202021cf49305a3d3a01cc039003d0106007847b0012001c05294bf00721024c9c803b0062108446e89010922161c04386f5317a1ef41809786807719747b04039a992002200fc01f00350086004800b030a3da200fc01f0012003cc968006803f0024005800f000e52fc23d801f0cba4f947cb401f801e001c00494bf0042007c7924021801e001c00494bf0291007e0078007001252fc23d801f019a3cb200fc5a9001211ac0078007297e005e0b58f328013007c23d8009005e005c703927c802f007c00b95b711fe4d04abb8039003e0024c4995bb053602fa00bc01f0012005cc7495b6803f00e4010801f2cc2002480e9a0730e50086027847b0072002400780170572001c01d81210082125c01988fd234200845d0804300625b6c97b8119021a58a4a684043802e002402190f080770144004803b20390146007804f004210fc5d0805b00a200c4244969b0c1e22c4267804d0ec200e40048dfb08da140409787b325ca53b42a5405b8072002400780170572001c7b380ab006216ac1e380c080a3003c01996db001200ec8744021801200843bb902a809f00241694043821a43ea020c039002e00240078f671f421ddc08681d08073002400780170572001c7eb401780123fe41c08039001e005c004901d340e3cbc0458fc28073003c01c8009011e3cba01cc0091ff20e0400480391ff100ee00486328073005c972800511fe236c01c8009001e3cbc7f48033014200c49f48917205500e60049006802f005c1c080170012007c0808fd6804300247f4401f80123cba00bc009001e001c84b4009801211ec0e28016803b0a84a68816d0589005e0048079001e007400f8017000e02ac04a81ea803f0074004847b001e005c00398d1003e2e84010919b01d5008600b8fdc803f2594004401d8122005e1c08009801e0104004823f0076001c021801700fe007400f813d2e1a23f48d095d7053609f497892fb07220c1a00fc01d003e003a00ec00f003a006a00fc1d7003b00cc083823f036a01b497840098076005c020801f00fe00742cc813d33f25c34004800111fe23f4483926d110a236c8d088f71106575c010810d0072))) (q (ReplayFast.packedGroup 6 0x536a00cc00f00120064003803b0026007ca9593b2803300243908018806319d413c973528b24eaa00cc019000e037200cc0310572093c004803b016a030400d86bb01a608648da949f00d209e408b8019010d034e00d86bb011e007c25a938f11b22394b578069051e006406980870122167c6c440d3b1fa19d4052828f08121bd400b98bd0f7a0904117805d2df62ea441683b101b6500205ac03b01a60302056c4b1096e02d2018c031015a037601d801f28ce004a040c081017502b60188007001d00c6056862502d200c2056c0ad01ba039c7f38ff728ce3ab2073c0dd015a00c4076802701ce004a076cea133a23a8a073d9f51bad0376056803b01ba0304018802d090e007c007803d043246d48e3885300d2212409994c9234202549838141053603b404340dd8076030401880d3a54e02e2056c0ad01a6001c7ea8031289a3f2a069c0071f9102b606985350159034e056800f051e1f1c0528409025a5e8cbfb80dd034a039c06992153265037694292150e0502b61c0803080d7010c004802587da0374243816301d603d405694cf00d6009407740f581d6121c092846d296200440128d3901df04cc873801e81d7038400f40dd890e007c04380e100560372071cb872d5d037609a90e681b7040c1a140d5adee2ea497c401592c2517c1c180148087006c018c00f00620024095801f00865194a3580db0025010e00f812b08da010c051801325d6036a021c01f025611b4966960d1aaa009413380db26ce02c4021866501aa20f206dd467007500060008de480ab000402a40d980025f3206bc00109e50356000852481a3000459740cf8002355a066c0011cad032e0008f8e819300046e540c580023a3a061c0011f2503060009010817f000473540bb80023be205cc001202502c6000910e815f00048a240ab8002452a053c001228502860008f8a8137000477a40978002373204ac001201d024e00090148123000480b408f8002373a046c0011b910226000910a810f00047dd4083800240f203fc00120b901ee000905a80ef0004832407380023ada038c00120a901be0008ef680db00048a6406980023ffa033c00121990196000911e80c30004721405b800244a202bc0011de501460008ede809f00046ad40458002436a021c001218901060008ed2807700047f0403980023e32018c0010581008600093591d4d007e0008ea6803b0624697401b80024032009c0011fe1003e0008fce8013000479340058eca1f345a94001801e001400080090016257480f801b001f003c00982b9000e001423d804e8027001400080090016004c4ae901f0026006e01c8004802700240058001001e004c00390988027004c0048005005e000423d801e80270024009828b000a060cadb400580420024005800108f6125400d88ff11b600142e8841f096a407a002c2b90009006e0048013003a0a5c00d402180020024005800f003a52fc7fd401d801200040a44005801e004c01a8009001602ba000c001000a0074017800f002600d423d80092a965dd493e885b11fe241447e85d1095e099c9a088a9234255dc0108201054253440b3814b058d00869a0957702226114004401d8042002400e80128043000400281630156003c11e804d000200140b1800f002600d4004800b240a06d41fa80b90751007614b8009002651ac000800f006a002ca2f9205036a0e4405c81e4803740dc0074001aa9623f48d0801308f60024007920509fe0a6c2e8809900025dd2002c005005e007403c847b0042006c42d80b10711006e00e8021001e004c00d800500f202ac04a802f08f60024bba885b0ba2099c33a807280430024009800f046e0014017803503165dd200ec005005e00240078007014a004c1458237002e002cbb4803508f6042c0b4978d0ba207a42fc8b4915c90016002801d001e001c25a811d1f950076002800f002600d423d8009046e565c25a88ff11b6062c20f4005801e0014003801d1fa2003c00380ab0042003c0038009002651ac0928fb3022211ecaf28fd28043003c0048007029900760078005000e004c00491f71e3d0016004800f297e00140528f1e800b007400780050012004c14594bf2ed2042c79480211eb23d4c0e394c90b7d00860108030803b003c00494bf003a02940c08f4e800b0024009828b001e52fc11b800500363df4052801724d6042c7c3806f08825a5a018c009002647dc007804d003a0254005939305165f1c0728f331e56165c9a988fd11ee563c90282ab055200646bc4021af46002200ec00f0026002411b9786802f1bd4a8e4013803a004c00b803108f6002400fc00b24fe407a00bc013002d007601d8020802f00240058fea8027007c00b816308f6003c020801300f202ac01780432f4e00740a785ab00c2083a021c01308f6005c017953f00823f8a009c041003e005c0b1847b0012003c00992a3092e23f48d080430062011408694d1026a0b24309927f20cd011601880448087005c23d81630082004c951849711fa4684021810d2376187c87240138012004c00b801f0082014402d8675001211bc018847b0b5649fc24888fd2342534409a80572eba3ef202bc47b0062048a009c017003e0104028816308f6003c05580570026125c47f88db324e018621f86530011016ebd380310012002c049800908de) (q (ReplayFast.packedGroup 6 0x22006c00f000a002c0018093002a0034008801f017237fca74801b2cc200ea00ac00d002a006c0ad8016802b0fb4006c011001a007c00480190171003600880151742002405c802f26de003406f803a803309b40fd4015801202e4ba880c08023004c00280150692004200ac013003600540148010802b006c0018dff1d62005425a85a101d212f407585bb1745005625a85a101d212f40758014802300440044015974610742e040118702004a006c0692906021a002c09300070064006801b004a00140048085000500362d084b5000a0034001c01100061aec01f8086802302e400a8079002214540354011803612d424385a10cca004400a8017a5ee021a00ac009000600bc046400d826a602448994d0800b004c001c0030032038400b8027090e439c09a8087002e00640708487000a006400b8487001a121c00b8019002a1434070802716f61bdc873401581c2009c99c9925014d00160029948801b03840139339005a439a002c29b16f5000e001801f000a189400e400589fe174400b8005001a0344a3b400d818213fc139803501aa08dc97c81b50572018c00b8019090e1aec1c0867503025084a2f805d298a0e1c14d8031002a00cc61d800d29921102019c69d05ba07fa00ad45f06e2016c05f801501f201da001c003003b05a400b40038006005c00c99190035000e01c80032992060400b8019000a16fc01985df28ee11ac31286bb0222044c3e385350e06152403f807723be117c2ca801c80670114be985350105000e01c80330096000a019c03908d6189402480332fd60a3c3e397708067012438184150e9659449fa402d826a01ea001c0170032121c020802d008601c40328115026a13eccb8800310a2099c0194043802e006407196af008601ea025c0692d5e23bc43291a7053619d4c9f404980d2006407180868087380ca9440418032019c071808280730e0400b4031a84e5aba00bc031003237fc00b403390de03ec04e4031803e002400b80190053022c0ad808680330014007401780d6006a008d39930110016018801105f600140b18079003206f43408007006500160188163002201e400c8005090e1aec902829b002e61e49834017a40a0aac154945f0a2a12f41be84b5003e0294bb482b9049e00d411b804907ea01344b093b72726031cc4b4011802e004400299d30025005e06d8011802200f40028031090e005c9d2845d11b1005e01881630e220062008c0050a2a00c40088163096a1c4400c80a1018a0a2c2c480a5046e5da400b80d701a616e425e8d1a800b058c0218079000a00a401882fb003206f43408033803e02b400940298036058c0218079003200c400880330572093c902818105ba00a2019c03102c6010c03c8019000a00e415c824f0022059422586bb28be0604a008b230f9a0242002c163008601e400c8031002200cc003828b014a08dc00b80d3007200140578cd90b7202ac00084bd27c5001601c8007014a058c021807900321aec0198031051608dc00b80d300220104026939302d24f7c02581a105de5c1400280908097001c052828b046e005c35d804b0b261f343b28d2f2e0a3252025c007014a0a2c11b801701210106235800725de02941458237002e00a401a86bb091e5f740b4844104a6012c9958075017a17cc34a80b708ca01849a6403980220252018c163006201e402180390082016405d99d3016101660b180790086004402c84f90cca1c5c9d0886511b24e9402882a128ae617a020c0310e5e010202cc08933a6026a020c039006202e40b18079008612d4008866500b213e49d080b511b24e940204059808a02d497b80d880730d5c018c16300620ae4003805901ba010a018c0130062058c00880390702028402180cb09f24e9433295d311b100e604080c48063058c00c8011000e029401880a10086032c27c8589096a1994ae9845311b21e6c2f480c312be00e2018c381000d00460b1809700f2010c018809700221c4400940118022058c04b8079008600c6ce98030802302e40b1809700f2010c243866500624e9446c88bb09f6021cbb780112d16004a018c031003d02b601782a1090e4ecc5ad885f10c6236c49f8423015a4e3a04bc031012e0334ce9801e819b002404b80592f46006a02cc02f00b1025e0b180310012006406684b5271e23648d08097090e481414d9307003d025e00480310702025c028403182c60d5c018403facf200fa011c00b0045034e01a811a80fb121403e40b78c4a02da066c0130702121c902829b003e4c1c00d8c7d10bd00c601882b9000d00c60048031006718940194031849e006400480cd096a00c2024c007046e029401a816908825f741c08c3300960a2c00b86210236339c3158cea8063001c052802f006a1aec27f85d1084a236447280d3036a001c11b80a5006a05a422097dd07025abc982804900c200c2066c24f0012006435d8007014a00d406680d3891201343b080d2819b001c0da8237014a00d422097dd07024c1402480312f46033206ed9d30189034e9c983bb01ca00d40da803101a5025e013808d8026016605c808d012e016206dc007003d034e07980a507ea10241438237036a5a742c08237014a0aa415593b7233e103c0d687972cf502d62438665016900763b287cd003902768d0886f013a1d3407e40b5adde) (ReplayFast.packedGroup 4 0xa002c05c8001000e0024006801702524f1c0094001801a002400180070022032400a812925d61164b30801b052600dcc7a92ff036a021c15996c109f6006c00093a511be023c8e68581001e253404840159c6e0302008d56b0025001e00680070572036a003c00d0012011c00840038032001c0048003002a008c01580010036025400e809080330024001801508da003409592eb003100763cd886a8033004c00bd4e900750056023800c800f000c02980090896005400b80070032121401e801c802f00540018053001200340519683002d007697f829b0132217c46d91d7274a02ba00bc0f100024ec405940158006014c2258009001a04ac2368017002900660368e370111005e9b3800c802b4bac003c0f1049a015418940038012000c00f800d000e027c9794003802e005400180190136013c067805700e601bc25a848509f216240a085e90bb2096446c88df0cce19a48d0886f11ee47342b085630d7a51bc26486e10f3a0f3403e401980120d5c0064017a5ee002200ac00900420032008c00700a1003e3cd930c801302e4004936f00760044004800f00a602a4013803d001a004c136964b2696570402f88550ba212bc00084f1109a4ae4103827b2bba429c5794011801e036c006400f8702)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40808 : (runProg 6 (evenMask 217) (s40808,get4 s40808 0) p40808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h34 h36 h38 h44 h56 h71 h74 h85 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s40808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,(R (R Z7259 u10 10) u74 74),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1642,Z5235,Z1642,Z1642⟩,⟨Z2594,Z6316,Z2594,Z2594⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3470,Z7405,(R (R Z272 u5 5) u38 38)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4648,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5523,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2753,Z6708,Z2753,Z2753⟩⟩,⟨⟨(R Z644 u5 5),Z3691,(R Z7652 u104 104),(R Z644 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4842 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z5775 u36 36) u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2911 u104 104),Z6870,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z806,(R Z4000 u8 8),Z806,Z806⟩,⟨(R u94 Z1483 94),Z4977,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2432,Z6046,Z2432,Z2432⟩,⟨(R u57 Z3118 57),Z7005,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3306,(R (R Z7282 u10 10) u74 74),(R u65 Z33 65)⟩,⟨Z1012,(R Z4432 u36 36),Z1012,Z1012⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5296,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2645,(R Z6369 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z391,Z3540,Z7460,Z391⟩,⟨(R u7 Z1158 7),(R Z4716 u56 56),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u57 Z2074 57),Z5596,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2792,(R (R Z6750 u10 10) u74 74),Z2792,Z2792⟩⟩,⟨⟨Z701,Z3780,(R Z7771 u104 104),Z701⟩,⟨(R u27 Z1375 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2341,Z5829,Z2341,Z2341⟩,⟨(R u121 Z2943 121),(R (R Z6903 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z822,Z4064,Z822,Z822⟩,⟨(R u94 Z1540 94),Z5021,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u44 Z2448 44),Z6086,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3180 u30 30),Z7028,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,Z7315,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z4516 u36 36),Z1032,Z1032⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5397,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2681,(R Z6571 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u27 Z518 27),Z3579,Z7487,(R u27 Z518 27)⟩,⟨Z1212,(R (R Z4764 u8 8) u56 56),Z1212,Z1212⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5710 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2824,Z6778,Z2824,Z2824⟩⟩,⟨⟨(R u7 Z739 7),Z3825,Z7795,(R u7 Z739 7)⟩,⟨(R u91 Z1392 91),(R Z4888 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,Z5953,Z2374,Z2374⟩,⟨(R u121 Z2975 121),Z6928,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z894,Z4156,Z894,Z894⟩,⟨(R u27 Z1559 27),Z5102,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6188 u10 10) u74 74),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3201,(R (R Z7184 u10 10) u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z182,Z3385,(R Z7374 u104 104),Z182⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4580 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2699,(R Z6622 u104 104),Z2699,Z2699⟩⟩,⟨⟨(R u44 Z583 44),Z3639,(R Z7544 u104 104),(R u44 Z583 44)⟩,⟨Z1241,(R Z4792 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2224 44),Z5752,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2857,Z6823,Z2857,Z2857⟩⟩,⟨⟨(R Z776 u71 71),Z3874,Z7834,(R Z776 u71 71)⟩,⟨(R u91 Z1424 91),Z4912,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6953,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z927,Z4256,Z927,Z927⟩,⟨(R u91 Z1597 91),Z5167,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 Z2558 34),(R (R Z6225 u10 10) u74 74),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3257,(R (R (R Z7207 u10 10) u74 74) u104 104),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3293,(R (R Z7263 u10 10) u74 74),(R u1 Z10 1)⟩,⟨Z990,Z4368,Z990,Z990⟩,⟨(R u94 Z1646 94),Z5249,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2616,Z6325,Z2616,Z2616⟩⟩,⟨⟨Z289,Z3508,Z7409,Z289⟩,⟨Z1133,Z4664,Z1133,Z1133⟩,⟨(R u101 Z1995 101),Z5529,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2771,Z6717,Z2771,Z2771⟩⟩,⟨⟨(R Z666 u69 69),Z3727,(R Z7661 u104 104),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),(R Z5780 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2929 57),Z6874,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z810,(R Z4016 u8 8),Z810,Z810⟩,⟨(R u94 Z1528 94),(R Z4992 u36 36),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u44 Z2436 44),Z6066,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3138 121),(R Z7010 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3310,(R (R Z7286 u10 10) u74 74),(R u1 Z38 1)⟩,⟨Z1016,(R Z4456 u56 56),Z1016,Z1016⟩,⟨(R (R Z1786 u33 33) u36 36),Z5356,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2651,Z6380,Z2651,Z2651⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3550,Z7474,(R (R Z402 u71 71) u104 104)⟩,⟨(R u85 Z1175 85),Z4732,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2106 121),(R Z5639 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2796,(R (R Z6758 u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u94 Z711 94),Z3789,(R Z7775 u104 104),(R u94 Z711 94)⟩,⟨(R u91 Z1379 91),(R Z4870 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),(R Z5848 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z6911 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z826,Z4088,Z826,Z826⟩,⟨(R u94 Z1544 94),Z5033,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u44 Z2452 44),Z6095,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3184 u30 30),Z7032,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,Z7334,(R u65 Z116 65)⟩,⟨Z1036,Z4532,Z1036,Z1036⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5408 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2686,Z6582,Z2686,Z2686⟩⟩,⟨⟨(R u91 Z544 91),Z3595,Z7507,(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4768 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2171 44),(R Z5716 u36 36),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R Z2831 u56 56),Z6789,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z751,Z3837,(R Z7806 u104 104),Z751⟩,⟨(R u27 Z1396 27),(R Z4895 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R (R Z5961 u10 10) u74 74),Z2379,Z2379⟩,⟨(R u121 Z2979 121),Z6932,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z904,Z4180,Z904,Z904⟩,⟨(R u27 Z1566 27),Z5115,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3205,(R (R Z7188 u10 10) u74 74),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z186,Z3432,Z7384,Z186⟩,⟨Z1107,Z4596,Z1107,Z1107⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5488,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2708 37),(R Z6627 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3645,Z7554,(R (R Z613 u74 74) u108 108)⟩,⟨Z1245,(R Z4796 u8 8),Z1245,Z1245⟩,⟨(R u44 Z2230 44),(R (R Z5757 u36 36) u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2889,Z6850,Z2889,Z2889⟩⟩,⟨⟨Z781,Z3880,Z7838,Z781⟩,⟨(R u91 Z1428 91),Z4918,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6016,Z2415,Z2415⟩,⟨Z3089,Z6957,Z3089,Z3089⟩⟩,⟨⟨Z932,(R Z4276 u36 36),Z932,Z932⟩,⟨Z1624,(R Z5174 u56 56),Z1624,Z1624⟩,⟨Z2571,Z6238,Z2571,Z2571⟩,⟨Z3262,(R (R Z7212 u10 10) u74 74),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3298,(R (R (R Z7268 u10 10) u74 74) u104 104),(R u65 Z21 65)⟩,⟨Z1000,Z4388,Z1000,Z1000⟩,⟨Z1650,(R Z5264 u56 56),Z1650,Z1650⟩,⟨Z2626,Z6335,Z2626,Z2626⟩⟩,⟨⟨(R Z297 u69 69),Z3515,Z7428,(R Z297 u69 69)⟩,⟨Z1137,(R Z4680 u56 56),Z1137,Z1137⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5550 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2778 u38 38),Z6725,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z671,Z3746,Z7673,Z671⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z4858 u8 8),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u101 Z2322 101),(R Z5787 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2934 121),Z6878,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z814,(R Z4032 u8 8),Z814,Z814⟩,⟨(R u94 Z1532 94),Z4997,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u44 Z2440 44),(R Z6072 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3150 121),(R Z7014 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3314,(R (R Z7290 u10 10) u74 74),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1022,Z4472,Z1022,Z1022⟩,⟨Z1799,Z5372,Z1799,Z1799⟩,⟨(R (R Z2670 u36 36) u56 56),Z6398,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z406,Z3566,Z7478,Z406⟩,⟨Z1183,(R Z4744 u8 8),Z1183,Z1183⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5675,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2801,(R (R Z6762 u10 10) u74 74),Z2801,Z2801⟩⟩,⟨⟨(R Z719 u74 74),Z3811,Z7785,(R Z719 u74 74)⟩,⟨(R u91 Z1383 91),(R Z4876 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z5852,Z2356,Z2356⟩,⟨(R u57 Z2951 57),(R (R Z6915 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z830,(R Z4108 u56 56),Z830,Z830⟩,⟨(R u94 Z1548 94),Z5040,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2464,(R (R Z6170 u10 10) u74 74),Z2464,Z2464⟩,⟨(R u94 Z3193 94),Z7036,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,Z7339,(R u65 Z130 65)⟩,⟨Z1040,Z4548,Z1040,Z1040⟩,⟨(R u37 Z1885 37),Z5417,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2690,Z6598,Z2690,Z2690⟩⟩,⟨⟨(R u91 Z554 91),Z3615,Z7534,(R u91 Z554 91)⟩,⟨Z1231,(R Z4777 u8 8),Z1231,Z1231⟩,⟨Z2209,Z5736,Z2209,Z2209⟩,⟨Z2840,Z6794,Z2840,Z2840⟩⟩,⟨⟨Z760,Z3858,(R Z7810 u104 104),Z760⟩,⟨(R u27 Z1400 27),(R Z4901 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2386,Z5969,Z2386,Z2386⟩,⟨Z2998,Z6941,Z2998,Z2998⟩⟩,⟨⟨Z908,Z4212,Z908,Z908⟩,⟨(R u91 Z1580 91),Z5122,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R Z6209 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3233,(R (R Z7196 u10 10) u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z190,Z3443,Z7390,Z190⟩,⟨(R (R Z1117 u21 21) u30 30),Z4612,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5496,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u101 Z2732 101),Z6662,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3661,Z7558,(R (R Z617 u74 74) u108 108)⟩,⟨Z1249,(R (R Z4809 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u44 Z2239 44),(R Z5763 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2896,Z6855,Z2896,Z2896⟩⟩,⟨⟨Z790,Z3886,Z7845,Z790⟩,⟨Z1447,Z4924,Z1447,Z1447⟩,⟨Z2421,(R (R Z6033 u10 10) u74 74),Z2421,Z2421⟩,⟨(R Z3101 u108 108),Z6976,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z936,(R Z4300 u56 56),Z936,Z936⟩,⟨(R Z1629 u30 30),Z5180,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2582,Z6270,Z2582,Z2582⟩,⟨Z3267,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3302,(R (R Z7278 u10 10) u74 74),(R u65 Z26 65)⟩,⟨Z1005,(R Z4408 u56 56),Z1005,Z1005⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5285,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,Z6347,Z2639,Z2639⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3531,Z7432,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u94 Z1141 94),(R Z4696 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5589,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2783,Z6729,Z2783,Z2783⟩⟩,⟨⟨Z686,Z3756,Z7678,Z686⟩,⟨(R Z1357 u74 74),(R (R Z4862 u8 8) u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2333,(R Z5798 u56 56),Z2333,Z2333⟩,⟨(R u121 Z2939 121),Z6882,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z818,(R Z4048 u8 8),Z818,Z818⟩,⟨(R u94 Z1536 94),(R Z5014 u36 36),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2444,Z6080,Z2444,Z2444⟩,⟨Z3170,Z7024,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3319,Z7308,(R (R Z87 u74 74) u98 98)⟩,⟨Z1028,Z4496,Z1028,Z1028⟩,⟨Z1814,(R Z5377 u36 36),Z1814,Z1814⟩,⟨Z2676,Z6476,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z450 65),Z3572,Z7482,(R u65 Z450 65)⟩,⟨Z1201,(R Z4757 u8 8),Z1201,Z1201⟩,⟨(R u34 Z2134 34),Z5690,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2805,Z6773,Z2805,Z2805⟩⟩,⟨⟨(R u7 Z729 7),Z3818,Z7789,(R u7 Z729 7)⟩,⟨(R u91 Z1388 91),(R Z4884 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2366,(R Z5869 u56 56),Z2366,Z2366⟩,⟨(R u57 Z2955 57),Z6923,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4124,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1552 94),Z5066,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6178 u10 10) u74 74),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u94 Z3197 94),(R (R Z7179 u10 10) u74 74),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨Z172,Z3378,Z7369,Z172⟩,⟨(R u85 Z1072 85),(R Z4564 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1891 101),Z5461,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2695,(R Z6610 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z560,Z3632,(R Z7540 u104 104),Z560⟩,⟨Z1235,(R Z4782 u8 8),Z1235,Z1235⟩,⟨(R Z2219 u108 108),(R Z5748 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2853,Z6803,Z2853,Z2853⟩⟩,⟨⟨(R Z772 u71 71),Z3862,(R Z7815 u104 104),(R Z772 u71 71)⟩,⟨(R u27 Z1404 27),Z4905,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2395,(R Z5998 u104 104),Z2395,Z2395⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6945,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z918,Z4232,Z918,Z918⟩,⟨(R u91 Z1590 91),(R Z5156 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u34 Z2553 34),(R (R Z6221 u10 10) u74 74),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3245,(R (R Z7200 u10 10) u74 74),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z247,Z3460,Z7395,Z247⟩,⟨(R u85 Z1125 85),Z4628,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1961 37),Z5506,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2740 101),Z6695,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z639 u5 5),Z3668,Z7563,(R Z639 u5 5)⟩,⟨Z1253,(R (R Z4822 u8 8) u56 56),Z1253,Z1253⟩,⟨(R u37 Z2278 37),(R Z5771 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2906 u104 104),(R Z6860 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z802 u8 8),(R Z3984 u8 8),Z7849,(R Z802 u8 8)⟩,⟨(R u94 Z1476 94),Z4934,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2428,Z6040,Z2428,Z2428⟩,⟨(R u57 Z3106 57),Z6980,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4320,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u94 Z1634 94),(R Z5204 u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2590 u98 98),Z6283,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3274,(R (R Z7235 u10 10) u74 74),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3289 u56 56),(R (R Z7260 u10 10) u74 74),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4352,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u94 Z1643 94),Z5239,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2600,(R Z6317 u104 104),Z2600,Z2600⟩⟩,⟨⟨Z284,Z3475,Z7406,Z284⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4652,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1972 37),Z5525,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,(R (R Z6714 u10 10) u74 74),Z2758,Z2758⟩⟩,⟨⟨Z647,Z3692,Z7654,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4846 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),(R Z5776 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2915 57),Z6871,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z807,(R Z4004 u8 8),Z807,Z807⟩,⟨(R u85 Z1487 85),Z4979,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2433,Z6047,Z2433,Z2433⟩,⟨(R u121 Z3132 121),Z7006,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3307,(R (R Z7283 u10 10) u74 74),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,Z4436,Z1013,Z1013⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5321,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2646,(R Z6370 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z393,Z3543,(R Z7462 u104 104),Z393⟩,⟨(R u7 Z1167 7),(R Z4720 u56 56),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u121 Z2093 121),(R Z5616 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2793,(R (R Z6752 u10 10) u74 74),Z2793,Z2793⟩⟩,⟨⟨(R u94 Z705 94),Z3784,(R Z7772 u104 104),(R u94 Z705 94)⟩,⟨(R u27 Z1376 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2342,(R Z5839 u56 56),Z2342,Z2342⟩,⟨(R u121 Z2944 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z823,Z4076,Z823,Z823⟩,⟨(R u94 Z1541 94),Z5022,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2449,Z6087,Z2449,Z2449⟩,⟨(R Z3181 u30 30),Z7029,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3337,Z7317,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1033,Z4520,Z1033,Z1033⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5399 u56 56),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2682,(R Z6572 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z522 27),Z3589,Z7488,(R u27 Z522 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4765 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z5713 u36 36) u56 56),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2827 u56 56),Z6779,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u7 Z742 7),Z3830,(R Z7803 u104 104),(R u7 Z742 7)⟩,⟨(R u91 Z1393 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,Z5954,Z2376,Z2376⟩,⟨(R u121 Z2976 121),Z6929,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z896,Z4160,Z896,Z896⟩,⟨(R u27 Z1560 27),Z5107,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R (R Z6197 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u94 Z3202 94),(R (R Z7185 u10 10) u74 74),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨Z183,Z3388,(R Z7375 u104 104),Z183⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4584 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z5472 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,(R Z6624 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z586 u10 10),Z3641,(R Z7545 u104 104),(R Z586 u10 10)⟩,⟨Z1242,(R Z4793 u8 8),Z1242,Z1242⟩,⟨(R u44 Z2226 44),(R Z5754 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2858,Z6825,Z2858,Z2858⟩⟩,⟨⟨Z777,Z3875,Z7835,Z777⟩,⟨(R u91 Z1425 91),Z4913,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,Z6008,Z2406,Z2406⟩,⟨Z3052,Z6954,Z3052,Z3052⟩⟩,⟨⟨Z929,Z4260,Z929,Z929⟩,⟨(R u91 Z1598 91),Z5169,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2560 34),(R (R Z6226 u10 10) u74 74),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3258,(R (R Z7209 u10 10) u74 74),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3294,(R (R Z7264 u10 10) u74 74),(R u1 Z15 1)⟩,⟨Z992,Z4372,Z992,Z992⟩,⟨(R u94 Z1647 94),Z5251,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2618,Z6327,Z2618,Z2618⟩⟩,⟨⟨(R Z294 u69 69),Z3509,Z7410,(R Z294 u69 69)⟩,⟨Z1134,Z4668,Z1134,Z1134⟩,⟨(R u101 Z1996 101),(R Z5544 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6719,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3735,(R Z7662 u104 104),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4855 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),(R Z5782 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2931 121),Z6875,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z811,(R Z4020 u8 8),Z811,Z811⟩,⟨(R u94 Z1529 94),Z4993,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2437,Z6067,Z2437,Z2437⟩,⟨(R u121 Z3142 121),(R Z7011 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3311,(R (R Z7287 u10 10) u74 74),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1018,Z4460,Z1018,Z1018⟩,⟨(R (R Z1787 u33 33) u36 36),Z5358,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2656,Z6381,Z2656,Z2656⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3551,Z7475,(R (R Z403 u71 71) u104 104)⟩,⟨(R u85 Z1176 85),(R Z4734 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2109 121),Z5650,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2797,(R (R Z6759 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z712,Z3792,Z7782,Z712⟩,⟨(R u91 Z1380 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),(R Z5849 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z6912 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z827,Z4092,Z827,Z827⟩,⟨(R u94 Z1545 94),Z5034,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u44 Z2453 44),Z6098,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3186,Z7033,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R Z7335 u104 104),(R u65 Z117 65)⟩,⟨Z1037,Z4536,Z1037,Z1037⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5412 u56 56),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2687,Z6584,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z546 91),Z3596,Z7510,(R u91 Z546 91)⟩,⟨Z1228,(R (R Z4774 u8 8) u36 36),Z1228,Z1228⟩,⟨(R u44 Z2175 44),Z5732,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2834,Z6790,Z2834,Z2834⟩⟩,⟨⟨Z753,Z3839,(R Z7807 u104 104),Z753⟩,⟨(R u27 Z1397 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R (R Z5962 u10 10) u74 74),Z2380,Z2380⟩,⟨(R u121 Z2980 121),Z6934,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z905,Z4184,Z905,Z905⟩,⟨(R u27 Z1570 27),Z5119,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,(R (R Z7190 u10 10) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z187,Z3433,Z7387,Z187⟩,⟨Z1108,Z4600,Z1108,Z1108⟩,⟨(R u101 Z1939 101),(R Z5490 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2712 37),(R Z6628 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3647,Z7555,(R (R Z614 u74 74) u108 108)⟩,⟨Z1246,(R (R Z4803 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u44 Z2233 44),(R Z5758 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2890,Z6851,Z2890,Z2890⟩⟩,⟨⟨Z783,Z3881,Z7840,Z783⟩,⟨(R u91 Z1429 91),Z4919,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2416,Z6020,Z2416,Z2416⟩,⟨Z3096,Z6958,Z3096,Z3096⟩⟩,⟨⟨Z933,Z4280,Z933,Z933⟩,⟨Z1626,Z5175,Z1626,Z1626⟩,⟨Z2574,Z6260,Z2574,Z2574⟩,⟨Z3263,(R (R Z7213 u10 10) u74 74),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3299,(R (R (R Z7269 u10 10) u74 74) u104 104),(R u65 Z22 65)⟩,⟨Z1001,Z4396,Z1001,Z1001⟩,⟨Z1651,(R Z5270 u36 36),Z1651,Z1651⟩,⟨Z2627,Z6342,Z2627,Z2627⟩⟩,⟨⟨(R Z298 u69 69),Z3527,Z7429,(R Z298 u69 69)⟩,⟨(R u94 Z1138 94),Z4684,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5568 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6726,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z673,Z3749,Z7674,Z673⟩,⟨(R Z1331 u10 10),(R (R Z4859 u8 8) u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2325,(R Z5788 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2936 121),Z6879,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z815,(R (R Z4036 u8 8) u56 56),Z815,Z815⟩,⟨(R u94 Z1533 94),Z4999,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u44 Z2441 44),Z6077,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3155,(R Z7015 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3315,(R (R Z7291 u10 10) u74 74),(R u65 Z62 65)⟩,⟨Z1025,(R Z4476 u36 36),Z1025,Z1025⟩,⟨Z1811,(R Z5373 u36 36),Z1811,Z1811⟩,⟨(R (R Z2673 u36 36) u56 56),Z6400,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3568,Z7479,(R Z429 u10 10)⟩,⟨(R u85 Z1187 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u34 Z2122 34),Z5680,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2802,(R (R Z6763 u10 10) u74 74),Z2802,Z2802⟩⟩,⟨⟨Z724,Z3813,Z7786,Z724⟩,⟨(R u91 Z1384 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,(R Z5853 u56 56),Z2361,Z2361⟩,⟨(R u57 Z2952 57),(R (R Z6916 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4112,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1549 94),Z5049,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2465,(R (R Z6174 u10 10) u74 74),Z2465,Z2465⟩,⟨(R u94 Z3194 94),(R (R Z7173 u10 10) u74 74),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨Z141,Z3373,Z7341,Z141⟩,⟨Z1041,Z4552,Z1041,Z1041⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5427 u56 56),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2691,Z6600,Z2691,Z2691⟩⟩,⟨⟨(R u91 Z555 91),Z3616,Z7535,(R u91 Z555 91)⟩,⟨Z1232,(R Z4778 u8 8),Z1232,Z1232⟩,⟨Z2211,Z5737,Z2211,Z2211⟩,⟨Z2841,(R Z6798 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z763,Z3859,(R Z7811 u104 104),Z763⟩,⟨(R u27 Z1401 27),(R Z4902 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z5974,Z2388,Z2388⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6942,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z909,(R Z4216 u36 36),Z909,Z909⟩,⟨(R u91 Z1584 91),Z5124,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 Z2544 34),(R (R Z6210 u10 10) u74 74),(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3234,(R (R Z7197 u10 10) u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z191,Z3454,Z7391,Z191⟩,⟨(R u85 Z1122 85),Z4616,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1958,(R Z5503 u56 56),Z1958,Z1958⟩,⟨(R u101 Z2734 101),Z6663,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z618,Z3663,Z7559,Z618⟩,⟨Z1250,(R Z4810 u8 8),Z1250,Z1250⟩,⟨(R u44 Z2242 44),(R Z5765 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2898,(R Z6857 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z793,Z3891,Z7846,Z793⟩,⟨(R (R Z1469 u21 21) u30 30),Z4925,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2424,(R (R Z6034 u10 10) u74 74),Z2424,Z2424⟩,⟨(R Z3102 u108 108),Z6977,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u27 Z941 27),Z4304,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1630 u30 30),Z5184,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2585,Z6276,Z2585,Z2585⟩,⟨Z3268,(R (R Z7232 u10 10) u74 74),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3303,(R (R Z7279 u10 10) u74 74),(R u65 Z27 65)⟩,⟨Z1006,Z4412,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5290,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2641,Z6348,Z2641,Z2641⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3536,Z7455,(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5591,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2784,Z6730,Z2784,Z2784⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z3757,Z7680,(R (R Z694 u10 10) u30 30)⟩,⟨(R u27 Z1363 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2335,Z5799,Z2335,Z2335⟩,⟨(R u121 Z2940 121),Z6883,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z819,Z4052,Z819,Z819⟩,⟨(R u94 Z1537 94),(R (R Z5017 u36 36) u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2445,Z6081,Z2445,Z2445⟩,⟨Z3172,Z7025,Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z88,Z3321,Z7311,Z88⟩,⟨Z1029,(R Z4500 u56 56),Z1029,Z1029⟩,⟨Z1815,(R (R Z5378 u36 36) u56 56),Z1815,Z1815⟩,⟨Z2678,Z6478,Z2678,Z2678⟩⟩,⟨⟨(R Z455 u74 74),Z3574,Z7483,(R Z455 u74 74)⟩,⟨Z1202,(R Z4759 u8 8),Z1202,Z1202⟩,⟨(R (R Z2164 u98 98) u108 108),Z5691,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2806,Z6774,Z2806,Z2806⟩⟩,⟨⟨(R u7 Z732 7),Z3820,Z7790,(R u7 Z732 7)⟩,⟨(R u91 Z1389 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z5870 u56 56),Z2367,Z2367⟩,⟨(R u57 Z2956 57),(R Z6924 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4140,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1553,Z5070,Z1553,Z1553⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6180 u10 10) u74 74),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3198,(R (R (R Z7180 u10 10) u74 74) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z176,Z3380,(R Z7371 u104 104),Z176⟩,⟨(R u85 Z1073 85),(R Z4568 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1892 101),Z5462,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2696,(R Z6612 u104 104),Z2696,Z2696⟩⟩,⟨⟨Z565,Z3633,(R Z7541 u104 104),Z565⟩,⟨Z1236,(R Z4783 u8 8),Z1236,Z1236⟩,⟨(R Z2220 u108 108),(R Z5749 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2854,Z6805,Z2854,Z2854⟩⟩,⟨⟨Z773,Z3864,(R Z7816 u104 104),Z773⟩,⟨(R u91 Z1421 91),Z4907,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,(R Z5999 u104 104),Z2398,Z2398⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6947,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z922,(R Z4240 u56 56),Z922,Z922⟩,⟨(R u91 Z1591 91),Z5158,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2554,(R (R Z6222 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3246,(R (R Z7201 u10 10) u74 74),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3463,Z7396,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4636 u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5507,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6698,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z640 u5 5),Z3670,Z7564,(R Z640 u5 5)⟩,⟨Z1254,(R (R Z4828 u8 8) u36 36),Z1254,Z1254⟩,⟨(R u37 Z2285 37),(R Z5772 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2908 u104 104),(R Z6861 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z803 u8 8),(R Z3988 u8 8),Z7850,(R Z803 u8 8)⟩,⟨(R u94 Z1477 94),Z4935,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2429,Z6041,Z2429,Z2429⟩,⟨(R u57 Z3111 57),(R Z7001 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z967 91),(R Z4332 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u94 Z1635 94),(R Z5218 u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2591 u98 98),Z6286,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3276,(R (R Z7236 u10 10) u74 74),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3291,(R (R Z7261 u10 10) u74 74),(R u1 Z6 1)⟩,⟨Z985,(R Z4356 u56 56),Z985,Z985⟩,⟨(R u94 Z1644 94),Z5240,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2604,(R Z6318 u104 104),Z2604,Z2604⟩⟩,⟨⟨Z285,Z3489,Z7407,Z285⟩,⟨(R u85 Z1131 85),Z4656,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5526,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2760,Z6715,Z2760,Z2760⟩⟩,⟨⟨Z650,Z3694,Z7655,Z650⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4847 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),(R Z5778 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2923 57),Z6872,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z808,(R Z4008 u8 8),Z808,Z808⟩,⟨(R u85 Z1493 85),Z4988,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,⟨(R u121 Z3136 121),Z7007,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z35,Z3308,(R (R Z7284 u10 10) u74 74),Z35⟩,⟨Z1014,Z4444,Z1014,Z1014⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5328,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2647,(R Z6371 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z396,Z3545,(R Z7463 u104 104),Z396⟩,⟨(R u7 Z1168 7),Z4724,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u121 Z2100 121),(R Z5634 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2794,(R (R Z6755 u10 10) u74 74),Z2794,Z2794⟩⟩,⟨⟨Z706,Z3786,(R Z7773 u104 104),Z706⟩,⟨(R u27 Z1377 27),(R Z4868 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R Z5843 u56 56),Z2345,Z2345⟩,⟨(R u121 Z2945 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z824,Z4080,Z824,Z824⟩,⟨(R u94 Z1542 94),Z5026,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2450,Z6088,Z2450,Z2450⟩,⟨(R Z3182 u30 30),Z7030,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3339,Z7318,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z4524,Z1034,Z1034⟩,⟨(R (R Z1867 u98 98) u104 104),Z5401,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2684,Z6580,Z2684,Z2684⟩⟩,⟨⟨(R u27 Z531 27),Z3591,(R Z7504 u104 104),(R u27 Z531 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4766 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5714 u36 36),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2829 u56 56),Z6787,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u7 Z744 7),Z3833,(R Z7804 u104 104),(R u7 Z744 7)⟩,⟨Z1394,(R Z4891 u8 8),Z1394,Z1394⟩,⟨Z2377,Z5955,Z2377,Z2377⟩,⟨(R u121 Z2977 121),Z6930,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,⟨(R u27 Z1564 27),Z5108,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),(R (R Z6199 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u94 Z3203 94),(R (R Z7186 u10 10) u74 74),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z184,Z3390,(R Z7376 u104 104),Z184⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4588 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z5474,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),(R Z6625 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z596,Z3642,Z7552,Z596⟩,⟨Z1243,(R Z4794 u8 8),Z1243,Z1243⟩,⟨(R u44 Z2227 44),(R Z5755 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2886,Z6826,Z2886,Z2886⟩⟩,⟨⟨Z778,Z3877,Z7836,Z778⟩,⟨(R u91 Z1426 91),Z4914,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,Z6009,Z2411,Z2411⟩,⟨(R u44 Z3069 44),Z6955,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z930,Z4264,Z930,Z930⟩,⟨Z1606,Z5172,Z1606,Z1606⟩,⟨Z2563,(R (R Z6227 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3259,(R (R Z7210 u10 10) u74 74),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3295,(R (R (R Z7266 u10 10) u74 74) u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z995,Z4380,Z995,Z995⟩,⟨(R u94 Z1648 94),Z5253,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2621,Z6329,Z2621,Z2621⟩⟩,⟨⟨(R Z295 u69 69),Z3510,Z7425,(R Z295 u69 69)⟩,⟨(R u94 Z1135 94),Z4672,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1998 101),(R (R Z5547 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6722,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3742,(R Z7663 u104 104),(R Z669 u69 69)⟩,⟨Z1307,(R Z4856 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2317 101),(R (R Z5783 u36 36) u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2932 121),Z6876,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z812,(R Z4024 u8 8),Z812,Z812⟩,⟨(R u94 Z1530 94),Z4994,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2438,Z6068,Z2438,Z2438⟩,⟨(R u121 Z3143 121),(R Z7012 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3312,(R (R Z7288 u10 10) u74 74),(R u1 Z41 1)⟩,⟨Z1019,Z4464,Z1019,Z1019⟩,⟨(R (R Z1788 u33 33) u36 36),Z5366,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2662,Z6384,Z2662,Z2662⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3563,Z7476,(R (R Z404 u71 71) u104 104)⟩,⟨(R u85 Z1178 85),(R Z4736 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2112,(R Z5665 u36 36),Z2112,Z2112⟩,⟨Z2798,(R (R Z6760 u10 10) u74 74),Z2798,Z2798⟩⟩,⟨⟨(R u94 Z713 94),Z3799,Z7783,(R u94 Z713 94)⟩,⟨(R u91 Z1381 91),(R Z4873 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z5850,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z6913 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z828,Z4096,Z828,Z828⟩,⟨(R u94 Z1546 94),(R Z5038 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u44 Z2454 44),Z6100,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u94 Z3188 94),Z7034,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,Z7337,(R u65 Z118 65)⟩,⟨Z1038,(R Z4540 u56 56),Z1038,Z1038⟩,⟨(R u37 Z1879 37),(R Z5414 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2688,Z6586,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z548 91),Z3613,(R Z7531 u104 104),(R u91 Z548 91)⟩,⟨Z1229,(R Z4775 u8 8),Z1229,Z1229⟩,⟨(R u44 Z2179 44),(R Z5734 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2837,Z6791,Z2837,Z2837⟩⟩,⟨⟨Z754,Z3841,(R Z7808 u104 104),Z754⟩,⟨(R u27 Z1398 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R (R Z5964 u10 10) u74 74),Z2381,Z2381⟩,⟨(R u121 Z2981 121),(R Z6938 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z906,Z4188,Z906,Z906⟩,⟨(R u27 Z1571 27),Z5120,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R (R Z7193 u10 10) u74 74),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z188,Z3437,Z7388,Z188⟩,⟨Z1111,Z4604,Z1111,Z1111⟩,⟨(R u101 Z1940 101),Z5494,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),Z6653,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3649,Z7556,(R (R Z615 u74 74) u108 108)⟩,⟨Z1247,(R Z4804 u8 8),Z1247,Z1247⟩,⟨(R u44 Z2235 44),(R Z5760 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2892,Z6853,Z2892,Z2892⟩⟩,⟨⟨Z787,Z3882,Z7843,Z787⟩,⟨(R u91 Z1430 91),Z4921,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z6026,Z2418,Z2418⟩,⟨(R Z3099 u108 108),Z6973,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z934,Z4288,Z934,Z934⟩,⟨(R Z1627 u30 30),Z5176,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2578,(R Z6261 u104 104),Z2578,Z2578⟩,⟨Z3264,(R (R Z7214 u10 10) u74 74),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3300,(R (R (R Z7270 u10 10) u74 74) u104 104),(R u65 Z23 65)⟩,⟨Z1002,Z4400,Z1002,Z1002⟩,⟨Z1652,(R (R Z5273 u36 36) u56 56),Z1652,Z1652⟩,⟨Z2630,Z6343,Z2630,Z2630⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3528,Z7430,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u94 Z1139 94),Z4688,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5569,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2780,Z6727,Z2780,Z2780⟩⟩,⟨⟨Z675,Z3750,Z7675,Z675⟩,⟨(R u94 Z1344 94),(R (R Z4860 u8 8) u36 36),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2329,Z5789,Z2329,Z2329⟩,⟨(R u121 Z2937 121),Z6880,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z816,(R Z4040 u8 8),Z816,Z816⟩,⟨(R u94 Z1534 94),Z5000,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u44 Z2442 44),Z6078,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3158,Z7022,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3316,(R (R Z7292 u10 10) u74 74),(R u65 Z64 65)⟩,⟨Z1026,Z4484,Z1026,Z1026⟩,⟨Z1812,(R Z5375 u36 36),Z1812,Z1812⟩,⟨Z2674,Z6458,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z443 65),Z3569,Z7480,(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),(R Z4751 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5684,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2803,Z6765,Z2803,Z2803⟩⟩,⟨⟨(R u7 Z726 7),Z3816,Z7787,(R u7 Z726 7)⟩,⟨(R u91 Z1385 91),(R Z4880 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,(R Z5857 u56 56),Z2362,Z2362⟩,⟨(R u57 Z2953 57),Z6918,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4116,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1550 94),Z5060,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2471,(R (R Z6176 u10 10) u74 74),Z2471,Z2471⟩,⟨Z3195,(R (R Z7174 u10 10) u74 74),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3375,(R Z7362 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),(R Z4556 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1889 101),Z5455,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2692,(R Z6606 u104 104),Z2692,Z2692⟩⟩,⟨⟨(R u91 Z557 91),Z3619,Z7536,(R u91 Z557 91)⟩,⟨Z1233,(R (R Z4780 u8 8) u56 56),Z1233,Z1233⟩,⟨Z2214,(R Z5739 u56 56),Z2214,Z2214⟩,⟨Z2842,Z6800,Z2842,Z2842⟩⟩,⟨⟨Z766,Z3860,(R Z7812 u104 104),Z766⟩,⟨(R u27 Z1402 27),(R Z4903 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z5982,Z2389,Z2389⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6943,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z911,Z4220,Z911,Z911⟩,⟨(R u91 Z1585 91),Z5135,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u34 Z2547 34),(R (R Z6211 u10 10) u74 74),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3239,(R (R Z7198 u10 10) u74 74),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z192,Z3455,Z7392,Z192⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4620,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1959 37),(R Z5504 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6671,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z621,Z3665,Z7560,Z621⟩,⟨Z1251,(R (R Z4816 u8 8) u36 36),Z1251,Z1251⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5767 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2900,(R Z6858 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z796,(R Z3976 u8 8),Z7847,Z796⟩,⟨(R Z1470 u30 30),Z4930,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,(R (R Z6036 u10 10) u74 74),Z2425,Z2425⟩,⟨(R Z3103 u108 108),Z6978,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z945 27),Z4308,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1631,Z5191,Z1631,Z1631⟩,⟨(R Z2588 u98 98),Z6281,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3270,(R (R Z7233 u10 10) u74 74),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3304,(R (R Z7280 u10 10) u74 74),(R u65 Z31 65)⟩,⟨Z1008,Z4416,Z1008,Z1008⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5293,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2642,Z6366,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3538,Z7458,(R u7 (R Z326 u5 5) 7)⟩,⟨(R u7 Z1154 7),Z4704,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u57 Z2067 57),Z5593,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2790,(R (R Z6748 u10 10) u74 74),Z2790,Z2790⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z3763,Z7682,(R (R Z697 u10 10) u30 30)⟩,⟨(R u27 Z1366 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2336,(R Z5819 u56 56),Z2336,Z2336⟩,⟨(R u121 Z2941 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z820,Z4056,Z820,Z820⟩,⟨(R u94 Z1538 94),(R Z5018 u36 36),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u44 Z2446 44),Z6082,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3175,Z7026,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3322,(R Z7312 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,Z4504,Z1030,Z1030⟩,⟨Z1817,(R Z5379 u36 36),Z1817,Z1817⟩,⟨Z2679,(R Z6569 u104 104),Z2679,Z2679⟩⟩,⟨⟨Z512,Z3575,Z7484,Z512⟩,⟨Z1203,(R Z4761 u8 8),Z1203,Z1203⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5699,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2817,Z6776,Z2817,Z2817⟩⟩,⟨⟨(R u7 Z733 7),Z3823,Z7791,(R u7 Z733 7)⟩,⟨(R u91 Z1390 91),(R Z4886 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z5871 u56 56),Z2368,Z2368⟩,⟨(R u121 Z2973 121),Z6926,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,⟨(R u27 Z1554 27),Z5075,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),(R (R Z6185 u10 10) u74 74),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u94 Z3199 94),(R (R Z7182 u10 10) u74 74),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z180,Z3382,(R Z7372 u104 104),Z180⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4572 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z5463,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2697,(R Z6614 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u44 Z574 44),Z3635,(R Z7542 u104 104),(R u44 Z574 44)⟩,⟨Z1237,(R Z4784 u8 8),Z1237,Z1237⟩,⟨(R Z2221 u108 108),Z5750,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2855,Z6820,Z2855,Z2855⟩⟩,⟨⟨(R Z774 u71 71),Z3866,(R Z7817 u104 104),(R Z774 u71 71)⟩,⟨(R u91 Z1422 91),Z4908,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z6000 u104 104),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6950,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z924,Z4244,Z924,Z924⟩,⟨(R u91 Z1592 91),Z5162,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2555 34),(R (R Z6223 u10 10) u74 74),(R u34 Z2555 34),(R u34 Z2555 34)⟩,⟨Z3247,(R (R Z7203 u10 10) u74 74),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3465,Z7399,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1127 85),Z4640,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1969 37),Z5508,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6700,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z642 u5 5),Z3689,Z7565,(R Z642 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4839 u8 8) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z5773 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2909 u104 104),(R Z6862 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z804,(R Z3992 u8 8),Z7852,Z804⟩,⟨(R u94 (R u85 Z1481 85) 94),Z4940,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2430,Z6042,Z2430,Z2430⟩,⟨(R u57 Z3112 57),Z7003,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4336,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z5227,Z1640,Z1640⟩,⟨(R Z2592 u98 98),Z6293,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3277,(R (R Z7237 u10 10) u74 74),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3292,(R (R Z7262 u10 10) u74 74),(R u1 Z9 1)⟩,⟨Z989,Z4360,Z989,Z989⟩,⟨(R u94 Z1645 94),Z5244,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2615,(R Z6319 u104 104),Z2615,Z2615⟩⟩,⟨⟨Z287,Z3495,Z7408,Z287⟩,⟨(R u94 Z1132 94),(R Z4660 u56 56),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5527,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2762,Z6716,Z2762,Z2762⟩⟩,⟨⟨(R Z665 u69 69),Z3696,Z7656,(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4849 u8 8) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z5779 u36 36) u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2925 57),Z6873,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z809,(R (R Z4012 u8 8) u36 36),Z809,Z809⟩,⟨(R u94 Z1527 94),Z4989,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨(R u121 Z3137 121),Z7008,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3309,(R (R Z7285 u10 10) u74 74),(R u1 Z36 1)⟩,⟨Z1015,Z4448,Z1015,Z1015⟩,⟨Z1765,Z5340,Z1765,Z1765⟩,⟨Z2649,(R Z6372 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3546,(R Z7466 u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R Z1170 u21 21),Z4728,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2102 121),Z5636,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2795,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u94 Z707 94),Z3787,(R Z7774 u104 104),(R u94 Z707 94)⟩,⟨(R u91 Z1378 91),(R Z4869 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R Z5847 u56 56),Z2348,Z2348⟩,⟨Z2946,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z825,(R Z4084 u36 36),Z825,Z825⟩,⟨(R u94 Z1543 94),Z5029,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2451,Z6094,Z2451,Z2451⟩,⟨(R Z3183 u30 30),Z7031,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,Z7319,(R u1 Z103 1)⟩,⟨Z1035,Z4528,Z1035,Z1035⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5404 u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2685,Z6581,Z2685,Z2685⟩⟩,⟨⟨(R u91 Z541 91),Z3593,Z7506,(R u91 Z541 91)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4767 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,(R Z5715 u36 36),Z2170,Z2170⟩,⟨(R Z2830 u56 56),Z6788,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z747,Z3835,(R Z7805 u104 104),Z747⟩,⟨(R u27 Z1395 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,Z5956,Z2378,Z2378⟩,⟨(R u121 Z2978 121),Z6931,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z901,(R Z4176 u56 56),Z901,Z901⟩,⟨(R u27 Z1565 27),Z5112,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R (R Z6200 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3204 94),(R (R Z7187 u10 10) u74 74),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z185,Z3403,Z7383,Z185⟩,⟨Z1095,Z4592,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5478,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2706 37),(R Z6626 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z608,Z3644,Z7553,Z608⟩,⟨Z1244,(R (R Z4795 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u44 Z2229 44),(R Z5756 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2887,(R Z6848 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z780,Z3879,Z7837,Z780⟩,⟨(R u91 Z1427 91),Z4916,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,Z6014,Z2414,Z2414⟩,⟨Z3074,Z6956,Z3074,Z3074⟩⟩,⟨⟨Z931,Z4272,Z931,Z931⟩,⟨Z1615,Z5173,Z1615,Z1615⟩,⟨Z2568,(R (R Z6232 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3260,(R (R Z7211 u10 10) u74 74),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3297,(R (R (R Z7267 u10 10) u74 74) u104 104),(R u65 Z19 65)⟩,⟨Z996,(R Z4384 u36 36),Z996,Z996⟩,⟨Z1649,Z5255,Z1649,Z1649⟩,⟨Z2623,Z6333,Z2623,Z2623⟩⟩,⟨⟨(R Z296 u69 69),Z3512,(R Z7426 u104 104),(R Z296 u69 69)⟩,⟨(R u94 Z1136 94),Z4676,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5548 u36 36),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6723 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3743,(R Z7664 u104 104),(R Z670 u69 69)⟩,⟨(R Z1329 u30 30),(R Z4857 u8 8),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2320 101),(R (R Z5785 u36 36) u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2933 121),Z6877,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z813,(R Z4028 u8 8),Z813,Z813⟩,⟨(R u94 Z1531 94),Z4995,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2439,(R Z6070 u104 104),Z2439,Z2439⟩,⟨(R u121 Z3144 121),(R Z7013 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3313,(R (R Z7289 u10 10) u74 74),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1021,Z4468,Z1021,Z1021⟩,⟨(R Z1791 u33 33),Z5370,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6395,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R Z405 u104 104),Z3564,Z7477,(R Z405 u104 104)⟩,⟨Z1181,(R (R Z4741 u8 8) u36 36),Z1181,Z1181⟩,⟨Z2117,(R Z5671 u36 36),Z2117,Z2117⟩,⟨Z2800,(R (R Z6761 u10 10) u74 74),Z2800,Z2800⟩⟩,⟨⟨(R u94 Z717 94),Z3810,Z7784,(R u94 Z717 94)⟩,⟨(R u91 Z1382 91),(R Z4874 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),Z5851,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z6914 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z829,Z4100,Z829,Z829⟩,⟨(R u94 Z1547 94),Z5039,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2455,(R (R Z6169 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3192,Z7035,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3359,Z7338,(R u65 Z129 65)⟩,⟨Z1039,Z4544,Z1039,Z1039⟩,⟨(R u37 Z1880 37),Z5415,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2689,Z6590,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z550 91),Z3614,Z7533,(R u91 Z550 91)⟩,⟨Z1230,(R Z4776 u8 8),Z1230,Z1230⟩,⟨Z2207,Z5735,Z2207,Z2207⟩,⟨Z2839,Z6792,Z2839,Z2839⟩⟩,⟨⟨Z757,Z3854,(R Z7809 u104 104),Z757⟩,⟨(R u27 Z1399 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z5965,Z2382,Z2382⟩,⟨(R u121 Z2982 121),Z6940,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z907,Z4204,Z907,Z907⟩,⟨(R u27 Z1572 27),Z5121,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2537,Z2537⟩,⟨Z3220,(R (R (R Z7194 u10 10) u74 74) u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z189,Z3441,Z7389,Z189⟩,⟨Z1114,(R Z4608 u56 56),Z1114,Z1114⟩,⟨(R u101 Z1941 101),(R Z5495 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2729 101),Z6654,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3651,Z7557,(R Z616 u108 108)⟩,⟨Z1248,(R Z4806 u8 8),Z1248,Z1248⟩,⟨(R u44 Z2236 44),(R Z5761 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2894,Z6854,Z2894,Z2894⟩⟩,⟨⟨Z789,Z3883,Z7844,Z789⟩,⟨Z1446,Z4923,Z1446,Z1446⟩,⟨Z2420,Z6028,Z2420,Z2420⟩,⟨Z3100,(R Z6974 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z935,Z4292,Z935,Z935⟩,⟨(R Z1628 u30 30),Z5177,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2580,(R Z6262 u104 104),Z2580,Z2580⟩,⟨Z3265,(R (R Z7229 u10 10) u74 74),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3301,(R (R (R Z7271 u10 10) u74 74) u104 104),(R u65 Z25 65)⟩,⟨Z1003,Z4404,Z1003,Z1003⟩,⟨Z1657,(R Z5276 u36 36),Z1657,Z1657⟩,⟨Z2632,Z6345,Z2632,Z2632⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3530,Z7431,(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5583 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2781,Z6728,Z2781,Z2781⟩⟩,⟨⟨Z680,Z3754,Z7676,Z680⟩,⟨(R u94 Z1351 94),(R (R Z4861 u8 8) u36 36),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2332,Z5793,Z2332,Z2332⟩,⟨(R u121 Z2938 121),Z6881,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z817,(R Z4044 u8 8),Z817,Z817⟩,⟨(R u94 Z1535 94),(R Z5013 u36 36),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2443,Z6079,Z2443,Z2443⟩,⟨Z3160,Z7023,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,Z7303,(R u65 Z67 65)⟩,⟨Z1027,Z4488,Z1027,Z1027⟩,⟨Z1813,(R Z5376 u36 36),Z1813,Z1813⟩,⟨Z2675,(R Z6462 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z447 65),Z3570,Z7481,(R u65 Z447 65)⟩,⟨(R Z1199 u71 71),(R Z4752 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z5688,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2804,(R Z6771 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z728,Z3817,Z7788,Z728⟩,⟨(R u91 Z1387 91),(R Z4882 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,(R Z5863 u56 56),Z2365,Z2365⟩,⟨(R u57 Z2954 57),Z6920,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4120,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1551 94),Z5065,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2477,(R (R Z6177 u10 10) u74 74),Z2477,Z2477⟩,⟨Z3196,(R (R Z7176 u10 10) u74 74),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3376,Z7365,(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1070 85),(R Z4560 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1890 101),(R Z5460 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2693,(R Z6608 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3620,Z7538,(R u91 Z558 91)⟩,⟨Z1234,(R Z4781 u8 8),Z1234,Z1234⟩,⟨(R Z2217 u108 108),(R Z5747 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩,⟨⟨(R Z771 u71 71),Z3861,(R Z7814 u104 104),(R Z771 u71 71)⟩,⟨(R u27 Z1403 27),Z4904,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z5997 u104 104),Z2392,Z2392⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6944,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z913,Z4228,Z913,Z913⟩,⟨(R u91 Z1586 91),(R Z5150 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2551 34),(R (R Z6217 u10 10) u74 74),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3240,(R (R Z7199 u10 10) u74 74),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z193,Z3456,Z7393,Z193⟩,⟨(R u85 Z1124 85),Z4624,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1960 37),(R Z5505 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2738 101),Z6688,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z622,Z3666,Z7562,Z622⟩,⟨Z1252,(R Z4819 u8 8),Z1252,Z1252⟩,⟨Z2276,(R (R Z5770 u36 36) u56 56),Z2276,Z2276⟩,⟨Z2903,(R Z6859 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z801 u8 8),(R Z3980 u8 8),Z7848,(R Z801 u8 8)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z4932,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2427,Z6038,Z2427,Z2427⟩,⟨Z3105,Z6979,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z954 27),Z4312,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1632 u30 30),Z5196,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2589,Z6282,Z2589,Z2589⟩,⟨Z3271,(R (R Z7234 u10 10) u74 74),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3305,(R (R Z7281 u10 10) u74 74),(R u65 Z32 65)⟩,⟨Z1011,Z4428,Z1011,Z1011⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5294 u56 56),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2644,Z6368,Z2644,Z2644⟩⟩,⟨⟨Z390,Z3539,Z7459,Z390⟩,⟨(R u7 Z1156 7),(R Z4712 u56 56),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u57 Z2070 57),Z5595,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2791,(R (R Z6749 u10 10) u74 74),Z2791,Z2791⟩⟩,⟨⟨(R u94 Z700 94),Z3776,(R Z7770 u104 104),(R u94 Z700 94)⟩,⟨(R u27 Z1373 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨Z2339,Z5820,Z2339,Z2339⟩,⟨(R u121 Z2942 121),(R (R Z6902 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z821,Z4060,Z821,Z821⟩,⟨(R u94 Z1539 94),(R Z5020 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u44 Z2447 44),Z6085,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3179,Z7027,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3326,Z7314,(R u1 Z92 1)⟩,⟨Z1031,Z4512,Z1031,Z1031⟩,⟨Z1854,(R Z5381 u36 36),Z1854,Z1854⟩,⟨Z2680,(R Z6570 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u27 Z515 27),Z3577,Z7485,(R u27 Z515 27)⟩,⟨Z1206,(R Z4762 u8 8),Z1206,Z1206⟩,⟨(R (R Z2166 u74 74) u108 108),Z5705,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2821,Z6777,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z738 7),Z3824,Z7793,(R u7 Z738 7)⟩,⟨(R u91 Z1391 91),(R Z4887 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,(R (R Z5886 u10 10) u74 74),Z2371,Z2371⟩,⟨(R u121 Z2974 121),Z6927,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z887,(R Z4152 u36 36),Z887,Z887⟩,⟨(R u27 Z1558 27),Z5081,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6186 u10 10) u74 74),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u94 Z3200 94),(R (R Z7183 u10 10) u74 74),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z181,Z3384,(R Z7373 u104 104),Z181⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4576 u36 36) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R Z5466 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2698,(R Z6620 u104 104),Z2698,Z2698⟩⟩,⟨⟨Z582,Z3637,(R Z7543 u104 104),Z582⟩,⟨Z1239,(R (R Z4789 u8 8) u36 36),Z1239,Z1239⟩,⟨Z2222,Z5751,Z2222,Z2222⟩,⟨Z2856,(R Z6821 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z775 u71 71),Z3868,Z7833,(R Z775 u71 71)⟩,⟨(R u91 Z1423 91),Z4909,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z6005,Z2403,Z2403⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6951 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z925,Z4252,Z925,Z925⟩,⟨(R u91 Z1596 91),Z5165,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2557 34),(R (R Z6224 u10 10) u74 74),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3251,(R (R Z7206 u10 10) u74 74),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3469,(R Z7403 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1128 85),Z4644,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1970 37),Z5509,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6702,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z643 u5 5),Z3690,Z7566,(R Z643 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4840 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2299,(R Z5774 u36 36),Z2299,Z2299⟩,⟨(R Z2910 u104 104),Z6869,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z805,(R Z3996 u8 8),Z805,Z805⟩,⟨(R u94 (R u85 Z1482 85) 94),Z4967,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2431,Z6045,Z2431,Z2431⟩,⟨(R u57 Z3117 57),Z7004,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z977 91),Z4340,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1641,Z5228,Z1641,Z1641⟩,⟨(R Z2593 u98 98),Z6295,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3280,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40808 ok40808)
