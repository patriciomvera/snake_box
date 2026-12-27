import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 963869286505037876) (lf 3020201997) (lf 3020201997)) (node (lf 14967087323) (lf 129754989428796) (lf 14967087323) (lf 14967087323)) (lf 2007251)) (node (node (lf 1155085) (lf 1080949681804935196) (lf 1155085) (lf 1155085)) (node (lf 4094124059) (lf 8855301932278463594524) (lf 4094124059) (lf 4094124059)) (lf 794719) (lf 114852675792886373586534460)) (node (node (lf 8043618172539944263818) (lf 1035935128356700206) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 9371810779537410097204) (lf 12953575583) (lf 12953575583)) (lf 1071983720075411622) (lf 141304358969585)) (node (node (lf 55528357437477) (lf 1008923977362178134) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731087) (lf 120955675049996) (lf 7449731087) (lf 7449731087)) (lf 1135039063399366828) (lf 3326251))) (node (node (node (lf 1204359) (lf 85772108652572) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 136352864862328) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861148) (lf 108864268189756) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980582645)) (node (node (lf 13892837519) (lf 109961767116830) (lf 13892837519) (lf 13892837519)) (node (lf 68723570860085) (lf 9298167905236374257692) (lf 68723570860085) (lf 68723570860085)) (lf 141302345474257) (lf 139104127525053)) (node (node (lf 6241361933) (lf 1135014320561684532) (lf 6241361933) (lf 6241361933)) (node (lf 1597507) (lf 9298167925027583557696) (lf 1597507) (lf 1597507)) (lf 136905372803303) (lf 9482770506747171700960)) (node (node (lf 99517413499013) (lf 1144037459983581280) (lf 99517413499013) (lf 99517413499013)) (node (lf 1513271053890756686) (lf 84671925010446) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140203907735783) (lf 3227975))) (node (node (node (lf 9463472261) (lf 116558434230356) (lf 9463472261) (lf 9463472261)) (node (lf 103366442524836) (lf 9297870667660967264284) (lf 103366442524836) (lf 103366442524836)) (node (lf 69825498701911) (lf 122060555403356) (lf 69825498701911) (lf 69825498701911)) (lf 140754200461544)) (node (node (lf 5704687645) (lf 878300894658461736) (lf 5704687645) (lf 5704687645)) (node (lf 106115557187741) (lf 9150620975343705309214) (lf 106115557187741) (lf 106115557187741)) (lf 59930430972003) (lf 140203773386943)) (node (node (lf 2080595991) (lf 1008913531800387648) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035271) (lf 9372063014101892137072) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052579048063144) (lf 3195149)) (node (node (lf 15503532199) (lf 1144046259834699888) (lf 15503532199) (lf 15503532199)) (node (lf 14430134419) (lf 122056126218266) (lf 14430134419) (lf 14430134419)) (lf 70926084202605) (lf 3277149))) (node (node (node (lf 13355901063) (lf 711654512359882780) (lf 13355901063) (lf 13355901063)) (node (lf 8120639541) (lf 8264916049926136627228) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 9445732879214366670928) (lf 122610245099679) (lf 122610245099679)) (lf 17114816699)) (node (node (lf 10268885128) (lf 878307491996762156) (lf 10268885128) (lf 10268885128)) (node (lf 139100905971869) (lf 9297969755648862617644) (lf 139100905971869) (lf 139100905971869)) (lf 1062977070778040484) (lf 70927023611969)) (node (node (lf 8191210140077751713934) (lf 126457260564582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1695883) (lf 108860778528776) (lf 1695883) (lf 1695883)) (lf 68727060930661) (lf 3195163)) (node (node (lf 128105521160357) (lf 756691609017712670) (lf 128105521160357) (lf 128105521160357)) (node (lf 122060220809414) (lf 8560289133987883630618) (lf 122060220809414) (lf 122060220809414)) (lf 141303419363537) (lf 3260781)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 7315234829) (lf 109963646271546) (lf 7315234829) (lf 7315234829)) (node (lf 14967070931) (lf 1802332) (lf 14967070931) (lf 14967070931)) (lf 137455329886418)) (node (node (lf 1206988891270258692) (lf 1134992877333479452) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 104466222637210) (lf 1008916278163537948) (lf 104466222637210) (lf 104466222637210)) (lf 6510321745) (lf 139105067180253)) (node (node (lf 237595) (lf 1135014320159031342) (lf 237595) (lf 237595)) (node (lf 17114325179) (lf 9150593965840568942644) (lf 17114325179) (lf 17114325179)) (lf 57731273498665) (lf 141304358904001)) (node (node (lf 88255274378863047984037892) (lf 1117010368419266646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448463) (lf 8117414146134136815628) (lf 14027448463) (lf 14027448463)) (lf 69826572574823) (lf 3473717))) (node (node (node (lf 1335435) (lf 92369178419240) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1117009266021957716) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053766869) (lf 140750105870396) (lf 139103053766869) (lf 139103053766869)) (lf 16980549861)) (node (node (lf 14026924169) (lf 1008893187278503966) (lf 14026924169) (lf 14026924169)) (node (lf 35738221977645) (lf 8855473069064303984668) (lf 35738221977645) (lf 35738221977645)) (lf 1153045214564942032) (lf 9445872513899808129212)) (node (node (lf 6241624093) (lf 1008913531397734458) (lf 6241624093) (lf 6241624093)) (node (lf 1859779) (lf 9372026958916594040896) (lf 1859779) (lf 1859779)) (lf 128108608430249) (lf 9482770504547611443392)) (node (node (lf 6641602578041397330052) (lf 1117018065000661092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16174948559) (lf 1163278) (lf 16174948559) (lf 16174948559)) (lf 140203773485287) (lf 3260747))) (node (node (node (lf 1006706695) (lf 123155503997024) (lf 1006706695) (lf 1006706695)) (node (lf 134153036538020) (lf 6862945485923151052828) (lf 134153036538020) (lf 134153036538020)) (node (lf 69825364418591) (lf 140752253354076) (lf 69825364418591) (lf 69825364418591)) (lf 140754200363192)) (node (node (lf 1243039680132431876) (lf 954870334661230632) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 139100906021045) (lf 8264979106917989695528) (lf 139100906021045) (lf 139100906021045)) (lf 13134604257418583777378) (lf 1153061708313116862)) (node (node (lf 6375596047) (lf 1080971125838446656) (lf 6375596047) (lf 6375596047)) (node (lf 127557309112518) (lf 78074452492296) (lf 127557309112518) (lf 127557309112518)) (lf 1925227) (lf 3326221)) (node (node (lf 15503581351) (lf 1144050657881211000) (lf 15503581351) (lf 15503581351)) (node (lf 7852499029) (lf 8117414153830718210074) (lf 7852499029) (lf 7852499029)) (lf 70926084202577) (lf 3318163))) (node (node (node (lf 1188972292462395396) (lf 878297595318222876) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194702) (lf 8707908158857985982556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2072701)) (node (node (lf 12349284488) (lf 1026927928967725100) (lf 12349284488) (lf 12349284488)) (node (lf 9298023808194401697948) (lf 9297996777246626889772) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1892455) (lf 70926889525345)) (node (node (lf 158333969612828) (lf 136352865214584) (lf 158333969612828) (lf 158333969612828)) (node (lf 1794187) (lf 9445669789237164769288) (lf 1794187) (lf 1794187)) (lf 13429734148749317144620) (lf 3277089)) (node (node (lf 1044936279962468516) (lf 109961767223326) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 999917328870719638) (lf 1343524) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303419314385) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 130304812884133) (lf 1135009370880311354) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846119067) (lf 1949806) (lf 16846119067) (lf 16846119067)) (lf 8121131093)) (node (node (lf 1171471) (lf 756691608145297438) (lf 1171471) (lf 1171471)) (node (lf 137451705688218) (lf 1135017067730141212) (lf 137451705688218) (lf 137451705688218)) (lf 8657838173) (lf 141304224719069)) (node (node (lf 1946378253) (lf 109964250480692) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (lf 66528037642341) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 1035951072684589152) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 120955675049996) (lf 16040845519) (lf 16040845519)) (lf 69826438291503) (lf 3522871))) (node (node (node (lf 1597603) (lf 107214061895726) (lf 1597603) (lf 1597603)) (node (lf 130853629116558) (lf 1035951069798908000) (lf 130853629116558) (lf 130853629116558)) (node (lf 139103322218653) (lf 129755660517446) (lf 139103322218653) (lf 139103322218653)) (lf 16443547829)) (node (node (lf 13959807116) (lf 1116979578335592478) (lf 13959807116) (lf 13959807116)) (node (lf 68723839311917) (lf 9372062967922403770396) (lf 68723839311917) (lf 68723839311917)) (lf 6778806307) (lf 14093889002893577404478)) (node (node (lf 121508719730829) (lf 1135009370007896122) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736546106338197510) (lf 1008922878186094676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835899593) (lf 3326211)) (node (node (lf 8412526040113556504708) (lf 1117019164512288870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16175079633) (lf 103363622961166) (lf 16175079633) (lf 16175079633)) (lf 140203773255855) (lf 3211601))) (node (node (node (lf 4764852231) (lf 131951597019248) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 8264898035527627112476) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424395685918) (lf 140752387571806) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8389615675)) (node (node (lf 10671562903) (lf 1035935127954047016) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138605) (lf 1026930677478359080) (lf 106115557138605) (lf 106115557138605)) (lf 13134604257418583777316) (lf 70927023841393)) (node (node (lf 122606218076303) (lf 1135014321366990912) (lf 122606218076303) (lf 122606218076303)) (node (lf 127557309112456) (lf 90169080578056) (lf 127557309112456) (lf 127557309112456)) (lf 16040960235) (lf 3260687)) (node (node (lf 57727112224777) (lf 810733705034629148) (lf 57727112224777) (lf 57727112224777)) (node (lf 16376307922) (lf 120956614574106) (lf 16376307922) (lf 16376307922)) (lf 70926084153425) (lf 3424613))) (node (node (node (lf 11342651529) (lf 878307490923020316) (lf 11342651529) (lf 11342651529)) (node (lf 12953526441) (lf 9150395794262824747036) (lf 12953526441) (lf 12953526441)) (lf 9371954918370892693662) (lf 70926889361469)) (node (node (lf 10404368998033204142098) (lf 1135001673426501676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 9371810775139363586092) (lf 4362592303) (lf 4362592303)) (lf 131407277777123) (lf 70926621089857)) (node (node (lf 158336117375004) (lf 963886881576763476) (lf 158336117375004) (lf 158336117375004)) (node (lf 6376005711) (lf 84671790792716) (lf 6376005711) (lf 6376005711)) (lf 139104396091621) (lf 3326245)) (node (node (lf 3959808045) (lf 837761899868667944) (lf 3959808045) (lf 3959808045)) (node (lf 8120967253) (lf 103365099356196) (lf 8120967253) (lf 8120967253)) (lf 1153054011731804368) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 129754989961380) (lf 116561655562324) (lf 129754989961380) (lf 129754989961380)) (node (lf 53332555767837) (lf 130856648556636) (lf 53332555767837) (lf 53332555767837)) (lf 8389566517)) (node (node (lf 1216014783430770703) (lf 878300893987373086) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (lf 8657838161) (lf 141304224522429)) (node (node (lf 237581) (lf 1026927929504596020) (lf 237581) (lf 237581)) (node (lf 1153027620231151800) (lf 9150593969139103825978) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132506789404901) (lf 141303956250849)) (node (node (lf 99517413531813) (lf 1117015862219309152) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513271053890756686) (lf 130851279847436) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 110621361578709332299202606) (lf 3440961))) (node (node (node (lf 2483101701) (lf 105563317952576) (lf 2483101701) (lf 2483101701)) (node (lf 4094074917) (lf 7822131141761518780444) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232520860) (lf 127557308317776) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034793)) (node (node (lf 10403111059) (lf 1144001176099864606) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810909) (lf 8265006123018195828766) (lf 68723570810909) (lf 68723570810909)) (lf 15504007331) (lf 141304358887647)) (node (node (lf 990895282651873420) (lf 109964250579008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7896134315035445444742) (lf 9298276029010826690656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136905372803241) (lf 3227913)) (node (node (lf 3154436131) (lf 1117024662070427760) (lf 3154436131) (lf 3154436131)) (node (lf 14430150867) (lf 129751902421006) (lf 14430150867) (lf 14430150867)) (lf 9372026984762365821102) (lf 3342673))) (node (node (node (lf 13355786375) (lf 138548666785916) (lf 13355786375) (lf 13355786375)) (node (lf 1368215) (lf 9150341751067296202780) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 140753461313646) (lf 123710025162911) (lf 123710025162911)) (lf 16980599003)) (node (node (lf 14429708439) (lf 1144021519011135528) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472877) (lf 6862999537914772619308) (lf 139101174472877) (lf 139101174472877)) (lf 130307766132901) (lf 70927023808609)) (node (node (lf 999886538786652302) (lf 117661167542358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1486246157188972610) (lf 122054918258696) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16846282987) (lf 3227925)) (node (node (lf 10920940896786378424328) (lf 954848893110747164) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6376054855) (lf 130852219371546) (lf 6376054855) (lf 6376054855)) (lf 141303419363565) (lf 3408231))) (node (node (node (lf 7379454317793297612932) (lf 1008892087766876188) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622825) (lf 8264979100320919928860) (lf 16711622825) (lf 16711622825)) (lf 53332690051153) (lf 114852675792889672658419772)) (node (node (lf 120409073885339) (lf 878307492130979886) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (lf 131407143297191) (lf 141304359002361)) (node (node (lf 15235080355) (lf 1080980471888609364) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 8781343810401557757964) (lf 7449731143) (lf 7449731143)) (lf 1135039063399416036) (lf 3162411)) (node (node (lf 1342130966965354530) (lf 1008900884732313644) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241869851) (lf 129753378816036) (lf 6241869851) (lf 6241869851)) (lf 1007715) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 7315234853) (lf 1008905282778824756) (lf 7315234853) (lf 7315234853)) (node (lf 14832853203) (lf 140750105870396) (lf 14832853203) (lf 14832853203)) (lf 2056419)) (node (node (lf 147336437276676) (lf 1080971123422527516) (lf 147336437276676) (lf 147336437276676)) (node (lf 11585104751533025091610) (lf 9150449837458353291292) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 70925010329681) (lf 141304224768237)) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114341567) (lf 1008916279774150708) (lf 17114341567) (lf 17114341567)) (lf 1908841) (lf 141304358969569)) (node (node (lf 55528894308389) (lf 1026938375871692886) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448519) (lf 129751768203276) (lf 14027448519) (lf 14027448519)) (lf 1957999) (lf 3440943))) (node (node (node (lf 1335431) (lf 107212853936156) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 138551888117884) (lf 7449600047) (lf 7449600047)) (node (lf 12839492374438441811996) (lf 120958896275516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16712114405)) (node (node (lf 7600842271574514024582) (lf 109964250300446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33539064438813) (lf 9371954881531346681884) (lf 33539064438813) (lf 33539064438813)) (lf 1153045214564942032) (lf 9445872513900345131228)) (node (node (lf 6241624093) (lf 1144021519816441908) (lf 6241624093) (lf 6241624093)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (lf 132506789404873) (lf 9482770506747171700928)) (node (node (lf 125906229502117) (lf 1144037463741677664) (lf 125906229502117) (lf 125906229502117)) (node (lf 184725470445649) (lf 90169483231246) (lf 184725470445649) (lf 184725470445649)) (lf 132507192058031) (lf 3342663))) (node (node (node (lf 11074084997) (lf 116561320018004) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675520925860) (lf 9371657643955939688476) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53332690001951) (lf 127558113624156) (lf 53332690001951) (lf 53332690001951)) (lf 1153058410180968632)) (node (node (lf 1243022086335774724) (lf 878304193193394216) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 139101174472891) (lf 8855211866882985787432) (lf 139101174472891) (lf 139101174472891)) (lf 59930162520101) (lf 1153061709118554334)) (node (node (lf 2080595983) (lf 1026927930309902400) (lf 2080595983) (lf 2080595983)) (node (lf 114912455614601) (lf 9372081028500401651824) (lf 114912455614601) (lf 114912455614601)) (lf 8855486620552901755048) (lf 3244301)) (node (node (lf 11745419427) (lf 1135043454868357240) (lf 11745419427) (lf 11745419427)) (node (lf 14698569875) (lf 127553684439066) (lf 14698569875) (lf 14698569875)) (lf 62129856946257) (lf 3342685))) (node (node (node (lf 13356032135) (lf 878288799225069596) (lf 13356032135) (lf 13356032135)) (node (lf 4362543145) (lf 9297933718055750565916) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 9445777915210640457808) (lf 140202699612319) (lf 140202699612319)) (lf 16846250171)) (node (node (lf 12349284502) (lf 109964250415148) (lf 12349284502) (lf 12349284502)) (node (lf 139100905906333) (lf 7084387488397454164012) (lf 139100905906333) (lf 139100905906333)) (lf 1099005867797004452) (lf 70926889590897)) (node (node (lf 4362330141) (lf 131954818244720) (lf 4362330141) (lf 4362330141)) (node (lf 1794243) (lf 127552476479496) (lf 1794243) (lf 1794243)) (lf 62129722662957) (lf 3277083)) (node (node (lf 128104447385737) (lf 774706007527227422) (lf 128104447385737) (lf 128104447385737)) (node (lf 122060220809366) (lf 8781650062872800903194) (lf 122060220809366) (lf 122060220809366)) (lf 141303419347177) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 1008908581313708090) (lf 33538124849165) (lf 33538124849165)) (node (lf 16846151899) (lf 1818718) (lf 16846151899) (lf 16846151899)) (lf 2007157)) (node (node (lf 11610988677) (lf 1135014318951071772) (lf 11610988677) (lf 11610988677)) (node (lf 137451705696443) (lf 1026930676673052700) (lf 137451705696443) (lf 137451705696443)) (lf 8657838173) (lf 139105067180221)) (node (node (lf 1946378253) (lf 1144021519413788718) (lf 1946378253) (lf 1946378253)) (node (lf 12819226783) (lf 9150611980239078457396) (lf 12819226783) (lf 12819226783)) (lf 66528037642343) (lf 141304358772929)) (node (node (lf 88255274414894044026257412) (lf 1135024766928781398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972615) (lf 8560136003903971360780) (lf 14966972615) (lf 14966972615)) (lf 62129856897071) (lf 3359031))) (node (node (node (lf 1597579) (lf 107213659242536) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 1008923974476496982) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766813) (lf 114362497499206) (lf 139103053766813) (lf 139103053766813)) (lf 16980549845)) (node (node (lf 14026907785) (lf 1008913529518686238) (lf 14026907785) (lf 14026907785)) (node (lf 35738221977629) (lf 9150620974244193681436) (lf 35738221977629) (lf 35738221977629)) (lf 140752589668560) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 1035935129162006586) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (lf 136905372803301) (lf 9482761497348356702400)) (node (node (lf 8412526040113757855906) (lf 1135032463510175844) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 132506252353737) (lf 122055320911886) (lf 132506252353737) (lf 132506252353737)) (lf 131407411994799) (lf 3293515))) (node (node (node (lf 1543577607) (lf 123158389784672) (lf 1543577607) (lf 1543577607)) (node (lf 466983) (lf 7084306414808068325404) (lf 466983) (lf 466983)) (node (lf 105785658228184424664186958) (lf 127558247841886) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2056315)) (node (node (lf 1243039680132513796) (lf 963877533915988008) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 103916399599773) (lf 8855274917277769089064) (lf 103916399599773) (lf 103916399599773)) (lf 107598678076773038304280612) (lf 1148555359906676926)) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 114362699792520) (lf 84671522357256) (lf 114362699792520) (lf 114362699792520)) (lf 7449976939) (lf 3162383)) (node (node (lf 15503515783) (lf 1144052853146370172) (lf 15503515783) (lf 15503515783)) (node (lf 761941) (lf 8560136011600552755226) (lf 761941) (lf 761941)) (lf 70926084186217) (lf 3342687))) (node (node (node (lf 145138219294724) (lf 878300893853155356) (lf 145138219294724) (lf 145138219294724)) (node (lf 12416622761) (lf 900818891990007836) (lf 12416622761) (lf 12416622761)) (node (lf 8265145767599913156766) (lf 9445777921807710224476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889607277)) (node (node (lf 1269787) (lf 1035935128222482476) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401632412) (lf 8265006130714777223212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029942616135) (lf 70926889525313)) (node (node (lf 158336117096476) (lf 138551888011388) (lf 158336117096476) (lf 158336117096476)) (node (lf 1925259) (lf 9445723832432693313544) (lf 1925259) (lf 1925259)) (lf 13429788193594314407980) (lf 3326241)) (node (node (lf 1044928033423917192) (lf 963857191877132318) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510272597) (lf 120957285662756) (lf 6510272597) (lf 6510272597)) (lf 1153054011731837160) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130303739076749) (lf 109964048924736) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029675162) (lf 2097280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8121131061)) (node (node (lf 1215997190170861574) (lf 774706006654812190) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548349) (lf 8412670146501176623132) (lf 1548349) (lf 1548349)) (lf 8657838161) (lf 141304224719037)) (node (node (lf 4093878299) (lf 954870335466537012) (lf 4093878299) (lf 4093878299)) (node (lf 8657575997) (lf 9371810782835944980538) (lf 8657575997) (lf 8657575997)) (lf 62129454227497) (lf 141304224686305)) (node (node (lf 99517413499043) (lf 1080987065200279648) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972559) (lf 122055186694156) (lf 14966972559) (lf 14966972559)) (lf 110621361578709332567834702) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 107214464548916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130854635823246) (lf 1080987066072694880) (lf 130854635823246) (lf 130854635823246)) (node (lf 139103053717661) (lf 130855172161606) (lf 139103053717661) (lf 139103053717661)) (lf 16443416757)) (node (node (lf 13959807112) (lf 1116999920575774750) (lf 13959807112) (lf 13959807112)) (node (lf 68723839311901) (lf 9372080982320913285148) (lf 68723839311901) (lf 68723839311901)) (lf 15504023779) (lf 14093889002893577273406)) (node (node (lf 103364630364300) (lf 1135014320964337722) (lf 103364630364300) (lf 103364630364300)) (node (lf 127008023060679) (lf 1035953272043389028) (lf 127008023060679) (lf 127008023060679)) (lf 136904835899561) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 1135033563021803622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1080987069898670280) (lf 120955809267726) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 9372026984762366017742) (lf 3244369))) (node (node (node (lf 9597689991) (lf 131954482806896) (lf 9597689991) (lf 9597689991)) (node (lf 1515671) (lf 8412471988117571960860) (lf 1515671) (lf 1515671)) (node (lf 123710025195735) (lf 129757942218856) (lf 123710025195735) (lf 123710025195735)) (lf 8523833403)) (node (node (lf 10268893319) (lf 1080971124227833896) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138589) (lf 1035937876733116456) (lf 106115557138589) (lf 106115557138589)) (lf 130307766132963) (lf 70927023841377)) (node (node (lf 122606218043535) (lf 1144019867797536832) (lf 122606218043535) (lf 122606218043535)) (node (lf 745551) (lf 8781388844198808289288) (lf 745551) (lf 745551)) (lf 15906726115) (lf 3326223)) (node (node (lf 10920940896786378440740) (lf 837755302798901276) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 134155184283858) (lf 122056126218266) (lf 134155184283858) (lf 134155184283858)) (lf 13577380161132323242088) (lf 3457381))) (node (node (node (lf 13490135177) (lf 109961632899100) (lf 13490135177) (lf 13490135177)) (node (lf 12953526425) (lf 9297969746852769595420) (lf 12953526425) (lf 12953526425)) (lf 9371950412022486253726) (lf 68727329366077)) (node (node (lf 10404369013426501156891) (lf 1135014320024813612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523358271) (lf 8265096203806836424750) (lf 8523358271) (lf 8523358271)) (lf 131407277777095) (lf 70926620958785)) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 7449747535) (lf 8117261023746805940236) (lf 7449747535) (lf 7449747535)) (lf 132507057823917) (lf 3375401)) (node (node (lf 1342104577880981538) (lf 1008898685709058088) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 189122443133012) (lf 108862657576996) (lf 189122443133012) (lf 189122443133012)) (lf 1153054011597586640) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 129753983254668) (lf 117661167190102) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725987057693) (lf 127558247841886) (lf 68725987057693) (lf 68725987057693)) (lf 7852564565)) (node (node (lf 9961593105864873598982) (lf 837756401438113822) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 68723839311931) (lf 8412724189696705167388) (lf 68723839311931) (lf 68723839311931)) (lf 123710025212113) (lf 139104664527069)) (node (node (lf 499741) (lf 1035935128759353396) (lf 499741) (lf 499741)) (node (lf 140750441922748) (lf 1008916280579457088) (lf 140750441922748) (lf 140750441922748)) (lf 136904835916005) (lf 141303956250817)) (node (node (lf 95119098552453) (lf 1117015865977405536) (lf 95119098552453) (lf 95119098552453)) (node (lf 184724396580942) (lf 140746884644876) (lf 184724396580942) (lf 184724396580942)) (lf 132507192090855) (lf 3522881))) (node (node (node (lf 106501) (lf 107215269855296) (lf 106501) (lf 106501)) (node (lf 11363716799950966136868) (lf 7895918118056491204636) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1135028616763703452) (lf 129756331606096) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 13872528070710125199416)) (node (node (lf 14161207443) (lf 1144021518340046878) (lf 14161207443) (lf 14161207443)) (node (lf 68723570745373) (lf 9150449838557864919070) (lf 68723570745373) (lf 68723570745373)) (lf 15772442787) (lf 141304358887615)) (node (node (lf 990895282651873420) (lf 954870336271843392) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486430125394151096454) (lf 9372063005305799114848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789159081) (lf 3260681)) (node (node (lf 6912598055) (lf 1135039056821846128) (lf 6912598055) (lf 6912598055)) (node (lf 14698586323) (lf 130851414065166) (lf 14698586323) (lf 14698586323)) (lf 9372026984762097385646) (lf 3227993))) (node (node (node (lf 10134610055) (lf 138551552573564) (lf 10134610055) (lf 10134610055)) (node (lf 104465954029718) (lf 6641602571436743295004) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862863) (lf 9445723866517553774662) (lf 140202833862863) (lf 140202833862863)) (lf 16980598971)) (node (node (lf 14429642887) (lf 878297596391964716) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 7084360466799689891884) (lf 139101174472861) (lf 139101174472861)) (lf 134705812644005) (lf 70927023808577)) (node (node (lf 999903581552459926) (lf 123158725222496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695939) (lf 127552476479496) (lf 1695939) (lf 1695939)) (lf 1941613) (lf 3277077)) (node (node (lf 92919941079177) (lf 963856092365504540) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609976631495) (lf 8191345245313766752282) (lf 122609976631495) (lf 122609976631495)) (lf 132507192107217) (lf 3457383))) (node (node (node (lf 1155211) (lf 1008913529384468508) (lf 1155211) (lf 1155211)) (node (lf 16711622809) (lf 9297996768450533867548) (lf 16711622809) (lf 16711622809)) (lf 6510338141) (lf 114852675792889672658288700)) (node (node (lf 120407194820755) (lf 109964250431534) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 8412580087702768582708) (lf 8523341871) (lf 8523341871)) (lf 1071984270166999238) (lf 141304359002353)) (node (node (lf 124255955353763) (lf 1117009268907638868) (lf 124255955353763) (lf 124255955353763)) (node (lf 5302181903) (lf 90169349013516) (lf 5302181903) (lf 5302181903)) (lf 1080994218402152620) (lf 3195179)) (node (node (lf 1342130966965370914) (lf 837765198403551278) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376087579) (lf 1540156) (lf 6376087579) (lf 6376087579)) (lf 1666398940121808978) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 4094009357) (lf 1135006072345428020) (lf 4094009357) (lf 4094009357)) (node (lf 16846135515) (lf 1622086) (lf 16846135515) (lf 16846135515)) (lf 2056403)) (node (node (lf 147337511018500) (lf 1116978478823964700) (lf 147337511018500) (lf 147337511018500)) (node (lf 138001528627387) (lf 9298023790048298139676) (lf 138001528627387) (lf 138001528627387)) (lf 6510338129) (lf 141304224768221)) (node (node (lf 8043618172539877081226) (lf 1116999921649516590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1135017069340753972) (lf 12819325103) (lf 12819325103)) (lf 62129454243941) (lf 141304358969537)) (node (node (lf 55528088969221) (lf 1035945575126450262) (lf 55528088969221) (lf 55528088969221)) (node (lf 14966989007) (lf 140746884644876) (lf 14966989007) (lf 14966989007)) (lf 69826572574827) (lf 3375413))) (node (node (node (lf 1597575) (lf 86871620280350) (lf 1597575) (lf 1597575)) (node (lf 7449468943) (lf 963886878691082324) (lf 7449468943) (lf 7449468943)) (node (lf 123709890978005) (lf 127555966140476) (lf 123709890978005) (lf 123709890978005)) (lf 16712114389)) (node (node (lf 9597722761) (lf 954870333990141982) (lf 9597722761) (lf 9597722761)) (node (lf 68723570860077) (lf 8855464061865049227292) (lf 68723570860077) (lf 68723570860077)) (lf 123709958095056) (lf 9445872513900345131196)) (node (node (lf 4093878285) (lf 878307492936286266) (lf 4093878285) (lf 4093878285)) (node (lf 1630403) (lf 9150666030031676768320) (lf 1630403) (lf 1630403)) (lf 132506789404841) (lf 9482770506747171569856)) (node (node (lf 125905692565637) (lf 1035953271707844708) (lf 125905692565637) (lf 125905692565637)) (node (lf 132506252353743) (lf 90169483231246) (lf 132506252353743) (lf 132506252353743)) (lf 140203907735759) (lf 3162443))) (node (node (node (lf 11074117765) (lf 117657945858134) (lf 11074117765) (lf 11074117765)) (node (lf 134153036562613) (lf 6420223628153316507676) (lf 134153036562613) (lf 134153036562613)) (node (lf 69825498701855) (lf 129757136912476) (lf 69825498701855) (lf 69825498701855)) (lf 140754200461496)) (node (node (lf 1243039678521819140) (lf 878307491728326696) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 103916399665325) (lf 8855247895680004816936) (lf 103916399665325) (lf 103916399665325)) (lf 59930430971941) (lf 1153061709118554302)) (node (node (lf 4228112411) (lf 1035935129564659776) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 9372081032898448162936) (lf 128106595147913) (lf 128106595147913)) (lf 9150634525732254580904) (lf 3260685)) (node (node (lf 15503515811) (lf 1135043458626453624) (lf 15503515811) (lf 15503515811)) (node (lf 8043744303020015894674) (lf 130852219371546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926084202601) (lf 3162463))) (node (node (node (lf 1122313) (lf 878294296783290396) (lf 1122313) (lf 1122313)) (node (lf 8120705081) (lf 8264925057125391384604) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 8560289170271767347292) (lf 140202699579551) (lf 140202699579551)) (lf 16846119099)) (node (node (lf 101165338640520) (lf 954870334929666092) (lf 101165338640520) (lf 101165338640520)) (node (lf 7084401006900703232156) (lf 8264979109117012951084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1099008066820260004) (lf 70926889590881)) (node (node (lf 6509813789) (lf 131954818703472) (lf 6509813789) (lf 6509813789)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315)) (lf 68727060930605) (lf 3178785)) (node (node (lf 128105521160329) (lf 783713206781984798) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211594469526) (lf 9445777885523826507802) (lf 118211594469526) (lf 118211594469526)) (lf 132507057856721) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 59927477723149) (lf 1035930179077980218) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967070875) (lf 1900648) (lf 14967070875) (lf 14967070875)) (lf 8389599349)) (node (node (lf 11611119757) (lf 1144000076588236828) (lf 11611119757) (lf 11611119757)) (node (lf 1126004373065261210) (lf 1080973872201596956) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 794717) (lf 139105067049149)) (node (node (lf 4093878299) (lf 878304193998700596) (lf 4093878299) (lf 4093878299)) (node (lf 17114325167) (lf 9371972909123995729972) (lf 17114325167) (lf 17114325167)) (lf 62129454243881) (lf 141304224751857)) (node (node (lf 95119098552483) (lf 1144031966183538774) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040714439) (lf 108861046964236) (lf 16040714439) (lf 16040714439)) (lf 69826572574767) (lf 3408183))) (node (node (node (lf 1335443) (lf 107213927677996) (lf 1335443) (lf 1335443)) (node (lf 104465350049934) (lf 1117010365533585494) (lf 104465350049934) (lf 104465350049934)) (node (lf 139103322218709) (lf 122059079008326) (lf 139103322218709) (lf 139103322218709)) (lf 16980549813)) (node (node (lf 9530605704) (lf 1026907585788018718) (lf 9530605704) (lf 9530605704)) (node (lf 68723839311925) (lf 9150666010240467468316) (lf 68723839311925) (lf 68723839311925)) (lf 140752589652176) (lf 2089087)) (node (node (lf 121506572230797) (lf 1080971125435793466) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 9372062987713613070400) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132506789388489) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 1144039662764933220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15101206729) (lf 127552879132686) (lf 15101206729) (lf 15101206729)) (lf 140203773485231) (lf 3342667))) (node (node (node (lf 2617319431) (lf 125357413040228) (lf 2617319431) (lf 2617319431)) (node (lf 1396149973103722518) (lf 900812294920142876) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 105784551419033653416149022) (lf 129757271130206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8523849851)) (node (node (lf 5838725143) (lf 1008913530189774888) (lf 5838725143) (lf 5838725143)) (node (lf 139100906021037) (lf 8265006128515753967656) (lf 139100906021037) (lf 139100906021037)) (lf 13134568226422340206628) (lf 2105473)) (node (node (lf 87421577519247) (lf 1116999922857476160) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044949476249747592) (lf 84671522357256) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 893035) (lf 3211535)) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 134155184283858) (lf 108861986488346) (lf 134155184283858) (lf 134155184283858)) (lf 62129722695761) (lf 3375461))) (node (node (node (lf 13490004103) (lf 878304192388087836) (lf 13490004103) (lf 13490004103)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161194654) (lf 70926889492573)) (node (node (lf 32437673631771) (lf 1080971124496269356) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298010295745849426076) (lf 9150449846254446313516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13208364209916567371846) (lf 70926889394241)) (node (node (lf 1297089473536049180) (lf 138551888470140) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1053962173398139018) (lf 5682236762817187397644) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 139104396091627) (lf 3178789)) (node (node (lf 1044936279962468488) (lf 1008893188150919198) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120885333) (lf 127554355527716) (lf 8120885333) (lf 8120885333)) (lf 1085498367919587536) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 954868684320047168) (lf 130304812884109) (lf 130304812884109)) (node (lf 1810525) (lf 120959567364166) (lf 1810525) (lf 1810525)) (lf 8389566565)) (node (node (lf 1216014782356905990) (lf 783713205909569566) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35738222026805) (lf 9150539909450900865052) (lf 35738222026805) (lf 35738222026805)) (lf 794705) (lf 141304224653533)) (node (node (lf 6241361947) (lf 963877534721294388) (lf 6241361947) (lf 6241361947)) (node (lf 11806492703664705601592) (lf 1135017069743407162) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 66527500738601) (lf 141304224686273)) (node (node (lf 125905692565667) (lf 1080987063388209219) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714383) (lf 127552744914956) (lf 16040714383) (lf 16040714383)) (lf 110620845065368920025317422) (lf 3350935))) (node (node (node (lf 872488965) (lf 102264783069242) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1117015863091724384) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520916) (lf 120960238452816) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9298276040562678857908)) (node (node (lf 13959790728) (lf 1134993976845107230) (lf 13959790728) (lf 13959790728)) (node (lf 33538661785629) (lf 8264898036627138740254) (lf 33538661785629) (lf 33538661785629)) (lf 15369789603) (lf 141304358985967)) (node (node (lf 120956816408716) (lf 1144021520219095098) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044231) (lf 1117018065336205412) (lf 127008023044231) (lf 127008023044231)) (lf 128108474212521) (lf 3178761)) (node (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 122055320911886) (lf 5839167571) (lf 5839167571)) (lf 9372026984762366017710) (lf 3260753))) (node (node (node (lf 10134560903) (lf 136349643530360) (lf 10134560903) (lf 10134560903)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 140753058660456) (lf 140202833862875) (lf 140202833862875)) (lf 17114833147)) (node (node (lf 14429659287) (lf 1116999921246863400) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 1117002670025932840) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681061) (lf 70927023841345)) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 876623) (lf 1114120) (lf 876623) (lf 876623)) (lf 16846266603) (lf 3178773)) (node (node (lf 10920940888539839889416) (lf 864776900563173404) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16376365269) (lf 127553684439066) (lf 16376365269) (lf 16376365269)) (lf 13577380161132323209296) (lf 3539301))) (node (node (node (lf 13490266249) (lf 954848892238331932) (lf 13490266249) (lf 13490266249)) (node (lf 16711688377) (lf 7084387479601361141788) (lf 16711688377) (lf 16711688377)) (lf 1843297) (lf 68726792364093)) (node (node (lf 10404369013426366930962) (lf 1144021519279570988) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341807) (lf 7084387492795500675124) (lf 4228341807) (lf 4228341807)) (lf 128108608413863) (lf 70926084087873)) (node (node (lf 11208532131) (lf 1026937276360065108) (lf 11208532131) (lf 11208532131)) (node (lf 5436465167) (lf 8191048000041778364428) (lf 5436465167) (lf 5436465167)) (lf 139104396091565) (lf 3457321)) (node (node (lf 1342130966160048162) (lf 810742501127651372) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794139) (lf 120957285662756) (lf 1794139) (lf 1794139)) (lf 1007733) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 3211649) (lf 1597573) (lf 1597573)) (node (lf 129754989961356) (lf 123158725328992) (lf 129754989961356) (lf 129754989961356)) (node (lf 68725718556701) (lf 130856782774366) (lf 68725718556701) (lf 68725718556701)) (lf 7852564533)) (node (node (lf 10671480967) (lf 864777999202385950) (lf 10671480967) (lf 10671480967)) (node (lf 33539064504365) (lf 8855446047466539712540) (lf 33539064504365) (lf 33539064504365)) (lf 141302345490653) (lf 139104664527037)) (node (node (lf 761885) (lf 1080971125033140276) (lf 761885) (lf 761885)) (node (lf 140750441922744) (lf 8412724209487914467392) (lf 140750441922744) (lf 140750441922744)) (lf 128108608659657) (lf 141303956119745)) (node (node (lf 125905692598437) (lf 1135030260728823904) (lf 125905692598437) (lf 125905692598437)) (node (lf 184725470322766) (lf 9445777877827245113356) (lf 184725470322766) (lf 184725470322766)) (lf 140203907735787) (lf 3547567))) (node (node (node (lf 2483134469) (lf 13423018123) (lf 2483134469) (lf 2483134469)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232471708) (lf 130855843250256) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141303956283625)) (node (node (lf 14161240211) (lf 878296496611885096) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187765) (lf 8412724190796216795166) (lf 106115557187765) (lf 106115557187765)) (lf 8634112179769926238370) (lf 141304358756543)) (node (node (lf 120958896808076) (lf 963877535526600768) (lf 120958896808076) (lf 120958896808076)) (node (lf 8486466154191170060422) (lf 9372081019704308629600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835670185) (lf 3326217)) (node (node (lf 11342766243) (lf 1135039060579942512) (lf 11342766243) (lf 11342766243)) (node (lf 14295916691) (lf 90170288537626) (lf 14295916691) (lf 14295916691)) (lf 9372022478413690945710) (lf 3178845))) (node (node (node (lf 11208351879) (lf 139648178413694) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 8191345275000580702288) (lf 140202833862815) (lf 140202833862815)) (lf 17114816747)) (node (node (lf 7895918115861830975622) (lf 878300894926897196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996946589) (lf 8264952087519248678956) (lf 103915996946589) (lf 103915996946589)) (lf 134706081079461) (lf 70927023743073)) (node (node (lf 999903581552459918) (lf 123158725681248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1794255) (lf 129751499767816) (lf 1794255) (lf 1794255)) (lf 68727060930667) (lf 3326229)) (node (node (lf 128104447402149) (lf 1008892088639291420) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211661586583) (lf 8560280126788628873242) (lf 118211661586583) (lf 118211661586583)) (lf 141303419363561) (lf 3539303))) (node (node (node (lf 1171595) (lf 1026927927893983260) (lf 1171595) (lf 1171595)) (node (lf 9150449853405299277976) (lf 900825489059872796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6510338129) (lf 114852675792889672121417788)) (node (node (lf 6862900449933387776138) (lf 963877534318641198) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 9150449850652492824628) (lf 12953575611) (lf 12953575611)) (lf 1071984270166999206) (lf 141304359002337)) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 90169349013516) (lf 7449862223) (lf 7449862223)) (lf 1135039063399415980) (lf 3244331)) (node (node (lf 1417261) (lf 837768496938434612) (lf 1417261) (lf 1417261)) (node (lf 6107586587) (lf 114361826410556) (lf 6107586587) (lf 6107586587)) (lf 2056437) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 7315365933) (lf 864793393237590074) (lf 7315365933) (lf 7315365933)) (node (lf 14832853147) (lf 1704016) (lf 14832853147) (lf 14832853147)) (lf 1859795)) (node (node (lf 147337511141389) (lf 1116999920441557020) (lf 147337511141389) (lf 147337511141389)) (node (lf 138001394393243) (lf 954873082634993692) (lf 138001394393243) (lf 138001394393243)) (lf 8657838175) (lf 141304224768189)) (node (node (lf 1286173) (lf 1135002772938129454) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8486511179185817124916) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 141304358904033)) (node (node (lf 55528894341157) (lf 1080981571400237142) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 103363488743436) (lf 16040730831) (lf 16040730831)) (lf 62129856929839) (lf 3391797))) (node (node (node (lf 1204363) (lf 107212988153886) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 1008922874964869204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103322218715) (lf 130854501072956) (lf 139103322218715) (lf 139103322218715)) (lf 16712114357)) (node (node (lf 14026924173) (lf 963877533244899358) (lf 14026924173) (lf 14026924173)) (node (lf 68723570860061) (lf 9150611967044938924060) (lf 68723570860061) (lf 68723570860061)) (lf 140752589668572) (lf 9445872513900345000124)) (node (node (lf 6241361933) (lf 954870335869190202) (lf 6241361933) (lf 6241361933)) (node (lf 1728707) (lf 9298239982621621616704) (lf 1728707) (lf 1728707)) (lf 136904835915977) (lf 9482770506746634698944)) (node (node (lf 125906229436549) (lf 1080989267981631588) (lf 125906229436549) (lf 125906229436549)) (node (lf 15101206735) (lf 8781388847497343172622) (lf 15101206735) (lf 15101206735)) (lf 140203907735727) (lf 3195211))) (node (node (node (lf 1105927) (lf 117660831645782) (lf 1105927) (lf 1105927)) (node (lf 134152768102564) (lf 6641584557038233780252) (lf 134152768102564) (lf 134152768102564)) (node (lf 69825364451415) (lf 130856648556636) (lf 69825364451415) (lf 69825364451415)) (lf 136905574121656)) (node (node (lf 1243039680132513810) (lf 109964250382376) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 103916399665309) (lf 7084387486198430908456) (lf 103916399665309) (lf 103916399665309)) (lf 64328745918501) (lf 1153061709118423230)) (node (node (lf 6375596059) (lf 1080969473014235200) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035209) (lf 78074452492296) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052578913616040) (lf 3293453)) (node (node (lf 11745419399) (lf 1144050654123114616) (lf 11745419399) (lf 11745419399)) (node (lf 1744981) (lf 103364428267546) (lf 1744981) (lf 1744981)) (lf 62129856913489) (lf 3211615))) (node (node (node (lf 145136138895364) (lf 878296495806578716) (lf 145136138895364) (lf 145136138895364)) (node (lf 8120639529) (lf 6862999529118679597084) (lf 8120639529) (lf 8120639529)) (node (lf 140202699514015) (lf 9445732885811436437596) (lf 140202699514015) (lf 140202699514015)) (lf 9372081034554964132026)) (node (node (lf 101165338640520) (lf 1008913530458210348) (lf 101165338640520) (lf 101165338640520)) (node (lf 9298023808194401697964) (lf 9150422824656682041388) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008067021611172) (lf 70926889590849)) (node (node (lf 6510092319) (lf 136352864755832) (lf 6510092319) (lf 6510092319)) (node (lf 1925339) (lf 8117504215927661133832) (lf 1925339) (lf 1925339)) (lf 68726792429613) (lf 3211553)) (node (node (lf 828755251310133384) (lf 810734804546256926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122060220711062) (lf 9445804907121590779930) (lf 122060220711062) (lf 122060220711062)) (lf 141303419347153) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 1116994972370796602) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569883) (lf 1933420) (lf 14698569883) (lf 14698569883)) (lf 8121131109)) (node (node (lf 774704907278172292) (lf 1144021518205829148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 137451571470490) (lf 1117002669220626460) (lf 137451571470490) (lf 137451571470490)) (lf 6510321745) (lf 141304224719085)) (node (node (lf 6241361947) (lf 878307492533633076) (lf 6241361947) (lf 6241361947)) (node (lf 17114325151) (lf 9150449853951027707962) (lf 17114325151) (lf 17114325151)) (lf 66527500754985) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 1026943873429831776) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893165199) (lf 114358605185036) (lf 13893165199) (lf 13893165199)) (lf 69826438324271) (lf 3424567))) (node (node (node (lf 1597587) (lf 95667713302574) (lf 1597587) (lf 1597587)) (node (lf 130854635823270) (lf 1026943870544150624) (lf 130854635823270) (lf 130854635823270)) (node (lf 123709890928797) (lf 127556637229126) (lf 123709890928797) (lf 123709890928797)) (lf 16443547861)) (node (node (lf 114358739894408) (lf 1080950781316562974) (lf 114358739894408) (lf 114358739894408)) (node (lf 35738221912093) (lf 9298275991627431346204) (lf 35738221912093) (lf 35738221912093)) (lf 6913040483) (lf 70927023726687)) (node (node (lf 121508719730843) (lf 1116999922454822970) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027664488512300269574) (lf 9372081002112122585152) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132506789388457) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 1080990367493259366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16174948553) (lf 130851414065166) (lf 16174948553) (lf 16174948553)) (lf 140203773452463) (lf 3178833))) (node (node (node (lf 4764803079) (lf 126456924668006) (lf 4764803079) (lf 4764803079)) (node (lf 1564857) (lf 7822176177757792567324) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 130856782774366) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8389615707)) (node (node (lf 10268893331) (lf 1026927928699289640) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021021) (lf 8855301938875533361192) (lf 139100906021021) (lf 139100906021021)) (lf 13134604255219359170596) (lf 70927023841401)) (node (node (lf 105014032031887) (lf 1135012668542779456) (lf 105014032031887) (lf 105014032031887)) (node (lf 127556839325832) (lf 8191047997842755108872) (lf 127556839325832) (lf 127556839325832)) (lf 909419) (lf 3244303)) (node (node (lf 31338833158153) (lf 711654513232298012) (lf 31338833158153) (lf 31338833158153)) (node (lf 14765695186) (lf 114359544709146) (lf 14765695186) (lf 14765695186)) (lf 70926084186193) (lf 3391845))) (node (node (node (lf 13490004101) (lf 864776899690758172) (lf 13490004101) (lf 13490004101)) (node (lf 16711622837) (lf 8855247889082935050268) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161129118) (lf 70926889492541)) (node (node (lf 10404224882845128286226) (lf 1116999921515298860) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 9298023798844391161900) (lf 4362592315) (lf 4362592315)) (lf 13208364209916567371814) (lf 70926621089889)) (node (node (lf 158336117375006) (lf 139651400097918) (lf 158336117375006) (lf 158336117375006)) (node (lf 5436465223) (lf 6936669403027247153164) (lf 5436465223) (lf 5436465223)) (lf 139104127639725) (lf 3195173)) (node (node (lf 1044936279962452104) (lf 1026907586660433950) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8120967255) (lf 129753378816036) (lf 8120967255) (lf 8120967255)) (lf 1153054011731837136) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 103365704188044) (lf 1008911879848591424) (lf 103365704188044) (lf 103365704188044)) (node (lf 68725987057749) (lf 127556637229126) (lf 68725987057749) (lf 68725987057749)) (lf 8389566549)) (node (node (lf 1216014783430647814) (lf 878297595452440606) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 35738222026797) (lf 8265105201110486532124) (lf 35738222026797) (lf 35738222026797)) (lf 1056865) (lf 141304224653501)) (node (node (lf 51131384569883) (lf 1008913530995081268) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115624304824) (lf 8486511182484352008250) (lf 106115624304824) (lf 106115624304824)) (lf 66528037642281) (lf 141304224555201)) (node (node (lf 125906229436579) (lf 1080987068958376032) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712209) (lf 129751768203276) (lf 1712209) (lf 1712209)) (lf 110621361578709332567638062) (lf 3375425))) (node (node (node (lf 73733) (lf 107214867202106) (lf 73733) (lf 73733)) (node (lf 4094107701) (lf 7084261378811794538524) (lf 4094107701) (lf 4094107701)) (node (lf 1008927827197329564) (lf 122059750096976) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2039929)) (node (node (lf 221203) (lf 1135014319085289502) (lf 221203) (lf 221203)) (node (lf 68723570810925) (lf 9150341752166807830558) (lf 68723570810925) (lf 68723570810925)) (lf 15772475619) (lf 141304358985951)) (node (node (lf 120958896808090) (lf 109964048818240) (lf 120958896808090) (lf 120958896808090)) (node (lf 8486466157489772093634) (lf 1117019164847833190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 136905372803273) (lf 3211529)) (node (node (lf 6912548903) (lf 1117024658312331376) (lf 6912548903) (lf 6912548903)) (node (lf 6107603027) (lf 127552879132686) (lf 6107603027) (lf 6107603027)) (lf 8855513644349823500462) (lf 3293521))) (node (node (node (lf 11208302727) (lf 136352529318008) (lf 11208302727) (lf 11208302727)) (node (lf 1564823) (lf 8855193845887406506012) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 130857722298476) (lf 140202833862871) (lf 140202833862871)) (lf 16980599019)) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 106115557073053) (lf 9298239969427482083368) (lf 106115557073053) (lf 106115557073053)) (lf 134706081112293) (lf 70927023808625)) (node (node (lf 855771350710796430) (lf 116561655914580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 876635) (lf 120955406614536) (lf 876635) (lf 876635)) (lf 16040943843) (lf 3195157)) (node (node (lf 89464347826474012186542088) (lf 109961633005596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1761367) (lf 129752707727386) (lf 1761367) (lf 1761367)) (lf 132507192107241) (lf 3359079))) (node (node (node (lf 110512261243017) (lf 954870333855924252) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524441) (lf 900822190524940316) (lf 12416524441) (lf 12416524441)) (lf 6510338141) (lf 114852675792889672658419804)) (node (node (lf 120407194837147) (lf 878304193596047406) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 900822192135553076) (lf 4228341791) (lf 4228341791)) (lf 131407143526599) (lf 116061638510497148659695712)) (node (node (lf 15235063971) (lf 1035944475614822484) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 8559982881516640485388) (lf 6375989319) (lf 6375989319)) (lf 139104127590573) (lf 3522857)) (node (node (lf 1342130966965370924) (lf 864785696656195628) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376104027) (lf 122056797306916) (lf 6376104027) (lf 6376104027)) (lf 958563) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3309953) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 131954818351216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12839366271999406669852) (lf 130857453863016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 7852433461)) (node (node (lf 11745353871) (lf 878307491057238046) (lf 11745353871) (lf 11745353871)) (node (lf 33539064504349) (lf 9150593952646429409308) (lf 33539064504349) (lf 33539064504349)) (lf 141302345490641) (lf 139104664395965)) (node (node (lf 4093878285) (lf 1116999922052169780) (lf 4093878285) (lf 4093878285)) (node (lf 140750441906360) (lf 9150593972437638709312) (lf 140750441906360) (lf 140750441906360)) (lf 128108608659625) (lf 141303419248833)) (node (node (lf 125906229469349) (lf 1135030264486920288) (lf 125906229469349) (lf 125906229469349)) (node (lf 1513271053890756686) (lf 84671925010446) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 132507192090799) (lf 3162439))) (node (node (node (lf 303109) (lf 13423370392) (lf 303109) (lf 303109)) (node (lf 134702859460773) (lf 8855148809891132719132) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 140751448047696) (lf 1826911) (lf 1826911)) (lf 141303956185273)) (node (node (lf 115459056910483) (lf 878297596123529256) (lf 115459056910483) (lf 115459056910483)) (node (lf 106115557187757) (lf 9150611968144450551838) (lf 106115557187757) (lf 106115557187757)) (lf 1876069) (lf 140204578824415)) (node (node (lf 1302559) (lf 1008911878976176192) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 9298276037806919712880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150666052579048063176) (lf 3178765)) (node (node (lf 11745435815) (lf 1144046256076603504) (lf 11745435815) (lf 11745435815)) (node (lf 14698602707) (lf 1261594) (lf 14698602707) (lf 14698602707)) (lf 1974385) (lf 3195229))) (node (node (node (lf 13355835527) (lf 139651064201342) (lf 13355835527) (lf 13355835527)) (node (lf 4362543157) (lf 7084324429206577840156) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612375) (lf 9445723872015111913552) (lf 140202699612375) (lf 140202699612375)) (lf 17114816731)) (node (node (lf 101165338640520) (lf 878304193461829676) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100905971885) (lf 9150395803058917769260) (lf 139100905971885) (lf 139100905971885)) (lf 1099008067021611234) (lf 70927023743041)) (node (node (lf 999903581552427150) (lf 125357748936804) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1925327) (lf 130851011411976) (lf 1925327) (lf 1925327)) (lf 68726792478821) (lf 3162395)) (node (node (lf 101716168319113) (lf 1116978479696379932) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609976533143) (lf 8781641055673546145818) (lf 122609976533143) (lf 122609976533143)) (lf 132507192074449) (lf 3195245))) (node (node (node (lf 1269899) (lf 1035935127148740636) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (lf 8657838175) (lf 114852565098911132447113276)) (node (node (lf 8043492070650799079562) (lf 1008913530592428078) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (lf 1044962122311188646) (lf 141304359002305)) (node (node (lf 29140078370853) (lf 1144030866671910996) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989263) (lf 1146892) (lf 6375989263) (lf 6375989263)) (lf 1135037413930598572) (lf 3309867)) (node (node (lf 4094009381) (lf 864790094702706740) (lf 4094009381) (lf 4094009381)) (node (lf 8255135771) (lf 122058407919676) (lf 8255135771) (lf 8255135771)) (lf 2007267) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p23038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34525d6cbad183f125c6094bad8272212259fc517175a089460f48418272212403e8d1b0ffa2f0403d8845015a0fbc1f58855107a21041a38b3e9a3f0fbc42a4d1b82720da41b0846b1a2932ee09c836900fe0d8403e8cbb08d2056468a4cbb997604e41b483611a0611bc68acb9f1049340e03f807d060203640ab4cbb978204e4334836900fe00ac00f836100fa28a40ac87fd08d203640ab825519761c9439385e10bd2191c30085ff07ca13f41d7833a997700ac00f83611826254c68d86490c020f941a0833b0a420eca514c8491a0620e24d0c5391a49251e1818709063922460158029002e007c1b080d514511e0e06880e2827301ec03e80b10f0604e4409c3ad126d1e0e4098b9f1122304c334836b00f601f418d8947063a0c0c17e89a11a4212b405683b1115a347c68a86450f06188c31381e3197615e410d82ec9a3f1b3c37189be9a2b271c36889b6934322444a3831d04ae038a4a3c07b00fa02c4457c27104e622b603d8017003e01f405683ad00f1204e4488c13102604e444e8bc1076222bc36886e3117222c418182750639224640988179782127c5cf83ad1141204e03f807b00fa0564694807d19c604e4334807b18261e6465b894701620eac49b47fd80fe01f43cdc253049e055a3ccc07f00fa345209cc07b00fa04e460986eb0daa1e646718cef137d1e6609c8c130dd6349c3cd8bc08273349c68f807f00f601f43668bc1093e0564695879911721ff4409831505260acc09c8860902701fc03e849f02b201ec1318891104a01c405647fd8c9a01fc03e849f02b234ac3668797102e20543588583046222542c6879b915e0eac45047999a561b3403d89a10e0e1c0c44d88af1162194414d82650c1a0c543cc879b0ffe1e743fe88130c7619e428b85110ab6159444888ad1126067410d4d2b85de0bcc44d89a11171349e03d807d173e349c694c49f0161349e0b18d1f00fe01ec60986eb095a0ec409a88809a3f01ec03e8d1f1a4e2e7c5e084a11a512f0603d807d01612e7e03f807d173e2f040a18baa973f01fc03e814702922e7a694cc130dd622bc1d884aa9a4f01fc03d807d1a3e05624a5ccd31295349613c86429a470fec0a580f09a4301ec03e8d1f893602c268ec2570639346e32289529a331cfc402875f1a2f02dc0784ce585fe339268ac301063a094c0ab4d1399021cfa688c53d194d343e06c8d0d87720f92685c7a10fee1d3a684c7c5100a1eba683c37b00a2021c64280948f27205c3c94d0580f601f4056807110a9340e0b388249a0306fc116824f03d1333e2978cce8a4b149467fc1c109fd223644286d7111933f6269860899f709e465f4cf98a66190a67bc301063933d613c86210a72190a66ec6050d4d32e618685b6932732e44c989b70de6251a65cccb919ba1bbc49f4cdd8de21bcc4c94ca586060c624a9cca519ba254a4d0c309134133ce03e807b015933c603f807b19d933be1d880b0997b10c465e4ced8232042408e8b7299d70b541348ce98c5a091265ec07f00f632f2673c89d0de222ba3fcc8170ff11dd63f7877499cb01f418e82510459338e03f807d08ba05624d0c07f0cc20a424a9c9530de62682670c7990ffe1ff266fc6290d4d337636c86db127d336e32a86a499b31dd43f7880099af09a41224cd58f0e1fea669ccd3133a1b9c49f4cd38dca1bcc4a7415d81a20c3c0ab415982b2095c0ae4cd182d61d044038766999f18a42b884df199b180c3514161861e0582665c62d0d4d3326181831c998f0bf4144416180fe01f406c81608fb71fbc3ed4cc58c46330c12886428fe3189c13786428e671ccc3f885fa998712cc27f4787901a1e1a660c6610d8d1e2e399878b04991f5e40b87d6997f188432147ed8fde1fb265ec2db027132ee03f807b026932e64a586f5133132de65b86eb0da2254a65bc94f0dbe272a0b0c46502c132d633086089967303c3368c08996308041018b8298ef198463b4bef97de2dee1048b7a93871bb44e14b418fae205c3b942338caa1b12118c23104aa08ca519c9f91466158c517475b8fce1d6a516c3b907a11aae20380fe8d531aac2fe86a889cf196c14744e187720f8a18fc623145903a627085ff09cd0386074825301c10c6e18f824f06352cfe3128646964b2c9459f86d5168132be31784de995b1c2c655c3030d8d1e3e12a83188f0709d43244227844e09343c187ff0f1d32a6192833a994f09e43244ca5938e2664370894a946b16741b683bf08be197c1eac3e304ae1b1a1e7c3cf0c020f520f7c5fd0c0a0f320f5c1eb04a207ba516c2790c8d28a606880cf08d60da40194a25944a28a451683eb1469328e13d8648945709ec3234a25944a28ac1f68a26944b0fbc1f88a249943188c3204c9f81b211941878c9d87c618143634779900a1de264dc7450f831f9c3e0477f80720744034472f8e5e1dfa64cc55106d9325e2048608992b176c2a8857a8ef7201c3bd4c7d98fa1dea649c40d06d932462f2857a991f013c0344c8d84f2322e3108644991309cc18e479f900a1e7a643c051012d31ee187865518f5321639f8c83900a1d2a640c8050ebd31fe3b08c7d900e1d3263dc45d0dfa1b1a63cc1c104b531de184829098eb0c24330828c98e70e540514c718b5e31be0e48500843f023410f4c6d81aa0f8a0cdc4af09dd06360c6819b0065) (q (ReplayFast.packedGroup 6 0xd663d483588f4b1e9c1ac478d8f560d62398c7a506b109363c6824c80271cc4009472d8e5a004a662c07f00fa0562643c37b190d0b0e38d82c2908b0f044224cc184f233e265ec51b19891aae03f86aa820301fc08040fd80fe03f2081c07f0205041603f8104867f0c9419f4337864a0cda639c07d18e5028e03e80a281ff01fc07f43c5864e0f12047c07b011d0ce61928338897b0ca425e4cbb8e1a33d218fc533063d32de1e3843698c30e341b64bc9880a2f223f4c7c90fd1165e357859680ab015402b825a98bb152c2cb4b419682074a3a4c0350e911cf63ca873c8e93020c3a487950f720e720d9c04f00cd06ae0f0825a803706cc00d81aa9853053412d4bc9880618223c8c24d0f3a1e423b0c8070ec12dbe5e48b6f021e2e225e4c10b02422f2260fc7370e83201c3a04bad833a07aa5cfc32706d92dce0278b3f806e019a4e5cc230cda30a24e3c401086d270e32f86c68ceb19d42b546bb8d7608ac2dc49bf823e04340918b7293770f9423649b7864e0f924cec3b90c111fce3f985fa9333008c0d6496b8796107a4b3c14712c712040b5495b804a0db24a7c41f0f7e1ec23efc7df100e1ec23abc8070ead252e12b8316927f177c1d947598fee1d6249bc1bf045d01ae01b806a926317a41d9475f8ebe20143b2476b8f2a1daa483c36d0ab2155c304489580fa2252478c037016e030a45cc02f06d922d6360846e91631ae42dc48af8cb60a2a456c3290c1122a62408170914309cc18b489b8f2a1d223f3c3531a2d1da63f387688f7f201c3df48958146224e02980b4911b100435c888c91231004446c49d08dd222631586a49103124c1d1485d806a02123b1c10b1a322152349c7e70ec51a1e34386930c111f0e3dc87c307360d4c20f4859867a11fe23f847d0912319a23fc33d18be11dc630433d88fe124c2458c5c804f009c00c808e837b0c9463c825b19520cf40de8361071600cc1e083e290ab00ec08c8082833706dc0cd47e3891e0e8a238c7c90fc5039e13b80e688db11c41ae846c90a30d7c1b3846a909316942ce836c908b035c1f148418612330241ec26d04891d2e033874b100a1cd2414c94b19a6270c4cc48258092021440bc741100e1cdc03347ad8f5a0d6240ac08510270e6c3ccc7490f2a1ee239cc7f70e710b0e13a85370c91057611681c90b6504e60ae807b00fa02c409c8813197a20bc38b8c1305862e7c24d88af19e20c74645888106062232161c13902ba204c38b831b05860b646728799112a224c0f8889a902704e40ae807f00fa204c0ac8b9f1152205438a8c1e902b01fc03e815d0272204c0ac8b9f00f602c435e8824902701ec03e80ad01620d84409882907660d0c40b83030dfe2054119481786d20d842378d0308d120561b5836906c20c0c35c831d0f323394129825108d616dc1f2860709fd204e03d807d015a02c41b48017003e0d8438a83af0f32205c2374139902604e440a807d00f602c40ae836b06c220bc24f8ce5115e33242dc4139902a01f403d80b102ba04e411889071026127c24d831b19e2222416b82c111e207c44984817928e09cc1388078902b04e403f807d02b222d2409c13900fa01ec05888130d7a2162409c3af12d5057609c815d108221623fcc7f91029058640387de82bb05740b087fd1026205c609807d00f6211439480b1075e05841b4807f00fa05640ae8361102611a406c87fd01c620f2422c15d02c21ff4409881718261c343108647105301ec1b0807d016202b41a383b2902f1b346458952902705843fe807f00fa05640ae813900f6204c058882f093e304c40b8c8b105226fc36d89b690531b7c4224817996e26ea409c07d00f6204c058416182ba01fc03d8161102e215460981391052272c42e882f067626fc422c6f1138d20a636d86df105e21444dd833b136d205e0b08c1302ba0da41b0846f173e22a444e86e1117105860ae836906c2205c514846f173e2f0435e83af1141057609c882902ba058451486fd10b105860ae88290272338c0b088590df2212468f884482bb2f040ae807b06c201f4609889119c61ff44c983b3015a0d1c3244891905204e442c8bc1105228a41d68937115a304c0ae889119ce3234458489180fe01ec0b18b9f1042126c09a482980f601f4058882919c604e444886fd093e22d65cf88b4912304e44488841908225aa448cc13067622440ae893f1082259a49fc6f11082258a448c82919c601fc03d8855913a2e7c5e0849b19e204d4437482982ba01ec03e86bd0161057609c807f00fa20a437d8707129e26740b3885902ba22d2414c13900f6005c00f807d182620a441780b1015a0ebc03c885510b233d468286f31091215624b893e905320a4417c07b00fa33ba414cc13092e20ba19dc27b191504e609c8829067620be420895a8d7b0d8442083b28677307c4148bc1027219a41b4807f0056007c1b0807d105e05643fe80d102ae095435e830108d21c9439385e10bd2039c32386010bfe0f9427e8343067520be41788291142210603d807d108120be09c836906c22e7c237813910522e7c4488167178201ec03e882f126e210603980ac905f0d84139870901ce01cc1d94829978204e403d836100fa32ec420816114522eb43828d150e1208c41d980ad068e01d4417885510a22cfc4144d15997621040b08bad0d72) (ReplayFast.packedGroup 6 0x297e1f18a2480af05d41b183690086015c01942af855e0ad41518af485570aac56d8a5b052a297a56dc2ab05320a7c56d4ae186e22b6623e839a8557297456c82ab15c5034e0698aef15c20a5457440d381a62b8c1508ada81a70a6c1568ad8819f034c06780329c470dd404b474b86ea01243a58096900f3204641837f100d388634987b49c3f17646f74e1d89a62f22510c0d700652876348862f0879286e50d8a1d07de288270dc37501312c5615c829f1629386623e8e1786e20e82691cbbf016e348a70ac5d90af1365e3098d969553143c55448098f262022709c0611951348e6058d231751353e6418c869a47353c63fcc7f1a45015602a80789c230e1c2f083b299370f2c64d4e0f8a960dcc3984e0d8f621f92228c13f07ae11426e1cdc3073d382e09f846a9937049c6fe8c9b083d38261fc84209c0f0fdc1b887a49c0b01441984e03861608ba6c4c1091b1138063cc839e9bff15340fc4dfd807637426fdc0150042101c09681030d56023c21c8307059a22ba6fcc55b043537de0d481ad0a561fc232cc40d0201070e01981c304b5195e32b865906d937d604f815e9be70bec3584023802a008c0d84b37868a01643ff46538ca60a0a59ac64d0d611bee37d830d0b4e08ca1eac5fd0c02115c1ea4b3390921b1256ac2e110792b4e316883c95a32ccc56a8ad30a0e2b42599cb350a2a143c5994b35966e142459a4df186ea0e746e280969bdf15442be4ded8caa1b1a6f5c5e5076537a6200839106d9379e67285c71bcb36e43f74de3824236dc3f24de1861e1b2a6efc27f03ed37762a885789bb71dd43c44dd9880236d26ebc3670af5375620384369ab7356c3d84dcb892a372c033489b91361f0a6e9c0351ba304840414dcf806e37361b784950366372e6df839a9b93101c0814d1f8722347a68dcd1b0e69352e2c0857b0cae352a6e3c3670af137163a987b89b871cc43d74a358f5e320c51a4013816e0fe4009477184061dc23f2c48f07351dc62e6854d098a15a46dd87710fc937063d783989b7f1cf43dc4d3b806a34ea6dec695086936ee0b981889b731e843d94db78f32020a6dac39308d536ce3f78db18f3202126d7c3f90f49356601b8d589b5b127421c4907864a241a6d5c40d02bd36a62a885b88f5b1d4c3d64d9f8c62367a17ac2f5044d351e1bc8d469b4f15343984da580a20dec04a4da386fe01441ec844d0f9636863a98d669b3f068c1214d9d8a9a1e92483c38d120d366e2a681f49abf040c6af80fe9b3319b424884229b2f098431d4d95844a321a6c9c259045d363e6c780c49b2310e421b862b0cae18226c7c00900cd198605b8d768613198418486c49b1b1f1433c4d8b827e05aa3a8c14908f61d42690c04f006e339469080669b1300dc02480670e6e1cd43b08c830fcd361e0248d6c9b0b071425c817a9b0703641f34d8186fa1cc2114c2290456096a0a9c15302aa096a6bfc3c107c9340e0d9804f06ee0f646814d7d86da040c331828a9af7100421a4d5d806a35740d94d79832e00ca6bbc14707f603c269dc1191a76019a02ec54f03e9016e02d805d04b533961bc8ce49853053c6144b41836e2d040cd475f87f2050c078875f02d5205e02488169a330fe40a18d1901e135d601181ae9ae7307c0d94d71879603126b7cc7d013135561928d549adb052424087519ace05ac3b487509ad7018c12d4d6786fe359a3f3c1430fce02526b4c0b70189359e0a480949acb0c1c1454d63812202c2642c05106f6050c0858095190a020a6b0c551192701fc6494d5f860e22ba647c1d1191d357639b8d5b8e8221526acc73900cd1ffe1c687fe9aaf084c022808e9aab15446304d53810635463ad87449a8b189c6a24d4f86fe052c04c4d4d8aaa352e2a98608849318c4124432f87b20cba67ac54f02e633d26a4cbc90c1215541b64d478a9e1e92664c551071a175c6644d3986fe34e26a2c26f0c89350e01681ac9a8309bc1224d0b8662342c6434d3f881e18225cfc7d90f76132a34dc5790d131a6c3448bc9173e182269ec305115d34ee60f80829a73052c04a4d378d1e182269ac6950af11fd63a3873f0e5e320c3fa4d338e9a1d040434d318e7e0222697c3090cc21b2a67ec4d719f934b637c86a69a5715442eb857a9a5318cc41e4d2787be0372682c3f71a090a36182828c9a431e7c39a4d1f8d7211a268dcc830129346634987510129026e04d8c7d03e934560b981f4866f13cc19b4d0588ee107a649c3911925004e2a6817300261eb2681c7350f3e0cba67cc3670b6533d611281f499e30e3c02f8221014533be0ba803299cf0f2c2114ce589d60cc2671c0350105334e1ec87f6999313cc2db4a358092025245ac38d067122361c7805f0145207e0398338901b000404b480b8cc20c2414548078296348c402c00901291ffe2798ca88fef014419747f5812e002c0fa47f38b4a28d23a4c36f0e911fbe1b7839c8d770e5435d47d3872222d23e8c63307a10cb6191832c86630c8c198432f86460cba3cec39111191dde3ce87768f2b1ffc3e840138f2a004a3c0c7950f011dc63ca87708ebb1e543ae47538f2a1d4a3d2c8070f491dbe403876e8f9f1fbc3e947c9901a1fca3e2c80d10151eee40687ce8f571f2440f47a98fee1eea3d0c7f70f411cc640287308e5b201439647a7900a1f122fdc7f50bf5))) (q (ReplayFast.packedGroup 6 0x3b8e2068ee29aef30a44464d138216344c6bb4f29826610f2793c515154935de0858d769e4b18a4272459586e6165262dc49918b53c8e0a8879c9b37002c6cd4edd86fa3b72790c5a70b5e15022cac54b0b293c7e1f284729b83170c1b98dc09e3b1bfc1194f1b837e07a278cc2ff06313c5e28e833e9e2b0f644ac4f1387b20f844ac4f11821a35da364c3030d913c3e331828e9e1b051c1fd844e9e170cfc27983509e1313e419f40f3821a0a040794f078502043453a4e2d808e38b26d6c4011b5934563978d148b6b027c2da4f058a9615aa781c6bf0ccd2e7e2578b9f09dd1f6e3ed88009e031f5c3e64eff85ba06ba6c9c2571b253bf63bd8d9a9df733640eb4ef984b209440714ef783be076c12d4ef58d5a3172779c54d04063452778c305045d05560aa8eef8456223268bc1091a2d107e1fc810f083d0276010812d013a1aaa776c0d101721aaa775c3f91cde383c3d741ab83ba06aa226c14707f611321acc10d06b13ba6096840702013b9e09781009dcb0c0418b4d79834e35e26a1c0191a853b8e0a88c731dc300840824edf86ce15f2727c5811c9e15fa1d0c3730b920e826d8cdb1073901760b9805c9a0b04846824edd87f61cc26c0c3f70a9e3602079c3fb028e03ca633c4850932319a76dc62f07a13b661d884389a7f104469f4ed786ce15fa70bc7b11c2d3b561a88ca89da7007401881a89da30e4c0514ecf847a006a766c35f0afd3b2e2fe860309c50b9609a82e49d93036412d4ec78d2e37b26b7c11101dd165e1be85969a3318a4271458f86aa163a3f3c1090fcd334e0878d188ebf043c3af4b6f844a35ba56dc37b19a50abe1578ada84c309845b740f187f203c2743cca11d0d3a663718e989ca300d47284df5861637d2693c0611a4d3a4e1308e928d670bcc3594e0586f63812723c3851c8d194e17c8652833714240cd4ec58726055418680a29d230b547484ec38e1e0cea56ac62d15a93b0606a8d0c9983188c6604ebf8a9e07e275ec24500353aee192836c9d73101c6304eb78f622bbe24a8aee9d6b0fdc2264d098b1a113a2c7c3f708f2161c2c78e171a12113a759c63109bd32e665c85b29c9b0dbc7264eb1880e04bc21d476780121d9c3ab80c49d5f09ec3224ead892a05aa755c38306713aa65708e219c421982753c38b06d93a967078dc09d47109c1b64ea186e211e41cd48ad864e22b249fc387127d362e0838d8a8cc304243304e9f842615fa6c3c7c30e7a1d746c74d69821235a23b8c0390ee133be31286408313002c0c4489b86e6170c1ce477183a21dc2197c04f065d049e2448dfd024e0f2c44d4a3586ea28d43f24cd586ea1f923f7c1191b0d16ee2e687ee8b6b16ec1af85b496df3a4c66a8d9686ef0c940318cee865f0ddc19745b18b5a16c41b649bf937e2dba74ec60f0a2a0d86133863a82bb0dac1b0807d02ba08c274dc7ed0ba53a6630685170c753a5e0da81d29d2b14e46534e938c2608ea748c2691d1f18b41214e8d8e2209d46454e8b8c421902359c6d50c9a1aca744c3050b713a1e014801703ef351465381ae802700fc00941f38a4e16ca07ac779190207dc0f98357001e03d2742c67b0f8a1fea6b7c3811ade33d2662c63314591ffe1a087fe945333145144e8384de189c1214e818d4215f2652c325064e38ca3e5c2750e0a32923a9c7530f9539fe16b831a9cfb04840434e7b808608f40ef81a89cf304c47354e77825a023a34fc69f0c1139c620083851ce139d620484689c7b012c71e4e73847a07840d44e71893611ba735c0451cd539be247839e9cdb0d942de4e6b841e023a734cdbf07451e0612c81e68b331ecc39c806a83eb153c0b982010b2a1e040fa459380be1edc2cc87e906ae164a672c05119c9030e05b87570185399e1b280329ccb356c1d14e638c4e20f268dcd1b00cd266600a8998991f00e464747eb80a233943d187530702025a3c0c7810fd539861c183431cbf01646544d59896613ea034c37500920e746df806886a71fbc0b6cd590f6503c6140811701e9024e0a1816d0ece1d943b08c830132024c1a9800901e1090613582409cbb137426a86089cb738046fe4599871e1edc3d787e90f4e113c225813f07ae028c19f822109d2166270bc4791c2d39661a88383069d0bde17b87909caf0e5402f84f7195139561b985c3073d22e603f8411050e22e23fbc37b0fed36861b9839c8f1b13641098d2a8d2706b400d8177047e18221acc54d040e0a041ac878d0d261cbc07a800f1bfd334e66980511b421e8a729c3f9021e03c2728c11f0111382e1cf87df0ad11fde3cf8c8300a21fdc04a83d71c15393e1b3856d087539360278330966719745994e4b81b20f8a724c4d90b01391e24f85e70765344e68980829c8b1a5c2c04e43880212746de42f585ea07e26b5c0611ad51e6601d80830f321fba6eac12d1ba9039e03880e68743124c1d04e4180e6038271fca7914fe0a545364e3d809a1e2a71dc08d043938e60bf8bf89027204c0414e3780922cfa50aca1513a931861928c60942b27fc0608a149c6b017c1c78338866f0e3419b4e3381aa0f92718c1af043122e645c81029aeb00546ba4e2f872e02d2716c13f18e535960818d6501fd38ae1b78e29892a0e6a713c02d035d38961bd87f68e5b013c3964aef86ea0e6a574c45d061e1b22571c131011d) (q (ReplayFast.packedGroup 6 0x1c43c04da39b72389240bc035102d21460a4847b07ee368a2d6c36708e621442d6830d093e1b12684c55906d91f1e0a483f706ea123c3a687b10f8e02646848e6e9f8302440594767829235b43b389629a37052468d4fbf8c82328431085788abb0dd40a18cd3012a00443a68c830f5e15727dec19904d512d625a80329f7719743614fb98bb60eca6a6c5e31a99326603e839519313d2e3098d971b1b36343fd4d4d9e96353434784d70b013d2e2bd857d09ae134c7a54f43898a310a6c1c7610ef63d0a22cc4591b053c163038603082512ee2fe860309c905ee018817b0c0e180c25d8f049f6f0c947db4be18292050c5f04fb787060db22eac5890ba90cd64228033066a036c1f345d58d6217543f6c7ed10353ed6601828117c93e3612a824f03cd3aee1ba8f8c9d7336946e28eba9c1f16e42d981c909fd37060068dca9b0f383c6e04d03806a340a658c11d1b0d31ce0a4896297df126c57cc385076520263158a2c8cfb02dc689401380a2004a33cc22b18e517d61de83bb02050aee328867910120a0a135c26b1d1d0ad633e85f50d010a8e151829d056e0ad453d42a38546299c15d8af885470a941518a7295eb0adc1528af4965332c45f74b25852e0ac41548af896432c9c5928b211651359e5708dc51acd2c9e3568b268f471b6c3d14e9980fe3ae26a3c3231a8d154e26a85529beb099c74c40d181a237d27d2c0d91f4935fe06b8d7e9afb01fc6be41bd9ad606f22c9c37d0b25030e08d80c29b1f00dc6c74d9186ce36427d9c65d06d93ec62d08468902f205c6e9496b891225aa7d7c6b50b652b661b887af15b1342e02886b9072216e42d9822109d2342a398c37f19061cc40068d668b2b170c2ca48058f6220143d74d4989a635222a9c17709ee154a6c3c0370912361a7d6ccb904593eae2798d551f5316cc65c89c29f4f0d0449f4825806a08244124f3184123cc27d2c45909c13e8e12b822c9dff303c60685cb1825052e5df8c0b02962ea271bceff035933362d3830d0d892d163148ccd09c92d0e5908b2516572c845a14b2796562c945908b2696571b5c36f86d116552d0e3758b4496431bc436d8b20964f1b5c3678b2696431b9c5a147a38d9e1b645904751823a1d4239ec04f065e1e8c39e8b3e8b5716ac0e484b699370fdc23e8c9a8f7b1ecc39c8e3681e303c43de4ea7881a01fc1928ea69f4308545714d878796361a402c761190620127cfc15108dd3b4610a8e6b8d2e387a708c49f1c2112e60958e6a80a7014c76841c5838a12e427f4f9d828636927cdc2750c461c743224f998476376c0eb4a758a563282157c3af0af90aae15582af14ea299c14b8a6894eb0aa414e8a749dfb29b414e82b514f1154e2a984bc81cb09640724d1f9dfa1d32687c4011a3e343c3ce445b88b611541b64f978d2a387a7cac3c101ae02fa726c6250c8937966f28e4c9f27017c1c78ca892b701f41ca895b18e53e463db8da09c7b15446f447979c7a1e5a3a5c0370e9536c66f880011b61285e1cb80b09127224c639418b942e05944ea403f82e600fc0c54f8d9f1a1e963d78cd48abb1efc1ba848f021e0fe473787a50aba10827c7c1091d593e366418c8110093ade75b8854902700ec4094f8b86de013c0b687e4950b2a141508a749f1308540474f87811a04f2078cc8101e1352626b8d489f0b07440354f83801a383a65bc40107ae116465b83f2896f12dc27e4f818c6218227bfc30f11192e4608e8b909efb060c0bf8f329ef70a540b44f7988e21edc7374e1d89ae38727bbc35d087535ce01a82051ae5385e7038e169eeb170c1a9c04f06a53dce0a880a29b6b10340a88db49ebb1a542c04661828e19841fd8f5c9ae735cc7284f559eaa10f27b8c1731de637fc110827f1dc33b840514c1f9ca2307c59f4f6783fe3d9a7b7c40d02a203fa7b3c2811ecd003e00781fa9edb099c0e94e0b8406153426285cd1c152dee42a87410f622b82552c20316f529be5528a57030629ba7b5c8dd030623a27b4c6050d4938867108e189ecf05cc75f4f65830609827b1c20504022fc20c5c23903153d8601d803f16f93d7e6ad8e289a330ca41b2857d1a3215ea7aec7610f8e113a5c5c10d171533763008cdc9eb715543624f5987a2297a6b7c0b71add3d5e3508edc8d3f1a6476e468d8d1a1a7a633c48f18cd380653f8aa10daa2a8a042ce0101093d5620381329ea709cc0714f518c0e138a729ca8d0a2629326d5cdab020520160a188051ca53aae02c83431d553aee1b7839a838f02f41e841c38386071c12d4e599cb23aec1a74f3b870a126c79d4f4f902e020a68dc37f1a35271e24d89c69e9b0d1419c4f4b8d061822727c6a10afd384e3508e4e8fbf05246d243a19c261f7c1d04f49860616e23c1c27b0f053ade3a08eb69e8f040c05e86089e8b04bc3554f43850237fc00780ee9e0b104c1b64e138cde3c1264ec7b711350cde27983371c2616cc65c8c9c9e831fc40d74659827e196279fc63110793cf66b583df067d346e0248d1a9e7710043fb4f399a8a06ba782c5c11e093cde1998a249b630dd46d84f358a96170c2b54f338a96170c2b44f31844a1fd63fa80849e5f22bc405872681cb09440724f2d8942384276ec407025e10e2498c4a1126135ee24d8d7a9b6f173c4404d31821636da088c1111dba34c2795c3eb02d5) (ReplayFast.packedGroup 6 0x5943fe8abe8f0f0fbc3ec816513d503365188787145e03344f94787957a1e1c55a482f8f0e27823fecab70f0e2b023edc5a506061c2418e827504a63224235884919560c9c2fe8f58883716747ec884918c226da1f4c7090bde16742d3807b06060c741388c8907d23f64424895b004a01e405943e98e120c0c18e82751912286a1d4c07b06061c2418e827504a632241d783b107520fa43ed86c50c0a197c32e841b08d51f6e181870919120c74129827104ea01ec1d783b107d21f6c22f8a1a8fb7177c2d083af109203a45688bed106620ac0c1884c8d932194435818310f90fa63848fe319561b24302865d18c20fa450d405386061c2418e82710586322402983af0fb61ff47f18cab0d9219742d3884912b6009400e807901591ff6181870919120b0c18e825304e209d402983af0fb61ff422f83b114351ff63fe836516651ff61d883a908d63fd4193841a8fb7007c00b807919e5106e7db83e480a70c0c384831d04a20b0c05a80b108361b2411780528837169c44942c38fba0b5c15f870906060c7412987fd0586106c6d58b1b005e118c424441b8586169c1818709063a1ff41298c890fba0b6416b82bf08361b1c231845d1dc6212421c88230bf304740848bd08bd72aac52c8aa70bd629c430e81831f31119e08c810916e1106e2d2859d0d7e22e40ad42c386061c2418e827519121f7416c82d70d921b1457482c308c611942fe836b14490b0e32e865f06061c2418e87fd0d92119c1b641b58e121f7415f8303191206d450782c3141106d61818709191220bc3628ccd0d8e1f7416c82d7057e0a4c809831d04ba09c42d0858313fa20dc4e98a11106a27ec50689f1036a143c4ed8a0b08361b942fc8d970fb613ba4edc59d08b520be3ee82bf06061c244ed83b1105e20dc25684ab1eb61afc2f7441b883628324edc7dd05b20afc3848a0b14221b94609441b93e227f4508850f0c261b9420d8e850c751f76384831a8fb3276c1f789dc8bd706dc0dd8a4485ef17bc2f583af0a89066e45684db202103360db819b0fba0bdc0668a0103361f643dd84af0a12060c30e84ce8f0f066c3ec878713ce18740c1823b053e273a809c26905a20c62772c3ab1ccf14b41a447c79f3a399c6b447538f363b922c3c5b3039216e20e2c1c509fe0ca4019458587ee0dd424787c71c0e161c2c280990ea6113a402c375100a0e7a7aec5510bae16ca7a1cc451e862fd259ec5e31eb913462f186830af1133626685f709a1004e0098bbe94b70a8452d4b3b915a2f2464c4b2396762cf43738b2282bf094c127815ea02309a413881ae8ad315341018568a01f401410a8b6aa01b40141088b6a9f5f0d94194832706b6136c28e8faf0c11402e31583cca0131a0c34788aca00f344449c4fdb84263a0c4058fdb12994016345869d1159400e2ed857c9113195c444500184aa093c0f64e4b88c2392a58dc30102bd2c0e58182a916353ffe2a885db1f7d373601c8dcc8f6b1f043da8ea09ffb113c11086ad0b713fee02c834500f1395e1a88e569ff30efc22f84129fef09c40df81e69feb0e141b64ff387b60cfa7f8c38508120db21d2c3a508713fbe2f284d71fd615f2558cfef15621b8454f4fef8db61bcc551494f80f6010419a406380c613e46544399929e0e62067c0cf01c519d62a682070ce93fb61a88e349fd71a2c3044fe98aa2129425688b1872217644584fe78df237b27f2c2750c853f8e18189c29eb738f47ad845a97971864156823a84df09bc5e54d418c4a3aba313c6271a812886313826f048d036e06d8a2087670e0c1a183b29fc310bc1e64fdf885a0f323afc0b70ebd1fd6112803d04021fd27eec3ad14492d0e3378c12965f2c9c5a18b2e9dab017c1c78ed49d6b0e3c02f8e350a460cfa238c4711e6911ee23d8eb49fb71b3c4aa41d78c1a075c367877710060d827c8c5750d9e2542238c4711f2108660be821898fb31f4711401386460dec0094fd988be270a526ca8f149a145c5464fd384122dfa7e7c32906ca138c27285e31fa50dae193843907a5069e0d381970c6235e41b58fcf1fa93f5e7e889470bd617cc1c385bc9fab199c4564fd38afa13927e8c2ff06392e46181870506392e1608c8b9097072e143368b829d7b010c75e4e6799061d521b5c36b1ccd3f3e1b4836300653f362038403017d3f2e0208ae29f930da421d4ebd83b63af27e3c041011d3db61b5857e96d70d942bf4b6796d6124c5b34ecd9d9a3b5c2374e6d90fa04e401947ed86b639b22e9c5610fda174a0ebc267036a075a798c6e50da62ac254dca9f15361454528417782ee1822442c885024604345e848859846043c5e3487590ea2212559c6d915653c2654f8aa10d9e2a8a43cc063071a3c2243ac87507e221e206fc07301bd3af60ba81ac9797189c75e8e8297170e042a58f3096ef2f2c5c58b769797042c08f8bca93973db44e58c009edb19c43378c4499b333647b64aa986ee13f252acfc7155229542858a569553145c5544fc794b22ab42868aaa9f8b11b451d8bfe9b5736ac0ab4fc3897e3f147e14dab9b5603f27e2c5150a22234a7e1c8d51372144c4d44a99883a106c4b94a9785fa0a2a51dca3b15322a5c2248aa2953311142218a98947728f451d84411485380e60885c3180d36e619983e4973f162c5cf4781837e380a13bc27701ce)))) (q (q (ReplayFast.packedGroup 6 0x7419289b1135223bc67f88d5035a17c60c08be885ab06fc3ed85710aea06742818365065200c400e802b06b60c9455a851505aa19543449005199606c42f8878f8b4213ea2f8c8d100ea07aa16ac5710aea304c6d586db0db22adc3c788d113220b541d587ed0be10b561388031003a0b540d88f1a8f1f0ca419284ff200a09443c74dab86520c944da8cff11b12ade1948325128a33fc4624ab58ae2304c1948325134a13ec27f85a1200a094412a89ad06321b6c4a147db864a140c194819d037e19243ed8ab509f6176c2d08c1306923d6a55acc13064a26c44d985150dca26944b08ee513211f6e32481bf033a140c60987db136234644d988d10d9e09c44a389b48fb70ca419284fb06520c9467f85a111aa235c36788d88c93140c19483250fb613fc128864894e3235c36a88d88fb706742818ca3109d171622b83e0837f140c1b28fbf182606fc281819d06520c942e28ac115a240146d5871519fe3f0c55b89428e2b26c428889a48b8b140c60981bf0b8a30440f4819d06520c9418e825104e213fc53889b083d30d94194835b064a1f6a0dfc503033a0ca419289af19fe13fc12882551bb63f0c55b831d1291067638a90031fc63edc60985030e2a400c7f18a7b09d20d941ad8e850ba2142c2758c07129a26a465c85b704e20c640df8ab5033a07a2742cc130e2a400c7f18639137129ee53d8e8513713f8e2818ddb1fc609d44a4850d1189400e38a850306ca3efc38a8ab71f6f141c28289b8956f0c446098fb7156d3f8e13c8dda956f140c19389b9158226a45688577156d3ede31c8c129f3f195445647159f3e1c542818fb71fc63da47534bcb84be2f2a7f1ce951f3f1c5428183251f3e14244af83491f6f176c2754f9f8a060c944638efd875e0d2238ac5730e2a140c77e857118260c947cf8fb70a1e3e641a6807310ad3ede609863911a93e7e1d783b11f32235c46a86e511993e662878968882f105c43d47158ae2304c66084eb0bb63e642818f690e293e662818c131eb63da6192807506993d8e7b18b7e8e2b25a44b686e70e2a24e27adc96912da1b3c4b74f598f0e23e2275c325182213ac6024f4d9a3a235a77ec329006200746fb862309c53a9e4af850712d13a964dc89af1d0b143c4694ddb86ca32fc32186230af136ae1b2832900560d6c344865519bd346668c89b29acb23bc475850f1179347646286e711a934664d886e71289342649c89690dce25b2679cc1319963a0c670c65515a132ae469818312391b5e0ff86d70a62238a36bc365064e15ec36b8c5f8caa33f261ac491093230d2560cac1137a26e437389488dd31ba44cd899f0dc6265a62dc88b11062e8637188868dd31ba44de86ef13891ba637486e513712e7e4ae896d0dd225925c4c65516d32b444e086db13712d9e48b86e112451b5e47a88ed0dae23ba568cad10dbe1bc44e44b3396661b7c37589cc9667270436a89bc963714c44b24ad192aa1b5c4a64ac1957e2544371894c957f1bc437589c4957b1bc44cd4ab79a32195472e4ab586ca40148014aab84e23f42542c3ef12b129ee285850d11a929c628b88d094ab07042804a4589b2085a4f5c08d124a21c44f5829f1f7a243a518c9a7119e145c4d44a1194220a5c14d88f2942323841528950941f283c470829d121d283e14b829511b9283650688dd12420a944864a0d941a237c15b8932941b0a7415088f2900b123c4024a0992ba0fac500c959194a20fa4fdc3ef10ad25ce4b9897b12e30c9c19283ef108638cc4b849f38c52137a4f8c3d908ee26024f7c85707da211a4f5c871124a0a9c4a841a1872601f42058d088327064c0d0803293cf094c68e49e180b23d324efca85052a0ab453d49db80fe101c6aa496b8c023da208ac3f9022a25aa4e9c3cf078902f605e8d64936f33046fb40bd817a39724adc3e31d4e0f92482cefd14c1224e2e88c1290fb21f427d46198236186243ec387106b161c66185b2905f1c447f247fd881239723f3c40b1cb91f7652a8c248fb7095427f8cb8896b0ca425a41cb80b2072c27f47d98caa188437c86a4856b1ba415a471584e2251a16ac2d50e2a09a478c42f199c20bc23e3c62309bd1e1e48486e71209186608c811d171117ae20683931f3d169630c817f0476376c74b41bb8c3a06ec5cf42b5882e0ad22cec3b10be5122e04f822c88370dcc75243e985be3ef2120c19904810ea6138831685e30bc418a42c38a2e06d60bf826082cb100421c41018e3e0c6a066cd6b067d016e02d80a2812b03044194053858606d4181870919121f7416c82d7057e404c18e827100a601ec10a820f075217bc2d3859d019a11d40b28101109231844ad84ab095a1afc21d88ad078e18bc603809500020fa4364882701da2e840288bcc87d32fcc5de87c7174902562df83a30f621ebc3b08c8307d21b2404a8109174102561ba809501da2efa1f4cbbd0fce2e920b2c4551fc5033638487dd00a60854181901305ae06d4161820f01160ea42f985ef0b4a16742d385a10b0601ec18e827504e209741298c89052616fc1f4852d08361f6c1b18fe31bd217ac05980a3111a011c2458165091a03320b2c16518be125c0664165806e019c3c387350e721e7c3d983a318b605941b78331105e27ba3c3c7d913bd122e0668b670912122c5b445eb8a06019406687870bd6) (q (ReplayFast.packedGroup 6 0xca419285a318dd02160768bc680ef021403b819d18260d9460682470be22dac2bc81fd0b7e175c2f28c0703b205f426689511286060c0c2890f04962fec741867110d2302428f8b7f1fb6077404d89248a3f0c946d98c0484970d8c017900f058a0b745bf824b10e113360ec82470be22dac03b81cd06c600bc18d900f05a20b5c15f8b7f0d92092e081810b177d07660ce8c0d06ca091c2f885790bca301c2eb85bf16d607f403b81cd00620074012835b17d2084474f81af16fe076480890131e320c040518ba904d636c20ecc2470be20d945f48e9f16fe2dac1088bfb033a30342bc85e5180e16fc1928c05010a01dc2ad8951128613343ea87770a3e202c49282a70e9207560ec824b03a9147e60982470be22dac0428077039a0074018851f035d17c6123808500ee07346098365065200c400e802b06b61a24802867f128617c42ba89490fb62fa40d78ccb0caa147e6a2851e8fb705f40c18cf3121d17c64a181cd006200740d685f111c11b5e7b5817f03022462123c19d181a304c26c8be9048e40142b885770dae2fea123c19d181a13645f484d7010a01dc609845712261f6c2b988e302fe244413482468fb7304c042819d181a115c489832719fa0d942be8965173e3e6c3ed4913833a30341938cfd09ae304c1b283290a6214b42be87db137226f436789c1060632d4809892d123a0a845fd821505ae2dfc08c88828fb7304c1b2835b063639fc10a88b916fe2efc0858ba11115115e49c83190a622b0216ac53112d909e618c827881370a045df4085864a30140ce8c0d0136304c1b2831317f60b545b58579201e40340fe85bf0bae17945bf8be91822301c01e83790932021216acc13033a303404d831105aa0c66296852b1a110b560ce8c0d01360c446098ac10a6225b4375896484f32c6c56041bf8dda1bcc4e241bb85aa2714379899e813706746068c13037e026c3169005115a195432d81bb17f60a5c49786db126906ee1888ad1037623bc2ba89b883771b6c18c88f4813740145fd8077039a026c1b2832900560d6c5f48689037509be1f68980837730241e781ba837f01dc0e6836506520c9c015835b0c42351404d90050d120f345fd8c0917d206ee1e582391225026e018801d09b206ba03bc26f00ee322c19d8279105501de3ed826f037606fc6098329064e0c94538809b0df631c418685410a7e37b403b86f30de2265c22b898707da14bc4bc407790ae01dc070409b982606fc3ed8a7101362b4455b8b6911aa14ec4b44b698db6236429d896e956f0d942bd8319137129c63ed826f0136304c2b88b6904de06fc1938c5e8fb709bc0dd809b037e304c1b28327118a29c43ed8ab70df6195467e857a956f2b444a48ab58a7624e2538c09b118a09bc6098575129229c46468ad094e3026c13788c50aea25240dd8c13061a37b45388c8d129929c619386ef1282115c49e83ed127614be3158fde84df026c0df8c130a5e09ba45fc9c90daa2712137c09b037e304c46288d71e9a1bac4698537118d06ee04d81bf182600941ad81bb118a22fc13788d714e21bac37688d3119a175c57489ea84df304c0df809b0376231455a862104de234c36f8f9f11b109be60981bf013606ec4628ab50aea15c480288bd04de2fec15488c0956b22fc462802506b63d3446a86f30db61bc446688d911a631ec2eb89eb814609aa28fc94d15a225547c8894886331b9c36d89cd0aea27020ddc09b037e304c0dd851f200a0c647ac451f8376401428f4233861e08ca28fc09b037e304c012835b0a3e0c6413580a310d223e44e286f30db6267c57489cc91f3304c16a86e70daa2ba44e44869982625444a686cf0dca255457489408377026c0df8c13037614be18c841d958214ec684431986ca14e4299857884d730441128ba883bb0d8c017812d01fd06ee60981bf01360ca419281bb1016196c456862115a22fec189894911f225542eb8525182216444a241bb837609ac60981bf0136077418c8bfb141e0c4c492431998262fec18989ea83bb085c7b187db0a5e2384477826b0db623d440588df141e2fea0ddc1bf03c2136404d819d182600c400e83190376084c67481b083770c640f1841d016a02b41b284d90af63ef40ee817d0ab600941ad80a310d206ec47bc31317f506ee4a4890f11f2250c0dd894490d30ca41ad83250a0214a46d48c7b1bd510760f185e501690c6626c83650af214ec29c8d08813706fc609836506c60c9c20e82710cfe026c18c830305fa199c67e85790a7614e47ad409b837e107433f852f04222fa401781bf083a19fc29782bf06c60b5c08181fd04e200941ad8325180a2efc0b98aab0a3e304404d8ba919ee028a04dc3790a9e0144112809b11ee03b4434451f86ca0d6c2eb85b70a3e15e2297c3650afa14bc5b547db86ca14e4299857a8f97061c5f4441d883a19fe802831a883b304c46b87db083a235436788d9128e09cc415441d837e304c3ed85d711ae06742ad83650a4214ac13a88d10afe233c257861509921f3c408841d1e321f2c45f88d90b22304220ec27505260b5c15f88651186194433f841d1c9a23223edc8d711a61b8c36888d511b209d45c8464991a609c44a442d58dce1bb44cd41bf981a067619483250a0606740df86490fb615d42b88ab7156a0b5428a896119fe231a55bc3290062) (ReplayFast.packedGroup 6 0x3514009894900ee3bfc37dcc130062007422b89390a7a06ba0bfc23b02fd1ba62e288d28ce32fe43368bf48b8b34444b245a5864e0c942e2423b982601dc659417f85ee004c03b8c13006200740bf86e90d520b84171823b0b4a06c43148ccf17121a8a2d2c0770d520b8c609867111de1bcc37888e70b4a23b2338c6c9181d08ee37482f700ee1aa4171803105c20a4c0bf8c13003a06a45a2823b0ce200c400e81a911821f2c467423b91de237445e88e904ca1b6c37886130dae145447a88ed04761bec3c488db0eea3a5a374c17f0dd10c3660989c50db6273403b80131582303c47981bf061a1e1c123820703e22fec499812b18ed0c3618685a7126d06fe479817d1826271436d89cd04ca004c56081bf133e01dc1948031003a0c9c46b81ad035218c426f88ad196a140c28c864b126634641778a11036e074c3b987930f160a0c0f88f590282169c57488b68dd3304c0098ac1037e16944cf46d38c621392364c20317d119fe03b85f1811a086a280c2dd11ed05fe17b817f0a020b542f8865385ba3a0a2f8c2d50be2248403b85331356235c0c18bf510b635041e5897c8a670ca429942d580ee0ca4329862305aa137a329c031003a35140d785f19a2225b2280c17f00ee00c400e88f30a0217c44d581b1035a1fc429c89bd0c6f158c60745f1806200746608d450351140603b832914421404299c62309c914060bf89ab11e61f2c490417f85ee01dc60986a90c421a8c32d82e105c61404299817f0be2263c761884c8be30b842f889171d8620ca2f8c6df05c20b8c018801d0c4214cc0d8829304be187460787cb11da237c65d88bd0dae2fd411d854d0f0a15ac3c987e10ca61f04704417f85ee01dc35482e105c600c400e86210a6606c4351865511ea248c0bf89ad0ac6066a299c32909be13942998ed282ff188403b86a30caa0bdc35482e112460b8c47a80310c6e304c00e86f7138220746078cbb0f7e37dc46c8aa502fe04ac5de8e0917e9140631080770d4600c435482e305c21954609801d08ea1bd43708b6711ea270465d8df711b205fc5f442f7802601dc609887105ee140444385f10dda1b84445888f0c42195435145f18a02221c2f88d4510d517c643d82351046140444382f7002621c403b8c13006200746518ec31d5e222c31186eb1106303c29c866d035e1b245fa450185ee004c4388c130de61bc443d85a511050bde009887118260d8c1948327004a0d6c01782f70a02221c37986db0de221ec44788830df631ec32a80a301fe218c34688ad18ea18b4436886b052a2f1c0a18bb08a03004c43882f700ee304c19483270a0221ec370888f0a431a343ec4501802621c417b8ec310450bde6098363064e222c21d86e7110e07a631283d083b30bfc7a4419b830e2fe2029c56111d1004e0298c1306c600bc18d80131cfe0afc16c810303360c7413a8c5b033b04245df419b86ca00941ad82ff06060c042dc80a304d6240c48586d11211004e0298365065200941ad832500260c7412a82ff06060c042dc80a304d61404481890b1202162460840138636014c0f48077182600c400e832504ea39cc0ec819b011e2b8c095819d014e30246028c0f1752004c5f441d9803a0b6c0478b290a41066e594819b11e50676609805304ea12b4374419b91de1b8c476405383d2304c018801d033a066c18d829300a6023c57182db05a617c4128824f04ba09c473982f7045e177c2d384ad03b10bde17b85a5876212b217bc50300ee304c194832503b2169461a85df0a021b1425d82f68b4b239c46688ff122e16944cf45f193ce304c1b1832706b60c944a3831d03b20c041d88f1f0951014e4f3831b033a304c1b1832706b60c9416c805303b20ec42f8831d06023c7c25545f185b2014c139885f10ae1b3c42d419b833a304c1b1802f0636066c73f82bf05b2040c233888b110e1b3c029888e8337066c7e88271013601dc0f4819d0636304c018801d048e39cc477852111e61b9436788e711ea169c66685ef075612ec2a2452186520c9c33f419b80ee07a40ce831b06520c9c012835b0a42028c180831d0336091c47785f111e619fe16d868d170a219a2f8cc130dca1b3c47388f507621174255419b86ca0d8c018801d057e0b6402986670336086a290c07703d2067418d8c130a420b64058805307620762290c24711b609ac2ef80b0833b09d47e881e90a4214dc012835b17220c743f6830101460672176c45d1081092e19483250f1d07a618d807706ca0ca4012835b064a303412582d705b60b4c77f82ed19fe09c418e8fd11fae07a2176c07718260bb47698c0f0be217cc1d7896d0ce222f42b388ce8ce31b5c5f445f18b9623b428fc9a70ace26f2266cfc314610bb61948031003a03a426f823f0351092e1258c0d00ee00941ad8eff05da133428f831d1fa207a618081e913d6240a28fc329064a094413884ff1d491336125801d011e01dc60785f3075e3f4c47142ed8fe209d465f82ed05fa0c72125c07718260b6477f84cd1106167412544cd80ee3bfc16c84cd0b3a26f44298c13194632244dc83030d9e2702266c02f06c60afc08182d9087217e2125c88310f6222c02986d3111d091e7e98c0e83bb18ac1e841d983b207744d186cf133d077636c86e5139907664e289c90da6266a0cec26b11f5061629b89388137))) (q (ReplayFast.packedGroup 6 0x7c40df86e70cde22fc1258d19050638dc4d4850918490a0e1948eb2837f304c0c2807705ee05fc0c0842f04f2022428081be83e309e46098181011207c411f88f684f301dc609818505ee05fc0c0842f181e02240cf8199061a1b9c4d4856711dd07c628180771826061400982f702fe06042178ac1181e02240be8329064e3d341318279034614640df8d190dce19bc33581b7117e23bc65a892f03a60bbc3b987930f1607c41418f590282169c47c88b284f300c400e8e3711ed06160448077006200740c282791e720ed619486230a56137a13cc3b5030205fc17b8077182609e421887d905ab115c37a86df134509e60c280890302004c03b8c13065200c400e8d45035e0b5431186eb04f106166098e95030207341db8184876b14840c08c1305ee0ed404482d50dd6004c03b83290062007471b862304f309e426f452181120bdc291818118260ed40c2c08905aa1bac2e2408981122884044818102fe0bdc03b8c13030a1b9c2178501181e1b24479442f982610c41708520830b02240c0817f05ee01dc609842f030a10c4290c62d19b60752217c13105ba2ca44774185982601dc60789c50cde0bdc5f885f1040623ba044c2f700ee06140448521181e10bc4e285670be223ba217c089030a12fc29082f702fe304c0c081bb085e18d40098329064e1b9c36d89cd196a23dc33f82e68a6714cc55e89968a671bd437989b88a43304c0c0817f06520c9c260c68d11ed07560ea89a30db6266a0eac6f30dc22722044c18102fe0bdc03b8c13011210c431081d5076a1f641db89a1119a1b8446c43b785ee05fc2188181182632341db445793821b844cb43b791a61bd446643b582fe07de19483270d19075604482f702fe10c40c2818100ee304c3108329064e1a3445687d90cb62d9c0c18bf1052a24a4370893481130614044892112da075468888d683ab060412f817f00ee304c0c18bf903aa2fb429b8527137a26cc2e08b4083ab304c1b185030b9633bc4de81f7086902260c2818102fe0bdc03b8c1306c61bb41db83b5181e159c33781d5086a245c044850319dd075603b8c0f030a159c17b81f70be2238a044c61506420c940c18bf317e22f2c09781310f122ef47b08b7d0f9e1dd405b8089099e075439f84b10e590ed630a86ed0dd60c94599891d132e16941568183085e261c5fc8bf317e22f2c4bc83b50cd604c43c287890e662df43ba84c11aba07521dbc18118261bac374818118261bb474a88cd03ee231a0c2c18102fe0bdc03b8c13030a0ca421883b71e4a10ce4c786f313510ede19483270a66263c3708521135906160c08c13030a26ac37586e70dda269c4d4898f12be07de192853707560d220c2cc1300ee03a400981810a662afc13c4181802601dc6098329030a060427280e90c52115a0c0c17f05ee004c4a1818103ee25442188433128224ec1db88c519761d221dbc013128607dc4a8817f06520c9c346801305ee05fc0fb8951086624ec21889410e92061400981f712a20bdc0bf843112820edc487818317e201dc31086a50cb6249410f8a0e876f004c03b8c130c5a3a0c352894d0caa1b644aa41f780ee303c009856711c206140bf82f700ee07dc0c282f700ee087a0fbc131043506060c2817f05ee004c03b8c13129207dc4a88ac10ac22fe41db88c503060604487865311c10ede009900683ef0ca4193843112821b7437789550a4225320c2c2f7006200743388185076e07dc17082e303610ede17b80310ce200740c28e370526004c4a18077181e0edc487861d0f0e2534291c539194d0ede17082dd12a2159c4704185802619c44a1817d02fe0bdc03b8c1306420c940c289510c2a07dc607866f0cd6159c2af8c2111c21bec4a686e5128210bc49d87870332231428a8c25076e25142918938876f16fc27484af0a8a133c1d587cd17fa1ccc1b783b71b851e1e4a1817d065200c400e8325121e06bc74985250f1225143e78507095e133a37dc0130ce21bec651883a8df700c400e87c71e7107de009867118262b040fb8d450df507de018801d03ed0616338817f05ee004c03b8c13086210cc4a0893b030a252436e86ef12aa1f644a64185802600c400e818507e2253467d8f40830b004c0c2874987e22532338c17f05ee004c03b8c13065219c43a484310c521a944a084df0caa255436e86d9129214ac4a64749802601dc609845712a2303c3378329184a137c3118639129919c60bf82f7002601dc6098363065219c4171874908ae32bc2f98435075624e23a4c01300ee304c4a484571dfd19c617b817f002601dc4708131048d05fe17b801300ee304c018801d02fe19c44a886a905c20b8c3a481a9036218a46678cc10d4633844a44749802619c44a880770d520b8c47082e1121e2d143e589428ce3004c03b8c130e9219c407489431e8619b46074671982601dc3a486711396004c3c7853312861f1c462818303021e1a3e3c53d12711e3e60980770e9219c44e5866900262b0455a8013182601dc3348c0f1a3a1e3c22b89428f1f159c0c1878791c20b744874749982601dc4e58669002600c400e874915821e1c55a84571c6d1e1e60980770cd2004c560894d0dca250449c83ab0be51d26609807713960ca43a485390f8e304c03b8749139600c400e8e951c6d14e6018801d0a5614e471b47498cd2) (q (ReplayFast.packedGroup 6 0x32ac4d34519845a16da141c36306b61adc23442358506254411a890e85070a0c49082a911e50a0e158851881d303a41418ed28a6704ac7c444498ca62712222c5330e52304a220c9c9135a248c7b288d8875711044d183ab1175110622288ab0882229a222c4450892260229fc36306b610cc23444678a8e119c29f4653937215944774235846a0adc28c436b86c60daa31ac60d04ca363431d42f18c1a0994178863a86d718bc1b5461d9272257430e83f192d220fc4ae832507e2255c7608a848c3b059c4518783107d17c63148f9e876f17cc1db85f111f517ce00986cd0c1a0ca419388190f8a174c4ab862f079a32bc20a855b0ced17c6179864d00261b3419383250d661ac421f858307c21e044ac8449114517be193862f1fc1174e1f68a008b9715c429684de88bb0ca4192845c8b8b0aa446f45c18caa188469645338a6625044a686ef129109be17b8973194a0fc4137452f864e14ba2cec329064a140427d43378b3a0cdc4e0459d8b1a16444d7450f9352143c4d2458b864a178c2f3834889d713ac606456791aa141c467456392fa15844bc45238a46222a2afc3650af2367c2be454586ca0ca4193835b1172182229cca7b11a226bc28b89b08a5714a40c1891d0ac22482294c8d70ac2234a280c365003a00ac012835b005e0c942c381c50b65134600986cd06520c94280856113522464130850319fe1342280c329064a24744dc82610a0633fc280452380620074012802f1cda1584441452186521b4a28fc329064e3e0215dc2ef0575146647082ad11b9142e26889b90a0313444d78507134d134638a85050a1626a2260ce03181d119e194832514a911760e0852909fd0bde42582f710ad10be423842f1085115e21983ef9096215c1f7884688670d8c193835b064a0f841f280d908dd10be1f5884a883b3a9c4b043b78b2237ca029c3b511e6014c47643b58a3e15942b189aa8757110c4c643378b1626d218cc58912010c3628180130d9a0ca41928c6f0a36160c4af85d30d610bde1f8897085db155426842e3864e3fc216ac2b115e9060636f818084f30e1c7dc423b8c4220ba0fbc3bf1c95018e1c6806283e30c0c78e41dd86f6342a0eac2031ee106fe1c68336822300ec08841bb8b863baa0c3c2531e7906062df8b2a82ff04746b840ff893a343a076c0730695025636b88cf1182061c45e407780ee208a044c329064a258429288c6810b0c9c31983d280ef025442140138112041c042817f01da01dc07f8013079e0602009cc1300ee004c04480ed0daa06ea009c089010a03b4009890f018220ec6a0893a80ef03b40bf80850112041c009807718260d8c1948031003a0c9c0178621037e07740ea88ad0d1a196c0818113011e07c465d83b51c6107c616a89550dba25220eec1bf06520c9c34681bf085a021476180ed0112004c609810711ee2852089c119170e044c5b841d5837e0214044810706c610dc6a0884a837f02143108089020e01dc1b2835b0d521a8c45c85f882ff05fc04286211f3d05fe0428089020e0d8c0bf8d41087608ec04480ed037702140bf8d41124203044be417f90b602240838085047603fe1b1832703d210ea076cd45010b02240838013182602140dd894d12a21b3c3728955128203fc63b8089020e004c0dd8c13010a254403b8c0f0cda0d8c604843b0112041c009808503762544609894d0d9e255403b8c0f0cde19b4372894101fe03b444f830f08ba1b1c2fe832707a103b6492810706c60c9c0768bc717a205fc17441bb982623dc6098085037e022408381bb01fe31dc0098ac100ee0ec42f781d50d7e12aa0eac089020e004c17480ff06c622b4319843b0bf103fe1b1802f02060bb407f41bf917e1b9c36d89cc830b041c1b1832719da05fe3e8843a810b0224083807718260d8c017817f010a18b40df81031f3e061436d81dd19da075442f41dd820e007404782df11ed06163168089020e004c00e8185011e0b7c41e883a830b00bc044810706c601dc0df810308cd02160098085121e06141e7893b07da20ec652893c830b304c009808903ba255436c8941085a06120eec655115a18ac0c2c0c11275021660983270db60774044810700ee0d8c00e802f010a1aa45c2808f059a040c2fc40858112041c1b1843703ee041c1b1802f030231ec07f8c75030a021448680c1124d021614c8084830b226406088a4830325fc060892282ff02240098c13129a06140c0842d12f605fc42b81d58c5a0ca4193868d107906fe316865b05921a920c0c327201601dc3548089020e0d9400e835b037e22e40c082df011e33b20dfc97b00ee0224351862d02fd06160ea8655115a18ac316818192f605fe060891e8113004c6098329064e05fc0c08089030a06fc0f884c100620074560841d063206ba0f8c0771826061400981f10652137c3148ac1030216740dd41f1837e0614044818102fe0bdc0098c13065200c400e8325035e33fc0f886e705c6346413c89aa85c71bcc194832519fe10c4219899104f3141c60641f1837e0224018801d0362060417b8c1303e20b8c47b41f186520c94044801d037e00c40d78cff030a26c44d484af123e18740be8181002601dc6098ac1037627145e585f30f120eac3e78ea7099d06fe0c28089030205fc17b801300ee304c018801d085e2b0460782791e9a) (ReplayFast.packedGroup 6 0x224106801281cf014c044801301ce083615f820c81cf014c1078541011201d42ad836506c60d6c017826104e21afc7fb81e7020616dc12c821b036a10e416280a701ce09ac41842c59c0617e444141b5836a0222130c08900261cac17483ad011a02d2107c08900260b44106c72b036b0eb433f411197d204440298293034e13a400986cd181a15040cc84d1138a0984490411197d200c4044853b09d206d42df8293034e02141b1801d005e06b40d78e37041e08fc162810305e608342a581111b421ec40b08f331e6a12bc30a84cf0f9e204400986cd06ca0d8c19388ad0c96199c33d870707a2105a179c01306ca0d6c2de82c38d6a22b20dac0890a7602141b2836300620074017822117d206b40d78e37041e08fc1628103036a08342d38fd4841b02241d785bf064a30cc5cc8c3d02321e620dac5bf0a9604441b981b51b41044604483af00260d941b18321171e2f3c45681110cce1adc61b41b58b7e0d941b187b70fd231743568fd4810b0224018801d03fa021406081b5181e0ed429d81d3835a1b220dac08503fa03046078235040e2fea0d3c4e90112142c284853b0acd03060098365201215fa042c1fd0112004c1b280850182099404240c18b1615f2042c0c1039a07f40448013003a00ac012802f064a0adc07481b51da6136c10681d3046a3ebc28f82c3034e021435686b71862315c62683790a0a0224009872b05d611d41d681071876204c5cb866102562f5a161c01306520c9c65a82bd0e4502160e681fd1da60adc11a8089002600740158025005e069c123808f1cf20b4c042872b0da603b42d289ee846b004c19483270d0d083610681fd056e13a4009836506520c9c1ad89b9046a17c42d989c90b121a1c613420d83fa0adc14981d3041a08d62248c0e841b07f415b829303a626e4274836506b617c42d989c90b12081c62b41d383fa03040e680e9036a136c769817d056e08340db80130d9a099c0e987730eee1f5c401863b0bee184430684ef046a17c416189790b1225fa161cd290a5e115a11ac32707a225f20dac1fd056e0834060866b097614840da8293046a2a5c50641b585e60b0c0da42f383fa112471c891e8587004c36682c31242159460741b580261b344dc81b5123903060fe82f301820ade044853b0a5a03a2060c3f10112030429a8c0c81830bcc20e83f10112004c366832911a6235c46a8565056e300428684e50a4218bc46088c91e960304328882b10ca230c07682c10e551436469841d11ae159415b8c0103fa004c366801d1da6147c3258635118a1416169808f048d0ade469841d11ae15940fe80e90112004c1948327056e0a9446088c30c62148465a8faf0d52236220ec4e90112004c1b28329064e0d6c2e5865b0a6a234c2f885b311b2162462b8687040e309a179c41d06ca07f4179441d8112162c00943f183fa0224009820d0b160ede1b282f38afa09968048012841b140c0fe808906ca0d8c01580e9013701d472c408985e6004c10682f306520c9404d852504ca140c20e80890ae2196a044c09b05e60734132850306520c94292841d12d214144b7808900261b344b6864d07e21c7c1db893885f7004c318819f1f9d026e28682650a060bcc00986cd064a231c4b48f990a2a25844af809b0496356447d896f0b06176417d865b12da19342f98b348a1b0bcc009820d8e361c6430e411f823e0834043426585e6004c13285e918190996286859504ca0c9c19283e112b20f64602426585e6004c24a895d0e261c6438382648b2b14341938325186e3c4c615458d9752146e1358c8684cb1c7c00986cd04c91416179851b00251196193832508ca38cc28288268a1b0bcc009850d0a371c0438383f08a1b10fc17980130d9a14fc38987190e3e09964b7896d12d224e430682648a0b212c0b3883a88cf09ac2ca431f802630342ee8c1086333e1c2e2430d866e240c19b831912150bce23389570ba6119c4ab8a0912ca004c366836506b61c74381870f127225bc4b682f30c9a0c3418f88c70a0a25842d985890a1a175459a83971036380c74d45058a361672186c0130e1e25b4381896f0c9a1c7449c82f312ca0d941ad857912be15842828c530dae0c3447d85b90b1a315a36bc96f12ca0d941ad89610b661aa62c48c568a0b259428185050b3a25822e9c5d312d10f4e00983270c561b5c1e9458582921612233c32708ce0f42312c6a910b5119e317862508cd1b7661883d91899119e23383cf0026257c4b2856112da18ac36bc6851159119e1e7801306ca34d41938325186225a44af89650a22314c23380ff07c23c54626453d80ea14f41a746b38d6e22b229dc3af0a750996132863b0ff21aca369c97d12f2159447246cf86c610e41e743ef9a1a0fba35fc2d71c751196193832508ca0f82358c2d71f0d1aa64298561109903b61d680ec8d4b01cc1a74419882e25f44458419133d105e54c841710ed1a8e129894a8d1b14c42bc44cd86520c942858cff099909be193832504de25cc17b899b07d638cc4c4465b865227ca17cc88f10da220c43f82f90ba907b603a81ec89bf0ca429884de8a1f196c33845098a1e145428489b08b9718a42e5453b8a763da22e5c3290b9519fe1928349069601d42a046718c4222b216cc2d90635171650789250b8a2432335c3291e4903b619280ec8ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x9940294077802601dc804805280ef014c044801306ca0214384857d0af2026c06080dd00ee066429c4077810a0d9402980130e1215e404d80c10afa1c2c0448329003a00ac012802f064a13ec0e286b504b20944456811f021e037c03b40dd810a0d9402980130e1215e404d80c10afa1c2c1b18329064a037427d86b5115a047c21a8c43021e106206ec05300260214384809b06ca15f4385805d06520c9c4d9891b01ba0ae4150887f125632d408f810e81bb01744d880130d9a014c04287090136246c6cb87fb0f8a26cc3858991135e0d942bc80c10afa156c15a8c2512ee0b5c1b540c180a6156c02e808900261b3419483270a06135c28e8cb5136226cc48d892b0ca20a847a5408580a6156c0098365010a140c2f1857d0af21c8404d80eb0221026e13483650afa0b442af408581ba022400983af075a1c82029c05301120ebc2df805d064a02146028c0706de37941ce8b550f5e1e7c7028331175200040528db316fd0216044853b181e00c400e81fd056e074a029c05d0112021404d80530a6a11744d788eb0c6e2692029c09b010a01740448031003a014c28e89af11d6303c2b289b30cd606a4675808500a6017404d80890a3a23ac4d78c0f0aca26cc018801d0cd606a4060809581da213a029c085012a014c6074095981e021400e8031035a004c1948327012a18b4343824304da1b244164095810a007401881ad012a2fa204dc085013603a42668c0c810b022404283ad002609bc1e9872b0d7e1b3a042c089064a0d2c6038085011a07f45bf8107011201cc19280870e7e1d043cf87b1180a01741b7832d13f60e6a042cc0f010a0224039832700ee0f44315862f0c4902160428c068183004c10d872a810b0224192834b0182029402e808508ea03941b7839b0f5e1e7c7028ba881cb0c9460240c1864a30140fe805d06de030419887a10f660e6c23a8084818300041b7808508ea20545bf4085864e1f44137405d836a039c07280850112004c366836506520c940d3805d11de23cc060857d055e0bec306852d0c6222f41a684e3036e099c1b0806502fa3bea02ec01300ba17642f184ea80bb03941b280e70af2068c12480e506ca039c2bc851f0c9618c40d3801d05260b4416e8f890a8a0614073805d00261b3444388710c6a222a073c013201206d2072c0e5020e02140448013064a06d40d381cd0b7e0ebc2f180e7069a0234039882c839b06d40d380e500ba004c1b28363064e07342bc857d01d61cac3588edb086903ae2f7808901da20cc04680130d9a079c4bd897d0c26365c3fd87c5041a3e1c358813505260b2c49d80eb0576249a106c0130d9a105472186810cee0ab4325864d127632b44bf41e7811203b40098327064a187c42d81e71c860f844f741e7811203b404680130d9a3e1c358813505260b2c41d80eb057620da0e6c0e5036a004c34b8695010a022409e808d1c8220b20dac05d181d039602e80e5181e069e0d3808509d202240da853b0ae635920dac1a70a0602241db8a7b033301d45d640e581ca0174607811180260c9c2f1811100ee0f4408fc3650c5618bc2bc41119c820222072c089064a1a9402e8c5300264024044836501ba0ebc072857881bb0c941a4808880bb0224192805d01ba0ebc73340e7864a30e461787991729037604480dd1c82214a06ec05d01120c9406e853500ea0d3a06ec05d09d202241b2835b01ba17c42d980e681bb01742ad84e90112004c1b2836306520d6c08884e50a4218bc08f8e030b6616dc35c822104de03b438585a504fa037425280b1087604b40838d2281bb00940178229013e037208fc089075a09ba088ca7b00ba02140be811111de23cc45e8df5036e3362088c089002604447018faf181904460448013075a1cac08882d71c820392088c01301120eb4390872b06060c9445086a301ca0fbc087c363086a1ac2072c089075a0dac17b405d89d2069c02e811101ca16fc08785411819043e2df80890cfe022400983ad0e421cac18183a881cb04440d3808900261b3408780531372269c30784af023e133c3dd87fb1d3a365c31d8529123a097403a819903ce0394429411f82fa044408789bd00a601740d3855b09d20224606854117f6073410f88830566252432480751f1a0c5a087c089075e0c941a58013036a177402e832517f63014107810f0f621ebc3a08c83023e2dfc052858c836b069c6064111822206d40d3831f09d219fc04441b5841a19a404281b508e2083a0dac20d00ba069c2ad808509d2004c36689b9134e23b4257860f0432234c0da8e9d10021f3c267817d0ca63a4410dc62d1f3e111210cc60f00261b341f4891d1b2e20043e78219099d039e0738e02813702241b283630056026a106c4e90b7e022433f81118112039e1d683d304dd017611a81a709d204440be80e7063e083427481a7022205f40738293010a004c366805d043623bc47082f111e5086e2c18089075e05f41928df904d602941a5405d89d2069c088817d01ce021402e820f81120ebc603405d8b0616fc02e420d811213a40d3811102fa039c29d83af0b7e02140098709181a1774106831f180e164402ec10f0f621dec02e420d8526004c36688f505a21102087c32511360e741b78c3281cf004c1b1802f00a6039c10681b50e560b5c081843917aa310c0878522841b) (q (ReplayFast.packedGroup 6 0x2d420b1c163190d06ee0488a16822f09845bf8c0f1812045c1568be9056a0ae40dd8bfa857304ac36481730a9a0a0c6058cd5056f1ec43d7877b190637fc6d2827f0cb10ad615680510aba2efa0ddc11d047206ea08bc11705670e5c7e0428386de0c8c1fb87ad0fbd06ee24783cb0f861d7402941178506123c1b783231f160acc15a81bb1caa1ec43d78b51168e1dec1918b4b1b02351c5ac83f50726045a15ac36f16a238345af877b06de0c8c0b982030a9a3bcc6ff8daf1c0e088413f8b4716963b8c5ac42b385060abe7c58b5c82db0e440f3826e809f013c0b6419395b63aec0c942ad814a2ea2141cbeb1b9a2d5a130cc0916fe0984141428f84720f2c02942618082123c1b787e50f621efc5f4828f17f63e2403b812b04c10a3e3d88757024601dc1474283850637345aa428f8472014a141c36f0fca1ecc39c8b7316a109be1c88c97036d09b675d8bbe84cf361401940df81be2fea132c51b1775098620f8bbe8327306c10d8bc28027004c0c941a18026068212ec0131111092e0098ea28487004c7fa41c38026070a06dc01301b5033e00980ce846b004c4a742298026326210fc0130669086e0098d608433004c22d420f802638f2106c0131a9107ce0098d7883d3004c2d841e78026195a0eec0131bd107560098d7c83a7004c64941cd802621220e2c0130fe506de009836c831b004c0c64033802600ca0dac6b9094900962318024834f07fc67a41a398fe34e2088c5cd0221066607f8436831736546e2889a830b0f2c1cc41838f621efc08a416399061e9208fc5510bb2077208bc15103a904467bc8674821f199414740ed87ee11e421040eb8e5e3272074c3c31cb9037e0ff80de80b7054c02d40e782e6080c2a682f51de503966df8ea081bf089463e8cf481bb180420940d195f62c2c36d8b0c81970b7c74740c7844a386a060c5d11101026e0c5816702c6277204ac3bf0782355455440898c5e2672042c3f90ec501de1e58c0880bb37241648edc80a7032c00180c6806301441bd8cd300063212017c895016100ae10e89f8804b004c4e18fb30d8d00760858d331f39004e192808900a6004c29b8efc802700bc00e860b0112014c009855b09be0c9c1e8801d004a26ac30d897c804b007430b80308027004c029802b0e060094605801d0c160302015c025005e007430580530112004c193832500560eb41a488ad0a620bb4626849d079a31141e4897d006318544ba402b804a00bc00e860b00a6022400983650e4e14fc13a8c4d0d1a191a012c0530112004c1b2835b0056009437c81f30a0100960158365004a007430580530112004c1b2835b064a14c41618834805700bc018802b06ca00962bc8325186210fc00e832707c20f64012898a805702241d6843f003a182c029836506c60c9c01583250a620f8472c86470152057c118826b112e23fc22188fc806300743058053115a10fc0448013064a00c41ec8349186214c41764031803a014c0448327064a00bc1f08349131614c4012c61513050076029808900260d94193835b064a00bc00e8719075a1c0c1a485310a4e15e42d98031087e0f840128c3118ae0f644c389850b122632012c0310026014c00e871906ca1c0c1ad8089064a0eb41a485270b6611d4190802507b230cc61585c31382111c20d40318026014c00e871901120c941d683490a6203b4017862500620f5c0098053003a1c641b2870306b6022419283ad0692149c2d9802f0a6215e423a83631862313462b8c3b06f211cc18683370736027c3d78d4f177100c60098053003a1c641b28089064a0eb41a4802f0a6215e460780258026014c00e871906ca1c0c1ad8089064a0eb41a485270b6618f40178363064e0094018845907c20f944488259115a199c778830d014630cc5dd8c3d188e368c66a403180a60224192801d075a0d2429880130e3200bc04d401d806200bc029808900260d9403b85310a6e18f42bc8095018200740688c4d013600bc02e832707d61f442b1808481a30d94029808900ee14dc01785310af20c9406883d91862120402e40d18026014c03b863d011214c404a88ad0c96149c29b8503005e1b344c3898b1302260c4c284770ac212bc33b84c90f2a203a060c09500260a0c456409580260c9c19283e10d6610ca03bc053002601dc219870508c901de0298077064e07a4217403180a60224192853c803b00bc029808900260d94018801d064a14c431e8579035e22b4141809517f22fcc5fb83d90137261c4c585611305025600980530c7a22b414180890a620c9c04d83d10129026e48a89830306232a04ac365005e15e419280850a561b72042c98f07d625d2017c05301120214293850300261c3c37c84330a7e143c38687110d9a0d8c1948327005e0c94338868707a6192c342842f00e60d2c1cb8095061a03441d5810518822f4c5ff811705f2398c18c40958026014c38683650df20d6c04480850a4e16cc38784330a7e0c946238c3313e2313a042c01300a61c3c37c843300ee0f4c217407781120d941b1802b00e6396202ec997133e15844c7405381120d941928053010a017403b83ad012a15e428e8348812b0174029801306520c942ec85e309f501de02e808500ee014c009872b0e4a178c125405d810a01dc0298089002601742c5872a80bb017404a8088810b) (ReplayFast.packedGroup 6 0x3ec1988267166e303401e807d04da083c6048dd10e821ec40608c130402030a136cc0b177e34c457042678aa2074c1334201844230245bf8121007a08040418de30e8e0d5468a426781f60c646058c09066e2dfa07dc0fb180d06163a287c10ed21cfc3d3812102920dfc1928d0481f72ea419880b101f601ec10780411f42276c6058bfb064e2efa07dc331166e303419880b10aa201ec63083f5008203ec768832d1f12224c08383490f621d840c28bd10286345a0c2c375091e061207dc0fb04da302207dc0b10662154403d8c6100820e3402c821b094a12541a487af19061e9c605837507ea01ec2a881491c36113c11086ad1b5217642de82c306362ae407d8266869333546044337807a0dc46f143358236258a198c1c718090cbe246875e865b0104299432b84722fea194c0771661064e18d84ab03250c9e086880715b10c96795847a859317642a88c61071a0b142bc86830592104c1df8878822b188c32340f1816e03c408a432384223b3a190c1e719950c7e34584128633101c114430d8d6a1c8217dc2bf19fa34aa17cc6ef15050bde3b4896285eb18bc7a883d085e7085474042f1845210140b184d509ba2cea170c0db07cd0b762938a2484df0afc13742d1829a053c75e8c291dee3b3a162cecb05890b26209817b078600ca162cf050826180427142b780e6289215ac6fd1bd90ace7d685b6855f15e406ec1e701ba1a9a141ca5714a6144452c4265806602fe1e180be846f086c363814f0cf2008407e42278d72127c2374203845206843fe41f984aa330c65c41c7809e301a0dcc5511aae176470f86831da215ec72e840f026d013e1b78f5f009d068e5588a7e809f013c5bf41998422393a0c5c2290161060e2a885d90b650446108811082c7176416841258032389a08fc5e31c91045e1df83e08223176472240538472049402940df84d6025a061c5511161024e24c8093177d013e08882ad009e030c096808101be355c08b40df8506037c05281111751037e088804f0186101c06f821b0452047c5d540df809e030c1cb8b55181e02cc10185cf01be3c8c6094141825a101c7ab84390ade009c6af411f8e7a2d22088c04f018604b40888d5703450446607804f00a2359c061812d034639e4203811f0282058c2e78c13093a36b4088843682c7024416e41418316307208fc04f034639e45fd80c3025a0acc020808f03fa101c03d832b023e07741c885490282173c609849d033105061b7839d0f621ebc0b087f70ad612745a1411f80a2359c60541118c5603d60e38d5e81bf1cf4605404f9812060c027811f06de1f943d78c83055a0dbc04887df00a2303c04b80f504d5013e06f8081009e060c1b78111055d037e60480df05c20ab41b787e50f661ce417840df8102013c06f81411811051601b8d1a82830dbc3f287af190601446f3809104ca01446b380c3181e03d610d8c0a81bf020402785bb0b9a1ec40b080f501be2fd207ac48f06de03ae7058be881bf13142b440c3977e373c1798081018639e406f40c383462fec0b182c905e60dbc19182270a9a03ac1ac83ff07fa0294140820702122ebc44d87b10f5e05843bd8d8301ea3cd479981f9028a05040dc8673096200142fd80c3046e1e42075cb5f040e0a042e180eb1d7e002c6f382c5056d089e5fd816305920dbc2c18e290502081c2a681090f621ebc3bd8d8301ea07e40a281410372001411382370185068e04080de82c7303c15a804102c60bcc03d8fa117f6043405280b717523e740d1874f18161e841078ce518210ad60b18c0f05e601ec5aa8d21056a083c6084163981e020408b82f302c63032179cc090307060c5df42e18102013a0c1c36f03061f920bbc551057e0e442bf81b705c21a7420481770361068e02881a285e32fa46478b5485db125470542bf87220afa174c3931ee50b160b18283872e130410141639c5639e426c8213167a0b0c6ab81070f721dac24a8170809f045c0b1804f16fd064e1618a7e809f3024027819319aa1ebc6418da5027e0dbc19187b11b3a0fd43cf87b70f561efc2a68283091e38941eb8c0b072211cc08e86ad0d72304c2e7866d1b320fb437b42af89722fea0c9c2ad1812047e1b787e50f661ce45b98b54809f0abc62982af009e064c08f42af8f1a303a08fc2af18d201446b38c650436047c5ee8c6b0286126475c42bf881615640db42af8f1a3112027c04f176e1e345dc404f857e0abc052836f0fca013c5b142af8f1a029415742bf988a1e3462142b786a62d6a101c35316a9058e1018c0904d6058c5d4426184423bd2101cb7f1b9e0ba208bcb7f01bf045c06f8203056e0afc101836f174a2fdc24a839b0f5e1e7c1978260856f2b6c6054203858a0bb45f48aef0f5e320c7ce817304062efc09682b685db01ec1078c0e85d302945aa42df8d7216d43ce42d18aa234d215acbbf1d52302a06fc0df05a20ad402880910b860b761358df0856b0afc1688f7505690b4616e82d085930b2457742dd81222bbc3d78c830a350b461688dcd16be02945d742d186de2e9c24a839b0f661ce45b980a516a5037e6078117058a3044168805117d22d540208fa101bd0b4603282b285970e5c05942c99b8a3e72162cbe9057f373415f42c391ee304a15fc2ad16a90aee0468dac857301ec2008393036d0ad65d18261814a))) (q (ReplayFast.packedGroup 6 0x2d4021818f004a0b22009c02d016a01640218079031e00944df808b19d2093c1298ceb0d1e154c3418609079e02c403e80131bae350c1e280ed01360f6c0ad89ce8027154400983c318c1022e01680b5071a15440c7868f0aa61a0c3048043004a139c4df81af005205d4630826f077e022c2e0823b0e1e191c2dc824f045a027c7e28a3b1c7e125461b408b879e129451240258aa60e3403f8241064201fc1c68551024a357c1bb81e7011603f40d08025091616e2120c5510d1e1a0c69f808b1e8d063e09e80b5005a0a8431382af059201640218241031e01d47b688b51f2a00ca164c9bf079e01dc6068a93152a145452742af9bba176418d82a10c4e37742ec80b5071a304c16482af0c3200bc2d38298855f0abc30c8298859317642a881d309450a9e1648b1515ee0a9c58242a19bba02c418786190bb20c6c11484ad021e0a6c5fe8c0309320a82187c6190bb2086c256885913b90c2e1c681a11ddd0a865508a6d14f20a845fd42fb90163a2414440ed8aa212947f486b9013e03b2093cb9d18d6049c63142998532380216ac12502090b265488a77054229aa14dc9df14ce29cc14d8a68855f016415741d794a22a8454f8aa31536075c53242af871a168464f833e85470e341ed8409067e1684239429f9e120a667988ab3155d0a5e2058f0285070e342d08fd9067d09b669384a284b3053c33c419390b2064a11bcb230f462ce436a8b1e825304a45fe422b95fa0a7458742018926122463541f78b0e08b42dc41d18e561ad469b417982f22fea0d1c15d0b710686187830b0b7106261518a6314b629720c0ca8d14fa1bc4547417b850605ec28b8f2682f72ab42898aa682f329e4530829714fd04a65ff8c030906068a080c551005209ba076c38d0b660ccc23940d386a20ce201fc03f01a60b5457f829d1621032e5cd8c5119363122061cb27165e2c840c086e3165900fe1888b2501a500f67648d6b116900b66038331040201ec016820f071a3554201803d01da08340b1403d97d20804016803d007e01ec10785511d322d647548b4a807f080401680c30aa23b4474c807b041e04a40e8803e8187080403d8d550aa200b474c810f007a07ac10780c302f207444498bfb18262efc605848303fe0a0456480cb020223dc56341798186080403d8551005a3a641078bfb18262f0c60d837109060e6c3d8876101e5030e100807b0aa200b474c8039041e058c7cb84bf03fa30340e88bfb177e302c6dd876d190203ca060c69d0afd00b60168be880d31994145402d807a071c0348b6100d2080401682150182030c76881c7182a305c44981790fc503c634e860880d303c401680c10402085403480c38aa201ec1c881b708120bea034c039040200b476880c3181a074444980691751030e01e8201005a03042a8807b072206dc20482bf042a017c76a84f70c121a742be85a3111a118406140c1807a03045aa41798f661ce47c240c181820cc2094cc1b1d522f0a060c201005a3b4403d8d55018203b61c685510bae13cc7d440c19da2062401fcc13181a1664060402d866200f4016821b007e03b45fd40f1807a2d52076cb5701e22d2a065cac31596023452b829f05320a9c5628acf15ae09a4065402d805a00f4059408b90163a24145402d805a080403d8d5500be09641c6803d058a0d440318e351f2605ec1df81f7043e104c44685fd0116168c6a5402d840200f4076807b1aaa103c208838d0aa233242eb84f319fa08ac6eb85791eba0a2c046802d046d03b624a84a506a20f3c194402d80f6355404685d90aa215dc347802c807f00f401f80b281870d4445a405b82aa0e3427c85a300b500fe01e820100f6355401f805f04b203b40948201007e01ec6aa805f04b203b42ec803d03d6030a094ced50b4622342308fec81db00f4100807b1aaa00fc02f82590aa203b40aa81a102520a240c1888502f103b603d8d5500be096416280ed0116375a12cc38d09e63d7419f865f1ff1060e2bd8cdf1dbd05e618d81eb02f207445e18bfb18260c4c0468f0682f3023418d8a571492292c44988f71f6904a6100807b1aaa0e3401e85510d72060c27b826f0d1e15e4311872108a63fb2076c05f00f635541c68551058a0b24157403f807a00fc2eb81eb0bb2080403d8d55081a030e254831b0312319c1618acc807f00fc061811b1845030e0948bfa807f0e342a8820100f635542078411081a00f401f857b1dbe33f431486691a7e395c076403f8aa2080403d8d55081e00f401f80c304da2eb40bc84f71a7e18c404681890656291a0c4c1d1181905e61c682b304b2256c43c40c3807e08041c6855100f63554206803d0af205e469f868f0c5a3eac0f5808d018505e61c684f7097a05e4159403f840201ec6aa840d071a00f42a8808d007e15dc016868f0c5a062466484f30456270c7ae418983d6030e5378893181900b61c684110d4e34fc35d84f7097a22bc2db802d013e03f201fc20100f635540fe85510af209b4604840d097e00e46058ea10f621dbc01f81d10312030a01fc03f184903b62a8840f1a7e33f425985b704420c641ba8049012e1d343a787bf0e721dfc62580ed18850c665d98bb50f6a03b2136c4d709a6099e69f8d54840300f405a40fb87ae112a072c37519061e9c7fe8e1a818703943bf403d980e2fa407d80a516fe) (q (ReplayFast.packedGroup 6 0x38c03c8333019d022e01680130422005473584dd00e23f9425489e7063a39ec13980291aaa022c72e83bf07762892045c60503de297a038c02d0026084400a8071033e064405d80bd1782022a05ec68b050a0b9a05dc02d03220e342a880bb0d1615c476381a3011502ee01682110322067c1738bc101a1025603d80b080e300b400982111cd612a42a9801509ba010c07e838d0aa2328406980bb04ae01c434585711cba32e460989931aaa02541dd80bc80e300b40098211002a39ac2a984dd01fa328405d825701a612a402c8def017e035c03882e681af0e340168013042239ac6aa80151bde037412b8ca10086154c2a88305050a16f472e80950776033e25480bd81c6289205dc02d0aa6137407e80d304220e3402c8551017a1a2c2b88ec71cba161c2dc825b01760a44067815d03e60b92067c551014a07da05ec02d0aa6137402180fd01a6084473584a900b237bc05e80bf032e01c406d83cf019e2892069c059008608441c6824f1cf608f4014827d017a35543458413077e207a068cd550cca022a05fc0bf182502f610881a905ce00a414886651aa901861ef80bb13a500560098015017a154401682110afe1a2c34e85530c12102403040cb8b02030634e8fea817b00540168203016502d620487e6815f09c4191405b826a0baa011c7f1194e006a00ac05b002a00b40098211016a355c16d8def0b7e301c5df8e21181500560168013042239ac251805b005a004c1088551004615fc345801500c31544630822900f602ba011c01300b6008c03080bd0d16035c20940bd80b6008c0308369005a004c10880b300be030430283c303e602f417340c1802600b4108805b00460184059805f06d20e34209866505ce07cc7ca80d2817b00fc1484061805a004c1088e6b0aa2318403d80ca80b700b400982110aa6154403f8d55081e104469f8e5d0181008e0168013042239ac2a880bd0afe1a74345805b01a2355400ac413077e0d4445a8015004601844cc823d200206f2068c0170052254c0d690011bd902f60168013042239ac05e868b0ae2034472e8d5501af0efc7f680b2817b00b400982111cd637bc05f8d5509ba02cc05e803d0fe2190c173824f0cca0a42068ce87132502fe00b8029136e20a204fc09f017e2ab43798a80817f1bd417c409f953e2a743788a7e80b71fc4692801a807f0c1c777403d867a08da009c02d0026355c01e821b026d00f6009802d007e355c03d8d550426154c1c68551037204dc18d84a901fa104407c84dd03063a7c01e862d013d00fe016803f09ba004c6ab855300b502f62d38f7f1385016e07e8136807f004c03d8d55005a084c6ab838d0aa23a7c2bd81e70bb200f43538ccb2002329c3058023115e0a0c2a8857b0bb20c6c016817d038e156c2c180b3026e03dc0e9888d0952168c5fd80bd00b600fc60980d105522c7205ec0bd08fe1bcc36c8af116020a7458940bd817a0b0c11540bd95da2b9c14a8ade807f016c01f80bd095e141c2658f0109d902f658b829d160d00fe58c829d1611004e01f81750025022e02c8043006603a46aa4013807e15441c681d9114200b400984dd19ae02d402c80430aa604f418d86a3062e02c409281df04ea06a403c83cf01160a2408084a502b6223405e86ff1e6e16ca05ec13d0c32062439085af0fb9022e01680b109ba154c06b8d3f017a03b4186403f816a0164016801309ba154c01f82451e7e094c07e813b137e2084038c1f3017e355201fc0b5005a004c26e8553007e176407e813b14ea04a201fc38d016a01640168043002613742a88619027a02c403e830b007e397c45a818d145601c45268c39011612b41008a88811700b42a981810d06025472e403f816204f430c8013007e00b41018192807f00b4058807d027a186400984dd0aa6154401f85770116139c0b682ab094a2ff424a8178807f02d4009855101620c2c016813d0c3213740c0864704a6049476f80ed1e5e05e401f849517f9049602184dd0aa6065407e8124831b01640218079116a064406d8ef6825300b42a984dd01fa15cc2ec80b1137e01f4114820301ba043c25482ab0251060639581b50e4505d62ec831a824b01f402f82650451032e0658c3e81fb01fc13340dd80b20e342d081c5067d00f62ba832100350096031803c802700b40098025016a01c406e857515a6006a06ec01301ba009405a8073194612b41c68e5f0b4204f430c831b0532304a012c013016a01c40168ddd027a010c01289bf01ba01cc19d831b01f90376009802d0aa60e3406e868f0d0620f405a804300b201c403981af1cbe22d43048029012903762a88e1481af176401685530115004e09e8012813f01d45fd88591606016e5728add052a2baa009c551031e027c2ba802d002602d402181df19d206c40148c6100ea0e3472f85d901ae037402d80b081af027c1c6802d002602d40ef80751cbe168c0ed8d770161027e009818f013e33ec05a80b100b201d445a838d1cbe00b40ef8ce903b6154403e830b18f23b2418d8619115e0f7c06b826d10b237b40c68905025103f60c08a8d15162a3c2888c54813f004c0c7802d0aa60e342a8868f0d0602d402c80751cbe22d405881df061618241ee8c7881170e341204013831e0e3401680130bb215d400d8ccb03ce005c01481ac8027063c0098e8b005a) (ReplayFast.packedGroup 6 0x3d460680f702e60e8c3d887b30f721d5c3bd87390ed6049c09480cd02a2035a066cbbf1ece2fec10a8e13033a0332094c10702620b0c0b841278d2a0aec59e400d98220e5c701855b06e6226c3d887af0f661ee40b087570ef61e9c39c876b024e302c01780c3182600342f68eb507ae03242268bbe824f226c3d987390f621dec0b087af17d200e41b98dcb009a012c7c1806b039e1b242b48ef31e6a130c26382210446193c446824d02a21f241fe8bbe824b2ea4135874a82270dcc7af411183fe2dba087ca2d0671040e11c811b092a2744501812d0862023450289f505620a944ff8cc713f904060a18f8e812f347c04b40fd8b520cfa07dcf7b01dd03e60858ce281ef0e3c02f807d041a0f6c78b8e3481eb171c07a405380a6217207ace691f0903b66588b5481b700e43d887b30f721dec39c876b1de6088406d4003800600246e540df9906037a075cd93071e017c03e822f04a2072419f88450385033e1cb85bf0b9e033a06ccc8301b10396004809681b3052407280d881d3153c3fa40e58b1e386a034c28b0cc601a206dc0671c5a05aa06cc3f70e61033e607800d9816036c0068c13180e11f41b883311812033c02f838f014a2d541cd87b10f5e1ecc3dc81610eae1dec3d387390ed603245df8147089a3c344b3816f07ae1ab408683111c6a0cfc5fd83510a4e1a6439140c980d6024401b8b3f00160024025804d01ae04fc756816f0236098c5fd86991cf23ac45f483c701ce3df406440d7871e01ec20381b70a922234774822104fe07ea067c00d1812302c06d8c13180e0cc40678ea9177d033e23e80e500822ea40a48e7703fa035c59b80cf18222dbc5f440d7975205241b88c0d15c21ee43b58ead02362fec73c80ea819f2cdc02080d701a5003606d8c0b001a301c1b883f7014a2d543f287af1b4e001c6e0400d98160cc420a84a507ee301c23c8ba902920364608838d001a2cdc51a8b54801b052423c83f7181a33546b385cd0f5e00340678e1681cb2d541b88ba90f7a0e6a06ec0eb1819036e5bf8c0b16f6301a06cc5c301b10276203838f025a027412c81d5108a3c2c71a40d9932a361a068c12d080e3754068843881af39e40968eed01c6093c0af863f04e63ba469788af0e45034e0f18ffa81a31a4407a40cf8a920392066c3c71b1d028616b872a804f04b42038fc7004e02cc355814f01420752065cfbb0d86197c0db40c3871e017c357837109061ebc06185930f4e0884274888d08a20cfa061c38f00be1724241837d0d5e1edc3d785930fd21e9c2748597067e0d5c07d40c1809e301205fc0131821014e6a88052817b0d9c20284031cba15e2034c069051201fc0db40bb8dd6304a058c0c3182502be78782fa812b0d747d4405d825e0172045cfff002501c62698fee80c312cc43e405b86be16b201fce53151500b62ff86030d4d00962a8807b04dd004e0e380131809008e1538bfa802700b40098023071a13cc7ae86550bae154465c84d90aa600940c386b9035615046a286211aea3fcc30440258bae0e342a884f319723d7426c8cc90aa637b415a8fe70dfe3c840e881e103560f7406640238026175c2a8802d09b215e2009c01300462f0410740238046004c016802505e23e5c10980b0804b00b400985530aa2009418d40239782008a01ec251056500be23e8c0a8053331421a402380520e34016801313b6154c2a8868918c210142018bc91cba058c74f810f0956008c5fd813302260a6a014c02d0026154c2a88025833239e426e8bc90315008e3198f28802b07640fb4013805a154c1c685510026084400a805900e2044401184ad004a02bc18e8303060207640458ecd054603c2012c02d022212b41c68553004a1b0404580290c120f6c73a4029842208fc34e82e7060e3b32012c02d022212b401281df04223af41c6855304b60f7c0c380290d3a1a2c304840900c100a676b8fb10b010096016804304223af41918d43035a00a4012838d00b202c40aa815304b6349c1ef881e804b08440bb8d5680471544016801300e2008c01f80af02222164254801500ca0e347e8803d004a0c04017403f9aae0b6c74f403d815e0444108817d0aa2006c6a187f119d60af41698e9f1dae1604081894719da075a011c01300e2005401e802300b20e3403a8e5f116a00fc1df8d550452025201fc02d0422154c06585a3018200b4108838d0aa23a7c058802f05a200fc02d4023805a004c01e8071049e095c0118111002a02ec1e780ce817700b41088043035a00a412b855107c60efc630403d802601c400a803d004b00b4108838d00b23bdc0ef85530aa201d472f88b5004a0f7406585a3005e01ec25c8e9f063e355201ec02d0026084400a80711d7a0e3402c832304b600f406a881e807b00b400a8071002608441e78ebd0646096c011811109522894038802d0026084400d802302222164254801500860e342a9855101b20f7406586930d163a7c76b802f0b4e00f43338127058e0a1c6768a9a804700b4009821100e20444011408b8aa21a2c142829680e301c40168551040602d404a8c6080e300b400a8013042239ac1c6855100e2022c0ef819115560c7418183010b7a3bbc05881db03be016411a81ed0671022e0168013042239ac26e80711fca0054021838d0aa2022c12b824f06060bfc2de8059079e)))) (q (q (ReplayFast.packedGroup 6 0x30240698c0b070a126c13580d7181a1fac6028e61076600bc27485bf008607d45f440d7868e37aa069c09116fe04641c08583029231cc04cc765190609ac04c40cf8702160c0488b7f1bfa00ec39f874319061d640bf826b01c90016607800516fd03361a3893080030f2c08e875100021d9a022c3850089012604880490702160c59f80df0e69025e24680e100ee0f3c04b8a268193024405640c78122020405640c3823221540a482f70e89025e1d68a18800b0e041128b8b041200140008096809b0f5c02640c193ae0eb44ee400f870a003a026c48d009902561b38094817f02ac009406780ce36a2052cc950025028613c8012813b176c009409380fe046403d810916ea01f40a48b6c80e301c4648408f84122172035ccfd1921019e1c3801280ab2d546c48bbe809f02ac001404b85c22892020c4a10d3d006e0a4801a805f0d0c73085830272100412184b704a209540e08ef900a9006e0a18b748023126c0b2400f8936271c12e8164800f271c0b2862b145a001c23540038006301a005c0031879001e11984688007012c0898003019a2ea4025802f0376002c0038d570426001c005800f09b2000c0f1801b079e12541cb8013012208c40278043002230140698ad500ee047c2568af2805f001c005800f09b2000c02181bb1aae084c7e58e77020e2cf460982c30126004604883970016004c135400f801602441cb801106ea004c1358aef0232003a008c011181a00bc2e38495074500be04883970016004c13587af1906388c00080090f621d5c0bf8c088023303400881bb0b8e125401783a28023001c005821316fd003e3d887af0e82320c4068082801b1a5c0504007872e002c0098c110022003c0068c09000e302a008c067001a1724609800f0b8e013c005800318122fa46028c0d16fe0e2c4f083db1a9a07f410a8cf517f61df40918759051d001e2c280d9000e00443aa817e801f019c007800b00062fa46058b7f029201047d0811117f5019e1ba80e917d1003e0dd800b001a17240018c13093a1a540b2810700ce01047d08bfb001e2efa006c00d0097002c1cb80be801b01ac025800c80d7012c5f483750016000c6048b7f100a39bc0208bbf0f6214cc3bd81a717f5012e75b8be9092a2dfc1d187b10ef600bc0fe8cf4805f1ee43b580c2801b0dd40748bf51cb612245fa400b981e000c060800b092a003459b804b1821003624a806b1819002e5bf808f005e0034067800b01820dd4242839f0122000c59b81490f5e320c1358e1a80cf101c04e402f801a302a005c00d00062dfc0178495019e302c0058c09073e1ebc15683f70a9a1cc2017c003019e302c005802f073e1ee43b580c71cf22fec05280671751031e00580dc801b00340638c090192000c066c0a516fd03260018489009e301402c838b166e0d146548c1109d239543db87e908cd031e0068003181230345bf85cd055a000c75d8cd5177e1ec41e781610cea2fec0958077023a2a1c03989d8811f0ab4001400d811e2dfc001800d1cf202945d4804f06ea000c6028be9166e0bb4606400d800601ec0ee80c1166e15245fd8c0d040e12542e6800c811f2dfc6088003014a2ea424a8e550f5e1ee43b580c303fa09ac04740c38006010473b8101177d02760968438811f320c3bc8d9b1c4501466198051177501ae2e68e6480cf052419a404d87960fca025cd5b1ca9011620681b680330e4400c400f8502050c2a78225018e1d343b0877b001e03ba01cc38b021d009e0db840307a217fc317869a80331ae42ee85b280170dc4605400396aa0e5c0018013181e002c0678c0b059638bc0768c09009e301400c8e7917f638643d8876101e602745df40198006002c1658be90072302c1b883970026303c06780910b0638643d887b30ef61ce46e5804d009601ac0e780e680170b2c1cb80030026303c0768c091c5e01ec15c8549009e301424a800b17d239e45fd8207001a16fc2e685cf181a304c27982de801b0e8c3d887b902c21dac2b586690cde304c3ce8d8b1b59002e0278c0500be12542008395072e004c6078771181a13cc19f83db120e002c6db83a3182616fc35c849d0d2218f4390400b892a1ec43d980db0ef61ea40838ef3196e33c2001c0ed18120494717800b008a39e45fd8397092a000c6078213004e03845df82811d52302c15c8f0f1416127418d82c3140d000e24a804f180a30441b983971c06226c00187b10f661ee40b087570ec21dec39c876b003203240068bbf1e22302a00cc89b0f721dac24a8c1302520e840fe808e801b226c3dc876b0f661ce43db87e90f621dec3ab8161092a013c602838f06e603245df810d02d604fc44682611121002e0608be9024a03b46048e2f001a303c092838f007230440768c091c5e01ec1cb80cd181600bc07a8c0d1d522efc20381b7001604b40a085bf09560384033888d1dd21aac182801901d5019e09684070d2a10ec1c7807b036e05042aa805f029e37847d28e35067e13d428e8527045e35dc59e8723042a09a40818bfa80170e3c03d8c0b1d522efc20381b70aaa017c60883a30f621ecc3dc80c30ef61ce43b58c1300ce1a542f1800b01ee035c21d813f029a13840b78de11c6a0cfc18885270e4503de083812d12ce2efa066c125182203b46048e2f092a03d460680f7019a17240938c12819b) (q (ReplayFast.packedGroup 6 0x28200fc551013a0bcc0368013070e01ec0db8d57012a02bc2bc84b309c60924317843d075a008a00dc45f1449005e04d89ce801b0244007800d000204d4676801b006600b40568013013a15441a38b37007e00f42bc833b191618840f2854309e209bc00f801700f100f60098387013a154426b8cbd007a191201fc013070e0d1c0698551013a21cc15f82e3043216cc278803f19fa02942a382d903c609dc4ea80f1058500fe2a8809d19fa15e2016c0c900ae003c0488001003600cc045800d19da04d404e804f014a00b405082d900ea027c0bd8be5065e31aa016c00f001a000409a8ced00360244019808b009e029402b8013070e02742a883ad10e606dc10c845300ce161c2d98eab09fe00b41088d01007e303202bc00f0122000400d8033011600346768135013a15442bc80ad009f0f3c0098387013a154402780a1076601cc41a8a2508be21d40db404f870e0eb443981b70432114c2d98eab00c100ce0098387093e013c0098e47093e1ae401886970d1e154404e80ad0d72127c1c383b31c1e021430387290c8e094c3cd89ba8063004c1c38551013a16cc2bc87270e42147413a8114803700340078013070e024401884a70066006c027c0d70159006e007800d094e0284048800102b233b409a8013070e02742a8808b00360ecc039807500c6012e4e7817b17c100ce007800d0062129c00983870066035c05e4033801e1544009809d0af237bc0068031094e028404883cf011601bc05681a5032a0ecc0398057009500c604880ad001e013c3418033006202440008159001a33b409a8013013a034c1a3870f0e2e1bf4033828d17f603442a381e304ee0172068c4d90aee092415540bd81c200040068ced026a0244049c00102b201760a589ce809f003c2a8809d0af200c401984d9042e37ba019c031012200040ac800d079e33b409a800f00260e1c2a880330036017402781b680bb1a0c0098387013a15447828413077e3aac70786fd0b82024a00dc09100020564676813501c2273c0a18149003603445ed403381220004006800f002602742a88def0af201bc0d284d5032a015c01980ac80af0244000815919da04d4027c14b10c100ce1c381b7009e20d40fc86b508260f0c019805703961462027ceab043e3982018c091001e02742a88e6b0d2e07f4108857900de02b40068b371812000402e804f006101be000800d001e004c1c38551058a04e40db4063906a07e46f6400d801a0322024c55100260e1c0244055868206fa017c013070e02742a881b70496025421480279e6e0282006c00f002602740008091001a00bc107849b0d7a009c099805500da0b0c41c4027802602742a886a11d0235ec2bc821105e90036007855100260e1c04e8001012205640068133004e01b418d82c300c606dc03780d3049637bc522857880df100c1f0840500260e1c04e8551011601bc2bc84270852024e15b80a080df039441a406d8026058c34a84a101cd009e099809102b215440098387013a3aac1a18e6107663cb427b831b0586018c0db824b004e1a6c20180bd049231b450a406390de024c44e400d8122003c04e85510d4215e4031800d0aa2004c1c38139009338740db400d8aa20274740821100261a842bc83871d9620d40fc86c709423cb4036807300de039c16b800d1452188c32381b709c6094c02440e7887210f450e83bb07a10396363809504aa330a031c551013a3a0410880130d4215e459b8eab0686398403183b31e5a13dc271860107aa0f8c7d1806681bf081460f40dd800a033c62787ef16c9033e0028b9880a300140488c4f00a235b2000c001019d02660028c1d06fe052404880990669002e002800a8003003c2a8801300fe0e1c0db8407043630240008c0a81b704740848bde81b30f3c4ec80c38796311a059c10917cd025e0a1814917c5021e08c810916f102161c3831b0d461d4c2f086b9093e3844236846f077e36e467c405586361d4c3ce4031824201540188c2c80bb2e4c4288b8c80ab02440a58d071799013e0c28e7c8023271c404801080933f3425a4043875a27a2017c49b01a5003e00780ce803b0014055800a801f010c00e8049009e003c02a80e10006126c2ef8fa7005d003e0488043003a01240278139001e0152017c49b027207742ab812d005e271c0088d910c5603fc1de85f512d61394609805d059a125c50189f9145e28cc0cd400f83ba04b404280b30936003a042c12d01c20e4420080b30936271c0088dfb0d3218ac3208a2d143611a407e834e809f01245aa814518150126027801c80873024001801d0156025a00ecb7f181e010c04080cf018601240428fd30272042c00e8087180a1cfc1a18e61100e302c5f7859b03b902160248143010a3022024c049177d030e02480d901862d5206cc8251699034640b8b4e818f00145e28d8916bd030e08580351e9d0126021808100fe031c06780d11812101c123811910aa030c39f8c0b00920d0c79d8c048093126c57c8e11039a304c7388497027e0122069c347127d0346090848d082a010c067803b1ba21d140c287690f8201dc60584231b3205c43348c130622178435c849f0e4d033e0028c108093334404340438102358a017c49b1cf204b4007c0d1001d00160028003009202ac5aa40058122033c5bf8003000a01241c0858316aa) (ReplayFast.packedGroup 6 0x4c604800b00223ac476e801900010046005800718162efc1fd813f000600343b18b7e8017001c6058003002630240188b55001a00dc5bf800b0cfa2efa005cf451d623b7405c800189c20eb40004007802a000c0098c09002e10040188b55003e00e4738800d004600cc00386c516fe00d4070811900162fec34c80411af62efc1e38d531ad1002e0098c090006126c01080171ce2001c20080230d8a2dfc00882930266002c34a81f1181e082410e801a80170a4c00180131812005c73880070802008c24d80211af600a41e3802f001602245f48069126e0b5200fc00300622d5409f801f177e00fc640800f16fe042c01a80830e8a1da40b5849702d21d0c3ac80b71ade23c417780fb04be00ac69d403f800600c45aa803f001a2dfa01fc73f003e03e45df4013800600345bf803116aa374c3a287c1082a004c60580771a09004e0018415002500f62508dbd0d2a3d52003c139000d000671a80008073223400040339d8a0002011c13903d100866ec8000803f05440004019829a000200bc3890001005602f8000802700345bf80811812004c09a803116aa0484246806501c20302009c001181202a45aa8dd30e861ea4009804d000210340118151072636d42398017093e0c2477040138272000400180a90026005400f8151081a0e4c01180171afe04147b780e1003200cc0f485eb0b3e0eb45098a1f0176288a00fc1390002103400f8f93075a07a42f5401f8002017c3ff801e802b00040a88393014600847b78003020e029c02380150152004c10d8b551a762cfc39b87bf1702304c5c1849119cd006e4fc89e302ce27da00ac139000210340a88393093639c40ee8db50fa607a42ab8ee3002a006a019c2cf1a7900c60548000805f181c2ff83d0805b0814728402b8f2e0c52013c4a1008200aa012c49b1db9008e03e8389036d007e03e80450b560ba200ec03516a9006e4e383b91b21006617e82c100d1005e1c4807d06ce016c0038472802b04bc0344013871210340a88226801f000c006c0a70001002e1058052800300045d44007881619740db400580fe101c0db40018002003406380130192003c0008007026a04cc350800d0122002c00a8d7b002e0014067803b17b232146194017870a126c06b8eab1cc201641a1803907be391c2fe85ff09fa095436281571ce10056006800f0002001c09a81330016001404b809102b21a84083805107063aac7308231002a09ac4f240159df231b406a86050c0e3d4c07184fd049e09ec2f280cd0d9602c2009c00d0039001e0068001000a005400580ab01c2001c06d80d8800f0014006800f002a000400580ab01c20244009800702b2025c4e780b3092e010c4f64015801a003c002800b002a001c00b848d188d005e007800d0002002c00a8007000a30643af8bc4800f0e1420080130936001a00ac001001a002c00780050122056404b80150026005c2f280190d423a2c18d82c3146e2aec059863916ed006600b800b00320d741d240198016005c2f28013003e33bc00c800500360da42128c59010e032c14f401f802e002c1d8843c8033005c00583670ada3b6200bc00b0026001404b8019002e009400f842d004500960058013000a025c213802398b2021c24b8a3c803f002c21b83a70037001404b81b7010e218200bc01901ba002c0028579002e18bc5168eab010e014200bc00b0026001404b8fc91eee032c00b8c588033002c0098005012e3eec04c8c2718b21a8400bc087147e290c3688a40802b33b41e780c31471004e2f38695094210e40738dc6801b003c2a88013070e003403d81b70002005c20082e3079e005409b82151da202ac0708071013a37bc00980a50aa20e1c03d81b70116006c2d980b5004d0056007855100260e1c006807b036e005c20083cf05c60afc00080910156038400a8019003e008c31086a7042a01aa011c0130156355c2a8807b05c60afc1c381b7013a024400d80670b0e16cc67e84f3045a095c7c683e51fba151a00fc01300460066009809d0aa23b44723849f0d72006404285270e51005600980ab01c2355c2a8838700f606dc20083cf057e027400f808b004a006c2d98027014a085400a82c319962852013c6290966138a00dc4550035009600980238156355c0708551013a37bc2bc8215049202141618a14803f004c0558387013a1544723849f0d720d3c2d9803109ee1a3c0124017801e15440098387001a01ec0db809d0002005c00f8023026e085476880a5094e025428e80a080471544009838700f606dc04e8022803f00340078013070e005c05580e10aa201ec0db809d003e0f3c01384a7012a01540508527022e2892013c00f001a005c00980ab01c2007c768802700022212013c091001e003400980ab01c2024a00fc55100260e1c03d81b7013a100c036809500aa0f8400f824b08520b74050401f80f602742a880490af1005e007855100260e1c006807b036e0274000801f079e005c09b82151da202940558def094e022c04a806301c2009a00bc01f012200040ac800f0aa2004c1c3800d00f606dc04e8d5701560b1407081eb014a15e410a81e708263374442804b0e1e3a3400b401f801e15440098387001a01ec0db809d003e008e215808d1bdd007e007800d017e03842a88013070e01ec000806d0116007c125802f069e))) (q (ReplayFast.packedGroup 3 0xec6b4875b0e7606cc0024007800230140018d03000b00c45aa4001800600040068b7f00622d54002800901be2fea002c003002630240188b55000200345bf803b17f6046c0038c0b000a00b43a187450eb21da406288a9078e00f416140058006004c6048005000e302c240803101c22d540008bfb023600345bf8c0f011e08243a287691152009c1614005800e00146054001800e302c0008005977e02dc001800d00622dfc5aa80351a2500060098c0900021a8434c8c13000e302c0018017080e00142a48487001a00c45bf8b55006a046404187470e8a1cbc3b4816b027e00e47738221048e377a000c0070006) (q (ReplayFast.packedGroup 1 0x30140d987370e82091c42e4005800a2fec0008c05000600340188b7f1ae62d52002c00f16fe004c60486a1000230140018007181600946bd8bbf078e) (ReplayFast.packedGroup 0 0xc0188005001a2dfc00e8b550002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23038 : (runProg 6 (evenMask 217) (s23038,get4 s23038 0) p23038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h72 h74 h80 h85 h88 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u59 := (R (R (R (R Z6455 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u16 := (R (R (R (R (R Z7424 u24 24) u34 34) u80 80) u88 88) u98 98)
  have u21 := (R (R (R (R (R Z7568 u24 24) u34 34) u85 85) u88 88) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have good : Claims4 f s23038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1101 21),(R Z4983 u12 12),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2304 101),(R (R Z7640 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z247,Z4174,Z247,Z247⟩,⟨(R u21 Z1455 21),Z5144,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u44 (R u16 Z2442 16) 44),Z3184⟩,⟨⟨Z668,Z4404,Z668,Z668⟩,⟨(R u91 Z1585 91),Z5607,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2646 u123 123),Z3295⟩,⟨⟨Z896,Z4624,Z896,Z896⟩,⟨(R u37 Z1974 37),(R (R Z6976 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2805 u102 102),Z3525⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4050 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z5018 u12 12) u36 36),Z1148,Z1148⟩,⟨(R Z2353 u38 38),(R (R Z7688 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u72 Z335 72),(R Z4214 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1507,Z5176,Z1507,Z1507⟩,Z2475,Z3204⟩,⟨⟨(R u16 Z686 16),Z4464,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,Z2678,Z3311⟩,⟨⟨Z926,Z4670,Z926,Z926⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7058 u34 34) u98 98),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2837,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4086 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5071,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2388,(R (R Z7754 u34 34) u98 98),Z2388,Z2388⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u10 Z478 10),Z4264,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1529,Z5304,Z1529,Z1529⟩,Z2542,Z3257⟩,⟨⟨(R u16 Z725 16),Z4528,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1850,Z5870,Z1850,Z1850⟩,Z2695,Z3373⟩,⟨⟨(R u91 Z971 91),Z4720,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2106 121),(R (R Z7338 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2861,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1398 27),Z5095,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z7811,Z2421,Z2421⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4328,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1545,Z5441,Z1545,Z1545⟩,(R Z2590 u98 98),Z3274⟩,⟨⟨Z776,(R Z4572 u36 36),Z776,Z776⟩,⟨(R u101 Z1897 101),(R (R Z6839 u34 34) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2764,Z3443⟩,⟨⟨Z1030,(R Z4921 u12 12),Z1030,Z1030⟩,⟨(R (R Z2217 u108 108) u123 123),Z7388,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z2893,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1105 21),(R (R Z4992 u12 12) u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4182,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5150 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u44 Z2446 44),Z3192⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4416,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u91 Z1592 91),Z5635,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2651,Z3299⟩,⟨⟨Z906,Z4640,Z906,Z906⟩,⟨(R u101 Z1988 101),Z6986,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2811,Z3568⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4058 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R Z5026 u12 12),Z1193,Z1193⟩,⟨Z2361,(R (R Z7696 u34 34) u98 98),Z2361,Z2361⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z386 72),Z4226,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1511,Z5183,Z1511,Z1511⟩,(R Z2485 u80 80),Z3208⟩,⟨⟨(R u10 Z690 10),Z4488,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5749,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2683,Z3315⟩,⟨⟨Z930,Z4684,Z930,Z930⟩,⟨(R u72 Z2047 72),(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),(R u72 Z2047 72),(R u72 Z2047 72)⟩,Z2843,Z3666⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4094 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5076,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2401,(R (R Z7758 u34 34) u98 98),Z2401,Z2401⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R u10 Z483 10) u12 12),Z4280,(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨Z1533,Z5356,Z1533,Z1533⟩,(R Z2562 u34 34),(R Z3262 u123 123)⟩,⟨⟨(R u16 Z733 16),Z4540,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6738 u34 34) u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2700,Z3380⟩,⟨⟨(R u91 Z980 91),Z4728,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2129 44),Z7347,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2867,Z3756⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4136,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1421 91),Z5116,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2429,Z7837,Z2429,Z2429⟩,Z3158⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4348,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1549,Z5452,Z1549,Z1549⟩,Z2594,Z3278⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R Z4580 u36 36),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u101 Z1902 101),Z6862,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2776 u38 38),Z3472⟩,⟨⟨(R Z1037 u88 88),(R (R Z4927 u12 12) u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2902,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1139,(R Z5000 u12 12),Z1139,Z1139⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z300,Z4190,Z300,Z300⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5155 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u16 Z2451 16),Z3196⟩,⟨⟨(R u10 Z676 10),(R Z4432 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,Z2658,Z3303⟩,⟨⟨Z913,Z4656,Z913,Z913⟩,⟨(R u101 Z1998 101),(R (R Z6995 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2824,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4068 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5037 u12 12),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2371,(R (R Z7738 u34 34) u98 98),Z2371,Z2371⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4242,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1515,Z5191,Z1515,Z1515⟩,(R u57 Z2497 57),(R Z3233 u59 59)⟩,⟨⟨Z717,Z4506,Z717,Z717⟩,⟨(R Z1788 u36 36),(R Z5754 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2687,Z3327⟩,⟨⟨Z934,Z4700,Z934,Z934⟩,⟨(R u72 Z2057 72),(R (R Z7118 u34 34) u98 98),(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2852,Z3690⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4106 u12 12),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),Z5081,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2407,(R (R Z7762 u34 34) u98 98),Z2407,Z2407⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z544 91),Z4296,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1537,(R Z5376 u36 36),Z1537,Z1537⟩,(R Z2567 u34 34),Z3266⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6794 u24 24) u88 88),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u101 Z2729 101),Z3386⟩,⟨⟨Z1005,(R Z4908 u12 12),Z1005,Z1005⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7356 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z2876,Z3778⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4148,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1425 91),Z5124,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2433,Z3174⟩,⟨⟨(R Z640 u5 5),Z4362,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),Z5463,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2621,Z3282⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4592,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u37 Z1960 37),(R (R Z6922 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2790,Z3496⟩,⟨⟨(R u21 Z1044 21),(R Z4940 u12 12),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2235 44),(R (R Z7512 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z2910 u88 88),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z5012 u12 12) u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2342,(R (R Z7676 u24 24) u88 88),Z2342,Z2342⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4204,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,(R u16 Z2455 16),Z3200⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4448,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R Z1654 u88 88),Z5690,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2674,Z3307⟩,⟨⟨Z920,Z4662,Z920,Z920⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6999 u34 34) u98 98),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2831,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4078 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u10 Z1324 10),Z5064,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2379 u102 102),(R (R Z7744 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u65 Z443 65),Z4250,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,Z5261,Z1519,Z1519⟩,(R u121 Z2529 121),Z3245⟩,⟨⟨(R Z721 u80 80),(R Z4516 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1813,Z5850,Z1813,Z1813⟩,Z2691,Z3353⟩,⟨⟨(R u27 Z947 27),Z4712,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u121 Z2093 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2856,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4114 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1390 91),Z5085,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R (R Z7768 u34 34) u98 98),Z2415,Z2415⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z557 91),Z4312,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1541,Z5431,Z1541,Z1541⟩,Z2580,Z3270⟩,⟨⟨(R Z772 u80 80),(R Z4560 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6824 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u101 Z2740 101),Z3415⟩,⟨⟨(R Z1015 u24 24),(R Z4912 u12 12),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z2175 44),(R (R Z7360 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2887,Z3786⟩⟩,⟨⟨⟨Z191,Z4162,Z191,Z191⟩,⟨(R u91 Z1429 91),Z5131,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2437,Z3180⟩,⟨⟨Z654,Z4380,Z654,Z654⟩,⟨(R u27 Z1566 27),Z5596,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2639,Z3291⟩,⟨⟨(R u65 Z872 65),Z4608,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1970 37),Z6930,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2800 u102 102),Z3517⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4959 u12 12),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2285 37),(R (R Z7528 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2923 57),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1102 21),(R Z4984 u12 12),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2307 101),(R (R Z7642 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4176,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1470 u25 25),Z5145,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2443,Z3186⟩,⟨⟨Z669,Z4408,Z669,Z669⟩,⟨(R u91 Z1586 91),(R Z5610 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2647,Z3296⟩,⟨⟨Z898,Z4628,Z898,Z898⟩,⟨(R u101 Z1985 101),(R (R Z6979 u24 24) u88 88),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2806,Z3539⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1163 21),(R (R Z5019 u12 12) u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2355 u38 38),(R (R Z7691 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨Z352,(R Z4216 u36 36),Z352,Z352⟩,⟨Z1508,Z5177,Z1508,Z1508⟩,(R Z2482 u108 108),Z3205⟩,⟨⟨(R u16 Z687 16),Z4468,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2679,Z3312⟩,⟨⟨Z927,Z4672,Z927,Z927⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7083 u24 24) u88 88),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2839,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4088 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1355 u89 89),Z5072,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2389,(R (R Z7755 u34 34) u98 98),Z2389,Z2389⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z4268,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨Z1530,Z5323,Z1530,Z1530⟩,Z2548,(R Z3258 u123 123)⟩,⟨⟨(R u16 Z726 16),Z4532,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1851,Z5871,Z1851,Z1851⟩,Z2696,Z3375⟩,⟨⟨(R u91 Z973 91),Z4722,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2109 121),(R (R Z7339 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2862,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1399 27),Z5100,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,Z7814,Z2424,Z2424⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4332 u36 36),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1546,Z5443,Z1546,Z1546⟩,(R Z2591 u98 98),Z3275⟩,⟨⟨(R u16 Z780 16),(R Z4574 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1898 101),(R (R Z6844 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2766,Z3446⟩,⟨⟨Z1031,(R Z4922 u12 12),Z1031,Z1031⟩,⟨(R (R Z2219 u108 108) u123 123),Z7390,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2896,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,(R Z4995 u12 12),Z1112,Z1112⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z2946⟩,⟨⟨(R u72 Z285 72),Z4184,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5151 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u44 Z2447 44),Z3193⟩,⟨⟨(R u16 Z673 16),Z4420,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1596 91),Z5640,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2652,Z3300⟩,⟨⟨Z908,Z4644,Z908,Z908⟩,⟨(R u101 Z1995 101),Z6988,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2813,Z3572⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,(R Z5029 u12 12),Z1194,Z1194⟩,⟨Z2365,(R (R Z7733 u34 34) u98 98),Z2365,Z2365⟩,(R u121 Z2978 121)⟩,⟨⟨(R u72 Z392 72),Z4228,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1512,Z5184,Z1512,Z1512⟩,(R (R Z2486 u80 80) u108 108),Z3210⟩,⟨⟨Z705,Z4496,Z705,Z705⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,Z2684,Z3316⟩,⟨⟨Z931,Z4688,Z931,Z931⟩,⟨Z2054,(R (R Z7113 u24 24) u88 88),Z2054,Z2054⟩,Z2845,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4096 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1364 27),Z5077,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2403,(R (R Z7759 u34 34) u98 98),Z2403,Z2403⟩,Z3105⟩,⟨⟨(R (R u10 Z485 10) u12 12),Z4284,(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨Z1534,Z5359,Z1534,Z1534⟩,Z2563,(R Z3263 u123 123)⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6767 u24 24) u88 88),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u37 Z2703 37),Z3382⟩,⟨⟨(R u91 Z982 91),Z4730,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7349,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z2870,Z3757⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z4140,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u91 Z1422 91),(R Z5117 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,Z7839,Z2430,Z2430⟩,Z3160⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1550,Z5457,Z1550,Z1550⟩,Z2600,Z3279⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4582 u36 36),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u101 Z1903 101),Z6873,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2777 u38 38),Z3475⟩,⟨⟨(R Z1038 u88 88),(R Z4929 u12 12),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2224 44),(R (R Z7506 u24 24) u88 88),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z2907 u88 88),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1140,(R (R Z5002 u12 12) u36 36),Z1140,Z1140⟩,⟨Z2325,(R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98),Z2325,Z2325⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4194,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1500,Z5159,Z1500,Z1500⟩,(R u44 Z2452 44),Z3197⟩,⟨⟨(R u10 Z677 10),Z4436,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u16 Z1622 16),Z5662,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2660,Z3304⟩,⟨⟨Z914,Z4658,Z914,Z914⟩,⟨(R u101 Z1999 101),(R (R Z6996 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2827,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4072 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5038 u12 12),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2374,(R (R Z7739 u34 34) u98 98),Z2374,Z2374⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4244,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,(R u121 Z2516 121),(R Z3234 u59 59)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4508,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1799,(R Z5774 u36 36),Z1799,Z1799⟩,Z2688,Z3341⟩,⟨⟨Z935,Z4704,Z935,Z935⟩,⟨(R Z2058 u102 102),(R (R Z7131 u34 34) u98 98),(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z2853,Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4108 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1381 91),Z5082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,(R (R Z7763 u34 34) u98 98),Z2409,Z2409⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z546 91),Z4300,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1538,(R Z5377 u36 36),Z1538,Z1538⟩,Z2568,Z3267⟩,⟨⟨Z768,Z4550,Z768,Z768⟩,⟨(R u37 Z1879 37),Z6804,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2732 101),Z3390⟩,⟨⟨(R Z1011 u24 24),(R Z4909 u12 12),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7357 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R Z2881 u24 24),Z3780⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4150 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1426 91),Z5125,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2434,Z3176⟩,⟨⟨(R Z642 u5 5),Z4364,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1560 27),Z5552,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2626,Z3283⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4596,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1961 37),Z6926,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2792,Z3508⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4945 u12 12),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),(R (R Z7522 u34 34) u98 98),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,(R Z2911 u88 88),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5013 u12 12) u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2345,(R (R Z7678 u24 24) u88 88),Z2345,Z2345⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z326 u5 5),Z4206,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1504,Z5172,Z1504,Z1504⟩,Z2463,Z3201⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4452,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5710 u36 36),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2675,Z3308⟩,⟨⟨Z921,Z4664,Z921,Z921⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7000 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2833,Z3619⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4080 u12 12),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1329 u25 25),Z5065,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2380 u102 102),(R (R Z7745 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3074 u59 59)⟩,⟨⟨(R u65 Z447 65),Z4252,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1520,Z5265,Z1520,Z1520⟩,(R u121 Z2532 121),Z3246⟩,⟨⟨(R Z722 u74 74),Z4520,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1814,Z5851,Z1814,Z1814⟩,Z2692,Z3355⟩,⟨⟨(R u27 Z954 27),Z4714,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2096 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2857,Z3727⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4116 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5089,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2416,Z7786,Z2416,Z2416⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z558 91),Z4316,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1542,Z5432,Z1542,Z1542⟩,Z2582,Z3271⟩,⟨⟨(R Z773 u80 80),(R Z4562 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1894 101),(R (R Z6825 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2753,Z3417⟩,⟨⟨Z1018,(R Z4913 u12 12),Z1018,Z1018⟩,⟨Z2207,Z7383,Z2207,Z2207⟩,Z2888,Z3789⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4164,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1430 91),Z5136,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u16 Z2439 16),Z3181⟩,⟨⟨Z657,(R Z4384 u36 36),Z657,Z657⟩,⟨(R u27 Z1571 27),Z5602,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2641 u123 123),Z3292⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4612,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1971 37),(R (R Z6947 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2802 u102 102),Z3519⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4967 u12 12),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7633 u24 24) u34 34) u88 88) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1103 21),(R Z4989 u12 12),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2310 101),(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4178,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1477,Z5146,Z1477,Z1477⟩,(R u16 Z2444 16),Z3187⟩,⟨⟨Z670,Z4412,Z670,Z670⟩,⟨(R u91 Z1590 91),(R Z5615 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2648,Z3297⟩,⟨⟨Z899,Z4632,Z899,Z899⟩,⟨(R u101 Z1986 101),(R (R Z6981 u24 24) u88 88),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2808,Z3563⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4054 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1164 21),(R Z5021 u12 12),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2356,(R (R Z7693 u34 34) u98 98),Z2356,Z2356⟩,(R u121 Z2975 121)⟩,⟨⟨(R u72 Z380 72),Z4220,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1509,Z5179,Z1509,Z1509⟩,(R (R Z2483 u80 80) u108 108),Z3206⟩,⟨⟨(R u10 Z688 10),Z4472,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5747,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2680,Z3313⟩,⟨⟨Z928,Z4676,Z928,Z928⟩,⟨Z2045,(R (R Z7085 u34 34) u98 98),Z2045,Z2045⟩,Z2840,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4090 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5074,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2392,(R (R Z7756 u34 34) u98 98),Z2392,Z2392⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z4272,(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1531,Z5348,Z1531,Z1531⟩,Z2554,(R Z3259 u123 123)⟩,⟨⟨(R u16 Z727 16),Z4536,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1854,Z5872,Z1854,Z1854⟩,Z2697,Z3376⟩,⟨⟨(R u91 Z977 91),Z4724,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2112,(R (R Z7341 u24 24) u88 88),Z2112,Z2112⟩,Z2864,Z3750⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,⟨(R u27 Z1401 27),Z5108,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,Z7833,Z2427,Z2427⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4336,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1547,Z5447,Z1547,Z1547⟩,(R Z2592 u98 98),Z3276⟩,⟨⟨(R u16 Z781 16),(R Z4576 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1899 101),(R (R Z6846 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2768,Z3469⟩,⟨⟨Z1035,(R Z4923 u12 12),Z1035,Z1035⟩,⟨(R (R Z2220 u108 108) u123 123),Z7394,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2897,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1115,(R Z4997 u12 12),Z1115,Z1115⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z287 72),Z4186,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1496 u89 89),(R Z5153 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u44 (R u16 Z2448 16) 44),Z3194⟩,⟨⟨(R u16 Z674 16),Z4424,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1597 91),Z5642,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2654,Z3301⟩,⟨⟨Z910,Z4648,Z910,Z910⟩,⟨(R u101 Z1996 101),(R (R Z6992 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2815,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5033 u12 12),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2367,(R (R Z7736 u34 34) u98 98),Z2367,Z2367⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4230,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1513,Z5187,Z1513,Z1513⟩,(R (R Z2487 u80 80) u108 108),Z3211⟩,⟨⟨Z706,Z4500,Z706,Z706⟩,⟨(R Z1786 u36 36),Z5751,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2685,Z3317⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨(R u72 Z2055 72),(R (R Z7114 u24 24) u88 88),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2847,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4100 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5078 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2404,(R (R Z7760 u34 34) u98 98),Z2404,Z2404⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z531 27),Z4288,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,(R Z2564 u34 34),Z3264⟩,⟨⟨Z761,Z4544,Z761,Z761⟩,⟨(R Z1867 u98 98),(R (R Z6769 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u37 (R u21 Z2710 21) 37),Z3384⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7353 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2871,Z3775⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4144,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1423 91),Z5120,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2431,Z3172⟩,⟨⟨Z621,Z4356,Z621,Z621⟩,⟨Z1551,Z5461,Z1551,Z1551⟩,(R Z2615 u59 59),Z3280⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4584 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6885,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2781,Z3488⟩,⟨⟨(R Z1040 u88 88),(R Z4930 u12 12),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z7508 u24 24) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z2908 u88 88),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,(R Z5003 u12 12),Z1141,Z1141⟩,⟨Z2329,(R (R Z7654 u24 24) u88 88),Z2329,Z2329⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4198,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1501,Z5162,Z1501,Z1501⟩,(R u44 (R u16 Z2453 16) 44),Z3198⟩,⟨⟨(R u10 Z678 10),Z4440,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1628 u24 24),(R Z5670 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2662,Z3305⟩,⟨⟨Z916,Z4659,Z916,Z916⟩,⟨(R u101 Z2000 101),(R (R Z6997 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2829,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4074 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R Z5039 u12 12),Z1307,Z1307⟩,⟨(R Z2376 u102 102),(R (R Z7742 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z2998⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4246,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1517,Z5201,Z1517,Z1517⟩,(R u121 Z2523 121),Z3239⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4512,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1811,(R Z5776 u36 36),Z1811,Z1811⟩,Z2689,Z3351⟩,⟨⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),(R (R Z7132 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2854,Z3692⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4110 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R (R Z7765 u34 34) u98 98),Z2411,Z2411⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z548 91),Z4304,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,(R Z5379 u36 36),Z1539,Z1539⟩,Z2574,Z3268⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨(R u37 Z1880 37),(R (R (R (R Z6819 u24 24) u34 34) u88 88) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u101 Z2734 101),Z3412⟩,⟨⟨(R Z1012 u24 24),(R Z4910 u12 12),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7358 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R Z2884 u24 24),Z3783⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4154,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1427 91),Z5127,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2435,Z3178⟩,⟨⟨(R Z643 u5 5),Z4368,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1564 27),Z5587,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2630,Z3284⟩,⟨⟨(R u65 Z859 65),Z4600,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1962 37),Z6927,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2794,Z3512⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4953 u12 12),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2276,(R (R Z7525 u34 34) u98 98),Z2276,Z2276⟩,(R u57 Z2915 57),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z5014 u12 12) u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2348,(R (R Z7680 u24 24) u88 88),Z2348,Z2348⟩,(R u57 Z2955 57)⟩,⟨⟨(R u72 Z331 72),Z4210,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1505,Z5174,Z1505,Z1505⟩,Z2464,Z3202⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4456,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5732,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2676,Z3309⟩,⟨⟨Z922,Z4666,Z922,Z922⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7033,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2834,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4082 u12 12) u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R Z2381 u102 102),(R (R Z7746 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3089⟩,⟨⟨(R u65 Z450 65),Z4256,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1527,Z5292,Z1527,Z1527⟩,Z2537,Z3247⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4524,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1815,Z5852,Z1815,Z1815⟩,Z2693,Z3359⟩,⟨⟨(R u91 Z964 91),Z4716,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2100 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2858,Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨Z2418,Z7803,Z2418,Z2418⟩,(R u121 Z3142 121)⟩,⟨⟨Z560,Z4320,Z560,Z560⟩,⟨Z1543,Z5436,Z1543,Z1543⟩,Z2585,Z3272⟩,⟨⟨(R Z774 u80 80),(R Z4564 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1895 101),(R (R Z6826 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2755,Z3420⟩,⟨⟨Z1019,(R Z4914 u12 12),Z1019,Z1019⟩,⟨Z2211,Z7384,Z2211,Z2211⟩,Z2890,Z3792⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4168,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1446,(R Z5138 u36 36),Z1446,Z1446⟩,(R u44 Z2440 44),Z3182⟩,⟨⟨Z665,Z4392,Z665,Z665⟩,⟨(R u91 Z1580 91),Z5605,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2642 u123 123),Z3293⟩,⟨⟨Z883,Z4616,Z883,Z883⟩,⟨(R u37 Z1972 37),(R (R Z6949 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2803 u102 102),Z3521⟩,⟨⟨Z1095,(R Z4979 u12 12),Z1095,Z1095⟩,⟨(R u37 Z2294 37),(R (R Z7635 u24 24) u88 88),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2931 121),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1104 21),(R Z4991 u12 12),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7644 u24 24) u34 34) u88 88) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4180,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1483,(R Z5148 u36 36),Z1483,Z1483⟩,(R u16 Z2445 16),Z3188⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R u91 Z1591 91),Z5633,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2649,Z3298⟩,⟨⟨Z901,Z4636,Z901,Z901⟩,⟨(R u101 Z1987 101),(R (R Z6982 u34 34) u98 98),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2810,Z3564⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4056 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1173 u24 24),(R Z5022 u12 12),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2358,(R (R Z7695 u34 34) u98 98),Z2358,Z2358⟩,(R u121 Z2976 121)⟩,⟨⟨(R u72 Z383 72),Z4224,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1510,Z5180,Z1510,Z1510⟩,(R (R Z2484 u80 80) u108 108),Z3207⟩,⟨⟨(R u10 Z689 10),Z4480,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5748,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2681,Z3314⟩,⟨⟨Z929,Z4680,Z929,Z929⟩,⟨(R u72 Z2046 72),Z7093,(R u72 Z2046 72),(R u72 Z2046 72)⟩,Z2841,Z3663⟩⟩,⟨⟨⟨Z88,(R Z4092 u12 12),Z88,Z88⟩,⟨(R (R Z1357 u74 74) u89 89),Z5075,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2394,(R (R Z7757 u34 34) u98 98),Z2394,Z2394⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R u10 Z482 10) u12 12),(R Z4276 u36 36),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨Z1532,Z5352,Z1532,Z1532⟩,Z2559,(R Z3260 u123 123)⟩,⟨⟨(R u16 Z728 16),Z4538,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1863,(R (R Z6736 u24 24) u88 88),Z1863,Z1863⟩,Z2699,Z3378⟩,⟨⟨(R u91 Z979 91),Z4726,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2117,(R (R Z7343 u34 34) u98 98),Z2117,Z2117⟩,Z2865,Z3752⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4132,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u27 Z1403 27),Z5115,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2428,Z7836,Z2428,Z2428⟩,Z3155⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4344,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1548,Z5451,Z1548,Z1548⟩,(R Z2593 u98 98),Z3277⟩,⟨⟨(R u16 Z787 16),(R Z4578 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1901 101),Z6857,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2771,Z3470⟩,⟨⟨(R Z1036 u88 88),(R Z4924 u12 12),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7397,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z2899,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,(R Z4999 u12 12),Z1138,Z1138⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z298 u102 102),Z4188,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5154 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u16 Z2450 16),Z3195⟩,⟨⟨(R u16 Z675 16),Z4428,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1598 91),Z5660,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2656,Z3302⟩,⟨⟨Z911,Z4652,Z911,Z911⟩,⟨(R u101 Z1997 101),(R (R Z6993 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2821,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4066 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5036 u12 12),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2368,(R (R Z7737 u34 34) u98 98),Z2368,Z2368⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4238,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1514,Z5190,Z1514,Z1514⟩,(R u57 Z2490 57),Z3219⟩,⟨⟨Z707,Z4504,Z707,Z707⟩,⟨(R Z1787 u36 36),Z5752,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2686,Z3326⟩,⟨⟨Z933,Z4696,Z933,Z933⟩,⟨(R u72 Z2056 72),(R (R Z7116 u24 24) u88 88),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2850,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4104 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1379 91),Z5079,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,(R (R Z7761 u34 34) u98 98),Z2406,Z2406⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z541 91),Z4292,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1536,Z5369,Z1536,Z1536⟩,(R Z2565 u34 34),Z3265⟩,⟨⟨Z764,Z4546,Z764,Z764⟩,⟨(R (R Z1868 u98 98) u108 108),Z6774,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u37 (R u21 Z2716 21) 37),Z3385⟩,⟨⟨Z1003,(R Z4904 u12 12),Z1003,Z1003⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7354 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z2873,Z3776⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4146,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u91 Z1424 91),Z5123,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2432,Z3173⟩,⟨⟨(R Z639 u5 5),Z4360,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),Z5462,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2616 u59 59),Z3281⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z4588 u36 36),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u37 Z1959 37),Z6921,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2788,Z3489⟩,⟨⟨(R Z1041 u88 88),(R Z4931 u12 12),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2229 44),(R (R Z7509 u24 24) u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z2909 u88 88),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5005 u12 12),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2341,(R (R Z7656 u24 24) u88 88),Z2341,Z2341⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4200,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1502,Z5165,Z1502,Z1502⟩,(R u44 (R u16 Z2454 16) 44),Z3199⟩,⟨⟨Z681,Z4444,Z681,Z681⟩,⟨(R (R Z1653 u80 80) u88 88),Z5688,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2665,Z3306⟩,⟨⟨Z918,Z4660,Z918,Z918⟩,⟨Z2011,(R (R Z6998 u34 34) u98 98),Z2011,Z2011⟩,Z2830,Z3614⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4076 u12 12),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u10 Z1319 10),Z5062,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2377 u102 102),(R (R Z7743 u34 34) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3052⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4248,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1518,Z5205,Z1518,Z1518⟩,(R u121 Z2525 121),Z3240⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4514 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1812,(R Z5780 u36 36),Z1812,Z1812⟩,Z2690,Z3352⟩,⟨⟨(R u27 Z945 27),Z4710,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2070 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2855,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4112 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1388 91),Z5084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z7766 u34 34) u98 98),Z2414,Z2414⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1540,Z5413,Z1540,Z1540⟩,Z2578,Z3269⟩,⟨⟨(R Z771 u80 80),(R Z4556 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1885 37),(R (R Z6823 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2738 101),Z3413⟩,⟨⟨Z1013,(R (R Z4911 u12 12) u36 36),Z1013,Z1013⟩,⟨Z2170,(R (R Z7359 u34 34) u98 98),Z2170,Z2170⟩,Z2886,Z3784⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,⟨(R u91 Z1428 91),(R Z5128 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u44 Z2436 44),Z3179⟩,⟨⟨Z648,Z4376,Z648,Z648⟩,⟨(R u27 Z1565 27),(R Z5588 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2632,Z3285⟩,⟨⟨(R u65 Z866 65),Z4604,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1969 37),Z6928,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2797,Z3515⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4955 u12 12),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7526 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2916 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3891,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R Z5017 u12 12) u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2351 u38 38),(R (R Z7683 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u72 Z334 72),Z4212,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1506,Z5175,Z1506,Z1506⟩,Z2469,Z3203⟩,⟨⟨(R u16 Z685 16),Z4460,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5735,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2677,Z3310⟩,⟨⟨Z924,Z4668,Z924,Z924⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7056 u24 24) u88 88),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2836,Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4084 u12 12) u36 36),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1351,Z5069,Z1351,Z1351⟩,⟨Z2382,(R (R Z7747 u34 34) u98 98),Z2382,Z2382⟩,Z3096⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4260,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1528,Z5300,Z1528,Z1528⟩,Z2541,Z3251⟩,⟨⟨Z724,Z4526,Z724,Z724⟩,⟨Z1817,Z5869,Z1817,Z1817⟩,Z2694,Z3372⟩,⟨⟨(R u91 Z967 91),Z4718,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7333 u24 24) u34 34) u88 88) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2859,Z3743⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1395 27),Z5091,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2420,Z7807,Z2420,Z2420⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4324,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1544,Z5440,Z1544,Z1544⟩,(R Z2588 u98 98),Z3273⟩,⟨⟨(R Z775 u80 80),(R Z4568 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1896 101),(R (R Z6827 u24 24) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2758,Z3441⟩,⟨⟨Z1029,(R Z4918 u12 12),Z1029,Z1029⟩,⟨Z2214,Z7386,Z2214,Z2214⟩,Z2891,Z3811⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4172,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1447,Z5141,Z1447,Z1447⟩,(R u44 Z2441 44),Z3183⟩,⟨⟨Z666,Z4396,Z666,Z666⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2644 u123 123),Z3294⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨(R u37 Z1973 37),(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2804 u102 102),Z3524⟩,⟨⟨(R u21 Z1100 21),(R Z4980 u12 12),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z2296 37),(R (R Z7638 u24 24) u88 88),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2932 121),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23038 ok23038)
