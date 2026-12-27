import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s28452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 117659421818926) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 12013797408) (lf 35738221944865) (lf 35738221944865)) (node (lf 9372026984762366017742) (lf 9445795905419894161444) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1206980094170578948) (lf 13087653934) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 9150359763266782461976) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1153057309192093790) (lf 16040845519) (lf 16040845519)) (lf 7852564565)) (node (node (lf 12416458905) (lf 963877534721294388) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 9150539910550412492830) (lf 1466531) (lf 1466531)) (node (lf 123710025162911) (lf 8191093036038052151308) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843072142) (lf 85772107743256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711983273) (lf 7231916395095520575514) (lf 16711983273) (lf 16711983273)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 136351925076026) (lf 11879653543) (lf 11879653543)) (node (lf 141300197728417) (lf 11006828580) (lf 141300197728417) (lf 141300197728417)) (node (lf 141303419363565) (lf 130854501072956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911367) (lf 109964250251288) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155279) (lf 900812294920142876) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 84671522357256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951)) (node (node (lf 981886983952629915) (lf 954870336271843392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417815) (lf 9150449844055423057960) (lf 417815) (lf 417815)) (node (lf 141302345490593) (lf 8781532961585907662860) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808625)) (node (node (lf 123705863954585) (lf 116558702215196) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 1112496869227397128) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040960235) (lf 6936714450018637217824) (lf 16040960235) (lf 16040960235)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 15772115117) (lf 16644636792) (lf 15772115117) (lf 15772115117)) (node (lf 178127595151364) (lf 1071955129416925232) (lf 178127595151364) (lf 178127595151364)) (node (lf 1974449) (lf 8781713150650979549278) (lf 1974449) (lf 1974449))) (node (node (lf 14295474329) (lf 109964250300446) (lf 14295474329) (lf 14295474329)) (node (lf 62126769446959) (lf 8855247889082935050268) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 7231970428395444469768) (lf 5839167513) (lf 5839167513)) (lf 17114833147)) (node (node (lf 12684894365) (lf 138551888470140) (lf 12684894365) (lf 12684894365)) (node (lf 9076653869361316282518) (lf 9371954890327439704108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307497681061) (lf 87970459942926) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002361)) (node (node (lf 1351717) (lf 131951999451166) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 16577036300) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788191944845590572) (lf 8781496943784004911136) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178801))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 136354475212896) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 1112518863486812228) (lf 1794255) (lf 1794255)) (lf 2023603)) (node (node (lf 10671562903) (lf 878307491996762156) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 9150593952646429409308) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846119067) (lf 9445372553860781031436) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419772)) (node (node (lf 105014166282395) (lf 1135030264486920288) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 9371810782835944980538) (lf 12953526441) (lf 12953526441)) (node (lf 15504007335) (lf 8191237152325639897102) (lf 15504007335) (lf 15504007335)) (lf 141303419248833)) (node (node (lf 95119098552453) (lf 95669054717996) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341883) (lf 1112496870435356698) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574823) (lf 8191147092427720228900) (lf 69826572574823) (lf 69826572574823)) (lf 3506491)))) (node (node (node (node (lf 9518673074317735018500) (lf 3195211) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11745419399) (lf 131953073193006) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 1112518861070893088) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9372026984762097385646) (lf 107763951239216) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95118293049477) (lf 1638595) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884109) (lf 1080973871933161496) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429406408) (lf 1153057310131617900) (lf 131956429406408) (lf 131956429406408)) (lf 16712114405)) (node (node (lf 17044376608787) (lf 1080971125033140276) (lf 17044376608787) (lf 17044376608787)) (node (lf 11363716799950966136882) (lf 9371909846634584522782) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9371954918371161194702) (lf 6936768482219049484300) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358756543)) (node (node (lf 35736342749209) (lf 13423018008) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026781) (lf 9150612004428334268512) (lf 35738222026781) (lf 35738222026781)) (node (lf 16174882985) (lf 103364428267546) (lf 16174882985) (lf 16174882985)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 116561118134336) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197630113) (lf 1062939679999754276) (lf 141300197630113) (lf 141300197630113)) (node (lf 1974511) (lf 130855037943876) (lf 1974511) (lf 1974511))) (node (node (lf 113261375897743) (lf 1026927927625547800) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040452263) (lf 6862963500321660567580) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 87970057289736) (lf 14295916741) (lf 14295916741)) (lf 2023655)) (node (node (lf 18143888236557) (lf 1035935129564659776) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 1117002670025932840) (lf 1515687) (lf 1515687)) (node (lf 15504023779) (lf 130851279847436) (lf 15504023779) (lf 15504023779)) (lf 70927023743041)) (node (node (lf 123708011454621) (lf 126454307012636) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472891) (lf 999897532694511624) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943843) (lf 8707601881097975398432) (lf 16040943843) (lf 16040943843)) (lf 3211553))) (node (node (node (lf 2617368583) (lf 3359091) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124076) (lf 123159530176596) (lf 128655344124076) (lf 128655344124076)) (node (lf 1026937276495052932) (lf 12616958003) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 958515)) (node (node (lf 810733705035399300) (lf 1144021518340046878) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 62126769446953) (lf 8264979100320919928860) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967253) (lf 8191237149027105013768) (lf 8120967253) (lf 8120967253)) (lf 17114816747)) (node (node (lf 1302559) (lf 1026937276360065108) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 9297969756748374245422) (lf 3825639449) (lf 3825639449)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901)) (lf 141304358969569)) (node (node (lf 29140078370853) (lf 94569274638376) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 1153057303689166860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104127639781) (lf 9445615759235775758368) (lf 139104127639781) (lf 139104127639781)) (lf 3309873))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686285) (lf 136354743648356) (lf 11879686285) (lf 11879686285)) (node (lf 1925339) (lf 1153057307447263300) (lf 1925339) (lf 1925339)) (lf 1859795)) (node (node (lf 14429642899) (lf 1080971124496269356) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 9298185919634883772444) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332690001951) (lf 8191048000041778364428) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085)) (node (node (lf 122606352326799) (lf 1135032463510175844) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 9372062987713613070400) (lf 16711622825) (lf 16711622825)) (node (lf 15504023753) (lf 130851414065166) (lf 15504023753) (lf 15504023753)) (lf 9482770504547611443392)) (node (node (lf 6641602578041397330052) (lf 13423181868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 738678303241830432) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332567834702) (lf 8707709969688055742500) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 846766893926080548) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129856946225) (lf 129754184122416) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11544002701) (lf 15302418532) (lf 11544002701) (lf 11544002701)) (node (lf 61026049777679) (lf 9150539907251877609496) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107962568) (lf 8190984947447971807240) (lf 16107962568) (lf 16107962568)) (lf 16980549845)) (node (node (lf 85232590957989897477251082) (lf 878307492936286266) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622757) (lf 9297942731852075089960) (lf 12416622757) (lf 12416622757)) (node (lf 9371954918370892693662) (lf 8707655913298387664908) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099733975230)) (node (node (lf 10625756950164884652056) (lf 136349643374616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860061) (lf 9372081021903331885156) (lf 68723570860061) (lf 68723570860061)) (node (lf 1080990369708572840) (lf 8781532969282489057306) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 12416589993) (lf 136352327729216) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595480224) (lf 1153057305299779620) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248952557) (lf 8781713136357328388164) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269907) (lf 878307490923020316) (lf 1269907) (lf 1269907)) (node (lf 131403384938639) (lf 8855211860285916020764) (lf 131403384938639) (lf 131403384938639)) (node (lf 712787) (lf 6936714436824497684488) (lf 712787) (lf 712787)) (lf 16712114361)) (node (node (lf 1279055281669775386) (lf 1144021520621748288) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1466535) (lf 9372062974519473537064) (lf 1466535) (lf 1466535)) (node (lf 59930162274341) (lf 9445732841830971326476) (lf 59930162274341) (lf 59930162274341)) (lf 70926889590849)) (node (node (lf 1008911880453079196) (lf 139648446742556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399599773) (lf 1153019920025387016) (lf 103916399599773) (lf 103916399599773)) (node (lf 2056427) (lf 96767761055776) (lf 2056427) (lf 2056427)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 138552693194836) (lf 33538393350181) (lf 33538393350181)) (node (lf 179227241136134) (lf 13153894451) (lf 179227241136134) (lf 179227241136134)) (lf 2023669)) (node (node (lf 954862087519223940) (lf 954870334661230632) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11216124835161333678120) (lf 1080973872201596956) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1549291054145634328) (lf 129751499767816) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16846119099)) (node (node (lf 52229017165851) (lf 1008923977362178134) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120705081) (lf 8486367060699206123566) (lf 8120705081) (lf 8120705081)) (node (lf 134706081079493) (lf 9445471634152094990350) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751857)) (node (node (lf 88253503491431971867082756) (lf 105564391079976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 882803942785318926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127590573) (lf 140748226822176) (lf 139104127590573) (lf 139104127590573)) (lf 3473717))) (node (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (node (lf 909391) (lf 15838666860) (lf 909391) (lf 909391)) (lf 2007157)) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564863656) (lf 9372026939125384740892) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 105785658228184424664186958) (lf 87970325725196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345131196)) (node (node (lf 122606218076303) (lf 1135033563021803622) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 1117010368754810966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16175128745) (lf 87971265249306) (lf 16175128745) (lf 16175128745)) (lf 3227907)) (node (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 846775146974248992) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735787) (lf 8781532974780047196196) (lf 140203907735787) (lf 140203907735787)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 105565599039546) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115557171377) (lf 882803944261713956) (lf 106115557171377) (lf 106115557171377)) (node (lf 13577380161132323242032) (lf 107764756545596) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9961593097067773902854) (lf 16913031292) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702671) (lf 7895918118056491204636) (lf 11879702671) (lf 11879702671)) (node (lf 14295916691) (lf 6936615357632695353352) (lf 14295916691) (lf 14295916691)) (lf 16443416757)) (node (node (lf 120409073885339) (lf 1116999922454822970) (lf 120409073885339) (lf 120409073885339)) (node (lf 16443220149) (lf 7084387486198430908456) (lf 16443220149) (lf 16443220149)) (node (lf 6510338081) (lf 8707709956493916209164) (lf 6510338081) (lf 6510338081)) (lf 70927023841401)) (node (node (lf 88521357631641) (lf 94568469331996) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570745373) (lf 806232303356608520) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 140747824168986) (lf 1925227) (lf 1925227)) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 11745468579) (lf 15034024032) (lf 11745468579) (lf 11745468579)) (node (lf 1728707) (lf 12013928496) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 140752387571806) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147957907) (lf 1080971123422527516) (lf 12147957907) (lf 12147957907)) (node (lf 26941189365801) (lf 6641611578635998052380) (lf 26941189365801) (lf 26941189365801)) (node (lf 135254360342678) (lf 8781388844198808289288) (lf 135254360342678) (lf 135254360342678)) (lf 8523849851)) (node (node (lf 10537361549) (lf 125357748936804) (lf 10537361549) (lf 10537361549)) (node (lf 2023615) (lf 8265105209906579554348) (lf 2023615) (lf 2023615)) (node (lf 13134604257418382180388) (lf 6051252710184853962766) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 70926621089889)) (node (node (lf 1351843) (lf 13423067166) (lf 1351843) (lf 1351843)) (node (lf 106115557138589) (lf 1112485874379390988) (lf 106115557138589) (lf 106115557138589)) (node (lf 68727060930605) (lf 7231970441589584003104) (lf 68727060930605) (lf 68727060930605)) (lf 3424553))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 139652339056726) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646729) (lf 999906875724562483) (lf 1646729) (lf 1646729)) (lf 2007219)) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 8265105201110486532124) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 8781650052977196253192) (lf 14967070931) (lf 14967070931)) (lf 68727732019261)) (node (node (lf 86441664369572614550798358) (lf 1144031966183538774) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 9298276001523035996206) (lf 12953526453) (lf 12953526453)) (node (lf 1892455) (lf 7231970431693979353102) (lf 1892455) (lf 1892455)) (lf 141304224686273)) (node (node (lf 99517145063587) (lf 131952670539816) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 16577052686) (lf 4362592287) (lf 4362592287)) (node (lf 1135037413930598572) (lf 9445804910420125663264) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424567))) (node (node (node (lf 106507) (lf 13087506460) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 139654889193596) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731087) (lf 17181335680) (lf 7449731087) (lf 7449731087)) (lf 8121131061)) (node (node (lf 10805780631) (lf 1144021519413788718) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 7895981169550786134046) (lf 417827) (lf 417827)) (node (lf 123710025195735) (lf 6493992581253686394892) (lf 123710025195735) (lf 123710025195735)) (lf 1153060609204256956)) (node (node (lf 7010483411371519295630) (lf 1144046259834699888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845873339) (lf 8265105231896812109908) (lf 16845873339) (lf 16845873339)) (node (lf 16712081637) (lf 8191093043734633545754) (lf 16712081637) (lf 16712081637)) (lf 3383707)) (node (node (lf 6912548903) (lf 98967723868206) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 882803943993278496) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735727) (lf 130852890460196) (lf 140203907735727) (lf 140203907735727)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 123156980039726) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 16577200160) (lf 70922862567473) (lf 70922862567473)) (node (lf 9372026984762366017710) (lf 7231970450385677025328) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1206988890263601156) (lf 13087703092) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915460010125) (lf 9150395792063801491480) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 1071986465699643500) (lf 14966972559) (lf 14966972559)) (lf 7852564533)) (node (node (lf 12416393353) (lf 1008913530995081268) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 8412679154799943008286) (lf 1466515) (lf 1466515)) (node (lf 140202833862815) (lf 8707601870102859120652) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985967)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 9371954913417183887446) (lf 1548349) (lf 1548349)) (node (lf 15369576617) (lf 96767358402586) (lf 15369576617) (lf 15369576617)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 138550948364346) (lf 11342766217) (lf 11342766217)) (node (lf 106115288670369) (lf 16577232932) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175194349) (lf 140750105870396) (lf 16175194349) (lf 16175194349))) (node (node (lf 95668115988614) (lf 954870333587488792) (lf 95668115988614) (lf 95668115988614)) (node (lf 131404458762415) (lf 8412471988117571960860) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 9445426594857286320136) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 981886983818403986) (lf 963877535526600768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 9298023796645367906344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248821409) (lf 9445615748240659480588) (lf 17248821409) (lf 17248821409)) (lf 70927023808609)) (node (node (lf 123708011454623) (lf 117658213859356) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187765) (lf 9127223304) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906726115) (lf 7231862355198526914592) (lf 15906726115) (lf 15906726115)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3441009) (lf 1006706695) (lf 1006706695)) (node (lf 15772115119) (lf 16913072252) (lf 15772115119) (lf 15772115119)) (node (lf 1459221260487139332) (lf 1112519961656279088) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 17248952497) (lf 9445795937305731367006) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147957893) (lf 1080971123556745246) (lf 12147957893) (lf 12147957893)) (node (lf 35737416605737) (lf 9371756723147742019612) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967255) (lf 103363220307976) (lf 8120967255) (lf 8120967255)) (lf 16980599019)) (node (node (lf 103914654638221) (lf 139651400097918) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 125909316706469) (lf 9445453619753585475598) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002353)) (node (node (lf 24741763391523) (lf 136350046027806) (lf 24741763391523) (lf 24741763391523)) (node (lf 103915996946589) (lf 1062947927746248716) (lf 103915996946589) (lf 103915996946589)) (node (lf 13429788193594314358828) (lf 107762877497376) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211569))) (node (node (node (lf 1188972293469052934) (lf 3219847) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477723149) (lf 138553498501216) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 1071964475467087940) (lf 1925327) (lf 1925327)) (lf 2056419)) (node (node (lf 10268893319) (lf 109964250415148) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607917) (lf 9298167905236374257692) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868826) (lf 6051225687487578062860) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14020102025499227619388)) (node (node (lf 122606352326811) (lf 1144037463741677664) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526425) (lf 9150539925943575281722) (lf 12953526425) (lf 12953526425)) (node (lf 16040911015) (lf 9445615749340171108366) (lf 16040911015) (lf 16040911015)) (lf 9482770506747171700960)) (node (node (lf 125906229469349) (lf 98967589650476) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 10335182874) (lf 4228243487) (lf 4228243487)) (node (lf 62129856897071) (lf 8707655926492527198244) (lf 62129856897071) (lf 62129856897071)) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 136351119769646) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 1071955128343183392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9372022478413690945710) (lf 8191237171017337569328) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 94568470126724) (lf 14228676692) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 1117002668952191000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034073288) (lf 1153052358504087662) (lf 15034073288) (lf 15034073288)) (lf 16712114389)) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716797751741530148) (lf 6641611585233067819048) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8265145767599913156766) (lf 7231916387398939181068) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140203773386943)) (node (node (lf 35736342732825) (lf 117657945423896) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 9150666047623862812768) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711753897) (lf 107762474844186) (lf 16711753897) (lf 16711753897)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (node (lf 12416524453) (lf 123158187999296) (lf 12416524453) (lf 12416524453)) (node (lf 7121298999747529801888) (lf 1112518861339328548) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175194289) (lf 140750642741316) (lf 16175194289) (lf 16175194289))) (node (node (lf 927837191354310790) (lf 1080971123154092056) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226767) (lf 900814493943431196) (lf 12819226767) (lf 12819226767)) (node (lf 16443416773) (lf 8707583853505326350344) (lf 16443416773) (lf 16443416773)) (lf 2023639)) (node (node (lf 33537319477275) (lf 1080971125838446656) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 1135017068535447592) (lf 1515671) (lf 1515671)) (node (lf 15369789603) (lf 140746884644876) (lf 15369789603) (lf 15369789603)) (lf 70927023611969)) (node (node (lf 123708011454617) (lf 131951865233436) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665325) (lf 1062947927477813256) (lf 103916399665325) (lf 103916399665325)) (node (lf 16846282987) (lf 8781388857392947822624) (lf 16846282987) (lf 16846282987)) (lf 3244321))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 128655344107682) (lf 125358553464916) (lf 128655344107682) (lf 128655344107682)) (node (lf 179227241136206) (lf 12617932860) (lf 179227241136206) (lf 179227241136206)) (lf 1007715)) (node (node (lf 954848893111255172) (lf 878296496611885096) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11215908654132681343016) (lf 8412553052910864777244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510256153) (lf 8781532959386884407304) (lf 6510256153) (lf 6510256153)) (lf 17114816731)) (node (node (lf 18144022454295) (lf 1080980471888609364) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639541) (lf 7084387489496965791790) (lf 8120639541) (lf 8120639541)) (node (lf 16443547845) (lf 8191093037137563779086) (lf 16443547845) (lf 16443547845)) (lf 141304358969537)) (node (node (lf 55528357437477) (lf 95668786282536) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 738668407637180430) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104396091621) (lf 122056528871456) (lf 139104396091621) (lf 139104396091621)) (lf 3326257))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (node (lf 128657491869890) (lf 14899634270) (lf 128657491869890) (lf 128657491869890)) (lf 1859763)) (node (node (lf 10671546503) (lf 1116999921515298860) (lf 10671546503) (lf 10671546503)) (node (lf 1080961229026328744) (lf 9371972895929856196636) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 69825498701855) (lf 6051252709085342334988) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653501)) (node (node (lf 122608365609119) (lf 1144039662764933220) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 9372081002112122585152) (lf 16711622809) (lf 16711622809)) (node (lf 15504023721) (lf 140747018862606) (lf 15504023721) (lf 15504023721)) (lf 9482761497348356702400)) (node (node (lf 8412526040113757855906) (lf 116559775957036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 806234503990509600) (lf 12953575599) (lf 12953575599)) (node (lf 110620845065368920025317422) (lf 8781496945983028166692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 105565196386356) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 846775147242684452) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084202545) (lf 130853695766576) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 94568470126724) (lf 15436636262) (lf 94568470126724) (lf 94568470126724)) (node (lf 11142328850567594819598) (lf 8265105198911463276568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 9445363544462503018504) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 85232590957988797898440714) (lf 109964250529850) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702591025317) (lf 6862999535715749363752) (lf 134702591025317) (lf 134702591025317)) (node (lf 9371950412022486253726) (lf 8781442889593360089100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881518900173848766)) (node (node (lf 10625756967207516225564) (lf 139648178307096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221977645) (lf 135800423866400) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117019166727536808) (lf 122056126218266) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 11879653513) (lf 138551351017536) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933327044768) (lf 882803945067020336) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1974509) (lf 9445795923012080205892) (lf 1974509) (lf 1974509))) (node (node (lf 1728659) (lf 954870333855924252) (lf 1728659) (lf 1728659)) (node (lf 131404458745999) (lf 9150359765465805717532) (lf 131404458745999) (lf 131404458745999)) (node (lf 778327) (lf 90169080578056) (lf 778327) (lf 778327)) (lf 17249018041)) (node (node (lf 10805813403) (lf 116561655914580) (lf 10805813403) (lf 10805813403)) (node (lf 1466519) (lf 8265006130714777223212) (lf 1466519) (lf 1466519)) (node (lf 13134604257418382426180) (lf 9445804899425009385484) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 70926889525345)) (node (node (lf 1008911880453079192) (lf 92369580261406) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021037) (lf 806222408020246540) (lf 139100906021037) (lf 139100906021037)) (node (lf 1941613) (lf 8191147090228696973344) (lf 1941613) (lf 1941613)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 139652204838996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 13154803780) (lf 1646789) (lf 1646789)) (lf 2056437)) (node (node (lf 954862087519273092) (lf 963877533915988008) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11216124835161333661736) (lf 1135017067730141212) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1794139) (lf 130851011411976) (lf 1794139) (lf 1794139)) (lf 9372081034554964132026)) (node (node (lf 52229017165839) (lf 1026938375871692886) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 9298023799943902789678) (lf 3825541145) (lf 3825541145)) (node (lf 134706081079461) (lf 7231916388498450808846) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841)) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9529876494) (lf 1564735) (lf 1564735)) (node (lf 1135039063399416036) (lf 8707863089876363362336) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522869))) (node (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992653) (lf 139654083887216) (lf 12684992653) (lf 12684992653)) (node (lf 647183) (lf 16577822828) (lf 647183) (lf 647183)) (lf 8389599349)) (node (node (lf 1253401) (lf 109964250431534) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 8707583855704349605900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153060609606975676)) (node (node (lf 122608365592731) (lf 1144040762276560998) (lf 122608365592731) (lf 122608365592731)) (node (lf 11585104751532957909018) (lf 1144031966519083094) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711999689) (lf 6493992588950267789338) (lf 16711999689) (lf 16711999689)) (lf 3252619)) (node (node (lf 8412526040113757855876) (lf 136350985551916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 846764698862321696) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735783) (lf 9445615761434799013924) (lf 140203907735783) (lf 140203907735783)) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 116560715481146) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171361) (lf 1112496871106445348) (lf 106115557171361) (lf 106115557171361)) (node (lf 1657395039200722992) (lf 8781532987974186729532) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 9961593105863866925062) (lf 17047249022) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040468655) (lf 8264852999531353325596) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 78074452492296) (lf 14698602707) (lf 14698602707)) (lf 9298276040562678857908)) (node (node (lf 120409073901723) (lf 1135014320964337722) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443154597) (lf 7822257249148155150376) (lf 16443154597) (lf 16443154597)) (node (lf 8657838113) (lf 107761535320076) (lf 8657838113) (lf 8657838113)) (lf 70927023841393)) (node (node (lf 106113677910173) (lf 95667980976156) (lf 106113677910173) (lf 106113677910173)) (node (lf 95507501207548606221221916) (lf 806234502379896840) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449976939) (lf 8781650062872800903194) (lf 7449976939) (lf 7449976939)) (lf 3326223))) (node (node (node (lf 1351813) (lf 3244399) (lf 1351813) (lf 1351813)) (node (lf 12550791341) (lf 15302459492) (lf 12550791341) (lf 12550791341)) (node (lf 1859779) (lf 11812134960) (lf 1859779) (lf 1859779)) (node (lf 16175177905) (lf 130857722298476) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147990675) (lf 1116999920441557020) (lf 12147990675) (lf 12147990675)) (node (lf 62125695688749) (lf 6862972507520915324956) (lf 62125695688749) (lf 62125695688749)) (node (lf 135254830145686) (lf 96766150443016) (lf 135254830145686) (lf 135254830145686)) (lf 8389615675)) (node (node (lf 12684861595) (lf 126457260564582) (lf 12684861595) (lf 12684861595)) (node (lf 1368215) (lf 9371909854331165917228) (lf 1368215) (lf 1368215)) (node (lf 15906676963) (lf 6493974567954688507918) (lf 15906676963) (lf 15906676963)) (lf 70926621089857)) (node (node (lf 15235063971) (lf 116558836432926) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 882803942651101196) (lf 139101174472885) (lf 139101174472885)) (node (lf 68726792429613) (lf 103364830920736) (lf 68726792429613) (lf 68726792429613)) (lf 3457321))) (node (node (node (lf 9740061028098481635332) (lf 3449251) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 125359358771296) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 999906881429028932) (lf 876623) (lf 876623)) (lf 2056439)) (node (node (lf 5838659603) (lf 1135014319756378152) (lf 5838659603) (lf 5838659603)) (node (lf 132503030849705) (lf 8855401011470265925660) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846151899) (lf 9445795890026731372552) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 86441664369572614550765582) (lf 1026943873429831776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 9150449850652492824628) (lf 12416622761) (lf 12416622761)) (node (lf 7449927779) (lf 103363622961166) (lf 7449927779) (lf 7449927779)) (lf 141304224555201)) (node (node (lf 99517413499043) (lf 136350717116456) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523358271) (lf 1062947927880466446) (lf 8523358271) (lf 8523358271)) (node (lf 1135039063399366828) (lf 6936768495413189017636) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522871))) (node (node (node (lf 122891) (lf 13087522846) (lf 122891) (lf 122891)) (node (lf 97318390243469) (lf 7084252369413516525592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 17181892736) (lf 1827023) (lf 1827023)) (lf 8389566565)) (node (node (lf 10268893321) (lf 878307492533633076) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 8264916051025648255006) (lf 417811) (lf 417811)) (node (lf 140202833862875) (lf 6936714439023520940044) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 1135043458626453624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001394393243) (lf 9150548947436481200212) (lf 138001394393243) (lf 138001394393243)) (node (lf 16175112393) (lf 8707601877799440515098) (lf 16175112393) (lf 16175112393)) (lf 3178761)) (node (node (lf 6912598055) (lf 102266258800686) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 882793495881351200) (lf 17114325151) (lf 17114325151)) (node (lf 140203773485231) (lf 140748495257636) (lf 140203773485231) (lf 140203773485231)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 125356003328046) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 1062937480237834272) (lf 70922862567457) (lf 70922862567457)) (node (lf 8855513644349823500462) (lf 103365904662576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206988891270258698) (lf 13087752250) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304812884133) (lf 963880281621315608) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714383) (lf 1112519965682810988) (lf 16040714383) (lf 16040714383)) (lf 7852433461)) (node (node (lf 101715631349897) (lf 1026927929504596020) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 8486466131094915432478) (lf 1482805) (lf 1482805)) (node (lf 140202699612375) (lf 8781388846397831544844) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985919)) (node (node (lf 18144022470681) (lf 98966247473176) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026805) (lf 9150621006130030886998) (lf 35738222026805) (lf 35738222026805)) (node (lf 16712081609) (lf 8707655920994969059354) (lf 16712081609) (lf 16712081609)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 139650460008506) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 1062939679261089828) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507192107185) (lf 122058944790596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113260302033030) (lf 963877532842246168) (lf 113260302033030) (lf 113260302033030)) (node (lf 131403519221903) (lf 9297915703657241051164) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 6936696422425988169736) (lf 5704933445) (lf 5704933445)) (lf 2040055)) (node (node (lf 981886983952621714) (lf 1008913531800387648) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 9371810772940340330536) (lf 1515699) (lf 1515699)) (node (lf 140752589668512) (lf 122055186694156) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808577)) (node (node (lf 106113677893785) (lf 123155772080156) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187757) (lf 12013600776) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846266603) (lf 90170691190816) (lf 16846266603) (lf 16846266603)) (lf 3490079))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 102266259734690) (lf 17047289982) (lf 102266259734690) (lf 102266259734690)) (node (lf 954873085387358340) (lf 882808893070671932) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1007733) (lf 9445804952201567518828) (lf 1007733) (lf 1007733))) (node (node (lf 14295670937) (lf 1116999920575774750) (lf 14295670937) (lf 14295670937)) (node (lf 62125695672361) (lf 900822190524940316) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272537) (lf 8191201120230085984264) (lf 6510272537) (lf 6510272537)) (lf 16980599003)) (node (node (lf 12684861581) (lf 963886881576763476) (lf 12684861581) (lf 12684861581)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 16443613413) (lf 6936714440123032567822) (lf 16443613413) (lf 16443613413)) (lf 141304359002337)) (node (node (lf 29139809902627) (lf 138549069316126) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 1071955127001006092) (lf 139100905971885) (lf 139100905971885)) (node (lf 139104396091627) (lf 8191237162221244547104) (lf 139104396091627) (lf 139104396091627)) (lf 3244337))) (node (node (node (lf 1188972293469052932) (lf 3375485) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686309) (lf 139653010145376) (lf 11879686309) (lf 11879686309)) (node (lf 1794243) (lf 1112519962998456388) (lf 1794243) (lf 1794243)) (lf 2056403)) (node (node (lf 14429659287) (lf 1008913530458210348) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 9371954881531346681884) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 7231817308207136849932) (lf 1826911) (lf 1826911)) (lf 141304224768237)) (node (node (lf 88521357582479) (lf 1080989267981631588) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 8855401031261475225664) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720846502) (lf 122055320911886) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482770506747171700928)) (node (node (lf 125905424130181) (lf 102266124582956) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 16577151002) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 7231970443788607258660) (lf 69826572574767) (lf 69826572574767)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 138550143057966) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 1153019921635999776) (lf 106115691421873) (lf 106115691421873)) (node (lf 1974385) (lf 8781532981377116962864) (lf 1974385) (lf 1974385))) (node (node (lf 10470137988) (lf 14362894422) (lf 10470137988) (lf 10470137988)) (node (lf 1433647) (lf 7896161310237346398232) (lf 1433647) (lf 1433647)) (node (lf 16107815112) (lf 5682227753418909384712) (lf 16107815112) (lf 16107815112)) (lf 16712114357)) (node (node (lf 85231410240267290920763402) (lf 1135014320561684532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916265447589) (lf 7084333443002902364200) (lf 103916265447589) (lf 103916265447589)) (node (lf 9371954918371161194654) (lf 96766418878476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099734106334)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 9298276031209849946212) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117024664420122824) (lf 8191237158922709663770) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 126456722931776) (lf 11342749833) (lf 11342749833)) (node (lf 9445602264933595545776) (lf 1071955128611618852) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248952559) (lf 8707863109667572662340) (lf 17248952559) (lf 17248952559))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 7822194192156302082076) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497220) (lf 9445453616455050592264) (lf 134154714497220) (lf 134154714497220)) (lf 13872528070710259515448)) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023609) (lf 1144024267790204968) (lf 2023609) (lf 2023609)) (node (lf 8634112179769926238370) (lf 8707863078881247084556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590897)) (node (node (lf 864779649745649816) (lf 136349911810076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399665309) (lf 1071931485487259656) (lf 103916399665309) (lf 103916399665309)) (node (lf 1958123) (lf 9445471644047699640352) (lf 1958123) (lf 1958123)) (lf 3277089))) (node (node (node (lf 9597689991) (lf 3473779) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124066) (lf 131955623329876) (lf 128655344124066) (lf 128655344124066)) (node (lf 179226167328774) (lf 16577429564) (lf 179226167328774) (lf 179226167328774)) (lf 1007667)) (node (node (lf 954862087519273106) (lf 878307491728326696) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124826914795126824) (lf 9297996768450533867548) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120868889) (lf 9445615746041636225032) (lf 8120868889) (lf 8120868889)) (lf 17114816699)) (node (node (lf 18144022454287) (lf 1117009268907638868) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 9150422825756193669166) (lf 4362543145) (lf 4362543145)) (node (lf 16443547813) (lf 8707601871202370748430) (lf 16443547813) (lf 16443547813)) (lf 141304358904001)) (node (node (lf 29139809902597) (lf 98967321215016) (lf 29139809902597) (lf 29139809902597)) (node (lf 9298023808194401697948) (lf 806234502782550030) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132507057823917) (lf 129753110380576) (lf 132507057823917) (lf 132507057823917)) (lf 3375413))) (node (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12684992677) (lf 139653278580836) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 16577708126) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 14429708439) (lf 1135014320024813612) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880044) (lf 9371981903129110954012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825364451359) (lf 6493974566855176880140) (lf 69825364451359) (lf 69825364451359)) (lf 139104664527037)) (node (node (lf 87421577519247) (lf 1080990367493259366) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 1008923977697722454) (lf 1531963) (lf 1531963)) (node (lf 16712081639) (lf 9445795893325266255886) (lf 16712081639) (lf 16712081639)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 117659287601196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 738678307805233184) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567638062) (lf 107763145932836) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 131953475846196) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 846766897885577252) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084186161) (lf 140749300564016) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 9150548914451132366872) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (lf 16443547861)) (node (node (lf 102815008792731) (lf 954870335869190202) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058213) (lf 7084360464600666636328) (lf 12685058213) (lf 12685058213)) (node (lf 1843297) (lf 7231970430594467725324) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 10625756967207516225560) (lf 86871887822876) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221977629) (lf 806221308240166920) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117024664419893416) (lf 129752707727386) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3244303))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 12416524425) (lf 139650862661696) (lf 12416524425) (lf 12416524425)) (node (lf 9445602263833815416992) (lf 1112496871911751728) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175177905) (lf 129757271130206) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 963877533110681628) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 9297933718055750565916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135254830145746) (lf 8191093033839028895752) (lf 135254830145746) (lf 135254830145746)) (lf 1153058410315284664)) (node (node (lf 88521223397517) (lf 117661167542358) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 8265096202707324796972) (lf 1564839) (lf 1564839)) (node (lf 13134604257418382426148) (lf 7231817309306648477710) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70926889525313)) (node (node (lf 1008911880453062808) (lf 95668115193886) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021021) (lf 806234502648332300) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930661) (lf 8707655924293503942688) (lf 68727060930661) (lf 68727060930661)) (lf 3375401))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 123159664394326) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 13154312260) (lf 13490495625) (lf 13490495625)) (lf 2007267)) (node (node (lf 1237015) (lf 1026927928699289640) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 8412670146501176623132) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087579) (lf 140746616209416) (lf 6376087579) (lf 6376087579)) (lf 2072701)) (node (node (lf 52228882915351) (lf 1080981571400237142) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639529) (lf 9150620984139798331438) (lf 8120639529) (lf 8120639529)) (node (lf 130307497435301) (lf 96766553096206) (lf 130307497435301) (lf 130307497435301)) (lf 141304224751809)) (node (node (lf 88255274414894044026257412) (lf 117659019165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 1080994218402152620) (lf 8781713116566119088160) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359031))) (node (node (node (lf 900812294652502150) (lf 3473791) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 15973376110) (lf 7449862223) (lf 7449862223)) (lf 8121131109)) (node (node (lf 2214797321) (lf 1080971124630487086) (lf 2214797321) (lf 2214797321)) (node (lf 434227) (lf 9372080982320913285148) (lf 434227) (lf 434227)) (node (lf 105785658228184424664121374) (lf 8781370831999322030092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153060609606910140)) (node (node (lf 122606218043535) (lf 1117024662070427760) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819341499) (lf 1117015866312949856) (lf 12819341499) (lf 12819341499)) (node (lf 16711999657) (lf 7231862351899992031258) (lf 16711999657) (lf 16711999657)) (lf 3326211)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 1112492472791433248) (lf 17114325179) (lf 17114325179)) (node (lf 132507192058031) (lf 122056797306916) (lf 132507192058031) (lf 132507192058031)) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 123157785346106) (lf 11342766245) (lf 11342766245)) (node (lf 106115557105825) (lf 11006271524) (lf 106115557105825) (lf 106115557105825)) (node (lf 1657395039200706608) (lf 122058407919676) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 9961593105864873598986) (lf 878294296514854936) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 8412426952121298173980) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 8707502788712033533960) (lf 14430134419) (lf 14430134419)) (lf 991351)) (node (node (lf 837756402579759250) (lf 1144021520219095098) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 9297996775047603634216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17248821471) (lf 8191237151226128269324) (lf 17248821471) (lf 17248821471)) (lf 70927023841377)) (node (node (lf 123705863954589) (lf 105563585773596) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 846775145363636232) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449960547) (lf 9445795899922336022554) (lf 7449960547) (lf 7449960547)) (lf 3162395))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 15772016813) (lf 15436677222) (lf 15772016813) (lf 15772016813)) (node (lf 1613893) (lf 16577331248) (lf 1613893) (lf 1613893)) (node (lf 2105585) (lf 140753327095916) (lf 2105585) (lf 2105585))) (node (node (lf 14295670931) (lf 1135014318951071772) (lf 14295670931) (lf 14295670931)) (node (lf 35737416622121) (lf 900815593455075356) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 8191147077034557440008) (lf 6510272597) (lf 6510272597)) (lf 8523833435)) (node (node (lf 103914386186381) (lf 131954818703472) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023591) (lf 9150593961442522431532) (lf 2023591) (lf 2023591)) (node (lf 15369789637) (lf 6936696425724523053070) (lf 15369789637) (lf 15369789637)) (lf 70926620958785)) (node (node (lf 1368227) (lf 117658348077086) (lf 1368227) (lf 1368227)) (node (lf 106115557073053) (lf 1112496869495832588) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429734148749317144620) (lf 8191201133424225517600) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522857))) (node (node (node (lf 1188963496369373188) (lf 3473785) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124849165) (lf 126458870415456) (lf 33538124849165) (lf 33538124849165)) (node (lf 1486246157188972554) (lf 999906877402497092) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 2023651)) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607919) (lf 9371909845535072895004) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070875) (lf 9445804897225986129928) (lf 14967070875) (lf 14967070875)) (lf 68727329366077)) (node (node (lf 88521357615255) (lf 1080987068958376032) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 9371810779537410097204) (lf 12416622745) (lf 12416622745)) (node (lf 13208400242012121219110) (lf 8191201123528620867598) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141303956250817)) (node (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 1071955127135223822) (lf 4228341807) (lf 4228341807)) (node (lf 1957999) (lf 7231916400593078714404) (lf 1957999) (lf 1957999)) (lf 3359035))) (node (node (node (lf 221195) (lf 13087604776) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 7822194189957278826520) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 1062971565098647603) (lf 1958095) (lf 1958095)) (lf 8389566549)) (node (node (lf 88520954929289) (lf 109964250480692) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 9371720695450234617886) (lf 1482931) (lf 1482931)) (node (lf 123710025195679) (lf 7231862344203410636812) (lf 123710025195679) (lf 123710025195679)) (lf 70927023726687)) (node (node (lf 8191210140627843104918) (lf 1144050657881211000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325083) (lf 9150593983432754987092) (lf 12819325083) (lf 12819325083)) (node (lf 16175112361) (lf 8781388854094412939290) (lf 16175112361) (lf 16175112361)) (lf 3211529)) (node (node (lf 11342766243) (lf 105564793733166) (lf 11342766243) (lf 11342766243)) (node (lf 1581121) (lf 1112496870838009888) (lf 1581121) (lf 1581121)) (node (lf 140203773452463) (lf 8707863092075386617892) (lf 140203773452463) (lf 140203773452463)) (lf 3162439))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 126455514972206) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 1062937480976498720) (lf 70922862469153) (lf 70922862469153)) (node (lf 9372026984762365821102) (lf 8707709976285125509168) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9887652997285959254020) (lf 13087801408) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 1008916277895102488) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079625) (lf 1153051258992459884) (lf 16175079625) (lf 16175079625)) (lf 16980582645)) (node (node (lf 828750302635278472) (lf 1035935128759353396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 8855401012569777553438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612319) (lf 9445471633052583362572) (lf 140202699612319) (lf 140202699612319)) (lf 141304358887647)) (node (node (lf 35736342749213) (lf 105563317338136) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026797) (lf 9372026971011221946454) (lf 35738222026797) (lf 35738222026797)) (node (lf 16712081577) (lf 7231970438291049119770) (lf 16712081577) (lf 16712081577)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 11879653541) (lf 13423345728) (lf 11879653541) (lf 11879653541)) (node (lf 141300197695649) (lf 1062947929356861476) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248952559) (lf 129755526299716) (lf 17248952559) (lf 17248952559))) (node (node (lf 113261375774854) (lf 1008913529116033048) (lf 113261375774854) (lf 113261375774854)) (node (lf 11745419407) (lf 6420241642551826022428) (lf 11745419407) (lf 11745419407)) (node (lf 7852433477) (lf 7231844327605877866504) (lf 7852433477) (lf 7852433477)) (lf 2089207)) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 963880282695057448) (lf 1564857) (lf 1564857)) (node (lf 6913040483) (lf 129751768203276) (lf 6913040483) (lf 6913040483)) (lf 70927023743073)) (node (node (lf 123705863938201) (lf 125354795368476) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187741) (lf 16577003528) (lf 106115557187741) (lf 106115557187741)) (node (lf 1941739) (lf 8191093047033168429088) (lf 1941739) (lf 1941739)) (lf 3178785))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 128654538801314) (lf 117661971955796) (lf 128654538801314) (lf 128654538801314)) (node (lf 1026930679425286276) (lf 1112496872717058108) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 958563)) (node (node (lf 12147990661) (lf 1135014319085289502) (lf 12147990661) (lf 12147990661)) (node (lf 62126769446957) (lf 7822257242551085383708) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885273) (lf 107761266884616) (lf 8120885273) (lf 8120885273)) (lf 16980598971)) (node (node (lf 846764701413228684) (lf 1008922877850550356) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3825639465) (lf 9150395804158429397038) (lf 3825639465) (lf 3825639465)) (node (lf 15906676933) (lf 7231862345302922264590) (lf 15906676933) (lf 15906676933)) (lf 141304359002305)) (node (node (lf 55528357404707) (lf 139648580960286) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100905906333) (lf 1153019920293822476) (lf 139100905906333) (lf 139100905906333)) (node (lf 132507057873069) (lf 8707745996286051516448) (lf 132507057873069) (lf 132507057873069)) (lf 3260721))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 1153029268759904324) (lf 1925315) (lf 1925315)) (lf 2056371)) (node (node (lf 10671546515) (lf 1026927928967725100) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 9150611967044938924060) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701911) (lf 84671790792716) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221)) (node (node (lf 105014166282383) (lf 1117018065000661092) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 9371981922920320254016) (lf 12416524441) (lf 12416524441)) (node (lf 16711999717) (lf 129751902421006) (lf 16711999717) (lf 16711999717)) (lf 9482770506746634698944)) (node (node (lf 125906229502117) (lf 105564659515436) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 1112511164086730778) (lf 8523341855) (lf 8523341855)) (node (lf 69826438291503) (lf 103365099356196) (lf 69826438291503) (lf 69826438291503)) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 139649654702126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 806241101328810020) (lf 106115691421857) (lf 106115691421857)) (node (lf 70926084202605) (lf 122057602613296) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 11543879812) (lf 15033983072) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060943) (lf 8265096191712208519192) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107962574) (lf 76974940848136) (lf 16107962574) (lf 16107962574)) (lf 16980549861)) (node (node (lf 85232590831888008332066826) (lf 1144021519816441908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685090997) (lf 9150368779262130241576) (lf 12685090997) (lf 12685090997)) (node (lf 9371954918371161129118) (lf 8191147079233580695564) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106302)) (node (node (lf 10625612834976808796184) (lf 131951596797976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860077) (lf 9372063007504822370404) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664420122792) (lf 8707745992987516633114) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3326221))) (node (node (node (lf 1122437) (lf 3178861) (lf 1122437) (lf 1122437)) (node (lf 101716705222793) (lf 131954281152576) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545760) (lf 1153019921904435236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194289) (lf 9445732872617296904260) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237139) (lf 878300893853155356) (lf 1237139) (lf 1237139)) (node (lf 16040452239) (lf 8264916049926136627228) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (lf 17249018101)) (node (node (lf 33537319477261) (lf 1135014321366990912) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564851) (lf 9298167911833444024360) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 8781650055176219508748) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 1008894837821505688) (lf 138548935098396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100906021045) (lf 1071955126732570632) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925347) (lf 7231916398394055458848) (lf 1925347) (lf 1925347)) (lf 3293473))) (node (node (node (lf 10134560903) (lf 3506547) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 179227241070598) (lf 1071960077420576828) (lf 179227241070598) (lf 179227241070598)) (lf 111830139851395718072385586)) (node (node (lf 954862087250788484) (lf 109964250382376) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11216124835161333678124) (lf 1026930676673052700) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120967193) (lf 122054918258696) (lf 8120967193) (lf 8120967193)) (lf 16846250171)) (node (node (lf 34636831121435) (lf 1135023667417153620) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362543129) (lf 9297996778346138517550) (lf 4362543129) (lf 4362543129)) (node (lf 15369543845) (lf 8781388847497343172622) (lf 15369543845) (lf 15369543845)) (lf 141304358772929)) (node (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 846775145766289422) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104396091565) (lf 130852622024736) (lf 139104396091565) (lf 139104396091565)) (lf 3391797))) (node (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611185293) (lf 136355548954736) (lf 11611185293) (lf 11611185293)) (node (lf 778319) (lf 15839158380) (lf 778319) (lf 778319)) (lf 9224480056518695862450)) (node (node (lf 14429642887) (lf 1144021519279570988) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 9298239962830412316700) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825364418591) (lf 7231844329804901122060) (lf 69825364418591) (lf 69825364418591)) (lf 1153060609606975724)) (node (node (lf 105014032031887) (lf 1117019164512288870) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 1080981571735781462) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16175128777) (lf 6936696432321592819738) (lf 16175128777) (lf 16175128777)) (lf 3195139)) (node (node (lf 8412526037914533249156) (lf 123156845821996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 846764694902824992) (lf 17114341567) (lf 17114341567)) (node (lf 110621361578709332299202606) (lf 8707745998485074772004) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 138550545711156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197744801) (lf 1112492473059868708) (lf 141300197744801) (lf 141300197744801)) (node (lf 1657395039200723052) (lf 8707863098672456384560) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9961448981879698046982) (lf 16644595832) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819243183) (lf 9150593950447406153752) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 6493893499862860808200) (lf 14698586323) (lf 14698586323)) (lf 16443547829)) (node (node (lf 120407194837147) (lf 1080971125435793466) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702859460773) (lf 9297969753449839362088) (lf 134702859460773) (lf 134702859460773)) (node (lf 8657838175) (lf 103363488743436) (lf 8657838175) (lf 8657838175)) (lf 2105473)) (node (node (lf 10625756967207516209176) (lf 92369446043676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311925) (lf 639585917299965960) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117024664285675688) (lf 130852219371546) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 14362935382) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 11811577904) (lf 1614019) (lf 1614019)) (node (lf 17248952557) (lf 130856782774366) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 8707601867903835865096) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056315)) (node (node (lf 103914654638235) (lf 123158725681248) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564823) (lf 9150539918246993887276) (lf 1564823) (lf 1564823)) (node (lf 13134568224772871192612) (lf 84671925010446) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 70926889394241)) (node (node (lf 11208532131) (lf 105563719991326) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 806241099718197260) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129722662957) (lf 8781442900588476366880) (lf 62129722662957) (lf 62129722662957)) (lf 3408169))) (node (node (node (lf 747680011046158471) (lf 3408249) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 33538393350157) (lf 136353804124246) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 16577495108) (lf 13490495625) (lf 13490495625)) (lf 2007251)) (node (node (lf 2080579607) (lf 1080971124227833896) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 9298113862040845713436) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765696389844703002650) (lf 8707863076682223829000) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 70926889607277)) (node (node (lf 52228882915343) (lf 1117010368419266646) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639513) (lf 9298194936729743179822) (lf 8120639513) (lf 8120639513)) (node (lf 9003074083391570215076) (lf 8191147080333092323342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224686305)) (node (node (lf 95119098552483) (lf 123156577386536) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 9530433550) (lf 4362592303) (lf 4362592303)) (node (lf 1135039063399415980) (lf 9445795903220870905888) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408183))) (node (node (node (lf 900812294652502148) (lf 13087473688) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218125) (lf 139654620758136) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 16577839214) (lf 6375989263) (lf 6375989263)) (lf 8121131093)) (node (node (lf 3825475609) (lf 1116999921649516590) (lf 3825475609) (lf 3825475609)) (node (lf 483379) (lf 7822176178857304195102) (lf 483379) (lf 483379)) (node (lf 105785658228184424395685918) (lf 9445453618654073847820) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1139548161054703804)) (node (node (lf 122608365592719) (lf 1135039060579942512) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107355) (lf 1144046260170244208) (lf 12685107355) (lf 12685107355)) (node (lf 15503794345) (lf 90170288537626) (lf 15503794345) (lf 15503794345)) (lf 3547567)) (node (node (lf 3154452519) (lf 139649520484396) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 882793492458659872) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735759) (lf 129753378816036) (lf 140203907735759) (lf 140203907735759)) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824393) (lf 131953878499386) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728433) (lf 12013830180) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175194349) (lf 129754989428796) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044522893318) (lf 878300893584719896) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 9371657643955939688476) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 7231817306008113594376) (lf 14698569875) (lf 14698569875)) (lf 1040503)) (node (node (lf 981871590655615122) (lf 109964250579008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516147) (lf 8486367057400671240232) (lf 516147) (lf 516147)) (node (lf 15101321377) (lf 8707745985290935238668) (lf 15101321377) (lf 15101321377)) (lf 70927023841345)) (node (node (lf 106113677910169) (lf 13423050780) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 882803942382665736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8255299691) (lf 6493992592248802672672) (lf 8255299691) (lf 8255299691)) (lf 3195163))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 12550774947) (lf 16107765872) (lf 12550774947) (lf 12550774947)) (node (lf 178126521409540) (lf 1062947930162167856) (lf 178126521409540) (lf 178126521409540)) (node (lf 17248952497) (lf 140753461313646) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147990681) (lf 878307491057238046) (lf 12147990681) (lf 12147990681)) (node (lf 62125695688745) (lf 9297942725255005323292) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 8707655911099364409352) (lf 8120885333) (lf 8120885333)) (lf 8523833403)) (node (node (lf 10805813389) (lf 136352865214584) (lf 10805813389) (lf 10805813389)) (node (lf 2023575) (lf 9298167914032467279916) (lf 2023575) (lf 2023575)) (node (lf 130307497681093) (lf 7231844330904412749838) (lf 130307497681093) (lf 130307497681093)) (lf 70926084087873)) (node (node (lf 1859747) (lf 123155906297886) (lf 1859747) (lf 1859747)) (node (lf 139101174472877) (lf 12013633548) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788193594314407980) (lf 8707709967489032486944) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440943))) (node (node (node (lf 1188972292462395396) (lf 3539321) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477723173) (lf 131956428636256) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695939) (lf 1112511166905303108) (lf 1695939) (lf 1695939)) (lf 2023635)) (node (node (lf 10268893331) (lf 878300894926897196) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 8855446047466539712540) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569883) (lf 78074720927756) (lf 14698569883) (lf 14698569883)) (lf 14020102025499227619436)) (node (node (lf 88521357615247) (lf 1117015865977405536) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 9150449853951027707962) (lf 16711622837) (lf 16711622837)) (node (lf 16040911075) (lf 107761669537806) (lf 16040911075) (lf 16040911075)) (lf 141303956119745)) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 1153019920428040206) (lf 4228341791) (lf 4228341791)) (node (lf 62129856929839) (lf 96768029491236) (lf 62129856929839) (lf 62129856929839)) (lf 3440955))) (node (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 8264916047727113371672) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695887) (lf 1071978769118249054) (lf 1695887) (lf 1695887)) (lf 8389566517)) (node (node (lf 10805780617) (lf 954870335466537012) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 963880282023968798) (lf 1532083) (lf 1532083)) (node (lf 140202833862871) (lf 90169349013516) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843104910) (lf 1144052856904466556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845856923) (lf 8855446079352376918102) (lf 16845856923) (lf 16845856923)) (node (lf 16711983305) (lf 9445471640749164757018) (lf 16711983305) (lf 16711983305)) (lf 3227913)) (node (node (lf 11745435815) (lf 13423198254) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 10737836064) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203773255855) (lf 8781650068370359042084) (lf 140203773255855) (lf 140203773255855)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc00781ea8563015415880a69fc30d8c0644fdf892e138a7eec16d06813f6e0148ea69ecf0d640674235846a0d023edc3230fe21f6a3b3c7671ece1da27c5c03b1efd1e7e431879e8f5b3e2c3d64f698b5e3da27ecc055054e02aa7ebc5970b2a14a42b24445886e11127eacd171fa736ec0948d889fa31df47e7c8630f0d3f362038a269f97312c62683409f933e245154fc7886e00fc2234e5185fe39427e2cd25025a364a7e1c6cb0e213f0675582d29f7f08f42354fbd9d560b3a7ddc2ab06813ee6017806c9f6f1df402e4fb58d56014c25d438185fe0fcc1c04fb3808a00847cf4fb19f6204bc0958ce69f6333c40968d709e1f14747874faf946a28ac3918a309f5b0bfc1c04fab855e3ea62d682469f4f1b6c6b544b98d5612e27d2c305019d3e8e7a3818e9f4310041674f9f8f0e218c3be8f9d81ea01727cdc5b10cdd0e76201839c9f3306e4125482b90b620aa3e5c7e90f953e5e0d881af06c610b27cac31103d1212e425864e9f2700d409c80b101a13e46055801302493e3e00a81ec9ee70abc2d68f728f4b20743d24f8d8a5e16f27c5c83d0f013e265178487144d3e1e07a80628eff05c479c406590a61dfc031c0650002018a7c2c4531ef13e0e19b842a889310dc2244ebd81c23af2224c03d08913e0631484889eff06e40f74f7d887616bc2354f7b8b6216bc3374f798c7a12227a2c2af1e893dde0938ec69deb1aac77a45a98b5616a43374f758802064a7b9c24d002a02aa7b8c42706821acc3b54f6f83de0c441a04f6d89b616ac2354f6b89ba04827b4c1bf04993d9e34386f69e9300dc7a44f65887619ba7b1c01901913d860dc82449ebf06e40f44b1d826a023258bcb1d070a2c5a7aec36308553d6e2918f0e9eb303fc0374f57802a3cea7aac00d02453d4e1378eb69ea314742474f4f809a39623f2c83d0fc91e3e3f4878e9e9b128c06580f300b93d2e00a80a69e9309bc0494f47907a1eb2795c5ad049a3cac1244f458b5a181a7a1c5ad08d53d0613781e89e7f0abc2d68a7c9e7b01340524f3b8b5a093279cc0b11e6f137408f4f358042020a799c6ab0d4e144a798c1b9003d3cbe15280a69e5b008402f4f2b83720a2a0b1c1631a8205c46b8416382d2058c69b4f2983720932793c3790da53c9613681b903d93c7e78f80829e4709e41734427882e109c1a04f2186060c0400f4f1f9cb616fa78ec21503a13c6e15780a68f9320643e44f1982ca059c1a04f1783f22a0a78ace5b0b7920d640c88348a230d9c083450d8a22118428645f788c611a428545f18bee17c42354f1381d212da76ac6a707ea3b52388c6a70e213c4635c869f0e36179437f4f0f8c5a123a786c05d0f231e44430877a901b203422e4f0b87de10b276ec8530efd21b676e886c9e131e4c418c86310613a163528e849e0f0dac7424f0587de1d34219437185ee042c1b84f0385ee0dc2780c32b064e05e2437c86f10d93bfe26a8157021d3bf619b84329df706a42184ef99de2020a77bc7930feb218c3fa4ef380523bcc0404ef5892a12e2779c43f1de31e3c3f487fa9ddf0cec0bc4eed9002214c3ca47dd90de1f72775c53b0cdd3ba60bf83089dcf1a3c2e586ee9dcb19943794ee387f21812770c36107de0b942164e6d842e0c8c73687b48fa715340f747778eee1f4a184c2f506113b7e35386c10e1a399c3774edd90de21523ddc8470f753b6e2e786f49db31fb442cc85b10b13b5e34786f282ff1f3c42b417b82f60cdc0bf48498d261bca3f7c7770fdd1de63bc88490c9d1f3e43487ce9dab1b3438847d58ef21f5419147b990b61ee2413c86f104d211642388449da7199c1a044098fd61022768c2ff0d4e1b34337431d85fa0c72767c6bb06df0bdc1b74ecd904e21bc3da4ecb8d821c3a540c5a714fb06e412346f99502132453e46f58df2194c37a44358d221bda218c435064e10c2764c1631d8f02c408f4ec580720232761c74f07de1c4209fc13f1d7d3b060608ebf806a023275ec363033e041a75dc425082a0d0275cc2871d6f00dc0474eb590661fde42987f69d670cd42164a978072111a54ac039011d2a4e329866509592a4613d808e951f2a3c5488a95097a2a5a547ca8d152612fc5474a8d898613245464eb18a3e1442757c02704a6020c756c2cd1d571e1c43187c29d530a6c3024ea781061dce3c487730fee1102752c53108813a8e298802b08813a8624b866e9d3f169c2354e9d8b4211aa74dc2770ba93a6631d848e8f6720643d94e9789b219ba74ac6230b421752749c28f01353a4623f848c9d1f13742354e8d88fa18a4246408380f2020a745c00f1cf93a2631985d49d0f00ac10a804500bd3a1634386b49d07003c740c277011d026e03d809a9cff11fc73d4e7d84d2023a73dc299014d39e600a800f1cef08cc0384e7586c610ca739c86910951ff643087fc9ce318442de4e6f86461f34736c86f0fa939ae025809a9cd308b40384e678c46399623e848c9ca70fec3608e529cc71e14730c8610f21397e07e83408f3b21843ce4e5d8f3e218c3c94e5b906a20643c64e5988fe029a72bc4630915395633e86e29ca71a9c28187450e2139461fa86cd0701393e35385fd1c9b082c2b24e4b8a4e14d2724c0e5096d391e118822106812e1635086a317092a0e293855c83c3119c0eb81e1003d0d3e1a2834f1505) (ReplayFast.packedGroup 6 0x3d3421f51038efa14c43fa8440a20314640a98477009612cc279881b21ff1e6c85f50fd83ce0c72863c0f5218d428e22b90a2a1f70a3c04e4e9388f23a4a87cc34b0d5943de3ba87fb088143d6251843ea1e71b341fa870ea1e30fcc09142818502023a405c80b100514fe27084df0a7e154433750ef8b6211aa876c4bd089943ae0a6900ca18f010c86350e989662dba873c5311ce14396269876ea1c703b425d4e718b3639c2870c04d1cf508d611182349ffb02947fe80a6a1bf1dcc043507b837241ea7ddc2a71f7543762608190a1b705d40bb83409ffb0fdc7fe50d98162048a86bd0d51ce540a6739804508de40a286ac77d1f9e404a869c05300aa0d027eec16f1fb93b360fc8ecd107943460218f9ea19f040c7f750cd8b523a3a865c4a310a143267e88e72a18f054c28c90c5a17e0644861cf470f2d43063bd8e61217f11dc0a98098a17b012c239814d025242ee04c8e63010142e62cd85e30b79400e0dc9002a16f168474750b586ba041a859c0f51eb542c63b98080a15f16b474750ad848e092c0ff83f1056942ae2a38a96a15309dc04950a78f22017a852c253010514b60df852ca1031a3484050a38a8e3c4a850d0951cd5427e14a8246a13b11dc0ab809ca137032434c80caa133013478dc4851e35425e1ad831ca12b1e4c7e780828b4716942d1866ea127032406586990639412e3fa904aa123113c14685590c09423e157824ca11b10dc235508b89c20dfc091508988ee3d12843c26b0ba9421601e8446a10740843c8805aa0cf11dc833508186be1ad283fc253042a41ae8358fe29ddb113c7768e6aa0fb008412982151e6a1e343c487b31dba1fdc7968063087e001c07984a301a7074418280cd81a60034066507b84e207b283cc253042a3cd47e88f2ca0ef169c13582468b931724235507589be19ba839cfd1010541c6414880f0a6941be0af901a9fcf3f9c402506d84a63a1c835cfd11e6941363c987951f9e1fd476e904d1e6941a676e805ca0cf055c04c503b8b4e09ac81d50658b4e1752831ce631cd541867e78086a0bf1e4c7e78084a0bb010c02f505b842a3f8a82cc6c10e29415e1fa86cd0e293bae2a28eea900f14d44108806a0ab02940298340a0a7168431285d4a04311e4810505185322a0272fc1051cbd413e3fe87f2a09b00a47f181cb0881412e2978440a09318d42a485d4a08f03042225045851a2a02821c3f11f5941062798817100540fe34886f2a07b1ff43bd503b8c6a151c2ea5039806e09ec04550378da20e0281ac3412067039c075801ea063398404c502f8d2a155a816c2691fc93a3e2408e8ea057008c10a805ea05312cc3bd87fd0899409e7f7806ca04b09a454a5023806a022a810c0431d25407e14d82eea03b10a40d9501b82663b1a80cc6650971405e14c80a8a02b12a43374f1782663c5a802c03b2009404e01080809f7303fc7dc5011805210fa807c29905dd40360218098a017096c79a4f7381f204041a04f5b808601727a2c04301353d0623182469e2f02c40654f0f8ac6083a77fc4d30fb13bce0258eb189661132736c28f1cd52a360ab88471507001404c48698b360a3c2f6422f843e08bc1a0486780961132431c0430f0a398404d4861890a3dca42dc0211cd9214e01b8f4090a301e4779484f84ca402a426c47d1eb5212e2408f0e908f01f477f483d8d423c5a411c47b1d6120762678a8c8fe31a84541455d8d4215721b9c2f706e51ab634e86ac8e031a7c38046ff8d3e1bfa086c07d0219044e03e8112822301f4088410f80fa043a04ec07b01390c1e17a830686170bd4185409780f6025a04fc07b013d026603d8098810301e4040408580f20212043c079010d1fa62428f448f7b1fc43de47a18fe21e82191c85b06451dd63f487748f371fa43cd47d990c61f62004c86300111ec643187b089af207426b4821908e208a40cc869109520464348866901f21a441047e790321f9a405c83d101d1dc642987709003214c400476f90c21dba3b6c8610ed9193e428864e9013213c3274807909a193a26bc81109ad1176405845c8fb3202422e476f900e1172191c7d9064500263b780088eeb1dd400447718ee200223b6c76d001139ae239807b1cd53c4e01984469e0f1a947834f1187ca3c4224ec49d1e253b2e3538eca9dc31d347704ec38d4e3b0a386c6a70e190d3e1a8834e8e2b1a9c38a470f8d4e1c3a250c43909411c4e35387128d6b1a9435a4e4d8d5239322b2c6a90ac914b621d852c888f10dc2234e498d56392225ac6ab096912de35584b689771aac25d42b1890a0ac279ec47f1e792a061388a80970b1a745c24a97886e2a5a805c29902be02a42318a7c902f20f440b5009803208fc091500784ca29f2802c34102020c44064500384ca07b2800c22703d93ede04187878f0e218c7db4fff8a56007a7fec29d068120fe40c883e9ff714f42a5866e9ff3099414c81b9048a29f423185b1070202a27fbc6fd0bd93cbe2428f2e9feb00ec0f64ea7805209842988ea69fe71b1c1254fef809e3fba7f8c41305460bba7f7c051068139b6796805d06a639b2766cecd042d3fb62208eb50b793fae016808c9fd3130402e4fe780ba1e0e3f4878280ef08cc03ac075001601da7f2c5ad0536091a7f1c0451e5939ce0228f9c8faf0c8c3278e730fad07ce115834083d7)) (q (ReplayFast.packedGroup 6 0x3b3e3ee8ecea49b0d3433c873b2261492e33986aca49319fc18452478cf20c1a922c35924871a4c18e52418eaa0d94742523f83560bc27fcc3f90e251c0635c87009de300a47fc8ef1220d43561fc913e8093008402190d500bd011e0238049064548f61f6842ea4770d7c346831ca47311cc84847e58fca1e2a91bc28d05dd18e631c92358dd6175a919c439235148c6447801e8e831d04742522f86ca1d2c785522d87ee01bc03880eb020607fc1a04eab859e3aac043522b88d2455240dc79b103548a628b8a54a44f0d9c1a05225877a10c204ec09d22320b3a911c031061a08a40f4522180de1624036521f804e4292853d0a7204148760948080a4370c540f5521986823eec1ba8244a42f085412982d2a42b3944286521386ee04728aac13b22a9484618a803b241f07c42be81e8a41b0c3411581e8a41704e475f52098272024a903d021051e481688c82cca407051475f5201806e0a0c047460b88ce182a7c3cedd1f0d47fe28f848aa3fb16b430551fb86fa09127a0c467003d09a61348f40a25b44b402e51f981fe01d28fbc0b12036137c8fad09b095a032a7c7c00b1f1d47ce13491e6a3e311c48e251ef8062400a8f6c02d1cf947ae2438a60a3d300b404751e7806a023a8f2c125003209128f1c005021d02d605a815d023d478618a81e8a3bf09b453e51dd843606dc0f451db850a169c8e351d98aa6150433747db85ee0f7c3ed51d786ee0922433c47310cd4756319848ca3a709c47cc459f8b36167c40351d18a920a1c74a5091809639843fe909101353d0614c808f0016003c7a080a685130a2404850ff9de6012c87f8804a39f011425990410899473601691cb84e6023a8e4c12f010d44960a49124a2fb009421f4f1388ae3c4a433c7fd1cc2012c4338099095e45f28e3c1b906ee092a8e2c045089d470e12d8082a383101c8d851bf814a06cc0298055084d46f628e8637091146ee3208596a373011402e4b3d8032003c0674b35967a133459a51b7837207c28dacf7f051546ce01290b2a363146c0cb51af839636a23ebc5270fad46b60949158a3570d8c21751a981ca12e28d3c337064e041a407c80f10ad0e860e581cf0741268e4d689a1097e268a7dbc0431f6d46964d684c91349468e01d80cf234300640f7519f88e6219a032c0650f114676137808ea33711fc05251998d221bba8cbc50307f61c4a34ec69d06ae035c191481d896e20726f4c043225a017a5bacde916e9451e6818d109f6f00847db50b19ca2181a830c4210361037e07180df003d3c36012805c9c0f00a404142ad80863c3404d42a985520ab41a04de984b6340a546c79d1cc211dc54646218c424502423c52f1bb5000e84e88470f26000c8304ddb805242c2074c0e9003d33e667c8d089a33098c1308dda9a07340c703825d1bc5340e12b82531bd12dd667d8d1916e309446814b6d93de27b426189f29517010c04b4a8787ee0fcc79d48718d72451c371881110e12a165428b6d150e130c5454b6d898e13145ba4a8596da2a142678b70a32b012c04b519384ae462a67dc25b04aa096467d519188d218842e950f98cf243e28c7c859108546363ee8864a31700a477c843ea31311a423091878d521a9c3004e5d88d2024c007824a99f3097c67c4b81807603225bec46516f70ccc02b8f2096f30b3c88c8e6a951f39847354847a13a3974423481d951e20745bc84c509822df25bccb7b09962e0240ec4cd103a131c5bc510d8076033406582fd221946162228556a3071e14041518188fa18b42445031a0621e128bfc25b0c2216fa8bec1490a152a0e541810ea2f7012c2275179a2ca3cd28bbc12904b602128bac469023609328b9c37d06fe1c3a075c0eb01c201ba8b8c02d050145be23f848a89eb1bf427a516d84ee45ae2d3824aa2d3057c052516782be3cf28b2c02100863d1404c8f2d00ba0f8c06b82b903ee216a8b1c10322c30c3c064515f8f1a1e6404180010131457600c824aa2b701142265159805202028abc2111e59455605883770245454e36084ff1d851b1600f8f21040a0d02361c6c30d8a11aa1f2c3e50dfd4546005801503e1453e159914d82ce02a28a5c5ad200d45261f48faca28f1ae437f47438e860fe42fc8ecaa28b1a4c3638fad064e0fc4540831ca28717cc38945f18be21c3a1c0c115070145062d085d6a27f1b04388510f8c661222766c07b02ae135488780989d4b1e247e787f71d4a3b34220504da09a3d1289ec03f0372153c800513b804e3fe61308082909f213c7fc45a38942168a548c037152144e623185f70a120fec3874ecd808a1df43ff805d00be113c1a98ecca26f16842e951358f761f42878d0f11d8d1ede10b87b70a6944ce23485d48f6f203c3db51318d5a3b64205501589564052897c4dd02723b1a896d0310ef53b260998ec8a2571a942c751298ee21e22893c48302d20292892c28d0151448e21482f0a243053404c511f8906142a88ec0210b7a396c041511ba13619ba0c3c187059d446673087c0a22f3984882511589ba0602889c5a10c0d44463f98f4ca21f1e6c4064ef79dee110287ec69721f9423e2d6908ea21b02bc1a04e87804a3a1a885c6c71f5944260119028a2070844175417582ea0292743d1031d0d43be26d90eea20f00ac2988442a20b012c239809888bb200422e4f4d804a) (ReplayFast.packedGroup 6 0x9b479f52a38b363fb294fc1271ee93e5601882291f2946de13691b6a4c304ac7ba515d8f66074e76e81d29cbb39742e141f3843a07ca7aac15109aa13ca72ed15d05a504f61398377027a39747aa8092a2bb20c43e150a5816204ec5c0438180fa0e02843c4dd24c1410e1f9817c9ffb14c412a85bc9fa70fb42154fb1827247da798c40705a53c7602680311e41312615080a907da0bb25ffc07f1f623f4a5f1d261028d05d60298174979711a42eb4ba380aa3ff25cbc2a101512ae60af812093c7049c0978fd30efe38723f2c42304620bc23d1c5a7210d1dc6238915a870313543b742fb86060bfc09140e781ce03845c0410d8ee20bec086838104e22f2a1c0c10d049e00a4041878d0f660bec3b885a70702429478e92a30a5e2e5c108863308b2165c2e98491254201d2326c5a70ba50bee086827107020434127802901061e343d982fb18390e061c0810c8c9318cc2e9439f8c62174a1c0c26b186d04363b8810d17a50c8604387e50735056e0dc8112821b0e040ad8321021a30da190c321070230dc29790a5258d0c861c08c3706420bdc17a825325a2278c1d789e482b7056c1c0929e85f318dc2ed415b85f214bc0ad8ab917fd056e17c852f070230dc852815a85f30be4190d1b718390c7e058813b00760c5406842f985f2094c90f878d0f660bee78e92cd17450be61c08c3683a3138483a415ba3b63072089c24b2086091a086c1830ee20c8417d864d063e192417b82f50b6600a4624825701061e343c287e70f3a07445f1812d021a044c1cf839b09aa100c0ad86df10221e8a0e8c02900f20be417d8c4904ae020c3c2876d0082074483780b1007611947984fb98b4e45720e8c2fb05f20bd40148079183a094c90f878d0f0a1ecc3b68f1d03a201045d182111f714b462d385d8a58b11a42ec529f8052312461b8bff04ae4a7c3f28082a36f00ec18a91b6a49b00ec0f843818c760e043b885a7249a2e5c17d82f9005201e42ea852f08821fcc022876ca257399c2c19052a0ab120c0b480a8a0a30c340f54bad8d2e0c725c9cf1920a92b0e35580ed06812b06354912a95734b446ed43818b4e0a6412380150492414417982f50c6a2eb42ee80a3014e0bac17683ed09064b142eb90570d8e49148a4838102be05b455c8e47172604bc6244ab995862b042f28ab8a5a304a45f14bad8c6a169c14c8247002a493417d82f9005201e479782eb175a08440228fe3259f1db43bd4ff788ea3fda966c47f259711648ea52c9825e376a870c47f21c149363b88bd308fe4932963c54918394b162d382990bae09241d482eca49b43845e9504d88e64132766c4771d99492e164924ca39f11bc8e750ff88e643fa7cec0251f3921a630888689cef116473b4f1d80463c720bfc34b02fd4726396924a9de711cc77951638042472268cc25b1a314126017916296fb0cc45be427d84fa412294ac27125294af622c8e78a53709d494d460987da18228eec03123b945ee239917aa37b11ec8de51c784da471a89ec265227945161d79144a29f12148a75245877649128e9c5a723a516be01c84448a5b16bc2964ef581ca3bd224ec6ab093943de23185d68ee343dc3b852a98c66175a852c02925511dc661b802900f60bec17c804b08e61db43b88785051a429495e52c394ee28d43988a78a5831074178477180f60bec17c87710f2a026a95fd0810b1d4af65408c1ca57718d4119845900ea475417582f1092248fc95cc46307d646ac3ad85d6a56f03840c050f78b4e09ac31a85d50a5e00a403d82fb05f243da95ac47b0a3e3a62959c407059d4ac61f582b4a1ef012c87b52af8c2217aa954d0a504a61e343d992a8a55b08b403a515d86ee457408e529f84ae4a7a955c29b05d944463bd9110a2530bec17c802922524562771cee30c0148fe22c80770c8208cc91f8490a45312cc91452138162484a8f0c03b23c14aa617c82f5004e0752953c6370bad4a9601c80929e3b0be417a8f1ca5470be417a802703a14a7e17b82f5025e4a7a950c7531e0d4a7e200839a9e1b011478650e784aa439a94ec26706ea0a5c122529b8b4e0dd41244f59805e3d6294cc57d09194a5e22c848ca52b00c411681b903db15240f652938aca1642948c36b0d694a3e00e8246a51b09dc8f4528b823e118405252899fd21132943c7f30ff639843c19164a50b02e400f5283808642fa940c52f1fe949fe13e85a720913d9621c8f649f0f3e1c3c4527da1923cd27c0c47d1f0149ee3fd87831ce5430602190c11f3949e691c877a83a7016c00381d2a4ef114c7465275886e3d0a939c52f1ce13f1e2298fc6a2070a348814ea98b5a18ac7544fc78a9e3f1a938c62f1cc916ae302860307f616ac937c5030e213b2626e8ec8a4db09dc54a526b808a3ac2887c453221d49a601e926788a6151c2235265808a1e143fe8eb0a4c7169c12350378c76123208dc11b206d49860588124a4bf128c808525d88f6123a92dc6410921496624a84b4a4af068403752558c5e1154732508588a64212923c253010d43160a990c4a3ff11ec8ff522d809a3cf49168f4e8c13067c8d546038c12118c301417fa48e05fc87c51f7816204720aec13301f205748fb4eb188de3ac2929c523091d17fe2fd85ff08d5452e14d914a8dc71aec3714fd59f623f52928c1fb0bc61fc2927c3550d59))) (q (q (ReplayFast.packedGroup 6 0x17a460e8de68bd3166c0218ea7005201e489480811bb616dc2f44c1d88f201e40948c1d184235dc5478eff22a94d7607a8cb0a6b73a9c6a45359849e4d649ad8641044e3c8a9adc76b1d4e098c9ac8227250d17a63c6883f052211e42f45287807600a48a5900325aa14bc69e8dc117de2fcc2208479250d4d663b58ea71b494d5e10881eaa6670e8c998c3a701914cb69998440a5e71dc4976c7fd0f09401e8aa846923ad3e3e1328299200e3e3c97952a3844e4cc20bfc71902fd47c637d8faf0e4a1cac53050938ca2196c35392ec909f1ff48f8476b8ed64cb4427932d0c821dac23f80a91cb2004c00592a305de08c417682672126123a951c19b2545213e113884ea6ab194432e86a50aae16329a9c2ff06020932849c1a1033a424a9a7c2270c7e0bc2752c1331d494cb614c876aa57f1b6c97d4f2385320baa2e0c5310b81213e427841d1e454a8e20e8423033e424a91bc2671fc947be2ab8592a25b0054007806e9def199437743af875e092a6a7c22523dd32c6021912c98230c546a74a8f8efa1e4c8b2483b844e4b523b5c76b1076304412782610c8248fc6588ea9083a0bb4178828d042232cc0218f2d151e1dea754c26304c2379a658c641049e48fc13185b3044e4c8c1758e23051a1bd48a58cc31c4200a4307847914e23d142dd8ef6982b0bf417f83c8982320ec3b592bf18223a9c6fd4c118c820adc996934d182210747538df908f232cc79a8fcf246d30462d980290dea4d3c9518ea90a6232c460a8c1126814d26230848ca65b3a9c98582b70bba4d24659530b88b249c21f1c6590d6a0f8a95fc83b0ed600a411386412616407c66a8f3526861e1407987fd265a4afa8fcc45923f14c2e320883b056e452c80f934f0c1e4c2a754c60f1d514d3e66993499a8a3cd2985c26513e1407e132923e8fa742043e986b49d531b6c538415d82660574752c0b12009353e98591e09a8b00a4752483b8ed619049a48ea9049e0984131923f1aa2351420e934f05da353c146860f0b363dc46a58ff71076200464a4f718a3e4972754d3490ed63aa480f4c95992a01147b8501f8052407a9a8c51f0921407e6a48d6b268a35a2754c6411d5208cc22c8077092206ac80f4ea9a6921dac7548d5b083a4d3e13392aa9d5311f47d38c9b00523aa42ac8d490a623a8c2e087f308b61ff48e253498c82089c991934904c6356a9a4d34919364d3622c934b81fe01da955c62b25554bee30792faa693190411393232692356a6aed26b1ab94d2601493490fe61fec3fe878f010e04b469b8ec924d635929a4c227007600a422093478a5e400a9a2c5312547183c9514ea588e63a929a1cf351fa23d6a9a0c2911e694afe7ed918b0a5e128c95f51a3a102468a95fd2bf23453c5e21f84a31e2d4c8e20e93228ed31a943538768a67f445c3c2521b84f2486a148c47900861e143c48e611dba026404d829100b94cf60da80e103614ca632193388ed71dac31f845926711dae994876b26773a9c65953398a46124299bc79510023bca99ac2271fb64cce2979331837209947fa532f8b224cb62ac917aa6574b546615329844e4c92991c27905e1216e1f1868f0b2d0f8e2cb85950a52155a148c0d707c60a4442d523780861df43c98f2d1e8a084491b4f719d62352a3b5c84d0c7e148c24884291ee2093c17682f10b161da43b583f90d82497438a4f718c7e148c214802901063dc43c287890086398476e8f2d00ba084407982ef03660a340a480969ee318fc2148f711d4635241139322a64f117c2474f718a4610a401487fb0f1e021c09381b501e61e0c31f804500c2084417793251a9214c46b48523085200a43fd878f010e049c0d883f7036a038431f859b0b822f545ec86d5052a3dc2992c4290c7e4c8e13282f08bd31a7c35085e8a64300bc91650a5862a4292734c04d1cd14a2602292889f3709347b48f9a81a7001c069531f8f0a1e243fe8edd1fd1019610a8065243d3fa63b880451fd1437625e90dca5ff02bc97f52b3887606ec00f4ead8c2a4aca436c86d0dfd32be75691c28b3f3cfc657459d8b3a167a98ec5b1048d04860af8120a5170d641a051c78a5e3f6a734c0311cd104d609a8b1c870311d41c04137816612b2090d1c706ee04dc2348120826b002c006815f026a4a2a0d6c0a5002603241ac81aca6370c4406653198d561a9c2865317846a397c03a5315849e044a989ce511e554c463a38ecaa61f0f4411d83cc9d6b0fac21645c188823ad42e0530d8ffa49aa985c01917014c262cd84710edd4c1e2cd84710fb14c163b08430a607084496a53019e8e1f1a389c3ef0e254bd60798211234545f697a917ca5ff02c40be52fd8256065a97dc59b0b7d4be60f7801901a14bde068801903e1436609c90d8a0e3149c838855ca5eb456c2608f0ca5e7118c05352f18622468a977c7f5088214bc8db4819903220a441e4f4d824e3d32186c1b904da0c340f852ed8dee1d92915d22b238d47f624286a70d520abc8fe52eb8b3618447f652db82064b6a974c3ed077a10aa973c39702fd3fb6015853104aa3fb2972c2fd060207ba971c30305fa033a970c02f01f602bc065421b8452086c1a052df8276048a96ec0e106814b6e1888b809f4309647d052d583724b5296cc01f015e3eea96bc0fb015e03c296ac26d23c14b4e0a89260a58f) (ReplayFast.packedGroup 6 0x190422c92bd05e24d048f0840d0832107c1f190ce8387026432082210422070c3b68a8f0c8200a423641c38bd2334404c82210422089c05681c300910886320809904421db43f28a8f908e049c0948ca1174e2e9405893588fcb026432088470052093c32085a70f46175c29784410fe61fec7308783012e0a3494582e88edb4d6c9b54221849e17a40568221243614bc6ed812718423342110c5e919a217a404c80ad0052070c6ed808100923f3c0e581c788e62a3a0e1c183049e17a409381291b2a31bc639911b19a200a48aa81c30f123b743fb905d0882072c6fb41c380520204084c1291b2902b62f48d668133093c0e38099015a2fd45f882330c82116417582f107d6433a056c24f247d02660e385e90052026410880ad194a34f46df80430c824d9402f40ad849e10f464c8221044e19043f285a70f46175c2a28583175a4ca4379865b0cce2a4c363824904960a5c7b98b3c8133071c12785e900520adc6048ca51a7a36fc5f78bf30132049c6ed8049010214bc0e5829120a6370204cc1c71a7a02640e09286813317a46df864100862fc45fa824f005201e46d085a70f46175c297853b0a8a11046ed87f30ff639843c1905d1eb6070c079876d015a33146de84771e8a042404c828d1ade0524174926321163b1c9228ea11679331623991050212052479c8d6e9813093c3208c09193317a470f4c09a56a0bac14680290f4614bc22087f31cc21ff460484731e8a3bcc6624c099aba32620e3c1c7005e093c1198641147b116495e8e7705e210647f2446da6ca41721e4c4410a5e1e8a0e3c1c726da071c9b581c726ce11b411382110c82093c01485a70f464da42eb852f0a7615142b585810b061b9c37584410ff61e0c1e4905d083a47fc8958a41147e28f476f8a27148a1cec2f08cdc88db093c32092c1038e4d7c9b380290b4e1e8c2eb852f0a76151437384410ff61e0c1e4915506ee401c7dc84df09ba092c14b818106020cfc33743c9805201e46d285a7049e32a46018c011ae23d6c3378f65021203cc2369333092e11aa0e3d3670bd2071c0938141195601246ed82110a5e072c90d8da8838f4d9c32085e90792071c108804919a10f269b38641049e17a48d78227255602c48aa900706ee422c230846909be0b6412583cf0792123c60a81bf063219bc377852318114aae2f48dcd049e17a420e92ab1b2a00a403c8cd11bee38ec23c8108a35f190412785e92582373288dd00706ee02c423484df09c2137414b91f7049606040078775837e038488d41c7849e17a49608cab184201248d78dda8213010c0e384410fe61fec73087830132417408481c30ee9071e0e581c7259d4db6093936aa6b34d648aa536b8c82211e42387a2a6d319048aa87a308c2160c81b5359a1164d643d153678bd2359c320824f0052350464d841d05e208447f193658efa412c3d153638982467a9b0c4dd22a9409e07d9026a6b7093c9ad535f8a92486a9adc1270c6a04a469b8bd917aa4554058908b22664d6626f8eea98531fcc3fd8e610f0641748818f44984b197c2564a8f985230945478cb69517010c545805f051a084417453338b4e03348a2824b00324cca27ac47909aa055c27a52cf808637a402f8109259d4cce00780caa65f054c88250cf805e01c48678074a6574cec17582f107d63aec8d54d4f84ca0a5c175485b87de181a2f4d32b0bd2353c42d532b8bd2216c0188233049e4cec3208459257a39dc17582f126823e541f58feea38f1ff4997485b8bd2116432091c70bd208cc2d9843d10b50a7e14f932aa38f17a411985b3087a190422c93329a9f471c6a7529d82763b1a6bec51d0921216e248807510b635f27f2c05104664d041338fe5253a0bc47eb8fef083e196435a53418d521a942ca4d7d9fb635f451f533b85fa0c040f45335852e1034173533380ea1244999885ba542216a999ca3f0b72290a995c2a306814a2e1d482489edf39ac2f1917a8bd317a47b75281825e330a894d08103d53dbe99a8f6e8bd33dbc13185e9044e4caa888ce4705d5424613390069f1f16b491c4f6f8bd24cea7b3c2611965025e0218f5b030a025a7a6c51d1b953c8e01d92e5002a014c7b74eff88320bba5f4c2111f1d17a65f485e9266935f62da8a4297d300a42f480830f123b748c584a31fb614bc753876b0c822fa423f82991cb202a4009800b008201540298f2d00ba084407982ef07da3e746be4deb85fa4a2a6bec64115822fac7b3834097d300a42f480831d4e2fa40228029010635163c48c179dba3e725f6c29b1e752fa63b582b700522fa45f68d39268235122f4cc170bd13086014921b062a4784297801908822e043fd80f3183b1e0c7ad4c17849e19041138f23044e06e41278c172502376a60bc22726b2098c1278c170372452c014803b23c2400c29784410fe61fec73087831eb6061480684791c41305e11381b923c2356a2f4c263049e3a9c3b585e908fe0a6472c80a90026002c00a8053048a0fcc17f864105d60bb41188e47020e4ccc60b45e98c824d64131824f1d4e0adc014935b008617a460e8deb08fa16b47f28019001e11cc6a2909101021dec3f98f4c983b0adc9ac85e9049e3a9c0148c1d1a8a020260ec12702523074803829b1bf1307602186411afa11f42d68fe50032003c2399091222117a61318ea70b36)) (q (ReplayFast.packedGroup 6 0x444623b807b0edd3a3e158914f172505ce0b9837d210d312624085a10c46461c0dc91d304e245042ea868f0d8e0f8c7b28e8e8c573cbc02982a50c5631248884e8d88b23a32771c6011dc63f0a9d1c26f23d145e63ff88051f9e1e0c3cd921f22f14e86127918aa73f101c711517f8b3645fa831c28f20c536f62298dbc9f03114c7c0539d88fe3c6c2d682af002a005c23580a902363cea87dc47921f54d76010935ca363101c07a91b082bb04a48ac87891dba05729cdc45509153e8e7d18796a733116499041d983b2425a9cbc459267318f499c4f9984da3e624e4c2c91391495e79e804d24ad4e560138082a083055c82053938292406a9c8c3bd271f0e9c125538d8bf24e2e1fc870e9a33003400980709a0734646815389802a003c038538784a6096c6fb53859bba389a9c1c3330cda12da9c0c2d906c23ad264cc0291932021a6eec26104b637729bfce271a16095467e5205a40a026a60bcc170f294df605280a9001608247b981ad17254dee13992a486f713841bd409d880202727b5cbe31ed542a601a90a8a6f319bc25484a0a6ef11548ff42918f0a39848108290a6eb120c0b88dd5047602a29b9c6111f414dc60938ebe8c431bac31051818a3a46029b7c623091d4db60109028a6d709dc8f353698042021a9b3c14d22094b660dc92d8a6cb438404b504188ee12cc820919ea6bf081c00f535b86ca1a249acc75f0d694b9e39892e6a26b0c1c89a8218a68f0d2418548198d42149c40c5333a666095c1298de4a667380c12e8ddc984b194461252f78cda196425652e380760c540f840e381c2038c05252e18e3228ca96fd1f114c94b3e05383f701490dbe35f836ea59304b412b8086a57711fc24752b98d161ad2955c9d913a20b044e552a387de0fa4369528b85fe0c0c0af813302394a1e32c866d05fa0c0c91fc4ad01a147be01784ad23dd486e18082fd007607ba8fdc143051147be07f92e2a3770cc419791baa2db0a34147916ca377169c15a9352a35f0c0417f908ea2db0c0417f8f3b190545ae14283caa28b093c88f512b84ea447e18082ff22d5446e2008886a2331004470511586620cbc18082ff048a092c2d682b494330bfc17e8a13942628641c68a32a11b2ebc10a8c2ca11744647d0507786020bfc8b64ca5886e00e4790427b84f632925f6c30105fe2fb217dc32f06660bfc181811d222a0bea839c30105fe09ac8b5505384ca32961128ca48c4b0a9424285a10c4a1812825c15109aa473a6aec04d1ab9401e1928333020d261607a8984a007032c1ae80d086f702c41bd92de9fcb128c18f454d84c64afa189c3130a9a07aa7e8c0b1028d3d8e0948d8a9eab008418a803b008a3f8c02e821101e63d8c8f04ee59fa2456264ccc990f113b7e26e8171223d3b4e86491629d63169c84644f188e212cc93586fd1006205c2784ea1a28a03426eac171210d370605892de88bb11749354dbf82e2405a6b7c0231add36f6320848c9b430d5410b4d6f9ce609848394d5d886e00cc7904d4d88e21bf428b84b309ed3376762802f00de03042d748df80661154916481591be073c47340e581ca12ea087c26304c23792002c4b302a23d5426a812b102620543cf8801000a043a0bac48302e9331614c9076994b00c499d4c998fee110a64ac1291b2d32166418c85068130a632b8ee4984303840be4c098d4a1aa4328865d23dd301e1338246980b196c7694bf59a8204bc6ad47a3862a1e8a5f9cca9025232823d1c03b0f452fbe70f812d1b292e0e88a8122967b0f0c0674a8fa0961ffa545c473196128f623c8cb0908f0a5c8fd47e59c3e04bc6e647a3888210fc29784a325ed1db631a85d3254246ea002c0051d6111b63628209068110669768ef287c73fcc08943c988e64a22178c6870de50b8613585d6815b00bc97080d106060d0204bc0ad0c76025a0e3c5170dfa2e0a04bc029012e020c3c487f7079102b604b81c705e202b216dc2e105b6091a178c233005e190422c8e7726964d0402085e9005231bc6e690cf08e642f46ca808321fe1e1471a8e6102e6026c843828d07d20bba0e3c097015a071c2f48cd0838f00a49a18f350f0a462c0e1c7fd26c506160de824c82bb00a473940998c761e8a04bc099012e0e0c12792bb013249fc04b80990c6a0574097884682bb026404b825d02ba18d4659802901321e8c2978441049e025c12e8da500524ad46fa84771851057693f863500521e8c29784410fe61ff40ae92c91a71057695a8c948133025c12e8383049e17a43208099005e08cc22c923f1cee0bac178934100ea014402783eb06c64cac6138fee8133025c12e85e90052026409781851bb614bc95180811f9e071a04cc09704ba057404c81c282bb190404b825d0bd204b46b381c3044e093c0e1803b0bd200a421e914b200614bc22087f30ff639843c1815d180e30146558dd508f245920aec03b26760bac6a782951b2a31cc0ae41c38bd237da0c2c5e91a9a026601d8227268e376a04bc3e30c76070c04c8183049e025c119845905d60bc403a90372572124204bc3e3038602649b58d5b24fe093c31d80290b4e1e8c2eb852f08821fcc3fd8e610f064a040938f5b012e03cc0c2828d1516498c9228019001e03221f1c1c31931088623b8cb08387070c110824f0c7600bc1198a3c8443070c127843d0466) (ReplayFast.packedGroup 6 0x3f9c6f553dba712091220ac64108293f9e8fb8123033e3f9c7d44ac7955a2b1c1c78ad6845f08bc0834415882a1a5c06180bf0d1a194410f82fd0b2e0b7c723808b1712267a117c22f219d10561ae831d082a10a484082270b2e16540f3820a89df299452a84ef137d48561328f608417082c175519b9c321b6c71350c595de2bcc3908af49a9f2bcc39c8ae2882b10541ae90c52356353c18e50c5a3560fac10f835d063a0b7c7b0441586ba0c7420a8225020d10569a082fd082a433c85a5069a0723f540918ad91fcf11845d14ac595a62b141c78aaa8b47175c5e585a29f530fb40bc4ec78a1a2a6470e4c0580ce2e0a5c8c4a10da619ba5c7c6a707de37aa5c6c7230e5e2e42105c3eb0d52082c6f5417995b205e25c4c3ed082647dc7ea4b838356041a58ec1ab091d2be638c8e2295cb2e3c5c6871d17112b665c1811c873f081c56c439988ce0074126421f87d20e641ae831d0ca237ac32981bd229202fc0619245175a087c215842d033e2c74763846508d24a141048247073e0a2a10fc3e906ba0e6418e86511bd6194c8a482fd15ca3b24083821f08b2433a572cdeb037a0a5405f8ae50356067c763846108d2091c171848e95cb02fc1ae82fd020e3fbc8709285030211947634ad9841a4a123f1c67b0b6a179c838439986ba0fa41cc842b037209943f18c05052a4c723f1c3e907321f8c1ae80c5085602fc81c8a9b153f1a9453ec6ab13451f8e1ae83e903720c6c05f87e305fa3d949428fef1d791f8e53e835d07d20e6421581b904ca0a5498e87e3229129f61ae83e9073210ac0dc80f31bd630148a480bf1d8e0994230846508d2137453e928520720b7414c80411536123c28a8c6d180643145ec4a9b978231340978c02873306ac0cf8af90732030c1ae83e9153637ac6029149163a2f0254dca9b0732067c0d281b90fc645247a48a9f263a08249428add1a492a7e7a4823b27ce337c6928ce702ae12cc4de47e3867a0c6c17e8ec708ca1b4426f8ae5250a19bc0f3820d0a590e660d5819f01fe06940dc80f300fe3f9c1cc8a9f15f21f8c0968fc51d8e11945728ad925092be67648fa9203245223f1c0ff1fce0e641b683fd01e60c1457c839b199e1f8c022802120d13ea6764921495f306ac0cf81a507322a7c0dc824f15ca3b1c8a4931d041221e49424ae588ca11a4942820914f92a7e1f48deb263231b21cccfe70356067c18d80ff034a0fa40dc80f309ca2a6c54f8a99025a0e646f58ba717ca0084763846115ca2be411d80a926862f62572c25704c630f474c8c7287332a64096831b01e62b94104919b15b22be41cc8a63138a13ac53c4ad986360bf40f38ad895cb4a1456ec4b311192b66127833d00aa083456c86d11d8e32847db8d3695b34524763852d20e92a7e1f482fd0d4e3b5472886cd0e9a3ea46f58f65047609049f49284953706940cf93da95332a6454d8ad909de2b9254dc4eb09d22b7254cca9b1532139c54f4fe781fe330c0d5819f27da38740798021008a3f9c93553ed88f63b248a48e510da2143a8cdc6c715021bda14ec0552335028e02a829d01454fae05c80c3018a4a14918888b246612f444653e98026083408f846109ba181482b53e780aa028a9f2c4bf14dd34b6696825704c6385a696cd0f04b234b29edc4b70cca126c76391489f530fa41ac82fd0d4e415c6f581bd05523ea2942c0c3250917ee10093da898b13148cf45f788d2144c2fb85fb07f2147438753e38a3a3e129f0c025205108860a98220a12b00a484a90be87c7169c13891d3037217542eb85530a820f8c3638f650cde137c2354625804a1dcc79a42a58b420a9431285690152181c72985d29ddb012c2398eeca7bf11fc74c53dd82a643ea82cc1df20b14f6e0fe801e8ceb19d435653d98d921c329ebc1ff05693a762428e9ca613134c98447098e120fdc2874fb59f6a02929eac5a70491044e3688112a09f3bcc8278ea2800b11bc00253d39d8216ba280c50121c5170601585c0a7a3194c3318556a79f1d7c29246698cd2195425653afa75e1ab29e6c3d507ae27ea9e5c5e1279512ee2ee8e4c893b127400f80ef09754f2e37f861b2793211443a525d8a3a4972144c14505114f1e19a8327046d4ee609f8dd0a6f705149bd53b5886e00f423d8453088a111c25493b8a76711ec28f816902ea02a424793b3276a12e2546c129151930868d38c20951b2a343c291aca78b4a0c3ca880124d54f0e901939ca7831f741b7486790ce11a491c53bf88f612220adc5a702b54ef627084df1ff5126624c849702454eee26d8ffaa77343bc7fd53b782723d229dac66509b24e3428753b38a16143426d938ca76320ac42153afa31e186a8c6d18d1e0541661ad92429dd30bf41ad83409db30fe482c4b3988c2118c3694afd8cf23ba487c4afb88163b6487c4af995f22ce457d84ef16812be69d78af909ce2bf29d7c4e909d62cea9b7c3290676041a684ce1f19f6340c6844f518c6e3d429a3c47d26dd4cd61339334a5d3066c9744fb984ea3ee2434c47910d149d623e9274a1e302c48784c4b825e312a1f0c685268d0dbe1f0836e862708ac18948df9aba237a734c4591cd14b5e02792d6a3930d548e453ad8d9211aa9d5c7931f9e487a9d4c4a91ff547fe22991fea74f13a470e53a580961c1c2408eed8c0e180414685591dd9)))) (q (q (q (ReplayFast.packedGroup 6 0x87c2648a1c826307d41ae80a302aa0cd421581ab03b610b438b819f082619f41c883d310d61e84098437187be0dc2098c1830262042c27489be88270d740518155066a10ac0d58a6314a607d21f2d1f71b0507d60628a5103b60d740518155066a10ac0d2819f043e03140fa8b0116c6042c1c891f71b1107d60ed835d0146055419a842d0e2e10ac0cf821f018a19cc0fa87170ce6493c42b881114360f4e1c886e283eb2bdc58d83df02160e4435d918d0dc5076e0fa80a302aa0d7419a842b034a06ac06281db13490dce2f285e315d907d61ae80a302aa0cd4216842b034a07d419e821f018a48ec917875d0eaa07040db83d3138e18241b9857f135e26ac4cd89b1134e1f8c4d443738b2243f41b943d3836e0cf410689c6871f12e426c850e86e72a845628abd15560ae4702420b88be182a0aac35d02aa1a4c10587550d690bae2f283e48417028c0aa82eb041602fc27780c5134a13244d042eb83561d6c218420b89de02fc57084ef017e03140edc373134105561c7821f171e22d410587dd05d6055405c80a307a6076c07f828b086218dc3b143d3817e0314277820b06ba041c20b870083b70c6c0ed80c506720bf41e9824d1f3611a425043d387da46a4072849b0a1e118c794438f86ba0bac05f84ef04160ce45c7821f018a0bf4346923b03b61ad42138107138e019c4cf415585d602fc277820b07da22d45c780a3043e06ac4de84310e2e1d7c4cd835d018a0f4c87e838f08262b2c54e8aeb15aa2b9c53e81551546077c9e3806b159d104e20989aa82ab1aec17b815488270d7406283d321fa0e3c20989b08bb7016408344138b6a17947888875108a185a1c7cacd15ea2afc56b8ae915de2bcc35f86810bca1bfc4398859249e2a94083806b15a50bae3ee80bf09de22d45c780a3043e0bac2978865071e2a9c20981ab137a10c42ed871715322ad457785b715512a6654c85bb15533d848a34a99956e2ac42f28f110b6a4f2430c4413818a2b1c2098aa9155a132454c8ab2955b16ec9ea8e109553132454c8af2954f087c45a84ef0fba02fc0518b8f10ca2a9c12c825727aa349a553c4ef017e2662432c0c515322a9c55a8aad156e2aa455986bb0e324f044328e54954f4f547b08d08953f26bc4d8871913590bae05f84ef116a087c1754a999ec248ea175c35d05d6269a1c7cabb157e0e3c5534a7d8cee19f45794a5986aa07dc10c47dd89de028c0628a59086206ac0d28701934242048d24373899226b20aac1f70d3e0d5492788550fba21bc3ea837302aa1c0252cc0bf1fd60bf41058339084e42d2209cac908262b8a4dec1ab260913be10583ed043e049c8fb84ef03564dc47ea44ef824e082c1f6821f09de47dc4de8fd4938f0c6c05c80c305fa4a14959846508ce48cc5c849bd824e13bc1ae8feb020d26ee6508c8f025a330a277c21f171e22d410583ed082e420409391f7018a26ec28689bd09de271c52c9019109129665288a53899229d24e3c9c70722286c2648a20938f388c6c4872f021628824dec50d210228745308a65137a143c26d884914c60e4457c49bd86ba118c8d486571e520c724ddc12723ee26ec45bc13f116d26ee2738e490cae199437989bb143a26fc531810b072236224ddc4ef09d629dc2648a5289df26ec274c4c91385139e27784e9138e139c4de48b79f8a3872274c4e909d62962105c0a3043e03141ae842b1bd6067c0d28651063a030c8fb820a916b028c10f80c506ba0fac215819f034a030c1f58deb0ca247dc18e820ba33a082c54f460987d608246f541dd83ba37aa20ac19f1f51104e1c78aae814719041ae88b5063a194405c80c3082a087c17e80a308523aec083806703bb0a540de8f410499028e20a841303ba02fc45a923b248a22dc56f8a7d01460254304835d063a195c0628bad08923afc8d581ab09722a642868d31012e38ba56fc35d116a0c7432983ef0e1e1c448d58481163929f6862872d0e322bc2051c8b7082a0d7445a831d0ca203145d68449248a48ec05f8ebf03ba028c6f58413882611648d340a38c120cd405191ab035629f45f28adf0e5e2bba5f2c72d1a9d29f66b1809719c122de45a923b017e07744d648b583ba02fc45b908114fa22d44d64a7d817e077406289a0916b132445a81dd017e269245ac8b721020d7406281dd017e0c6c45a841503562e0c602806b250a121c06180c503b606dc53e932a916f0d7406281dd017e0c6c45a84150852041c0338be4916b22cc91988b5097e12f445d9359116d2f960dc92849713190c24742eb9ec22eb20eec64103b9082e5e08c4d025a2f920eecb89024e105410f835d04161a5c5d6857f0a92153c0ee83390cb61a9c17586f70ec618248d591f720722f0462b876b17dd0bae09381ab20722a6a0eecb8906ba082c5d681dd01723f2c093821f06ba0bf417583eb1bd641a410481ab264e4a125c4cfcb024e087c1ae82fd044e0c74061865101162e24723420b9f960bf4560820b0b1e48ec7fa9081036e3aea105c20b1f97049c75f835d21fa0b8c7f381ab082610a416f90811f962f046f5858f264e0e7a7e5cfe7043e104c0cf93e701fe093c1ae80f31f9604b45f28ca11bd6008405193431a6d3f2e7e58cc3014600849a18d5aa7cf049c8fb4fe7824e3f9c75f8fd49fcf049c10f835d05fa02e475f8b891536) (ReplayFast.packedGroup 6 0xe2c5a1460396162c3c9738b1082ff05fc15e83bb189e0a3c5e7417f865e199c38782ff05fa05fc5b48b5d16d62d845b38b2506aa19cc2f2c38d0bb307e489a417f82fe28cc0fb82ff05fa17645ad8b5f068e19fc1c691348bb319cc52c87190f7a217c927417f85fe0bf458a8b1916422c8c1c6817e8b470784018826d267501a60348c4e8b2b09b488a441388061b6c5a941e18c1a18a42b8857d0b1218f43198413045a0cc419782b50666015c18082ff060644540f0824c88270cc419282371e260cbc333870f04220ad41998595082632146168c630a6228ea209c52b0b4617642988413179917662098bd08b47104c5ed45959882303c6198c3f0a6214ae5338a050bce29b2294c5cf0e3224ba221c03125c9107e20182ce882b304c10a8b9c8827012c208c473051e48121eec34b15f90eee17f82fd162e0bfc17e838b072e2c4a122c403080e2fc2117cbb100d22e72098c52f1e25030e01b92e48173285c1c28a2280d3100c50c406780ce0d74034810681472984531871914c901a60518421081e067c11783b707720e8c1dd80c3017247dc27485e480cf03fc05183150146019c208841f045e04c40348697076e0e8c1dd83e507ba0054028804d171e1d8c31382b504890f9621b843b08ce155c318860887bb01a405c80c3003e08bc051806702620edc1d183bb07ba1d8c2748b8e87bb15f42bd938887a70e8c7cc439f80523be4221406781460c540338069073e15ec9c4835d01460e8c03383b7082e09120fec6d31ec9031635381fc80cf0d7403480b9018603141cf822f02621a5c05183b707760bf4033840d08b216549a08deb0b463fbc9af406788660ce41f585a307ba019c22b801f0a560f4a1eec5950a52461487b8488873f01a4035857d073d0f4e94d8556873f1244117c06906ba06ac1ee822f07ca15f4292847b091908be1ae81ab07ba08bc20b80a3076e0e8c209848727b508be1ae85d901460c5406180c500d21a5c3018529230a0d741ee81ab01464d041e980a301720bf41ae81ab07760edc0348697018a0c54206822f1bd610541cf8602845f1aac117460b8e32277a304c4370bae155a301c1310b29105e1f582dd08650f960358b8287bb0f740518411083e06ac1db83b907460d7408380c301720c541f284e91bd6308c61e825317810f7605180b901861d3c3b080c502620edc1d183bb07060d741ee887f13e627ac20b84bf0d5627b22d1d233082904c605180b901861a941db83a3026242022b0c2011a3512861f78710882f0fac30486c4882b10dc21d85a30aad07761f7874b0865076e698825b1c8501a60628068826310440ed41099a4e346c2988cfe811704246e6406980d228ec03481dd1482028c1dd83b700d227a420a80a30262105c04584111c79105e03480a3076e27a405183bb148616ec38c808b07de291220ac5bb1485022e09880a3076e0e8c639808a83bb01a434686a501460d7417e86b5084210440838deb0446433a034c0a3076e0e8c1ae80690d4a1a3435a84110117030c0458dea83b713a46f5408b817213a2034c0a3076e0d74034845917061282034c561082e04c405183b707720eec301860b00d601a403381db011607746958d0d1a4e10742dd8cf1062a146c67f81cb165d077609880a30746105420680b9062a1b8c1308c7303b91b8e61181dc882b1054708460b8262028c1db83b906ba041c0618315083a022c6ef8e1104c234320edc5610262028c1db83b900d601a404581db1c22343420ac2611e4a377a0edc0a3077204c4301806b083a103405c83150746438420a8ad90776076c52d84c91495180e1ae85d988b22e0a274c4e9037a082412245618262028c1db83b90ac206ac0618315011617622f2cb8f03fa37aa2ecc427094115861ae8459020d109e9c38560882f028c1db83a306ba108408380c3017201ac0338417084e13a45c745619a4e095467f44278776109a277cdc106f641d2274c1bd1e82092a250c9ef13e613244f544278c7a1d8a20bc0a308221d3c3b080a3063202e406183a307760bf42c78ac11bd6158410384171e822e44919839e882f119400f41db94ea276c53481db0b76072c6bd43dd882e27841ee89e4882f27844f889f513e627dc2f286730e3621c2209c1ab216907f698c81fc87cb00b404941fd8d4a1aac2738be7190207f40ed43d388660fac94d421f867a2e8a100cf631b8507f60fe82010216269439789ae8403288c3978a1c83fb26fc39789c483b726b4510810b1385055623385d88263028c1db83bb25a1028e051835d02aa0cd421581ab026207f410093ea82630d740518155043e076c09883350856067c0d2842d0e8e06ac1e983e50a1a12e424d847b0a1d0f968fb88b687a7139407284e683eb225444082bf10f906de26488968263076c1ae80a302aa0cd421581a5033e10b410f80c5026248ec917875d23ee07d41e983e5036e0cf410489c687cb0f941c88d89021626d44d982bf13810f964e78a1f057e27ea1e9c0a302aa06dc062833d043e38141c889c70c1208343018a25143e27ec2f28e1283eb0d740518155066a10ac10f819f034a076c51183d306ba028c0aa8335026248ec0db842d0eba07d44ee43d387ca042c4e241f58172030c0aa833d113229c400f82bf0c122832098c1f50262087c510835d0146055419a842b0356)) (q (ReplayFast.packedGroup 6 0xbce2598c6a850703d44c84245960e2c242f08b04845f115c9a54219856a09320bfc45926a100de3078f1e80130024320803702fe30fc1178c0f04c2097c5db82191c0908be004824f06020bf49268009049e0c0417e857d007607a20ccc1a3014900de004824f223e066401b8009045e095412c8bb5182608663208009049e199c32c832f064a0bfc17e863d043108be0cc80370c82002412786670cb20cbc19282ff05fa309c5e1863d04a2387c10cc09102861bbc21983ca833300dc004825b04a6451461340378012093c88f8009006e096c12b8e1f25aa15f48db40378012093c18082fd006e15f492640378012093c18082fd03d200dc5df417fa28a00263208008815b0a34034c8631e69011e01e843706622dea004c63318de18f461c80090c5218341978325008e05fc219806919163034056878d045d02b62cd8835015a35747348c671ffa30ba056c219176101a6192832f0866199c387866b066201a42038a3513ce08bc3c687c91d5a0a347a793530b3215940cc836e80d30cbc333870f06620c9433082fd181601a43c687f91e6a2e646ae8e6917f22fac01480ad220d01a62cd8325065e10cc32c833105fe0bf441a87c922fe153473886d517e214bc1e5826d17d63ff45fc8f13046e2e6435a8068845f4e540428127189630541368c1e84333ecc805417f82fe31e20e6c459091505fe0048047065e199c314870f187211fc336817f0a3e4e0c0e68c7518d62e9437e84b31e9e459c59d895909c63efa0e6d00b0f0a1ff49358c6a82ff00240238629065e199c3878c390c1a19ac19882fd039a3d3c9a98e590b32395c2b2800b043215ec22985890b0a3dfc1228021045e3c7c0bf85e70e3a2972122cb9f1fda2e6a117c0211e3e29943978a76839b00240238629039a08663368333276612e49148c7e839b0a34004847f0c1a166c0e6877d0ffe20e47fb916f08b2114c9d98c5b175207868c580291fd107367e78f35091611645d24047808e2efa0ccc5e71459022628a91ce808f480c8f38ebf0c52002461c83251ea611fc333832f0cda0ccc0448017033202a411e846b008e10ac21681350a461d3427184b90a19011e0f083310c52002461c8047064a08dc0e68a19082a27420e6c1e1066218a40048c39008e0c9411b81cd08060eec31e822f042a30ba0f0c6670cb21bda0e6c0091872199c336863d1c46091409a93b309c50666314800918723d4c04483310cd615940238325046e199c32c832f01424ba431e870f0de206640e683bb1c4604fc12241cd85fe0bf415e85d9082906660cc8a190829066617f82fd161a2c6458f8b15164a2c8c2f3838d189d02260448331008e0c9411b847f0cd6196465280a51e42155c97488910c7a06640f085311756387c0e68c8683c3319c5cf8c45039b100c10a88cc8333196433386f1184e304c61784030db624ba023c66b0cce196419783251e7a357402691e9005a3fac9748f2104de09cc2ab889103c218f4910870f185e1bc40cc8047039907863338659065e18f4910870f0de2066402381cd190e14c463341cd848a24b44978719126107165c68ae4815b021c2518127015900260048c3881871fdc7514009818600220bfca0314161c8c50740db9e6a396c73840c3866218a4335856480d3085490b871f0e622cc2004c63d00120784198832f0c520ad43068325039a46ec06d857b08a610b410c8069175e0a3c0bf40698cb2199c37880c300d2322a06dc1cd090e00240f086290c1a19b4199857b08a6161425c8b850432036c5d580c31905036e06d8baf17622e7c147859b038a3fb45ca92011735036e199866d0972030c6318b6d01b63a1c1418c2c81b7318c012847305e62f148c5917926c64d0a061c043051e104406d82cf042a030a10ccbdd17b62f442cd8fed24362f320e2c59b0b2a0712061d0210f261e647e78831107e3cd460f82190b3621a42098bc71f1a030a209c71f25f508666438bc3080600dc70f828326750736004832f0cce18a438781e106620ad43068659064a0c0417f82fd0c662f5488a824d0b320734147916d175e322c10c836f178a214c139908d085a1bc462786db16450dbe5d780211e3e020c36d878d189e1f24136908d05a5086615e8403189e09cc5e280211e3e1c7c4ef41cd86620cbc31482b513fd07165cd80271e3e4e543c687c9107e0b3c38f886882ff2eac5d886670cb20cbc1928b9d085a1bc420940db8f8239848108c748013078419786290cce05fc221863d0c661c3c00480db17bd04c60988e7081b718cc31e84590cd6199c32c80470b26155c01984452332289c521871f2585002619786670e1e116419882b5001231d2023c659064a1ad2004c28f00f60164335865905e60bfc17e89fd00ea27e450389fb141e272c1a693cd070a1a840fc836f0fbe1ee4023832304323a4c0e781cd038a1e4c29580090aae036c01984451dea2802221c1e106620cbc31482b5064a116431e843300ea06ac72b935282ff01640f086290062110c99d85cd0b4605fa2ecc9f9070a27ea0bfc1c106620cbc15a86670cb20c9417f82fd0c7a15e421686f102fe17645868b4516962d445a983470cfe17922ecc2ff05fa180c1a6860916922d3c5ac8b57070a19e42ec4609869a0bfc17e860916aa2d345a381f9071619fc89a460985fe0bf439892e71c46) (ReplayFast.packedGroup 6 0x208e008808f077a023234cd2391cda37622b7c883070a2212273c5d50bae3fcc77543d188ce09fc4d341db9cf6025a07cc1db01f210dc00e801107a2139c49988a32102162c2bf88ff11a207bc34c894889cf0f440ed80f90022006c2b784e71046132c266895f2102033a411c437003a004445384c9115a42042c5857f113e07bc44e86991151139e0ed83d10ade10e48d48823097a12fc273895e904710dc00e801112a213244ab90810b1615fc48081ef11a6254c34cc1cf1be515be49b84bd099624d491988a087a315bc09f8d2b07a2009434c86330c8218a470a804501f2004400d8823019638f407987872015208e0938081263e38fa34cc1db264d15be07c893303b6228c273c585264d0f4652c8cd483b7147c21c84b515ba38e207cc13f1a56128c21b80110872006c97b8a93095a309434a86910d32251c84d894d01f215bc0ed81ab07a1076e014843f0ff61e3c21c91a908be123c32086290c6638541e8840f033e1c3c411808309ce076a1e8d3a107a115be7118a53128903e652c8029087e1fec3c780f90202119400e8011002e117c00d811f22d243c40d08ebd0682122c24780970ade18cc2c48e15041e07bc0419193261e34224a6c4371c55251e21b8127028204cc715894588ce0074014843f0ff61e3c98a80869147251c4a68439099e130c45191a91289296652e8a5b14b1297622f81cc94b7069c28f8011002e01b4037858b087212d443b8897098e22320dbc1b72461229625f84cd1149296621b80110872006c07f91f494a7119421b801b025a294c6b58d99023e0524715804b08e6296404b8e1494b300a412b90310105294e096801708be45a46cc48b1916224441c8892e94a3120c7b64a4b809e12e2405c32b1df9134640584d094770e141cb8acc824b006c08f83b10249001628c8004826f033409b80c8944718dc5114a2d8b4211f43119238944b051c06640b7860602dc8ec4a238a464aea510c4db23b1287e71182571c2927264e489f0943b10ec7ff4a1ba4d6307440244e78362139c21084a09433121415780aa8003184412d8411051e0004657462b88fa18aa4e5c36713950d2e1a58674942f0ff430682c92555283e0dc826d24451be637c84cb099e2cda506cf9500324b6a24bc49709591f561f683eb01510f6606b83d90fa9282e1f582d908651f7616c87dc89e30c1c2788e4a8f9f1f3c1854a078e6a0b2420544439d9e21521f9c7571db5045608a83f3088528161e2905885bf0d8416f842c940706947ae4a0186c20b7c215461b86b20edc21545e38bc649449d8861a869327e41a445f1a75a17c20acc10b02b102ae86980aa86930d2492449ff86ca1ad24fdc01b002203223edc0d70fb527e676787cc93db0d641db842c80cf03e403349e59e023f4a2a7c54f236d191e31b85d48a731e4482e45378a6e191c29c49e19e2a44ea4efc0330889274614d8c06939707fc2ca49c7807a114c22249c58052470a4e1c315050a0f424dfc59b0edd26c6319849085f31bac17c49af967a032a4d6c3e907d63cea4d5c467003a0fa44d4c3eb04990f4e1e981f0934f22dc2eb49a58022023a1d6c3ad0495268614292e2933f18f444a499b8d2212b24cbc6e50dd23d9245bc6e70dda3d9245ac1bd054e498a3f8c21500461d823f0c1f7057e36823d2c1fb0bce1fc20acc3df1e0605643d287e0879719041e5487584b639c441788371cc21e3c749800123851d7612a82150eb921c609c90a890cb1d2c38747dd86c207fc11b46618fba096c12b8e1f04a636a48db825b0fba094c6d486611f8e371a330c25b0fba094c6d482571c3e19843ee80290a5e094c12d8da904ae387c65584411bb61fec3c18127049e3d5210dd2d5015e086a431c5b106f23e62429c47b09b211aa3eec7dd0a92094c6d246278c66151431385d6901b0ddc12581bf09dd1f7612787dc8fc703ac0c047dd8b4e3a223e0cfcf0fea456409387a2840b081415a476780521d9a3dcd2cf02f9114683884508f434a2421f4767a472460a3b0c043214d1d7630892068e9b3e3c3c24701a276459237bd2650de3098479a46e39d1640b233cccc50532005472c466b88b240da152c47d0c764f7c1528e908cc308b496a463188a6111a313c6e70cdd18264cb89ab05922672301c03b25b1179617a83d91cde14aa2ecc3650ebe4ae22e6c31500764be22d1c3f7206916561fb92dc8a5719fc1cb830681df1a2c94840e981de03a2278c8210fa1110e1da910a8447088c028804f262d088e03780710446397a20ac51709e1104e0238c5307770eec637907318710eee61c91f3187217a45df42f38b3611e4406427b85e630e4839827a85e7414c61c427b808e19ac32c8557187209ec2ee80090cd60cc422c8233252509ee13d800908f64a5a13dc27b008e196433691ee84f730e413d8bed181509ee61c83bb1872011c13d930b18c509ee179841302a619b419984b7187243841978181082a011c61c866b0cb20cc4197832506662f1413d91710966155c6168c850a622c0a20acbed1871104e61c90e123e62eca179d0ff18724384023809717a1011e61c8009008e438492a8455091a11ec9a58333065e060433387150cda12e4198866b0aca00246008c7505e60914635815317a9011e02380090797114c74843bb97da31fa1b7c7070ecd0c06094814d1329))) (q (q (ReplayFast.packedGroup 6 0x117c72891730c3e18145348577127a119421b873b0e7e0b044af8e031ca6406c4d54575934e119c00e824d00d6117c4788a9d11f239448b9861f11ea181439d857511ed2a76394872511ea161c47b4a9980d624bc49687190e5e24c48cb892494fb119c2c385810ba529b64d58e03080e36e24d5c403080a36ba0aac0f908ce007443e8361141621f44d5827502a929a6233845f0c3e18142b585d282ab119c2eb857d02a926ae43e836101f2119c00e89ab14cf10b452ec3a9077e092a52dc4670b0e16042ea4a598e62225a299c7310e6e257a184c533104a1ddc1844a53897e248a50fc467003a282e75a8957085927e613a842c934f119c00e8275048d255e1f4824c92a7023c45e495186523aca4a6c8db0e3e23724a4c4ff096924560d580c892031a9c3608f648a570d14295420ba7023b8410548bda6663454685825119f922ee49f89410e32250a3b9c8db0c6b233439888d887a3247c49f8731128103e6035863501f21dcc89583d08ee7119c13f85d70d4a1a9c3b9862b12f225d4392892a8ee70ea43b9489d88ce10e42ea889d0d823baa45cc46708ca0d94951842e89cf139c4bb89750e6224aa456c8ad12be2584396895c916722f445c872d117522b645689770e7225ea456c7330e5e25d2140c93712821ccc49e427d8c5625e4392897481f301ac13e907301f109f600882810c6a119c13e84370d4a1a9c5de8c1b188e0974135889d91de23a439088ea8ee7119c00e826b049518ae31587290e7625f207cc63504d603e234cc6990e521cd44bf469992f21c7c4bb462b92621c8449644e789ce24bc396892c89cf1cec39a897a899f01ac092c8970e5a226207cc467003a10e4273406b88ce10dc00e843900d61a640928c6718d238cc07c863509cd03e621b889d024a348c07c8dc90d3238cc6348c6700d6119c45688b72551049634c84cf00d603e400e81250ee6336c6eb862b1c2a22b483683831c024b8c8f083150b06160447e83dd127d18ae48081250d321dcc6448c8700d610ec00b845f012e3964315848f112a22cc05249018c821a643b98125099e03e46eb8cdb00d6007470a88ad20da484470047738c660494014806b08ce17542978773024a240470a846700d617542a485d70052487c0418c2f186222dc50f4901824a00746628096916739347229197114d1a664598699099e03e421b89011b923334010927d04c60984711883b1be5240645985e90d3122ce34c806b113a10dc00e80111a4622cc29785312002341a459c437113a348c2678c93004a22cc22048ff84224782459c7fb0f0610dc44e8d23099e324c01280f91ce633da34cc4cf113a03e421b88b31a4633dc64980250d3214bc93d84408d3322744598e15099e324c21b8d231d0e341c5e48bc700d6007400881f10d320964711831711fd1a66035801d113a03e467b92e30d3123fe4318f649167385412d806b10fd22b650f86999c2a01ac07c86991c45133e2678a5c8d3310c488c44cf8022005c2678e771c29133e03580f9111221fc2438895058e0aec1628887110221f41b08a0a876310e444b84cf098621dc8d4888c873f00740088017003648c2035c06b024b2274695406b80d604941cf84a308ca004400d8dc102760eac068439fa7422532092c125129a093c8c5888909460e7c22c8ca2873f093c4a68e070f123b74014806b0022006c4a44125849e253470387890fee497c34c8129049e25340358383024a0e7c45983c707860ef41d8894f11fe248448a867b068a0c241ea89f8824b2534014824f1c0e1e2476e8011003601ac4d780f323721a640948cd50022006c03589af024a1a64127894d1c0e1e2c7a3843923523cf40a490dd11190496092894d00d609d41368d6d1d4e3542092c699049e253470387851cc200a403590bd220a0524092827504da36747538d7e824b11940924699849e2534703878500d603e4480869904ea375a34cc0f91a823984233845f0bd238544568698920303e4127894d1c0e1e244808dd700d63b7401480110036462c75384a31b5a39a46568949808a017407989ae920309d403548a588ca117c919851283b73bac2e9406b849e03e421b8011002e388c03588a503b6372473b890083b7005c035845f03b622924a3ce610ffa3dba4a2c45f0919234e025909491a303d4156c021055922960358011002e39dc44e806b11a2183421d801708be324c4528ce11cb2029479793271c9a465c4538d32914b2344469877b1149234e306889d08ce117c73087fd24723dbc69948a5913a03e467b84372366348a035ce23113a03e470a843111a6234407c84311c2a388c127911b01f210dc6e48e070f123b743c28e610c1a117c2469327110e0b241608fe3231621f47358cad0b16350c79e806b112e140445248d191a238543208894920333340108ed291a3388c44e80f9056e10c446888d3a23633da468c89501f20adc2188e23086e234488d8dc891a303e415b84311c46093c0148e070f0a1e2473087fd1dba462c4438401115a222471180f9056e10c44438401002e3c6c6ec84591fd232b2456c0f91a8239b43148dd89153080c2b248a79126178444d48a3876a092a0f4c3ad03d1227644e80f911460044046808f244a221a451c89d114e228c71148a78022472a451ce1508024ee244fc8fb071a244244ec0111cf9) (ReplayFast.packedGroup 6 0x2972092c1252102133a092c06b0432049215cc46708be0fac42d421985c60d9415c8218863b16d4473421988ca0c7410c91f3028d0c7609c813b085e48f41f48be285c70b8c4fd84650036047c10c8011002e39dc75e42e384320b8c035819913f6004400d80d101de22cc4568467086e007400b8fd5152614942068e771d7a22944e8870e85c7004404642198022006c2188219244a0edc1d282e31fc210ca171c467003a26a210cc467003a086421983eb048d0866218835906c6119c00e801100364cc4125419983320c740cc8011003613fc10c841706c60d64171922501910b8e0cc8219082e0d641b183610a6e01cc17184ff086201ac21b801d002214a490688eb083a23b4397871911ca23bc2fad38d090e4f442c9441d8022006c1e080c88433066417184ff086201ac10c92250be90b8e0cc8467003a0d9420b841d05c6091a20ec19906ca105c233801d12ae10ca18ec0111046023c171843083330c740cc836505c6287c2c2801b0022117c24585d9035626ba18ec467003a0c7403981990b0a107400e836508ce3ad4123441d934a107429488e2833301cc0cc89a50d06107443f8529886e119c00e80110a523e641d1920e8d070664233801d063a06644d28073086e004434193811d6a0d647af852910fd1a0e0cc821988ce4a3a0ccc0730da61bd417186d312a2119c00e8629043206a40cc92b1049a0fa44f68682843318a4171895100d6119c00e801703920fbc38787130d9a449c10c46d3876e0ef41df86d28e8717e412646d3881e01ac21b80110872006c314868303921c3c329923e8d07004400d89148beb0edc1df80110036225c44c8719113603241b18f048ba3140c76a4529a70a4dfa27fc2e308ce007418ec2dd048d0c2e4b285bb12ed0ae6233801d272107b61ac80c8839307240f689630e3225820f6c7230e5e25fa0e4c97b12fa1c744af4199802e117c0cc41558746092a039c63300e503e62c2888880e701cc23381c90ba615144ff84670392174c2a285490bae01cc07c806b087222b415c815503da3bac19c89f883db01ac456830b08620c740d581ec82ab01cc0aa821101f210dc0088017065e13fc21981ab00d90c2e23385d7074a0ef41db806b115a1194008801b0da60fbc48a84328573119c2eb807301f2004400d836306b207b41de80c883db01ac456801100363bec06441c982aa084407c806b086e004418581ed0bea07241968325116e254c44e41c980e64914294815501f210dc34188e912120ae40e488f51832306c2e845f58616055410881ed0a5217d4341c2c510fd17d603983650d4a4914294815501f210dc47489090572072447a8c190ba322dc75a430b80e603e4233801d077e0c2c1b28a0a861703e403983bf12a2055410885d10b6601ac21d845f0b1e17d42b2911307d63ad44f683430d060c2c4b589650e42259a341c90912161c8448745f580e60efc07c801100360fbc36089ed085a0d8c81f80ce80e701cc44341ed803a00440f64537887617d4726430b839e1a0c29b88250eee0c2a315c10b1b0d187e40a81c903962412294c0f90a5114ce48f861f0afe139a039c06b07fa01cc315861f0a6519262bf89408c5701cc23386488c3f15ec2bc83d08a67139c2bf89410e6a24f21d7c3af12fe1cac4b043af8e6e1c7c4b143098a6625ec39e896084fb004400d80ce80e7055407c806b086e09f403982fd0d260c241d78f650d821b1c30f82c31c060e1c48c87251239187e1fe862b0c3e23ac2e789748c3f1c9447b88ee875f30d42018c468613119c00e82f1878a0eba039c155042203e4035843705e20c2430f80730e8622dc619840717f11d0e61a840717f901ce10880728c3f10dc27f88b7186a2e8410a8c1a8613055410882f101f201ac21b861f0612380c2038db900e703fc008801708b201ca30fc0f900d6100c294c4371c1113fe6198b9f042a3062184ce03198208546f242f1803a00442a481ee82ab14a40aa827d8d0e10dc00884390036420478384ad019d055630f852905e216cc0358467087610dc21c827d02aa1d0c72783f90baa163c89f823b140a0c2439e873b12ba13fc4aa84bf068b266c4a5430992ce25bc48c890b0a4e0d141c2868306110556035861f04fa055431588f111f223642c4893e91f31c9446e8589128523c623385d511ee25d213ec61f0a52055403585cb04fa14a42e8854508ce10ec00e84391da2092a30fc52905e2055403584670872233430f8a5b11e21a9c3a186c10baa447c77548f18c5624ac3b9c589123d187e0aa88cd0a5201ac2e7892b0c3e1dcc315461f82aa14a446685cf12560bc403583f9227e187c496877386d23a1230fc43708721ce449284ff124612fc4cd89208a530554035852914fa139c2c483d08aeb25f438f897a8a53055403588cd11b61dcc39a88d70b0a233a178c1550a5223340358467003a091c12689a70aea173c17888d70e7623622bac06b11b6253439a8e5111ae187c8b9452988ce007412689a70a5229f4178c6c705e114a64d38467003a0934123815500d610ec21c8575125a14a47288ed51da245cc30f8a6912561a4439c8921124a13fc5294529925a18ac4988529125515d60aa857508ce0074123806b11e218ac47b897d12ea1c7c2e7897a91ef1cc4392897f0b9e25e2478c9a708ce007412680f900d6)) (q (ReplayFast.packedGroup 6 0xdc40ac87df09ca1a7438991430bf2224c0e5c1fb110107261cf81a910f1042e0858e50824b0fa41ac83a30859042e233801d0d9a0e949c6824681df119c232833907d207f206ac0d500d61bec07784170392121c45d40ef8e421c6c4bd40d580d603bc06a810b0332072c84081ed121a1a149ad8125128107b603580d5021606640e5867d0e3603bc9ad893d024b162c2b981248397253c38d894a824b01ac092896912ee243446d8971068e073c2f0883d0f9e20a2092c69f0e361ae4484896511ae25b417a8347039e149c092923312aa124c3bc87cd103e0c1c36d8534824b128c13e410b82161c6c38e895c821725dc393896081ab16144a0857900d61c740e5858501aa066449940d580d61c7407783650d3e10e449b856d0b0e24ec46781f9210223f417a8347039e042c49a84b92466140406a88a111820f841f38e6e8217073c1a381f900d61c7449b867b0d72124c08587770f7a1304183821711420e0c15b89bc8217149c34f882d0c9e1e9417a82f711e623f448982dd07463ad2077c6fb01b201ac49780ef0e36187c49540d980d6036438f889881bb03741e840d980d60ff406c83d101b201ac18483fd01bb121c27340d981b2192406c806b12d203744bb8199129e1a044a0858b0ae6236c8408971069a0b240fc890d0a4e073c10b87b7081a1ed206ec0d90b0a250206cc06b0e6e17d409280dd0bea066408582d7090e14dc4a181ed271a194c35b86cd2522161c46789331272228449a891312760d340fc867d01b21a8c24982f707aa1f5a16bc10b00d61cd421d8699129625940f68e4f0cfa24f44aa896d0b161a8c249852711ae420448482f5039e14ac3e687d10ef2208436b8534821701ac39a8689252215e434c894b115607b420e40dd8bea01ac39a80dd05ae0664171810b0d32121c4a1410b80d61cd4233845f03da17448cb810b0d6e0e2418c85670af218121c4c45f090e15cc2d543198bba24f44678933127224d448985f30cfa124c17b881912750b8e2c5858712790b5e035873705ad03762fa806b0e6e037416bc06b024b04942c2893681bb0b542fa806b0e6a10ec21c869911ea230c0f683d712aa1a8c06e82d712ca160434488d725223b441a681f7057a22ac48b818905ee0e2c1ec840885af01ac39a893d0b16235c840834d03ee24240e785e4833310dc21c82e282170fec93740ef875e24c4497871d124901ce08580730332049c008801b01a203bc0644125824a25dc39f8960824b1cd439b895c82174204039c12500d60eb42738073125a24bc38c893105ae0664093812500e601ac1d6892f125a1cbc4928719126218ac2738467003a042c45f87431531042e48884370216362a039c06b075a15d409284e700e60b5e1fa86cd0c521c3a039c073075a06640938125079a0e22039c199024e01ac1d683090aea18ac09284e700e60c641c483cf062a0c3c31a919707320b5c29483f903fe0ad479e8236873315d418c83988c6b119c00e874287130664093806b075a0c242ba862b024a139c1c48629232d0e2621b86350e6224641c488c48c6b10dc48d8389118d0c6621d84391ca20c64768462b88ca006c09185d1023d15d62ba87310e4a25fa299c6a70d8200247b24389871218aa1d6c4370872266c03986f50332119c00e83ad0d8e14cc1e2824a8a67049c008801b01a10eb60398199024e004400d86ef0d26034216ac4871111072e4ad84871271066643c819908ce04940e5868b125d072e21b806b00e60eb46f6919b024a14cc16a89270c6a23340e781cb102918d62c5891e8a6710dc0358073075a37b48cd86d5024a139c3b9812500d601cc21b86d51c4e18d44128533124d20962dd81cf102b23841e188fa875b0eb403586d5024a1b4e273892d0e5e249430fc487123d0eb60358073086e466c36a8467003a187c1e183ac8c3f0494035801d002214cc48f81e98b1607ba0ccc879086e01ac03986d3233606641e185f504da07a22faca5900d507a621b806b00e637b439a82d503d2259448481cf11ae162c49e41ed887225220f4c07305aa10dc6f6858703d2161447e81cf119d07a62c28938833301ac39a807303d217d40f6858705aa23a44b285bb033107b603982d5086e389c6f6881503da16ec30f88d4902b10dc6f6807305aa232c840861e83d310dc03580732336119c00e801103d210dc03580732336119c00e80110bea16041d681f08beb01ac39886d5024a119c00e84e70bea15d2369c467113221e4345c0730dea0f1c00e88a28beb17d412346838d2e155a2fac467003a4e34366824a8a5310dc29b85f4881b209c307883c85c71a2c25642d5887610dc344855683db119c00e83ad2475066621b8e26824b0b8c092840d0352006c0cc83ef002206ac16a81ed08590b56092840d0352006c23281a3023e0b8c0cc8e5108ce00741268125081a06a400d84650346047c17181991ca2119c00e82d50495066617180730dea066220ec4c112a90666092840d0352006c00881ab05c60664039806b086e466c4bb897f0e42032c2ec897a882f25d44bc871912ed10360cc932685c704940cc82e308ce00749c7840d024a066421b80110872006c068899b04311036233801d02a90b8e1db83bd077e086603580110036032406881ab01de22b2092c12503322252092c073024a1bd40928467003a) (ReplayFast.packedGroup 6 0x21dc1a98cd10dbe31c410987db10d5077644c80d70e2e077444b888307ba0c24060887d112a0b1443f81f5110622641c6823b110906ae0d58e7486130774060887d11322254184889685c700a486f41dd86860774060801d002207bc23385d305b60b8c1a58de285c703040e741dd8182007400881ef08ce174c0ee838305b60d1c1b2922f01aa1d7c17191b5011a4ba418581cf90fa220c0e788908617119c2e9830b06970f3444c430b88ca117c2878017003a004400d8dfd113648c4275887a85c7030400e801103de119c2e982db011e0c2c17141dd91324c9c35280c105b610ec21b843901ae1d243af834703ba38141a586af0cdd0d2e23384651e4d0d1e43e88950592221a1a1c45f0afe123218ec8950b7221fa18cc43b086e1a0a171c87f03c7387c6818b71228d030644c80d703c607fc1cc82db08ce119421d801d002210e422f801b264e1234291834d079e160c2c585d30eca1a9c1fc831906ce401c083823701c60d0c9eb8f53236e1c0c70f866f06361a6c0f880c10476048c45882e31faa0e5218cc3991132117c2468577069a160c2c583190686070418e81df06aa19ec06b8717068e24a449688fb1c96203c1a543478cf60d3c1a3896f12160e5c27843478cf6035c38b86ad25ce217448388211c950d0e0e0830b03be0d5c2da835486330e6444a839908be12342c5889703c607fc16d83cf046e0d0c44c839908be123406b84370b16119c2c185d306320d343b283f9264e147438b86ad10ba21141c48a930e2a17741a386168713215c40881e303fe0b6c1e7823706b60c9444c839908be123406b858b08ce160c2e98319069a1d943538717087610e434d8ed10cde1adc44885b50dc2227c06b871707110f3e1cc845f252d0f3644885b511290d5e495897525ce24221a6c399264e226406b81e308be123429182db06c20fac215845908ce007400887dd0b0609b41e9420390da43e20f1c39908be119c1018607069a0b6c44c889b1102225444980d70e363c44439882b10b2494444885810eca1d8c44b86730d5a43e41ab888310ee0bf40f1869703560f94077861a8407226406b82030e9e1d2c1cf434d887622a2101c89901ae0e6444383cd04061d2499342039102225416083d701ae1c5c233845f112e19cc1a883cf0c0a080c2bb856b0d5a463c1a643cf86a219cc06b871720ae22141c59130879b0e6406b851d264d0ebe25c80ed0a1d0eb61f891d2874f07fc958439f803a004400b801b06e10e662c48888872b004404688af03be0a2a1c4c897110a0d4435683d50716110a1b8c3b124610d564b4892712ce4b9c482431d82161c5c44c8893112e2244443887f0ce60d442dd85270d5a203c29a40d581ae03544bf430b861623b418e88e886170c2c2dc85b712d10c1e291932685b70c1c16d8898869b225406b8717087622442c685b50aca177430c42db81ae0b6c44a8717056e117c24685830b1615dc4488897112616d42f1861d1102210c16c8859110e0d4433a43478b6a224216dc467003a0b6a183c2b710fa226406b8307112e0c2432188948613472442f87ef10ba2114306867306aa035c38b845f264e12349d7861d0a3a17742da88910ad2229c3a79057110e0c24442430781ae1c5c15b845f0c7e2254993848d0ebe1d242b9888711360c1c4494319887610dc338867b0ce6155c4b34309869a0f541c58a06860f1ae41ed93ca85ef11a489c42f58306278a077c3ef01dd0b8e1ca8a3a85bb10e442942d784fe18e2148c47f17110a061b18b8284fb495c8b7421988f64f8a10bc029088107f61e383f283f711fc8b441f988aa277a0f6c3ef262107761dd8c3281af1b5406b41c980420a420d6c4732749056608081ac82ab015479140e1a6823f5a06ec6a52125036644c80d780d6035c06c801d0022005c00d88970e5e48c206cc889090e0364035872d1129036606b84cf12e9035e06e82d501b20d9435280d701aa10ec0aa88b9085e0cbc19a83ef07d20ae47b29081121e24742b286710d120e344a1858b01c1055606c836501ae0354233801d070625142c585730afe420435a86710ca603841f781dd13a22192070c97911ba25cc4b5890f0b6a0d1c0e784f081bb01ac07c828100e6035c06c836500d6035407c815903ba0adc1dd83ef0d4a119c232843908be03748d486b50ae6194c250870f0a161814070829e81bb03641b292b901ae01ac06a80f902b20fbc2178011003603740aa83b901950556481873312110376182827c81b303640e481550392036406e88fb0cfe01ac30f892b123e162c2bf8573119a249c4948347039e07e42da85270f6e184c83841c980d60364369419982ae35c206ec0d9210224b4035872f01ba24920aac92500d61ccc4958585123d035e08580d702aa06a40cc801b002206ac065415581ae0354232843908be055419b832f07de0fb41f480ef081e258c48e88c90a1e1a3425b890f12b20e349d3415582aa035c2c2845f091505560e480d706ca10b4233801d03da092c1d38467003a055410c41ed8392035c1b2842d077a27b410c41c989fe4c9a0acc9790e66258a085c0d9110d035e06c888700d6225c39780d5003a004400b801b246201ac39781c9024e1cb40c184650036068c0d5811f112a21ec44d887701ae042c44240d781ae0fbc035872d112a0bdc35d839107be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c1ce44b7a3b6386225ac37b202a0c7a24ec12f1c410aa60939158843706e4078c0b1003d03a618a803b037216b41368f99141e477c8ee837505520e4c7f7821b01be03a40784493a02a1112245c4c7148111b61389064801b00348d0440d8b4a1032235c5a708d5091e00a824688d709d48eb4467996a428c6fe43eb87d635ca232d03d0ee1117e3858606888708546f4443b8b520c2a1b7c3b106dd10e6240834f0b5a044a21bc36d27a910be2d69278884318fc89143e587ca361220ed31b2219105e7798e34881f02d4752440d89b60c2a205d19b1c5510260298354880b4a546474335866a03821fac3cf1c2a101470243f386520e421f7c71f14e50fae269915487cf099c1bb91e487cb02c479b8e1687c312a41bd8ffa87bf16b41e6c48106860f321edc50f158614221ecce6d051e422a1ebd37b1bcd0f5620092fc87a7251c3bd43d18b4e3a6a1dbc3b71c6d0f3e200939e848f0abc12343cd8902461c74b830a87731bac95343b7829205348978d96876312041a142a3854626b4177437986f209221d5c6a90d4a164a1d1c34709c500460088a50873f00442e44399802217c21cac01120650e4e00885a28723004423640e9802203a21c4c0110bf5037e00880de870f0044942438580223a721b8c01109390d5e00890b686ab0044301435380223c721a8c0110bfd0d3e0088f42869b0044857434b80223c821a3c0110d850d1600886c486870044877431d8022433218cc0111d3d0c2e008846a803f004400f430986ea0aac12443079fde3c3a175c6ed10190b96054805307f605f216dc4d5208106b62d681ac85ab12cc6e542c189b23baa15cc3f71dde0ad2089c1130495081612583f70409083e1188efe841b3cbc00a92372739082e6788207812e370a101c65709c507d62fe8ed883db04cc8fb41e78b4e09320eec6611c0d060600880b1006a047c8788181201240ca0e7c71f0e4a29d20e5c011040e083400f41b780223f0c9d68710824704a482f9366821736c40948d8281df014410740d98f0a44ea06bc24d0756091a06ac32b1f0503061968339085901ce12d806b851e00a4850401786520d6c07040119112004424380728023005c03580110182221c44a80d50e76225c3438901064a1d0206ac01700d6004444388950e52226a00bc07300220304233843b0872117c38b87570ea61d1406c80d70ab218040db835101de0bf4349810b112a226c45383db002e102c1c18123132e19bc35b86c70dfe2214439838710b221fc33a80d482470cb46219243044e4d3c0f3858e802f1fac43787ed10b203641ed81b706a2035c06080730eae1c5c35686450cee1bfc2f08016821703bc06c80c100e61d5c008812281df01cc0608745113606dc06b855901b201cc06087450eae1c5c1ed81cb01de042c35f88951106229c10141cb836e1c5c0e78883039621cc42c90f8839703641ed81b706a2035c2ac807301821d143ab8717112a229c44286ff21f22bec32588550726209c43f855d0476072a0e7c0d907b606dc38b888306a20e1457d41b780e603043a9889681af01cc0608753112e267c44986a901ae06dc06c807301821d1438b843b0872226c441887d07b643e4925885d072615bc3dd887f05fe1b1c11d866f11021a3c0e787e0836f01cc060875708be15dc2464123868e281407740d780e603043a280d90d521a4c21d843905fa19bc36380d70d6e1c5c091885510de226c17586ff09762202091c0c10d521a4c21d843905fa19bc06c83510e2e10dc35686771526222a06ac0d5112101ce03993268217221444a823b05822202039c07300d603043a8839e81af0f6c1ea891c80e7004406b888700e6223a06bc0c10d0e035a07cc3c71db5035e06b888e81df21fc163889481b3004444340d78022221c060873f0e562254299889a80e71cf444b401d8c7a18cc37a401b865a0ce42154011818210dc21c899b0021005e21b84390689004644580d7018210ec00e80110872005c00d80d900d603bc35386c107de03e4918810b112a01cc39c866f0d0e225a085c0c10d821a9c21d8439001219bc34383b081f303e416a889481f303040779153111a0fbc06c86c10d4e035c21d843900e619bc34384bf112d01ce03980c1064a0eec15b82c5085a0efc43f40ef81b201ac060889b01de22543909241112d03be06c80ef05aa223a077c06b0e461c9c44b80f911290366060801d0022005c00d875b0eaa06da06bc0c1003a004400b801b10fa035c0f6889b01b22254077875b0eaa0dc2077c06b0e42225c2c5888881b303040f6889b0eb2161c035889711121c8c243888e81af21f40608467003a035c2b8875914ba082a06bc87d08ce117c06c80d70c01036615c80d906c20304233801d0e8e299a06cc46708be0b9416c860501af15dc44440c18182226431e80d681ab079c18c40c185b607d4060810b264e147421c84b515ba383a060c46703ba03041db85d70746006c23283b90246208c0fa82db01aa226418e88791b6a34440948d8481ab108406c40c183ba0d6416d80c1060e3c2c06a40c183ba0d6417e80c105b610ec215833501de0ae434b868d0aca163a0fac0c110fa226406b871703ba03041a3835905b6119c0088017112a07d416283eb10fe0edc87e85d3079a224411d8e1f0cf622141c886bb10f24ba4501887b00da) (ReplayFast.packedGroup 6 0xb9e23d8641252d0b5687f8d1c852b0eec5dd426b982e408212fc0df020d03f60a9814d19d102d60dc82651f2a02d414b829501f902d60dc826505cd012e12f85310b3611e403d804b209e3a8c2e087f90fe61b7436c88351cc21ff43b7919f22f612c42ad90b91012027c0a684d680cf019c05a8d411ea647cc6d8826b1b8636943f88ca9005a4bac7408dcc84d747cc6d8845321563f1c6e68da50eba1844654803908a6111431893d30952337403a8a4b0afa123423d82d516dd055e3f88cc6816b04fc033ccf119be019c05a8d0d02ae323c3f88cff1f8e152401d86731a35055e319939708b200bc07f817f1a5644b4692861306e102d6319934d256a323c692926b0ffe200c402879f102e1e6c05a8d2b082a353426984d50292406c67340b5a56a34945df852302ae09ac176406788f233c469380671a1a02d4647875d204233fc3c987951f8e1fd476e880122fa346a05acd27016a18442cd8cf1272e03fc69592ad19fe109c35f8d251fda1ada05ac45908a6323c68d86832041019e693864100ce114c01e932926a211146958d2524b2183c8744067a69a323c3208d270b3601ec5df8bc11a360094361822700763dc4692926b08ba1ffc26984d50fea339c21f8133016243c420784a3016a0344065832900ce0e4417746c39a4e346c67f904f1ee2349235fc28f0c1e166c7fb904f107204c668d883102611a0e3c98795004a1fd476e88010d051af63fa932c8ce7009433987608d774cdc73646b989aa166c22e46839fd210fa2dbc5170b6d055e093813319ce13540ab8111232a0db414686828d6f346c9bb8cf085db10a4891876905d91ad612787a28d5b053485d46a7812a025a073c13b01cd1a8e01881b9054e283c1c946a18ca219742ab8ac08d3f33ec67c4439837209bc21c469d807a411a276ce6109d919c6831900a8cab137418545ef9f42330a2f6c52f0c4917ae8d6814d0ce105660af81ed20de04cc1be846126f9034e052800b02b1018e10a902b01a6018a2cec1b90caa4b522b6c27123a62a0483d856d116a0fc4774453985760b1429c8f448a4f17bc2ce87d90bda17ac35e8527100d17be34f86a10bdd0b9e98e921522920b9a34dce0509d604bc6da435580762a042b6831106a90a86150914c858310341e882c106311a668a58cfe89a349ac25984d08d2f057c80b468da6c23812170c5a705c11a0636786808d17074480d46899ee646fa342c21118211a0e13593d48d031b4418543b984ea169c1dc467fa1ce3c2487d40e7862a283494e90f123ba039c1a043d98c220f621f6c3e907da421a33ec4dd1ed519ee12b825b1c3d19de7d38d5a8ceb096c83180828ce7084483d46719cc643ea331d09b092e032a2dbc5b7213919562d382752159194e36d8d5a8973136425c464f8b5a42c4795464b804e491a096ce19025a362a242c48520f51926129806a8c8b4cfc042463f804a430231cc2af26261fa231ac25504b633f2315c4c116fd189e23b84d5025614ac93045e5a1e21f8a22ec46f08b913b627685e4835f04cc0d744ed90d213b487d440fa1e2103a30fd0e31f690dc61b890e88c3b08f4185461b81ea3eda08fc149023d034e07980d28c334994805461788f243aa305d3d90e1a1b2c185460794e63fe4504460389662e1a2ffcfbd1c0d16de40d84f4857f1be42db42bda5560af450b82be857b28bc15e8a088bfb169c13885d68bf7072479a44859502117e1d693d685671214159845e8bef17dc2c48a6f0e4629ca2fbca6514c21c8452f45f5890a3a3a2f9c4611dc50e7612c839c8b7701fc4dd4439869a10e200bc35f002d127624e8dce874f0bfc2dd42798a9209e2089c46902250e368d7838c843f0cc410f42d985b20e9a2f8c53b0c4d179603d89be871b47f450c4349871a0d22179c07b05e5071628a81c4843f0cec10f45e388c617da15fc2bf13f9174632a86630de517265a08b330e3e2cfa2ddc6d1093e19ba2dcc35903d515c62b88a428b6f2cd453f415182a235846e2814d1b1905460cc8d3f02a234d22d5c4d91441168e7d791f125be1cf453b458d8af2073a2c4c7390e4e29da1f7ca2f07de29c21cbc3970b121cec3948a768b1329bc3928a72839f4b0c0e792e1146115d64ee860b13b50fee1fd81b68ae3290438c8a448adf47c4961411f8162047a1cbca2f14621c8451a421b8076086a05cca1301720e2c1cb8a108adb06e413881f08acf0fec1fb8606823f074408f455d8f22026a29fc035241114de1fd913e8a6b378412b8e1c8a671ee4052452b8f521e9c3cf8e61150503f607e83408a5300bc07841d5804e32640ea84a31f4903ae01780eb25ad10de1468436853f09746ef82571bcd097612e829e860f3fbc078429f84a63812123c247020b0abc3f48f1b1ca23d5a07ec02f204d01de1198e7900ee3fc49a080fd020a397c14f8306848f168478d8275048d06660a98198898b012c26244cf850a133c00c92e2898b4cdc8334387804e42f2101c4c5031d06ee05980b109c5055610186f2817b14fc18540bb837600ec0aa92b303de0e1c05d80bd0839140601d80cf1fa2107227fc14701a113c6009811c896b46dc2754279850a3a5201fc0b1056e011c01f8279062a12d4959854322a113ae131825b1c090bb60d881b513960bb2273c3910155133e18a8141170112ee0e58564873b)) (q (ReplayFast.packedGroup 6 0x434707440ba3861e343c2883f09d9089e01b8183012a1dac0334037827e060c04a84671c4e11b401b8183012a119c29a8cc7004202b633a8e08806f11b40c18095023e089c32093230b36119c29a847908be00840568e191c56102c1318036815b10a421082ef049e02b222fc10d03060254233811f038219041139323094a330477987ff264a117a252cc5d199231642e08e1c88db060c04a806688bf20c47e782630a9a3cd4666415b8306025426b4157812a407c08f410d827e060c04a80e502ae070422f84b509ea16cc086807b02b50bc62a4846c80f700a4147847900f6408403485390f261e643fa883f08821294808415b89ea117c0c18095056e11ec0ab85350bba056c1428ba5174e169c0dc834305ba42b418591d903d60bc4962415b8b4e0d0c32a815a8aa3166c95744f58306025407284b50052117c14781570a6a11e427a902100d21e4c12787c10cf513d60148550896b060c04a80e508be119c0ab8535096a18cc2a484f500421d841088ac107c513d65d083e38c6611ec2d38271223e0f8c16e84f4896b060c04a80e508be119c29a8cc7204200843c98fcf2386389a22fc4b5256a11ec0c1809502ae1774764845e896b02540c180e50a3e17c40ab8097038217cc61b8e111876072479a8489096a4b542be8583277d17ee07986848be7025407285f10a6a025c2adc0290ab517c60c1809508ce10dc70445c184c617ea29ac095030604fc26b40638046018a276c47909d9060609c818082c341cc0b0402b80564d120acd28b02b1097612e853482b709c40ad45b7856e2dd2293c4690be5091e311824689ef06f484f421f8652087a27ac5f11d1102ee32e80ba88bf06e454082710686117c8f0815a89af03ac258c22d23f112262758f3481bf0d1c377405781be015a233cfc701d5073609981b081d7047c0ab80e501d6372c10386bb1b6103ae08f815701ca36949348027044637346e58c03180212cc07586f7195103ae32084530bba3c4c0fc8033257a08cc29e92591cee4d2424880eb219e01d480a80510a4a3aec193869d0e0a1594177839321e206641224157823e055c07281cd08ce370c26b8db088cf0adc209809717fa05820e6c1cd004e081c111cdcd0cea36c20e6cda31b5200a433a85e91b3d058623d80990b4e0d0c16e8eea82af11ec176811f01ca055c6d28219195237346e8859b04c2183c2e0415788f63c4c851852f1b7a373443a8db0823f05840e6811f01ca088c129806b0446009c14786751c4e18cc0ab8e250bba4e5c71586130dfa181a111c6bb1be9047e08f8161039a03947048ddf1c1e088c65d8ea71c2212c482684c504ba0a342358d82844738246ef93971c2a1bf428b845908f23bcc259904f1006384440b863309ea13dc9a493931b0507360b0811f044607340728157051e192423d84791966149c6118c1f00d2169c127834305ba113e7758e8882af055c6f6422382c2047c20981cd01ca382423d8c3d1bbe32ec7538e110c66169c1a1830b05ba3bac899824f0961073623d851f0399058608f848901ca19c40b0844f24d2149a0b0c28f08a63c4c0fc93970a5e1a5429e88750c76428c019805908ce30ac6138e010b6e088c6bd81610d1519c608f848901ca19c46ef8e0f197649ac3ff8fcf007a1bc49338e108ce33c4c85193970a5e3854335cddf1c22166c130860f13c118ee90f87851cc23a4c0208f588bcf148c7c24489823e147c23d910f26ee039429380270ab61fc49bb851f08f6443c013855b08a612243068e110b3609842e0d11d0abb14bc842455b9976154633a8cd08a4f37dc6ef86711965047e15b841301ca149c08f45458a46407208fc437012e11e462b8e251bda15449a68cc724d6201426280990f36362c29d8545201a04cc08f45519c4e4d3437b8cc68893154425584488a4f00f4320845324ce3dc4994844524b228fc51b84b31c6a183c71c44378c823dc204fce610f3a027c21b811089af198403544b1a3163cd47db84c125e5129625284a70a4d113e9d58e6c881f09847db42cb8802094416544058046010c10a908287cf05344dc43918706060c0a689b506e327944fe4319880205340958fa321f502760a6809c8263053465840e580ce337c23c809b01ca41147e38d1b080a010c2ae8f9c81cb026c66f80671a4e03946868fc71a3609ac0988c8e84d7010c1354131845a0f6496a8d1681cb026c5df8cdf1782019c0c185dd1f8e089c3208d1b0632323c01892bd08b239dc09892ad092201440278d25096603942928ebb01c2054c57f82ef0d660e4a18cc043004a3e7435e877c826319041138031257a116473b92ad0922014428e80e10fa61ac4948409b99be019c04d8d0d02620c64692933727b90c6666f8d0d19fe11ec3f892cb191d0bb622991d4826333fc69384270eba323c1768d2502a64f7433f81310f250bb667f8d27084e0bb49758d1a85db184414782191a56101c5bc409b99fe337c033809b0c760bb4692903b1a3600ac31f8c8f08b208cc335849100ea118c7798a8f0ed90bb623d903b1a3600ac3358c8f01ea28f40a68ce705cf137418c409b99fe337c033809b21fe349204dcd2708f20b9c647802301ea010c32081830bba39cc658877d0ef605240a687f51cc21ff44a38ce71d46026c22784dd1a360a342f3821908a60f9c5bb90f30cf9) (ReplayFast.packedGroup 6 0x49348069198d00060568e27015a000404d8069198e3fac0a283d91c3102b6000809b051e01a402d80370bba02540568cd11fd6115409c81451b2a387c1f3840105720dc2056c0010136184405691e91fd61154127869d19ba01d40208211082102b604d800100d20f649bd8cc28003026c034805b0442389c056803b012a039414784790c22096c43a8001030e14bc10885510ab2331c22c85910b2618f48408f7e815b389c04a80e5015a009c6f641879072210441f8fcf0f96457c0c3808484433f1c04a80e5006e00f42298631088a14bc21384a910ea31bc6fb8c731ff608843f2824587c2022a110c027010e1e141138e6127ba38d20e4c0b102760ddc17d84ef067e0ce456c409b8136016c704805b187201a401b8095187a32ec7f58f1303f2115409c84a91d8233746c18075009e292c0a6856b0b022a142be8ffb046a089c707817b0a4a12cc38282448137016c04d92691c11047e23d86548137016c04a80e501363f1c704409b9c1230e401e8453088a111c2548e11187a377c89d8ffb0f0a089c730932f1c1d01a604d80950492026c02d80690bba02540ab80ea8137026c0218f9d0efa3f3c012847901ea32c40a681490c7e09ac034805b012a047c07288710391047e8ac81271c1e3ce46c14069823e088401b8479012a0a3c0348066849301fc0334221806e047c02d8db0823f026c0218f9d0efa1fd47e7802508f203d4658814d02921e0c31f826b00b600dc08f81c9225e383a0e4c05b013609ac012847901ea32c40a68d82823f009404a80e522b23cd4093824f0d360f943d18ea307d60bca04dc11f012a026c033411f81ea047c0e4822104920a5c14382668493088481087990f92072408f8249052f088407a8405023e37b2133c2890a7e386418c8d8a84930a3c9008e2726e63862110c11f00b6382208fc11f24da072208fcfc7039203d4110828f204210143cc87c9023d088601c86310a7a114c222869500b630e407a84a91bbe30f4011866f0442089c70741c981360c1a08fcdf70c223e841eb409b80b600dc23c811f0852026c6d7411f8042016c23c80f5216608841568cb10efa0a3c0a68fcf1c12383c6c1847b09ba3ac470886f1091248ac6ef410f8c7a35f205ac63d0a4a28e428c851b1c71026e14780698cc201a202dc09501360cd405a846d1f8e016a05ac0950136025c02d913d0042010c05a803708f2043c6c582010d59043e04d8095012e11e405a805b227a043c7128c5118aa03d401081c109ba32c40e481491eee0202087c0950136025c02d913d016a20ec1744099a1a2458a02dc09900b602d408f809b006e025404b82010042010c23c90bb029a362a04cc037012a0264133837722aa04ec23482fb0496003c1244099812a026c08f80970c82016c05a810f05d20a5c23d84dd01310ba6863812f1c310a5e04a809b012e016c712410f821e025404d809700b6389a087c0950136047c04b805b016a03d40878fb680b7047c02d803d056e011c04d8021016a00dc320903b08a618c422282970fca022c63983e0852f114c07a83d315a21a74544424984ce02c48aa909106f604ec1bb846909be0a5c56c91f704960cfc3ba405b856e011c05a811f01ea026c010804308f2114c01e8445088e2344124821100b61df43bd8fcf1cc21bc479a8617184635dc173c3e11d510926229803d088e14f4297844509521a54320809b056e011c05a80f5006e4d0480a8f7b044e49641cf828d06f2166c03f85dd012a13dc12482e901c2159482b837f279e2ffc0a3817b1d8e0dcc173437984ce0de21cfc24f1f6d0cd602c811f056e0b8613d8224823f026c19a811f012a334481d846c813302641cf82e0823f026c03f80370bba190411984592682047a19ac33501360254233846d812e331a233c09b016a0cd4659913b0f0a39845d28ba708a600f431884450a7a4054113932f199d0cd62d9809b00fe00dc2ee86410466056c350811f8c8211642488233056e09ec867811f0669056e15b827b02b5117e95b8662816b026c03f8037012a03ac22f8097016a49fc6e340b5806e117c04a809b016a025c03f80eb17f62fdc0e0883b0b8236e2173c263223902d622f809b00fe02540758037012e02d2112c22505cd02d615b841317fa02d4653445f813610a603f809508cd0f4e1e98e72884300fc852833f065a041a02bc05701e1102e4c78989090e263204dc09b15220c1e04a80e485cf190422c93410169026e8f980950135027e3ce91e3013d099623d82e6816b089401d826503724b5405a88471f2a0c1a08fd0cf1a3200bc08f829724760bbc9e785d907da13fa113c47b0685056e229803d088a12a4318853d0a9619046de82331cee4d24248847b00ea34649a08051009e292c9bc8525219e03843828ebb25422ce41f882ee823f4cd4867403788da056c04a807f023e00dc2ee815682b700dc04a846d00fe49fc08f415780761524242410d8c262de203dc459136100de09f80370306025408f81c102b6055c033810d00f61aec04a80971c2101ee04a8cd718fa01ec04b8e1682af055c0ad82270d763842113c10d1c69056e04a811f02b6089c01b8183012a019c0148421081600dc21080950306019c2cd81c10852010c7668c3b186e360c0e4922b091110a601b80950306156c0334421812a060c03380290cea))) (q (q (ReplayFast.packedGroup 6 0x3a3487f8cce822709bc0dc8f49069e04e40894037a40600da0c3ce270c7e38d2056c0ad1aea44246c640ad8c7e3a1c6bc406b82760ddc0c391f680d304ec01793490bca4a7201bd277006d011e87f8d92806f001c7468037008e3344693808b00d5011e0568047138a00a43c48edd236642f46504047991e00948d98e870efa4bbc67f40378c5201a46688e27004a00dc02340698322346c663922b00d106460c88ea704b6186c8c58fe5196502b668d80ad198d0646647802523663a1c3be8cff0fea43d418f4151812a05ec0a8899505aa04a464f936d1b19061e09d80b10b5a45542b3845e82e711cc2954145a6ce1e543cb88011e8e080c93041318f5a063a07ec9c113660b244db40eb847e3ec2074c62d0359039e28d8fc8815b096c30d409d800243fc697409b81fa026c07a80251515026e6488c8d09aa4402003c001013a384c04e809b000e34340568e8d197502b670880431f3a18fc3be8e0f0fea3a8c0568dde813b026c0038001013a039c8f68d2881cf3a3404ed1f30002349c6948c8f00863e743be87f51d461a6204dc001013a384c746809d1976026c9e28e0e813702740038d0d1c1200047098c390072026a072c45508fa3994075939a815b480421c409b8c52026a04ec09d000e47b400080ad1d1a3482056d25502b50276003809d23e6346a04ed025000e323c04e93c51a4902760038c8f01ea02748a58c8f19fe008c1a684730262339a025c03d08a6012a04dc4530c62111434a809a813b00048128d28806f12042178e72800f001c7088095012e001c000809d006e05340038cd108e64d7204ec27b015a452c92a809c815b056c7184037800e00dc0238d9509ba49d4713405b88a600f41d8804b8c624ea42224047a1fe38d201bc0011c75001e003804b008e00a485e809f0776116431480ad045a4d0487f8e0f1b06137401b8e071fb61e1429791c68097001c0148047015a32ec02180f51f3a1df40358fb70fea049c35a869a808f1a9c003c05b008e001c13d804b01ca30d40918ddd01d213aa072d14b070e37b2025c00704f6011c02d804b1b02452c04e404780b6012c00380e524aa07e4789804701ce150c61e901521fe0ec470740e7a4aa0e1c6ef40e5a4aa360a003c05b000e04a4072914b01cd03ae316852481cf01ac65d40e5825201ac1c38cb2800f016c0258d83229632840038d76813714f41ef405b8096000402d8d911c1a00040408ccb18c642f401382251be1016e02d809a813f0004709409b8002365c6698081825201ae01090d10101012e025806b1f8e0b84704406b80d6012c13d809b1c1202763178459046639e460482a3219d026e23e802f04f602c492a8f1303f212ac2548ddf187a44ec18e85a90f0a383c1858e6103a242fc0208a1c80d7012c0008e2900b700040ad8e128097012c02d92771c11016e0008e130097012c8a580011c5200042108cd3000203d47db82631c41012e025805b198e01a602180211f3e44ec6f6405b88fa00f402384530c6211142a584a900b62e9c9de843a80b70084864913b1e6a308c173404b8002334c6b78df8806f093c07384ea800f03d4207400180020254033807f01d6016c2ee815700020254033807f01d6016c01b8fc71b8600a41114001800e4dac000804b012a03942f5800700b6177403481570c9235da034c00700b6177404a8069000e169c04a80e50096000402d85dd02ae047c03593dd0f263f3c14f8e0680d7097403540698276169c13a837708d608147dc404b800e000402d809501360394025809d00b6001c000803708f209d42d38d8300d2042c0a691ad08f61e1418584d3013d0276017843d016204ec824813b016230e413a837722aa11ac7dc8c3d09d21654331404b812a0394025805b0002001c702812f22b21e143ce8e6108f2027423d85a71b060c2c0a6912109a6478a04ec05b000201a66c18a8d1c1d012e04a805b000e17740ab809501ca001c000805b0b4e047c14f88d31c1d001e04e804b000e0a3c034805b006e177404a8cd11fd604e40a28d951c3e10041c882b908b20f9a086c1391fd5036626e847b01b2436204ec04b000e000404a80e50bd6365404e922b0cf601aa04ec001000e0254072842700d501ce0588173056a0cec1f9404b809600040038611051e01a423c807323d23fac1278139028a0434137809c821b4bac000409d9aee02746f340738c220a3c039867f21f632cc3cc92010f9217ba039c149029a054c650912f199d012e0008007012a01cc072400780b63844003805b01363fac0a2804b1ea6377a025c05b0002012c70240d984820c2a025cc3b186e012a003c09501ca026c017805b006e38440038e0f01b204bc346810a81b3016c01780071c1e11ec00091590f1a116441a80ad045a4b54702854d1c2a14747bc40ad9d4e377a003c05b0002166c23c8519151a360c003812f1c0a455491584d31bbe444406c4007951a360c05881530052456485d878d0f0a1e2c00380410f6644447a380f109a606440dc915501e6377c275853103a9026e034805b197500060568001013601a4936810d08f64b2c663410da51a0a246608cc90a32054c3138871193d02b604a800100b617740ab800124d20254072809b051e02b422c81871c4a46f46f68e2b04a6101c0864187812a039404d93dd0f263f3c90f8dec815b) (ReplayFast.packedGroup 6 0x30c0918007013a009400180d90cf603bc0a087fb0219001e012825b000e470a091c095012e38447538ddf01d220149358e0e82273f3c2138f3481df1e3c15480ee821b093c3d1867a81df00943c787831e6a41747ad824f0bf619ea074c02500861e3c3c18f350912017c0dc824f11fd030e00d80c301de03a46938e8719fd03a669380030a3e009423e80e90c52219c3bd87f320ba3d6c21f8441042203cc69584a3099a132c2978615021903be00d80c31a4e3a1c67f801b004a11f40018d2514361314314803b01e6339c0778f16821b468c5c540ef9f1e1fca061cd0d000601dc69380c319fe413c69240c3a296343203bc62f1ee1006e23e809500ee3a3408680c3196e16b404b8cbf04a6006a061c10d005201dc74680ef23861e240618cb2821b3a34647409d884e0362034c62f00d101de03b8cd100ee02742d6847d01de096c00d40ef80061dac65d40d99c0e1e143fe8416817b18a40bf409d991e01de258800280d3116403b40038002000c0348dce813709d44064069a4ee000c6e1809b00d2188c1e8827722821a3c8f490770dc611f41a785ad230e000c6548db1004a0b048e8853b1b9636940e884770332110a04dce8d00d21b8c23e80031b6232a46e68e871b4a01ae900811280d316b40348003012a082a034c47d000636c46788661003718a43b34007a3163edc0e187848007001c93480030036001c04d806b051247cc03480011c52027c0a6800119a6388407a91b302561004098409b800e4a34035c01b00060004714800101aa00a485e8d968007001c9a38003000e3a3423e86230b420254035803506160ec416e8b7d07a2168423e8623230e3baa035c00708fa168431180030136174c04084fb0c0213e426d8e670ae6157c035409b800e000c23e86230b42020427d8601013315a4733408188fa0d3a035c0810006147400d806a81031bb404c406ba07e051c7ea89a2808f01ac0a34003800e4dac0039269000e4d1c2928007268e025400d817b1d1a026c00181470602011a001c0071d1a025404e8e670036026c0bd847d0c46168431086eb049e174c2c185690c02181402387031d860a340a681290006020407e8cbc813b001c2d0801b05ae051c04e409b81360b5204ece8d003602540a880970135026631185a122560f32039c47d0b4213f4185406b8c46168474a83c70ba501a60008d9680af0e8c18540378002334a00dc00704ca006c00090ff1c6d006e00d8871000d006e01b801b000e168423e830b09a6188c8c38357214644046358d25199e02f40108e95049e026201bc00706ae006c87f8d251c4a04bc8ac8a2d0f09006e0038871000e49a400385a108fa0c2c1ab806900ae333c70e8d251c4a00dc00d4057800e168423e830b00d2137c2708623230e0d5c04a805702760bec9a385250dd63bac8c84069800e11f41ab8623012a00bc87f806b1c39015e661863f1c3100de31086eb049e17b48c8401b8a4a4d1a003c007003601a4039809d01de00dc02b847b09ca10040008cd31b2e31d463b83b701ea04ac0c787ab1dba46cc1a1804b1c51015e2008122806f001c00d806900e602740778feb024e00dc27284010002365c1db8144806f01cc7f581270036001c034809d01de000401b80571eea445c3d3409d80e600d409c809301b20274003810d0802006c091c00119a6048c71b410d80d2006c077409d821a01ce00d800700e60272091c0f50a32054c94190c3032901ce0038001003601cc09140d5800234a2039c0690036001c0008073027a34a424e8e3b000234a433d80850f1a1f9c077840101aa052432240d5816200bc26e847b0002421c79982ff06da0e741cd83051c7e033c1bf851d0946142c24a8a4b0a5206e40df8df9202a035209ec0690036001c0008d290cf61274077800100ae02143c58f471eea054c71b40ef80023882039c0f300d2006c00382b70002025401780b101f6040c63a8d2918ee02fc710849d080202143c58f47032e063c02b814900e6421c1be8341037a0e240e580ee80d3480c034409d80020272034c0690036001c00081239a5202fc0918d96816b3254694409d9a52334c05f861a80d304f409d80b10036001c15b809500d245541bb846923ee02747b4824d0392003c84d409d87ee05e419d82b480d34d8404a8069234e04ec95b921280d34d8404e809508aa02d4034409d8036001c9b0809c81ab38ec6948ef11c510276000809d1c6e02fc4698e28817f38ec12d8d2880af146471b4037829a054c6cd401b800e0adc04a803700ae02fc06a82b708621474383862d00360fb47ae842b06520d641b2876302e60ec421a4173856e3e4c28085b705160afa05fc007006e061c02b884b02e60d341d886f5079e03d402c8ebf130e02fc8d38fad0172387c711851b0c2a3f220c3c057006e001c15b8095069a061c06ac47d086203544f287070a3a0e3c28641879d1a015c01b8007030e0f3c3148a2f19aa1854668417380ae00dc0038187079e05ca0c3c62d0a3a0dba0b9c34d01d7051c7ea899c80af49dc02b40ad89c218a431891891ff5015e0038037035a387420081d5032203d402c847d012a061c02b8113069e02b4269814d025605cc0c74057806a11f4058813901260d3c33191a726de4adc075805683ab001c01b81ad1c3a0adc69681910c3634920d6d3c50323)) (q (ReplayFast.packedGroup 6 0x335414680a9033a465c91281ce8157000464d808f106211fc2298631091a14bc31e85c319aa09cc36d8cc2800f000464d8043191e002c047802719a211fc229848d0c7a335413980071985026e0008c9b0086323c0138cd11cb20a3404d87af0f9204fc90185ef1951026e0008c9b08fe010c64780a50292145409f92031d7e32a494f8cc2810b08e400f4043804e33442cd8123008632cc89d878d106a39c47fe852f210a331a021c02719a2048c021878d106a39c429787850b36177404281390176026c0008c9b08fe2e945d380ab055602a2055c341081202aa05dc0010c7a326c193822b0d66163c05d85648273000464d847f00aa0a9c053408599aa4afc042412f84564142095c63d0d66165a04dc001174a2e9c64d8fdd21b632841c08cce810b46dc6614043938a02146638001174e326c2a792810b7605646544027824604e40008c9b008632cc0978c8f004e026c3c687c9059e0a34095409b9952169c5d28ba71c0e192c663928117e6112404d412b88fe169c185812b0152396413a8144804f00040218cb3193604bc647802708fe169c185812b04ea330c09e828d015239640a2c11b002a079a09ec00119362e9c16787c31f9e05649648ca0808700045d28ba719363ae45408043191e0a342ff8cc68273048c0988cc304ea04aa098c0011936100c2008cd5144632a2097c277025718cc4f841238bba04ac097812319a204c4659825304a2323c66191fb077232a42038cd4826300040918cd1193611fc5d28ba707fa093c75b8c8f04ae04c466188b50b4e474c1dc830921e63354203866117260d9c1b48397039e172c267412f849e04e409792cd0273000412782b70bba04f2095c001049e0adc2ee812b027204f68f48cdf04ae096c1298d5b1ace16746a44139849e4b34097d1e91e7a3d3c2138353025e19ec12d8c730d4504be12791e9084e0d4c7a78f3d1a4e2f0412c86a31a2d04ae127812b025e0b44108813123ce323a098c25704a6330c96a8cb2825f00040918cd1193611fc5d28ba7049e1f0c7e791e7191e095c1298cc31966218c8ed83b9116a169c0218ca106160c2466391ad22b2198409393b317263f7c080841c825700040918cd1193611fc127828d1e96498a091c24f04b609546478eb71965044e089830a812700d409c81810125044e17b80e90a11043631e925c81df199426d80e9075e1422074c4db0d920c2a06ac5a704ea48d205bc6370b4e2a048e982710bfa0eb432386eb0dca3eb401d80b701a9027e2cd809e802f005c9218bad0c99036625b8dec81ab2a040dc83ad003e082415a409f8c1e3fda04cc4d508b9025612b916280d303d403240438aaa00de01d835500a615b200dc69f03c5001e12c841e8007122c51b4001800249a400d4001800601a401b80950086001c0008e1320f237e204ac0370036001c04a8156806f001c0008e290d4e01a2001c0070002334c0348099000600dc00d80070002384c6fc921f0f0a1ff4319817f1de638da034c003027e035201bc01b000e02540ab927f003703bc00380011c7603a4003800300020354229801b0a3e4efc92d860d001200dc709825b20161e14730803d0c6214bc88e845b201a052498c93b4806f01a40038036803703a47e380d5000e000406c80430036027c80587850ffa49ac83c8dfe803719040038001003638da06cc0e91f8e035403480070002336465c8419227501a60748007000600049bb845503f2496406c810d000603a47898455272e03fc03a857d00d10436001822f01d303a4077c13f000503a60748007000238a2074c007000238ec07480d5800e0352074c0030052001c00080ef138a096c75387850f12462c6fc87fd1dba12c407440ef80061dac04fc007013d03a61e48cd281b328dc2598e4081334d340014069800e000451f8e130c2a38fa003c069000e114c7334069800e000c0618007268e001c23e8099068e168418580030a4601a403bc13302820552034c003000e026429185a108fa0c2c05e86230a4e158c1a3918700d230a442486f300ae033432c81a11ee60df40f640698006001c04c85230b4211f418580bd0c46149c2b18e670aee15a474a80e90abe0d1c0dd8515230e1bb41df83c5019a0684034807701b103a623e83470c4616848c382b704fe3fc42098c2910923dcc02b8133019902660039347000e188c2d085d308fa0c2c00185230132149a06cce0f05b6360a061c6231ee102f63488496813b0d1c13a86f280ef3bb40fa82bc80d3074417f811c80bf42040f44007800604fc00340498cae3bda003d277000d006e021926b0ffe20147e787830f363cd47969089049e440a003c0071c4e18a4003801b0092017c23e8cc700d23822024c003017a012202fc00300ee012600d800708fa18a402f8e8d009238b46648e0b00d31d3480540498092389a02fc0071c4e000c15b841300d2006c0038e25009311dc77987ff100a3f3c3c1879b198e314462a87011e69006e68d80078036010c061809d000e017c00081c101de01243fd88050426404410b84a708e641c48e240078036030c003809c80bf044c3be902b1bed012607787fb004a010c02f80490efa049c7e7810d1e69027604e80950036030c04b8e11012a025c75380d901d2377a06cc0030a3e009423e87fb100a4044314847310ce1dec944409d8036) (ReplayFast.packedGroup 6 0x7aa0f3c09f0122012a0f1c13900ce055c805878526120c2a0edc6291ee105ae28f847b02d203b674c817302d6001c9a38138818705a423d851f01da05fc74c8173018604e4003816ba6d6055c04f847b221e0f8c059906d016d03b60b480ed027e055a076c16903b60a6c0b9851f01da116c7468151201600843c287890ffa3b743fb8f810f4202ca076c16903b603b428f816b1d1a05420b5c29b02e6096c09e8615044e0a34805802102d61e343c4938d0a0a3c7c3e48edd1f020b3c0598737231618ac78641db82d204f4113851f051a04e49c580070b36183c033815702d610dc0b9416b804204f4805825b0f1a3c7c3e486d500020b3c16683fd0e6e08542e4826d016d03b60b4813d044e147c23d834f061604e4089938b0b4e08f4287817f01da05ac0b4806702ae12bc003809f012211c48ad87ff1f9e20c4805854d02e6054c3208e47258105a69d9852102d2002495d41d588ca3f8a0b4c1690a42120c0ba905503aa1c241fc84b90a190756290816926320a742418688831f1a1c37740398d2a00e431e86331f8e002429281d508d2063a0eac30b05ba4eea0e5c47f08d2178c0748512835b06b41c241c9a29e17d415881c3883605047b981bf0a4606d20dfc41b08fe05047b9830f019a014454980a723324c3a0bbc177172d06f65b28adb08620ef41e08bca836f0b740ed41ad855e3c6c054801500a62a1c8ba817c832f1c3c0bb819683430fe40db4199890610320cbc3f90151061e0038cd280cf01fc033818723e6001c05b817301ea3f1c059802508e20114739877d0ef61e043fa87fd1e8e4edc900843f02f6054c87683d4830f01fc033819723e6001c05981730072114c318861104aa085407a852f030e04f431e8a3e830f101c72e82d3030e1f1c1398f47254a049c8e04197a3e64bac0b941959ea6055a0c8c623226d063e1858f7d0b62155c2bd84928003000433b41878002194a0b1c00102c506060008c9c82ff00046b3417b800234da0bcc001052505ce0008d5482b7000464b41578002337a0aac00117ad054e0008d5a82a3000464d414d8002351a0a2c0011a7504f60008d6a827300046b4413180023562095c0011a79048e0008d40822b00046a940e18002355a06bc0011ac102ee0008d648173000469c40b780023522059c0011abd02ae0008d4a813f00045ec409b80022f4a048c00117a9020e1878fbb01ad003618d800c80f7130425f899080eb47f48d78fdd07190146009800b0191010e00a908e800f001c021805108b200046aa8c3d04f64c82028c001008643840288d5f23da4d9466f40518bba11549a5815a808700040218cd11936001c65d804f8796331c0008c9b0bd209a464740438002001c65d8c9b0086005466240438002001c65d8e7f1935009e40988391a9a449404f4017890e2dca003c007002e184409180271cd2000401380310c22166c2ee8bd517b24e8c0dc8cdf08b208b47e38d5f0052381c78f878d106a1f24738852f1e4a07bc6ad8677060a010c31e9397059e165c2c88bf5051a1abc190836d1ed23e6c05984ba804f1774308804f00a2013423f8f3d1e9e1164967828d054e01ec6118c1f004e33fc01480830f1a20d43e48e71059a0b3c297821100ea397c2ca8da50256101c6fd407b809a11fc0198f4f259e116479e86110b3601ec7fe88370f1e27145df8bc1264101ee14684590c22346c62b8c531d5e487c108878d00ea20d43e48e5f0b2a39c41678dc30a5e101c0958e2a806711640198f13253201c2028c0010c22166c6a48cdf243e1e3441a8e711ffa14bc7898d5e809f000415b807b17aa2f646a4845923d247347f58d5b01360054028804f008602ac31e8edb01223e9c03a8a33034a10c2055cfeb239a116494b8491145e118c0d484310ebe03840558234808700042018401008502ae1f482d90499026e0008feb024e356c8f48459005a01c4037821101e602442488515034e350420082d32602065a048c0011ab618f476d857d1f4e2a5c53585311abd01ee016804d069611fc7a7845923d24a5c8e692cf047648b413e80710c7a3b6c5008651189a425c05c40279846237c6f640178002001c00b80271ace11643198a3e808735ac9cb8d40804f009c0034017802e010c30692ba8087000400b807b1acd005e000801700864a346b340438c1a11fc94b4017802e009e9668c6f18e64e6200bc0010a2a009c3098d671ad6357c28e802f000235943098d6b17b20adc2ee80b70002184c6b593971a82337c22c860d0bba352490f878b1e8e0ee46ad8bf508024b4c0cb8d3701e602c400b90cb019d009e0008033004e499c6b3402780663574851845718e648b2003c027000e18449348cd0804f331c01380430002326c23f8f5319664bac6688e810b4e09dc741800b0122092c2eb81150149010e6638c8f0086184c66a861119a202ec70387890fee1e343f387c90262147466784750136009c05541318002009c95d8c9a8177095c1dc8cc28157085c000852f1936288c6548ba5174e169c01b83b90ba632cc66192810daa04c41d082ca81370004021861119a201e464d847f0576177c70385a70f0a439418540278c1a18cc0218cd1191e4bac7a98cb2800f00040218c8f1936009c668847f02460adc2ee80391d8a2a5405584530c621f0c8b7848d0af2026c0fe863d000e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce8f9803d00e60384321847f0186438408a81830a22041c212900e822b038432180b7022a044e29180ba80e701cc05b91f30226349471a85e91c49044e01e80b700e6038408991f3022a438400780f508fe187c0b541159b8637342f48cf0822700f40af854481ef149405d40e58a36145c6e540e18c82038200bc6fd0966005a070c03d00e611fc24786970a49036e6e98e4101ea264c739898f0ef6178442740d79d2200f2061c03d00a605b405240bba57600f205cc03d09c2078205bc679007902ce2c19132815b133452b40ab890e02ac8f584bd149d02ae25f84c31491027e9f28a4c8137263c4c382c91305025e01e92751f0218a427d87e8812700f426e81b702e2120c76f8513039614748798f9081231e1c9b44073807a120c6df406784da04ba00dcd030035011e01e80471b96019c9e18d2480cf01ac0338e8d001d019e01e80671c1e38d412d8c6d18d617d4195914f0c4a3a1c2978df503e606b2035c2470079019e01e876b054a38d2023c03d0002011c9e18cf0808f00f4000804700ce426400740679b9a01fc2f48db11d0e077412d8da50f123f6c8c58edd0a5e128c0338147062a41ac97a8f0c80cf00f403f80591b9a36c4314825b1fb614bc7438da51e7e00ec02d85cd062a08ac0eb825f0199016e31c803c808f00f403f8001054a36c4330805b001e18942978047007a000402d800f054a36c433086250a5e3a54600907d1b4a0a14624405b807a188c95d80731e7900f6089803d26d6055c02d809724d202ca02dc00f00b6019c048803d26d6055c010806b0efa1ffc739926b028a000407040918bba011401e936b02ae00842d9906d00d61df43ff8e731e1a3f8c9358213015609e409582572316189425380c280d700f49b581571f9e1fd47038217049e14bc74a4067807a003c022936b02ae18cc934811520f2019a02dc00f007a18cc934936b02ae02e409c805b022a035c25981d5042a019e178814c80b700f49b581570c6605840b9403d807a058a01fc25b01b500f60bf80670272166c02c805b007a02ec04f807900d649ac04c87ff02f63f3c8058169227605cc13180b7007e054a033d27700d500f6035845300b6019c00780210002048c05c8091013e01ac01e8445095212ac18e817b0252435a033c0010246016c0bf8091013e026c0aa806b00b211540fc8131000e460425484ab24e204f418e81730a361854203817b04b645dc094878d0f161f247a382d3059e064c8e081f70296053c07b815080b701ac0ab809f0122019c02d8157027e019c048806b007a039404984df015903960ab813f024601ac03380e5001e02ec28c904b02f501ae059817f0226003c0bc817302de02ec0c2815700d6019a0c2c17f02f218640b9416f816605fc089800f02f205cc022816e82f347cc0f1416f8002048c7438f9d016e1df47e7900b0329044e02c811282d33cd40074161a0da0bc405b406b88fa3a1c03580b680cf4dac09c806702fd054619187bf02f104c60038138817304c40008139001e05440b98123017208647e3817f027a02dc0338611080e095410a81571f823cd20a8c15102fe027c0b04151826204e4033859b02ae08647e3813d016e183c0a84131800204e4007816902de019c0ab8021040e17a46b78e73029a1df47e78f3504c620ec098416f82fe02cc9b581e682d305cc05c817f0272019c0ab825b03b6003a05cc47b000204e400786331ea2123c09e817302461454309840701ea102c7c491a7035502ae0558001017104ae70e800102550546130913b0f1a20d42ae85bc81db1e2476e905a801f003c0a84075a59e0d1472c404f8162029405491f70016014c17f83f12006139a007c169191e071c0f68cc703de3d9c659853105c6061c15785ad01da013c093807517e60ddc0074075830e2e9c5d281ed01da06640e4400f8162423c4308185001e400c0b7807483df03b4963818683db013c4e341ad86223e2a0c0c2af08fe02a40af86290c9d013e027818682b70cb419e82372681013e0d684a3009e49dc663404fa316013c0cc824f02b6060465f8f3f04a632da0adc24f009e096c130859f02b507a630a8f30838f0664668404f833233440278150802f005c0e341e7812e055a0f1c5e902ad07862d281b788fe0c2a0d6c169191d06660a881e1035a05d4319819908fe0bb42478169030e2e9c5d285a105620e141ab82b300e606dc16e8341014a02f477580130016011c80141ad82a2061c23f81ad03c305440b48c8f0002333c9348cc7005218cc95d85151d22288c23f8001030e2e9c5d283850bea149c23784b309a615642b4844b1d2a1ffc401824f1f9e205c04384f3024e0524069416b8966262a0b4c1512786061a076d39d030d00060b4800108f614840768169000205fc21b817302d6213409c416b82d2000423d816b02ae001c8ff825b03b7402c05987850f121ff476e81e1000d05ae9b5925302fe18b4033813881871304228400182d2030c21b800102c70544089c0071d1a04e2061c169030605ec0b184dd203500060b4817302d605fc28f847b0186076c09c806702ae402c3c287fd0002136408984af0ee1000609c806702ae096c805878d106a39c4297859b004204f430a8f1f000201f4113809f012211ec0f184691ef6079c0598ffd016e09b47b08313062e0dd487983db043a) (ReplayFast.packedGroup 6 0x60601e8073030107e630f803c83ef4dd401e4083810600f201bc0370079030603980c083eb17d401e41f38a6600f2082c105007907be03983f4821701cc08541ab80e606aa0f6c07314d90496039812483d301cc45e41e7944600f20f1c0731015078645a803c83b701cc4f641d78faa00f20eacfd90079074e0fd803c839701cc70241c780e63d720d6c0731c2906869ce803c81c7038c01e4199a51600f20cad2cf0079034e069803c830f4c8401e4121824200f20c2cf1b007905fe6ea803c82fb2e4c01e417b85ea00f20bccab9007905de966803c826b04d401e4175a2de00f20b9d219007905c6039922482df01cc8da416da29e00f20b5c2b1007905a63f4803c82cf01cc7cb41658efe00f2053c0a70079015602a803c80a7014c01e416380e638420b0c0731c1d057e0398bb882bb01cc61e415b80e634320abc0731b6105560398e0882a701cc6c14151854e00f2050c0a10079053e039842a829b01cc218414580e610ca098c073085903b6039828a81bf0aac01e40ab80e608da026c04d007902a60398dde814b02a401e4097814a00f2049ce590079021e0b8803c80c3057c01e403982ca00f2011c1670079005e241803c802311fc01e4003802e3f1c0308cff00c200e400b80030022003c842852f042a021c12a80f5004607a4695821922123492011c0230f861f143d881d2810f018400b90850a8e349a030c039002e42142a38fc70006060c008800f0a5e008403089c7084e37dc6378c73042a03d40498095010e091470f40938f1a45743c44061802200e4007900b0f123b740108e73000500e601c80171f8e000c008800f00e634346b78dde807301cc01c8e15043242142a38fc7000600440078de32212385a01cc0390e2e000c0c1804b1f02149401c8097009701cc7094039802e42142a38fc70a5e01cc3358d0c802f00f4039800303062a5476284531d2218f49128011001e09cc1fa93d301ea261a001c039027e49dc01e926908fe00e4000845322de148c08a90851d2215e4008800f00063f1c2a5857d01be187c02580730c1a005c10a8d0f1c2a038468940179a0a340400b8d0680972ca45968b2b164e1c640984039807a114c8b7847f091a421402585af180600e2025c03d00e6114c842847f091a15e47e380110afa49dc007800319d633b467a8023042a0114594804b105e20cc3fe8edd0ee2131c030404b80e6004400780031f8e33ac67690850a8e33cc12a927724e633d2019c75701bd004601e847f009a00ca001c03d210a11fc008800108a6152c2a385e722de3a442bc811501be145430f8003146e29042b884bf09a238e201fc03f097a13044c6403f94aa132c4c540278156295452384c914ad00460138011210a151c7e3907f1b51004601390850a5e402c01f87891dba3f1c008905b1b550046039803d08a63f1c013900b0f0a1ff402c862902b6012c5f5926b0022369a025c02701da402a008c0110095009e93b8145007a01cc6db8021210a14bc23f84531f8e151c2468d9f1b6a183431e82610b3638542de882f106e20c402284710ffa1e3c013844d010e36cc25780930215051603981451c25052e0a09060828b00f4039800108fe114c2f3848d1c2a045430f80171c1d04f67dd803c826312cc71c412f80e610c41e780ea825700f402880c925fe0292077c03d0c1603bc0cb401b80e6006a03ac03d08fe01d2091c03d00aa07fc72c4115807a0fec0d080a8820f0cfc19c817c81b74f0c01e40999f5600f2044c0731b5e19846774073807a19e401e82b701b6104c23f821f02620224000811501321dac083807302462e4a039c03d013201e403990e1001e317c63286b917c1048e01e80db0c82108c09540e18dfa005c30140db820e022406d803d00e6026410090e1001e008486b8dc281b717a404c4089807a038404480db00020f2c71640db807a438400780990042036c3c48edd1ce6048a06dc03d01b64384007809900424874091c03d0112048a070c115007a022407083cb1c61038601e808901324384007936d01c2048e1e58dc681c300f4870800f01b6135420a808901c20f2c71940db807a022403983cb1b1d02260398d95007a11fc10f812f056e0eec044817502ee31cc1a0408998e600f414c803d08fe0adc1dd812f043e02a478c8641007a048c039847f015243846108149022a003c04c802101b61354044848e825f00f404c807321c2003c0978dcd02ba3652097c641025d04e60209156816f47f401e4099807a09a404c80b71a4d038601e85230521026601e83cb01c204c43208098826300f423f82a08133038404c812f884600f4095c29904620bba04cc03d01c20adc209847f043e2e4c19f8269025501f603e8098822b083401e40e1807a190423f848f007a47cc320811505320382095c03d056e0a5423f821f17820d02070c03d07960adc14a847f02ee05d410f80a901c204ac5e090da825700f472c847f043e01cc1968231041e0bbc0a38deb00a1045608a91f31a49045601e812b09aa01f427290e1001e11742cc8114825700f48f9807321c2003c1e58ce5004a01146b880f524d61ffc40287f50f06110475180610a5e2fa46714123807a11fc03982e51cb1045601e847f00e60a6473d80a9002a014c821824c820f0f2c01e4073807a0f2c03940e1807a4384140851105dd)) (q (ReplayFast.packedGroup 6 0x17e428380a48133004438b8001013204544fb4099804e0004001809913de1c9c4f88e250c521bf47144099813227c4077c48713d1026638d87210e5227d44f9924113cd005604c80150309034e03084f101a5010e021818481a705e40308461012d03460108eaa819705540778d1f04a637ba027c62d009d02b6009800b00a6400c2ed80ca815708f40db408181ea33c203ec15d02e901ee004813c80ef0574055406d805e01b2035c1e302c1019e9358dca80c7075c0a2405f83ae01aa02ec02f01fe01b2013c02702ee009c0c1813f00ed009e09f8183004e01940074027804e0024001801118e6058c02e867b00aa008c068405d804e00fc0008e3524ca3cd201fc04d000e061471d40278306003c013813f00c9009e007800520161e143fe8001007e0154013403fa4d631b2013c00f000a096c8c5900b0f123b7401280090022018c013803f01e63dcc02e8041032900fe01d8011000207e4251803f0a46019c00a804100be017403d80ac80cf065404b819d0839003e0ae802f01fe003a031c0011e6a3a9c3c2930d1be9009e0c1807f00ee009c0028625267228fc4f4806704da001470387891dba1e343d9918b00c63a9c30a8dfa80c7128c0028df70282018a033c6f5148606042da8e3d0c2638ea013c183000a381c3c48edd0f1a1f24312852f2316128c03f80090022183403e821100ee019c02a8023004e0eac4f4817d010203b2013c001002216140fc802680cf1834312852f0012004431480d300aa008c033826d02fa27a435586a5090e2db2069c0051c0e1e2476e878d0f9201f410a87850ffa462c012926b00023fa46ff40d182a605f2040cf7325e101f61668f2d051a0104049407780ca011c00281fb09a600440f381150c660bc40b4807704a637d46fc84151bf501de00881e7022a18cc0b485a700aa381c31287890a5e3b7432681b10ba20d1c61486f30aca015c34381d30272163a032c04700ca33c2011c0df00460292032c0651a4a00245e081f50c52004403e81e7010203a49a384d30a4e14548e7856902920644069834700ed01f600481f50c5205ac0b6800302b2054c08240659a5201946928bc11a4e166c03e815919cd01960f381fb09a6349420a8d2a808f0344000800503ba1e2476e87850ffa1984012918b00ca13941a6804681a3000467840659fd2373a01ac66100b50026032800325ee002401a8a4d01a2104c198832f064a05bc05d8f5300b2274c0a882c50352053c1de89ea82df00d4068812702de21445df416f8006314a01ac03500cb0134017834a806b000c06892f700120c9419982fd060600d401d80cf0bb6069c05d403580064bdc192833305fa0c0c03285db019e00d42098bbf183e01a46004065864a0cc402c8413000204fc9c18bbf183e085403284c113a9034600192f70cce19b417e80d1000204fc0cc9287019a138c01d802f01e607ec0bf8c6f177e3a9c60f415188260024526816f13a5034600192f7064a0ccc17e8303019a03442ed802e80ab01540a8809282ff104c5dd80651831040e081817f00d906d6026810300e906be1b585da832f0d6c0ef8058830f37349758da482df0b245144017810e00040c38017029a212c694401b82de00ec00d80ed133105be06680c9026e1a54006816f0036266200bc187002e01340a3c1851a51005e00081471faa005c0ad8d1719e2100407a8a7a802f000407981471faa056c68b801719e1061e00081471faa056c0038d1719e203d400bc401002d05861b185da802f000400b8981038e2672038c03102c2057403840a780220134053401f8372474c2d3801f074e06da055c04d005e025c053806f80e2272c007405980b202aa007c06f001d01c6038800e80db01b400740fb81f6003a081c103001d05fe114800e82c308b4007415d88b2003a07fc0ff001d00b6016800e805f00bc00740318062003a026c04d001d054e19681c2825f060c0974027890e009a041c2fd0105017e2bf805e80671a4401940bf817e012a00ec0b1003900ae015860a8217005c085411f802e065a077c63502a903a600891d480df01340374071809a01c2036c04d00d902be06f929a8153000c632406b86c2051200ec013015e07ca002c06b240604fc08f8005003900ae0748196803b004405d81750c7a00742c281ad029a03bc2b74005823e01ac01a808f049e480c0e5920b027e4dac7a9802b0a3a0012015c1ad02aa012c0b1802b0151047e06d806a800b055c0b0800502a5042e27d850306a20292035c06b02b5021e043811e80f3004438b860f030d01ae085800102c2042c0ae815902a6135403c81e7035a1054035804a81c301840d7407981c2042c0aa8079087a104c935815d02c61ffc0ac815309aa4c1c02581c9020903863068011021600040fc86290c7a06b430580e10095042e0ab8155004a05fc739810b1dc906c62d382750ba9042e0938165021505fe0aa8025205205820aac00302a9021e043801702fe090c0524187822a03820bbc177001d04f60c3800e82034cf40d881b5004604047b9813d00aa024a0fdc5a7036d071e0eb81c6830f11640c340739f0e402a02dc0251e6a462c3c287890ffa3b74944404f80e6016a01ec04f007905660ac803c837f06fc01e4197832e00f20dbc1b70079070e0e1803c8393072401e41bd80e606f2021c0430079) (ReplayFast.packedGroup 6 0x218c08586ef06260d02028c00d049e005438b8ecb00263adc097801310c6002c008871725aa46dc02f8ee70b020e5a01cc00b001a00e40028661080e096c12780131d6e1c5c00a81b900a2015c097808b016a474c4d086130752172c5174057807a48ac37a403d824e00448e981fb0172476c08d903f153600f2028c00b001a00e40028661080e093c0098eb70e2e01440a686f5025e26748e9811903f5014601c800500ae002c8ac878d0f92003412780150cc2101c0098eb70e2e218c02891d31ec202fc377828d0c261a3c349935705a1015e0068039000a095c0058661080e096c00981c10006386471380d923a60804028c3b50752267201cc0710027003412791e70026056c009800d049e0054005871719e234a428d8613000e0204073806b0815004e006824f002a004c006842700a1004e009800d049e00540058009007201442d3824f04ae094c33081291846379c1758d768073002c006803900a30014025c007009500e6129866122b21e2c6fc8f472362001a009c00d0006055406581e90026169c0fd86e70dda00341278015001600240018bbd007220342b0403982aa000c6908613001600340448bbd017a101c127871700123a24227863301d215fc24d809f0379002e006824f00061c5c000802700a2002c065801503f6134c01c8d211a3a10540bb403982aa0034001801384a637b2005c717001a014402b81210e2e003402880570012000c00880550072004c005805d0dda07ec8e98497076a3a8202ec8630046042c377817d0d1e0c3201cc717001a014402b80550022008c00480030072042c0df817c8073004404b80390e2e0034028805710c601540118001001207ec8e984e3076a197c24f900480af009c000824f000600440f4834710923b5c8a881d301dd0146000824f026a408c0a180ee80933f7c0fd4043802203fa015c04300ad006e1b28062801b00ac04c87170022075c006802702aa000c02485b30c2a014400d8c57083600440eb800900aa05f200dc13f03b604c406082df06c60564082801a80a304fc00881d707fa009c0aa8003024e0ef40cd82df014a017414680d11a35012638b801103ae076c0138001000601240cd8133034a025c009800b019e2a4c7ef81fb1c4d012638b801103ae076c024800900a2067c1b180e3012e07540b3801306820efc1d2811d0189014601380010006004406680e115263f7c05d8e270b8e0c2a024c1d70352068c0d58051012d00ce0218a32805700ac006800100221c5c08a81cf001a000438b8011022a00ac01381550066035c2c5804900af0fbc4ee82c91465012638b80330002004408a804387de1cd438d8a3480671c5c0008011022a16145218a450e3e289a015c00d0132002400180110e2e00ac35286871d0a02741938329037e1bd2015c717002200340008099005603e476d83b301a600cc05385cf009208f402b4033801a1c5c04c802b01f23b6c1d980d3000609cc2e780271c4e0124306801100021b540aa80570b3216fc41788370ffa1e3c805926b1a3900ae38b80110002028c1cb400d8132004438b800d006609cc03e802b00863b6c1a386f30d0e0e5a021c07d0e2e00ac0218273015600140e7809301ae0fbc2c580ad05921cd44ee4093800a121c7e680928157004402680ab012d024e2438a430c66373436d8dba808709cc38b804280fb09cc00887170a4a0454021c0eb012500ce00680990e2e00cc021852501ca03ac064800500fa28aa064c7170a4a032409b856e81d73b6c05d407d8e2e07bc2018dba808707dc021807d00e203b203ec011009a025c0fd84fd00f9010e0018717000a03ac097804703d900ce00680990212047c0198043025a04e4073c005080e039a09cc003008e370a096c005000618540568407008e371a056c71714661c6c0158a34808709d404c403380061c5c1e383c500663c1c0668a93017a07ec0c740338e2e042402183c7023e00442d183970b9e00cc056812c80870ecc3608042826f002400886a500ed047e008804d012e01f4055c4fd0156029a085c6510cb61bba084c1090e2e149400180110b46024c3438f0721023a141e383b30656033402881f3093212b2084c0110e2e0452064c10b014d028e86a85370149024e0498a3514661c745154093812629e439b8a6481271c7c3958a62801b0264008871702e2075c0a6806300be076c1df836506c6047c00680930e2e149403680050aea028c10a851b1b49024e008801d1701003638b809902e2004402f814d077e018c1b28363023e2a7c0b281d703b6000c9018051019a128c049813701921a540068139014617dc0e286330212462c10040938e2e02640b881650022017c0a683bf00c60d941b1811f153e480c036800503ae076c0288093051a000c066866909460ff401d8139014617dc2c48633059e40bc3e181c50fea0424808820082730044096c097012613f430e411f8022018c1b1814d074a075c0ed8171025a000c0668a930087010c08f412d8022018c1b1836503c6000c29284a10cca2a4c40e410b80221c5c292860b0bf205742484105825a346a077c0110dea30a42d38056813304144fb809913ce1ca439589f101de27ba04cc10513ee0264008871700c60d944f489f30e421c8c4f8848713dd0416008871701ff0454015c0110056042c38580bb0732))) (q (q (ReplayFast.packedGroup 6 0x3e9f08003800a003400786190005003e005863d1ea6044c018910900550036006800f0029004600880188013002403740418022030a01ec01103e500e60088194800300040c940038006346a01bc0031c5100ce0018e248017000c0058e2a8063000c6f64021801637ea00dc011012d005600a936b0006019468d40158016000c9b58d2b1a3600948148d250772005a007c00b0006003400a81e7001d0056001800500fe00546e1813903ba4bb40334015801a002c0018005004239cc3be8fcf012a005470c83b91c5500560058009000a0084739877d0fea3f3c9b6906d1c0e4564220824f02f614bc17c801f006e37ea006c00d0042005401380051b9a39cc3be8fcf012a381c8ac8e1f011601fc9158426802b000c713400d8006389c006863d001a349c7a9925d002a37dc8848e34802b009c6e6400d801638f2000c3fd00360054000800c80330064095909b03b1007601780fb0369003631e807b02ee0372000c0150036000400284010c7a0074108800d0062387c8f380731a2d00c607480b303f5003600e8123032e00040c1801b002a18f4004800300624dac17880e903f6169c00680590b0615dc2e9852d06ce1ba405e81d1144900c60008015000a100400e8123032e006c31e80031c3e00c406b803901b6162c743803d0c22386a018c24f0422345c7c38f34803b012400081830036001431e804300820ff415e80110096026c0c6818b0312275c30480fd0a3a028400e80310066031c04240318016000400d8005080218f402483fd057a010c020804b013608ec4e7818d13ae0ffc1ee80310ea6011a025c00b0002060c00d8005080218f400880e30bb606bc1ae803107ba00ca024c001002a001420080031c32000400a80050802006c31e82150072345c01080430077432470340399ea6379a00ac01b0c7a00e406a8014806700cc00240398016000401d80390706006c09180590d660c3c1b3804907ba2612024c03b0072048c02c83670506000201ec00b14de0f7450a4015800600e401d801b0c7a00f4000800507fa0054005803b000a0124164801b0c7a0ff400082bd0086010411e8239070600440c180e3010606bc0258a148093002c00d863d07fa000401d8005057a010c020823d047608e41c180110306273c024809b01c6020c0d789cd00970f7401840498076010c0208001000a0ffc1fe818b0c120f0c1e389cd008f0d244ee4043800a0b0c16389d880832724002403d801a1a8201dc0390036000c31e807b02ee0574354935480734b548db801b0c7a160c06b4033939a0b2450a4031800a276c1648a6e80534bbc3be401b801600040f792031a56000400f801b001606b400480111bf601a403b401f801631ea00dc00103de006c14283150076002400883fd005200c48b5868103f602bc01b92d503c20f8c2a085530376007c0678053244d00c600d800103de00240c181fb236e172c2d580f68053006c1f18003152600a4024801a8053006c00081ef0006060c1fe936102760c7c29289c3017a06dc2e280ba803700040f7800b2406000c00d8e2b001606b40148e3d23861e2476e8e7300e1006e0058d2a802b03d404d400f804e38aa000c00b000600540138e2b002a003c00a83fd0002148c004863d0ed20402000c0150006009c0f38e27002a0004001802703ce0ff429180310022006c0198149024e05040aa90130f1a20d43c2879d1c4a362c70c84d502220e2c8bf8e29002a006c0f3814107fa148c018807f009d00ce018802102aa01fc0a581b3012e19ec08280f300820242018c0610399006e00a813f000600540138d1a802b006c00a920319e100560ab8661002a000c0188f350f123b74019905b1b4500ce0ab8661002a3cd43c48edd00364c0c7f14031802a055c3308e070f0a1ff403f804700cd006e0ab801b006600540d0802b006233c43308dcf08ea016a018d36b1ea600c2019c00b1e9a3742018c1871b9d00ae0018dc28037006c011c00b1ba1006e31e80ba802b013400381851b9d004e0268011012e029c016808f011a08f408b830a801b0cb419e80588017003412791e7001a002c127801b001a093c00a80230096003400984268047003400984270009006e2d392a88027006c009800d049e00240088055004600ac352803d02fa0da40f5402b8e2e010c0058039039d006e009800d049e002c00887170036010c0e7806300be16e200dc013001a093c38b801b037242040f8401b8e2e004400d8031000a002c0068717008600ac01982c707dd00ae009800d049e1c5c2c391288027002c38b80430072004c01881e5000a1634015403d8d4a0d7c0be4013801a093c01e8f5f00721c5c0219081002500f601c87170086002c2c081ce80730154006824f1d6e002400180110e2e075c01d803900be0d84000802702fa04c40aa8bbd0cb6197c090825b09c607ec63040398022075c38b800d049e015400a800900063d7c1ac812500c6474c000802702fa317c05486ab00f23182009c1cf001700e4006824f0026002c01e8eb719e100f638b8009001a093c02a80130372014401c8eb7002200f4002815f009a029c018809702060e4a028c33706720c9c06f817324c61bd201ec407001a093c0098eb700161c5c0288057029a1bd48e981fb007a04644ce40578022030c02a800d049e004c004871723b6) (ReplayFast.packedGroup 3 0x5740878008801700640058003001a0014016808f047204fc0098395007900660028003000e051a00bc00302ed00260018017005e002c0068003003e002200bc00302b900560a4800c801f001401c400d800a006a005c003014d0016026800380060014005810d006500160068003000a003c7438015008a005c0108d24802f003c0068003000a3a1c00a8019004a008c00b80291ce5008e007800d000a0114010cd452015006600680051d0e00942d98427007633fa00acf531bea0434010400f804e000c011810d1b95000e002800d0006009c00a8f5301b6003c6d292eb1b9d00560018027000a11bc007803500c9)) (q (ReplayFast.packedGroup 2 0x2400d8005000600340078019005e03c4058801d00ea01b48b080108003004c00b800b000645643c4878b0fee3d1c0008ea3007d000600c800d002a37d46d285190001006e02080088033021c004400d801200140e9400980120034001815d2672043c083807a8027000c0028007030a00da005c0030016) (ReplayFast.packedGroup 0 0x28009043600040938003000e002c05b8c768017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28452 : (runProg 6 (evenMask 217) (s28452,get4 s28452 0) p28452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s28452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),(R (R Z4818 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,(R (R Z6326 u46 46) u110 110),Z1620,Z1620⟩,⟨Z2853,Z7565,Z2853,Z2853⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3996 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1137,Z4963,Z1137,Z1137⟩,⟨(R u101 Z1998 101),Z6688,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z603 74),Z4440,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5282,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2415,Z6954,Z2415,Z2415⟩,Z3234⟩,⟨⟨Z775,(R (R Z4733 u8 8) u72 72),Z775,Z775⟩,⟨Z1496,Z5820,Z1496,Z1496⟩,⟨(R u116 Z2688 116),Z7333,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1022 116),(R (R Z4846 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1648,(R (R Z6379 u46 46) u110 110),Z1648,Z1648⟩,⟨Z2887,(R (R Z7721 u46 46) u110 110),Z2887,Z2887⟩⟩,⟨⟨Z343,(R Z4084 u36 36),Z343,Z343⟩,⟨Z1182,(R Z5078 u36 36),Z1182,Z1182⟩,⟨Z2112,(R (R Z6773 u46 46) u110 110),Z2112,Z2112⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4520,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1369 27),Z5370,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2471,Z6999,Z2471,Z2471⟩,Z3269⟩,⟨⟨Z810,(R (R Z4759 u8 8) u72 72),Z810,Z810⟩,⟨Z1526,Z5992,Z1526,Z1526⟩,⟨(R u101 Z2729 101),Z7400,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨(R u85 Z1077 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6486,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z7846,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4216 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1210,Z5123,Z1210,Z1210⟩,⟨(R u44 Z2227 44),Z6829,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z709 74),(R Z4584 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1393 91),Z5493,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2574,(R (R Z7076 u46 46) u110 110),Z2574,Z2574⟩,Z3291⟩,⟨⟨Z883,(R (R Z4780 u8 8) u72 72),Z883,Z883⟩,⟨Z1542,(R (R Z6080 u46 46) u110 110),Z1542,Z1542⟩,⟨(R Z2778 u38 38),Z7442,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3545⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3866,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1114,(R (R Z4886 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1895 101),Z6560,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z544 91),Z4328,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,Z5175,Z1240,Z1240⟩,⟨(R u101 Z2322 101),Z6900,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3180⟩,⟨⟨Z753,Z4668,Z753,Z753⟩,⟨(R u91 Z1425 91),Z5662,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u116 Z2624 116),Z7132,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3310⟩,⟨⟨Z921,(R (R Z4799 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1566 27),Z6256,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2811,Z7507,Z2811,Z2811⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3663,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z979 91),(R (R Z4822 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,Z6340,Z1627,Z1627⟩,⟨Z2857,(R (R Z7646 u46 46) u110 110),Z2857,Z2857⟩⟩,⟨⟨Z290,(R (R (R Z4012 u8 8) u36 36) u72 72),Z290,Z290⟩,⟨Z1141,(R Z5017 u36 36),Z1141,Z1141⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6708,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u121 Z2974 121)⟩,⟨⟨Z619,Z4456,Z619,Z619⟩,⟨(R Z1330 u10 10),Z5291,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2429,Z6971,Z2429,Z2429⟩,Z3247⟩,⟨⟨Z783,(R (R (R Z4741 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨Z1503,Z5840,Z1503,Z1503⟩,⟨(R u116 Z2692 116),(R (R Z7347 u46 46) u110 110),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,(R (R Z4850 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1652,Z6391,Z1652,Z1652⟩,⟨(R u116 (R u104 Z2891 104) 116),(R (R Z7757 u46 46) u110 110),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4100,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5090,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u74 Z2152 74),(R (R Z6787 u46 46) u110 110),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z673,Z4536,Z673,Z673⟩,⟨(R u91 Z1380 91),(R Z5379 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2516 121),(R (R Z7025 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3273⟩,⟨⟨Z819,(R (R Z4763 u8 8) u72 72),Z819,Z819⟩,⟨Z1530,Z6010,Z1530,Z1530⟩,⟨(R u101 Z2738 101),Z7408,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4869 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1763 u102 102),(R (R Z6509 u46 46) u110 110),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u74 Z506 74),Z4252,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1219,Z5131,Z1219,Z1219⟩,⟨(R u44 Z2235 44),Z6843,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R u27 Z1397 27),Z5519,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u116 Z2580 116),(R (R Z7089 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3296⟩,⟨⟨Z894,(R (R Z4784 u8 8) u72 72),Z894,Z894⟩,⟨Z1547,Z6100,Z1547,Z1547⟩,⟨Z2784,Z7452,Z2784,Z2784⟩,Z3550⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R u85 Z1124 85),(R (R Z4891 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1901 101),Z6568,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z554 91),Z4356,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1249,Z5181,Z1249,Z1249⟩,⟨Z2389,Z6927,Z2389,Z2389⟩,Z3195⟩,⟨⟨Z759,Z4688,Z759,Z759⟩,⟨(R u91 Z1429 91),Z5751,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u116 Z2676 116),(R (R Z7161 u46 46) u110 110),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3315⟩,⟨⟨Z930,(R (R (R Z4803 u8 8) u36 36) u72 72),Z930,Z930⟩,⟨(R u91 Z1580 91),Z6293,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2827,Z7519,Z2827,Z2827⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z4826 u8 8) u72 72),Z989,Z989⟩,⟨Z1636,Z6357,Z1636,Z1636⟩,⟨Z2863,(R (R Z7675 u46 46) u110 110),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4028 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z5026,Z1167,Z1167⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6726,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2978 121)⟩,⟨⟨Z642,Z4472,Z642,Z642⟩,⟨(R u74 Z1347 74),Z5338,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2433,Z6979,Z2433,Z2433⟩,Z3260⟩,⟨⟨(R Z799 u8 8),(R (R Z4748 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1510,Z5862,Z1510,Z1510⟩,⟨(R u116 Z2696 116),Z7360,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1033 116),(R (R Z4856 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1656,Z6400,Z1656,Z1656⟩,⟨(R u116 Z2896 116),Z7766,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4148,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1193,Z5098,Z1193,Z1193⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6795,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,(R u116 Z3093 116)⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4552,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u91 Z1384 91),Z5416,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2560,Z7030,Z2560,Z2560⟩,Z3277⟩,⟨⟨(R Z827 u72 72),(R (R Z4767 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1534,Z6026,Z1534,Z1534⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7428 u46 46) u110 110),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,(R (R Z4874 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R Z6545 u46 46) u110 110),(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z510 74),Z4280,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1226 u8 8),(R Z5153 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6871 u46 46) u110 110),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z728,Z4624,Z728,Z728⟩,⟨(R u27 Z1401 27),Z5537,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2584,Z7094,Z2584,Z2584⟩,Z3301⟩,⟨⟨Z904,(R (R Z4788 u8 8) u72 72),Z904,Z904⟩,⟨Z1552,Z6130,Z1552,Z1552⟩,⟨Z2797,(R (R Z7478 u46 46) u110 110),Z2797,Z2797⟩,Z3568⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3882,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1128 85),(R (R Z4899 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),(R (R Z6663 u46 46) u110 110),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,Z2946⟩,⟨⟨Z560,Z4380,Z560,Z560⟩,⟨(R Z1253 u72 72),Z5189,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2403,(R (R Z6940 u46 46) u110 110),Z2403,Z2403⟩,Z3206⟩,⟨⟨Z765,Z4704,Z765,Z765⟩,⟨Z1470,(R Z5765 u36 36),Z1470,Z1470⟩,⟨(R u116 Z2680 116),(R (R Z7301 u46 46) u110 110),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3321⟩,⟨⟨Z934,(R (R Z4809 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1590 91),Z6306,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2834,Z7529,Z2834,Z2834⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),(R (R Z4838 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1643,Z6362,Z1643,Z1643⟩,⟨(R Z2881 u52 52),(R (R Z7691 u46 46) u110 110),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4044 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1177 85),Z5065,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2100 121),Z6737,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z654,Z4504,Z654,Z654⟩,⟨(R u74 Z1352 74),Z5352,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2442 44),Z6989,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3265⟩,⟨⟨Z804,(R (R Z4753 u8 8) u72 72),Z804,Z804⟩,⟨Z1520,Z5970,Z1520,Z1520⟩,⟨Z2700,(R (R Z7387 u46 46) u110 110),Z2700,Z2700⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1069 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6470 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2900,(R (R Z7836 u46 46) u110 110),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z488 74),Z4176,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1202,Z5102,Z1202,Z1202⟩,⟨(R (R Z2220 u99 99) u108 108),Z6804,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z702 74),(R Z4568 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1389 91),Z5481,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2567 u52 52),Z7068,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3281⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1538,Z6056,Z1538,Z1538⟩,⟨Z2768,Z7434,Z2768,Z2768⟩,Z3510⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1110,(R (R Z4882 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6549,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z522 27),Z4304,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,Z5165,Z1232,Z1232⟩,⟨(R u101 Z2313 101),Z6876,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3167⟩,⟨⟨Z747,Z4648,Z747,Z747⟩,⟨(R u91 Z1421 91),Z5584,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2594,Z7118,Z2594,Z2594⟩,Z3305⟩,⟨⟨Z911,(R (R Z4795 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1559 27),(R (R Z6148 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2804 u102 102),Z7488,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3575⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3980 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,(R (R Z4903 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1974 37),(R (R Z6670 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z592 74),Z4420,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5214,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2409,Z6947,Z2409,Z2409⟩,(R Z3210 u110 110)⟩,⟨⟨Z771,Z4720,Z771,Z771⟩,⟨(R u85 Z1482 85),Z5789,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u116 Z2684 116),Z7315,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3341⟩,⟨⟨(R u27 Z945 27),(R (R Z4813 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),Z6310,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2841,(R (R Z7555 u46 46) u110 110),Z2841,Z2841⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R (R Z4819 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,(R (R Z6328 u46 46) u110 110),Z1621,Z1621⟩,⟨Z2854,Z7633,Z2854,Z2854⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4000 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1138,Z4988,Z1138,Z1138⟩,⟨(R u101 Z1999 101),Z6702,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z605 74),Z4444,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5286,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2418,Z6956,Z2418,Z2418⟩,Z3239⟩,⟨⟨Z777,(R (R Z4735 u8 8) u72 72),Z777,Z777⟩,⟨Z1500,Z5822,Z1500,Z1500⟩,⟨(R u116 Z2689 116),(R (R Z7337 u46 46) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1025 116),(R (R Z4847 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1649,(R (R Z6380 u46 46) u110 110),Z1649,Z1649⟩,⟨(R u104 Z2888 104),(R (R Z7722 u46 46) u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4088,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1183,Z5082,Z1183,Z1183⟩,⟨Z2117,Z6778,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4524,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),Z5371,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u104 Z2481 104),Z7000,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3270⟩,⟨⟨Z813,(R (R Z4760 u8 8) u72 72),Z813,Z813⟩,⟨Z1527,(R (R Z6005 u46 46) u110 110),Z1527,Z1527⟩,⟨(R u101 Z2732 101),Z7401,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1083 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6488,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u104 Z2905 104),Z7847,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z499 74),Z4240,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1212,Z5126,Z1212,Z1212⟩,⟨(R u44 Z2229 44),(R (R Z6833 u46 46) u110 110),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z711,(R Z4588 u36 36),Z711,Z711⟩,⟨Z1394,Z5509,Z1394,Z1394⟩,⟨Z2577,Z7081,Z2577,Z2577⟩,Z3292⟩,⟨⟨Z884,(R (R Z4781 u8 8) u72 72),Z884,Z884⟩,⟨Z1543,Z6090,Z1543,Z1543⟩,⟨(R Z2779 u38 38),(R (R Z7447 u46 46) u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3868,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1115,(R (R Z4887 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1896 101),Z6562,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z546 91),(R Z4332 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1242,Z5176,Z1242,Z1242⟩,⟨(R Z2325 u110 110),Z6918,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R Z3181 u46 46)⟩,⟨⟨Z754,Z4672,Z754,Z754⟩,⟨(R u91 Z1426 91),Z5677,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u116 Z2627 116),Z7136,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3311⟩,⟨⟨Z924,(R (R Z4800 u8 8) u72 72),Z924,Z924⟩,⟨(R u27 Z1570 27),(R (R Z6269 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2813,Z7509,Z2813,Z2813⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R (R Z4823 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z6342,Z1628,Z1628⟩,⟨Z2858,Z7647,Z2858,Z2858⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4016 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1147,(R Z5018 u36 36),Z1147,Z1147⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6710,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R u121 Z2975 121)⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨(R Z1331 u10 10),Z5327,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2430,Z6972,Z2430,Z2430⟩,Z3257⟩,⟨⟨Z789,(R (R Z4743 u8 8) u72 72),Z789,Z789⟩,⟨Z1504,Z5847,Z1504,Z1504⟩,⟨(R u116 Z2693 116),(R (R Z7356 u46 46) u110 110),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1030 116),(R (R Z4852 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1653,Z6392,Z1653,Z1653⟩,⟨(R u116 Z2892 116),(R (R Z7758 u46 46) u110 110),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z352 u69 69),Z4108,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1188 85),(R Z5092 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u74 Z2163 74),Z6790,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z674,Z4540,Z674,Z674⟩,⟨(R u91 Z1381 91),(R Z5380 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2523 121),(R (R Z7026 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3274⟩,⟨⟨Z822,(R (R Z4764 u8 8) u72 72),Z822,Z822⟩,⟨Z1531,Z6018,Z1531,Z1531⟩,⟨(R u101 Z2740 101),Z7409,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3471⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3835,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4870 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R Z6510 u46 46) u110 110),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z507 74),Z4256,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1222 u8 8),Z5132,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2236 44),Z6846,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z725,Z4608,Z725,Z725⟩,⟨(R u27 Z1398 27),Z5521,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u116 Z2581 116),Z7090,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3297⟩,⟨⟨Z896,(R (R Z4785 u8 8) u72 72),Z896,Z896⟩,⟨Z1548,Z6113,Z1548,Z1548⟩,⟨Z2790,(R (R Z7474 u46 46) u110 110),Z2790,Z2790⟩,Z3551⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R u85 Z1125 85),(R (R Z4892 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6654 u46 46) u110 110),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z555 91),Z4360,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1250 u72 72),Z5182,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2392,Z6932,Z2392,Z2392⟩,Z3199⟩,⟨⟨Z760,Z4692,Z760,Z760⟩,⟨(R u91 Z1430 91),Z5752,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u116 Z2677 116),(R (R Z7162 u46 46) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3316⟩,⟨⟨Z931,(R (R Z4804 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1584 91),Z6294,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2829,Z7520,Z2829,Z2829⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R Z4827 u8 8) u72 72),Z995,Z995⟩,⟨Z1640,Z6358,Z1640,Z1640⟩,⟨Z2868,(R (R Z7676 u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4032 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1174 u21 21),Z5029,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2067 57),Z6730,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z643,(R Z4476 u36 36),Z643,Z643⟩,⟨Z1348,Z5340,Z1348,Z1348⟩,⟨Z2434,Z6980,Z2434,Z2434⟩,Z3262⟩,⟨⟨(R Z801 u8 8),(R (R Z4750 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1511,Z5894,Z1511,Z1511⟩,⟨(R u116 Z2697 116),(R (R Z7383 u46 46) u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1034 116),(R (R Z4857 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1657,Z6454,Z1657,Z1657⟩,⟨(R u116 (R u104 Z2897 104) 116),Z7767,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4156,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1194,Z5099,Z1194,Z1194⟩,⟨(R u44 (R u35 Z2175 35) 44),(R (R Z6800 u46 46) u110 110),(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u74 Z698 74),(R Z4556 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1385 91),Z5457,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2562 u52 52),Z7036,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3278⟩,⟨⟨(R Z828 u72 72),(R (R Z4768 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1535,Z6030,Z1535,Z1535⟩,⟨Z2753,Z7429,Z2753,Z2753⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,(R (R Z4875 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z6546 u46 46) u110 110),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z511 74),Z4284,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1227 u8 8),(R Z5155 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2276,(R (R Z6872 u46 46) u110 110),Z2276,Z2276⟩,Z3155⟩,⟨⟨Z733,Z4628,Z733,Z733⟩,⟨(R u27 Z1402 27),Z5540,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2585,Z7108,Z2585,Z2585⟩,Z3302⟩,⟨⟨Z906,(R (R Z4790 u8 8) u72 72),Z906,Z906⟩,⟨Z1553,(R (R Z6145 u46 46) u110 110),Z1553,Z1553⟩,⟨(R Z2800 u102 102),Z7480,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3570⟩⟩,⟨⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u85 Z1129 85),(R (R Z4900 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R (R Z6664 u46 46) u110 110),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z565,(R Z4384 u36 36),Z565,Z565⟩,⟨Z1254,Z5190,Z1254,Z1254⟩,⟨Z2404,Z6943,Z2404,Z2404⟩,(R Z3207 u110 110)⟩,⟨⟨Z766,Z4708,Z766,Z766⟩,⟨(R Z1473 u21 21),(R Z5767 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u116 Z2681 116),Z7308,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3322⟩,⟨⟨Z935,(R (R Z4810 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1591 91),Z6307,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2837,Z7530,Z2837,Z2837⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4840 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1644,Z6364,Z1644,Z1644⟩,⟨(R (R Z2884 u40 40) u52 52),Z7695,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4048 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1178 85),Z5066,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2102 121),(R (R Z6742 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2998⟩,⟨⟨Z660,Z4508,Z660,Z660⟩,⟨(R u74 Z1353 74),Z5354,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2454 44),(R (R Z6995 u46 46) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3266⟩,⟨⟨Z806,(R (R Z4754 u8 8) u72 72),Z806,Z806⟩,⟨Z1521,Z5974,Z1521,Z1521⟩,⟨(R u37 Z2703 37),Z7390,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3821,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1070 85),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6471 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u104 Z2901 104),(R (R Z7840 u46 46) u110 110),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u74 Z491 74),Z4180,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1205,Z5103,Z1205,Z1205⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R Z6823 u46 46) u110 110),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z703 74),(R Z4572 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1390 91),Z5487,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u116 Z2568 116),Z7070,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3282⟩,⟨⟨(R u65 Z866 65),(R (R Z4775 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,Z6062,Z1539,Z1539⟩,⟨Z2771,(R (R Z7438 u46 46) u110 110),Z2771,Z2771⟩,Z3512⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3861,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,(R (R Z4883 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z6550,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z528 27),Z4308,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1234,Z5168,Z1234,Z1234⟩,⟨(R u101 Z2316 101),Z6882,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨Z749,Z4652,Z749,Z749⟩,⟨(R u91 Z1422 91),Z5605,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u35 Z2606 35),(R (R Z7122 u46 46) u110 110),(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3306⟩,⟨⟨Z914,(R (R Z4796 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1560 27),Z6158,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2805 u102 102),Z7501,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3579⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z3984 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,Z4910,Z1133,Z1133⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6672 u46 46) u110 110),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z593 74),Z4428,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5215,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2411,Z6948,Z2411,Z2411⟩,Z3211⟩,⟨⟨Z772,Z4724,Z772,Z772⟩,⟨Z1483,Z5793,Z1483,Z1483⟩,⟨(R u116 Z2685 116),Z7317,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3351⟩,⟨⟨(R u27 Z954 27),(R (R Z4814 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),Z6311,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2847,(R (R Z7556 u46 46) u110 110),Z2847,Z2847⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R (R Z4820 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z6337,Z1622,Z1622⟩,⟨Z2855,(R (R Z7637 u46 46) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4004 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1139,(R Z5013 u36 36),Z1139,Z1139⟩,⟨(R u101 Z2000 101),Z6704,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z608,Z4448,Z608,Z608⟩,⟨Z1307,Z5287,Z1307,Z1307⟩,⟨Z2420,Z6957,Z2420,Z2420⟩,Z3241⟩,⟨⟨Z778,(R (R Z4738 u8 8) u72 72),Z778,Z778⟩,⟨Z1501,Z5829,Z1501,Z1501⟩,⟨(R u116 Z2690 116),Z7340,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,(R (R Z4848 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1650,Z6389,Z1650,Z1650⟩,⟨Z2889,(R (R Z7754 u46 46) u110 110),Z2889,Z2889⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4092,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1184,Z5086,Z1184,Z1184⟩,⟨(R u44 Z2119 44),Z6782,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z670 u69 69),Z4528,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),Z5372,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z7022 u46 46) u110 110),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3271⟩,⟨⟨Z815,(R (R Z4761 u8 8) u72 72),Z815,Z815⟩,⟨Z1528,(R (R Z6006 u46 46) u110 110),Z1528,Z1528⟩,⟨(R u101 Z2734 101),(R (R Z7405 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3465⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3829,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1760 u102 102),Z6494,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2915 57),Z7852,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4244,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1214,(R Z5128 u36 36),Z1214,Z1214⟩,⟨(R u44 Z2230 44),Z6834,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z714 74),Z4592,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1395 27),Z5510,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u116 Z2578 116),Z7084,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3293⟩,⟨⟨Z885,(R (R Z4782 u8 8) u72 72),Z885,Z885⟩,⟨Z1544,Z6094,Z1544,Z1544⟩,⟨Z2781,Z7448,Z2781,Z2781⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3873,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1122 85),(R (R Z4888 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1898 101),Z6564,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z548 91),Z4344,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,Z5177,Z1245,Z1245⟩,⟨Z2382,Z6922,Z2382,Z2382⟩,Z3186⟩,⟨⟨Z755,Z4680,Z755,Z755⟩,⟨(R u91 Z1427 91),Z5728,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2646 u99 99),(R (R Z7158 u46 46) u110 110),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3312⟩,⟨⟨Z925,(R (R Z4801 u8 8) u72 72),Z925,Z925⟩,⟨(R u27 Z1571 27),(R (R Z6272 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2815,Z7512,Z2815,Z2815⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),(R (R Z4824 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z6346,Z1634,Z1634⟩,⟨Z2859,Z7650,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4020 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1148,Z5021,Z1148,Z1148⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z6715,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,(R u121 Z2976 121)⟩,⟨⟨Z639,Z4464,Z639,Z639⟩,⟨Z1344,Z5329,Z1344,Z1344⟩,⟨Z2431,(R (R Z6976 u46 46) u110 110),Z2431,Z2431⟩,Z3258⟩,⟨⟨Z796,(R (R Z4744 u8 8) u72 72),Z796,Z796⟩,⟨Z1507,Z5860,Z1507,Z1507⟩,⟨(R u116 Z2694 116),Z7357,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),(R (R Z4854 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1654,Z6394,Z1654,Z1654⟩,⟨(R u104 Z2893 104),Z7760,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨(R u85 Z1189 85),Z5093,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2164 u108 108) u110 110),Z6792,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,(R Z3074 u52 52)⟩,⟨⟨Z679,Z4544,Z679,Z679⟩,⟨(R u91 Z1382 91),(R Z5381 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2537,Z7028,Z2537,Z2537⟩,Z3275⟩,⟨⟨(R Z824 u72 72),(R (R Z4765 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1532,Z6021,Z1532,Z1532⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7410,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3839,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4872 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R Z6512 u46 46) u110 110),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u74 Z508 74),Z4272,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1224 u8 8),Z5136,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2239 44),Z6847,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z726,Z4612,Z726,Z726⟩,⟨(R u27 Z1399 27),Z5529,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u116 Z2582 116),Z7092,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3299⟩,⟨⟨Z897,(R (R Z4786 u8 8) u72 72),Z897,Z897⟩,⟨Z1549,Z6114,Z1549,Z1549⟩,⟨Z2792,(R (R Z7476 u46 46) u110 110),Z2792,Z2792⟩,Z3563⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3880,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1126 85),(R (R Z4893 u8 8) u72 72),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1958,(R (R Z6656 u46 46) u110 110),Z1958,Z1958⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z557 91),Z4364,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),Z5186,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2398,Z6934,Z2398,Z2398⟩,Z3202⟩,⟨⟨Z761,Z4696,Z761,Z761⟩,⟨Z1447,(R Z5761 u36 36),Z1447,Z1447⟩,⟨(R u116 Z2678 116),Z7171,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3317⟩,⟨⟨Z932,(R (R Z4805 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1585 91),Z6295,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2830,(R (R Z7525 u46 46) u110 110),Z2830,Z2830⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R (R Z4834 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1641,Z6359,Z1641,Z1641⟩,⟨Z2874,(R (R Z7677 u46 46) u110 110),Z2874,Z2874⟩⟩,⟨⟨Z300,(R (R Z4036 u8 8) u72 72),Z300,Z300⟩,⟨(R u85 Z1175 85),Z5033,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),Z6734,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4480,Z647,Z647⟩,⟨(R u74 Z1350 74),Z5341,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2435,Z6982,Z2435,Z2435⟩,Z3263⟩,⟨⟨(R Z802 u8 8),(R (R Z4751 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1512,Z5954,Z1512,Z1512⟩,⟨(R u116 Z2698 116),(R (R Z7385 u46 46) u110 110),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3816,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1035 116),(R (R Z4858 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1658,Z6456,Z1658,Z1658⟩,⟨(R u116 Z2898 116),(R (R Z7834 u46 46) u110 110),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,Z5100,Z1199,Z1199⟩,⟨(R (R Z2217 u99 99) u108 108),Z6801,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨Z699,(R Z4560 u36 36),Z699,Z699⟩,⟨(R u91 Z1387 91),Z5474,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2563 u52 52),Z7058,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3279⟩,⟨⟨(R Z829 u72 72),(R (R Z4770 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1536,Z6046,Z1536,Z1536⟩,⟨Z2764,Z7431,Z2764,Z2764⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,(R (R Z4876 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u104 Z1857 104),(R (R Z6547 u46 46) u110 110),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2932 121)⟩,⟨⟨Z512,Z4292,Z512,Z512⟩,⟨Z1229,Z5159,Z1229,Z1229⟩,⟨(R u37 Z2291 37),(R (R Z6873 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3158⟩,⟨⟨Z737,Z4636,Z737,Z737⟩,⟨(R u27 Z1403 27),Z5578,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2586,(R (R Z7112 u46 46) u110 110),Z2586,Z2586⟩,Z3303⟩,⟨⟨Z908,(R (R Z4791 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1554 27),(R (R Z6146 u46 46) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2802 u102 102),Z7486,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3884,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1130 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1972 37),(R (R Z6666 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u44 Z583 44),Z4408,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5192,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2406,Z6944,Z2406,Z2406⟩,(R Z3208 u110 110)⟩,⟨⟨Z768,Z4712,Z768,Z768⟩,⟨(R u85 Z1475 85),(R Z5771 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u116 Z2682 116),Z7310,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3327⟩,⟨⟨Z936,(R (R Z4811 u8 8) u72 72),Z936,Z936⟩,⟨(R u91 Z1592 91),Z6308,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2839,(R (R Z7552 u46 46) u110 110),Z2839,Z2839⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1019 116),(R (R Z4842 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1646,(R (R Z6377 u46 46) u110 110),Z1646,Z1646⟩,⟨(R (R Z2885 u40 40) u52 52),(R (R Z7718 u46 46) u110 110),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R Z324 u8 8),Z4060,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1180,Z5067,Z1180,Z1180⟩,⟨(R u121 Z2106 121),Z6745,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z665 u69 69),Z4512,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1355,Z5361,Z1355,Z1355⟩,⟨(R u104 Z2469 104),Z6996,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3267⟩,⟨⟨Z807,(R (R Z4757 u8 8) u72 72),Z807,Z807⟩,⟨Z1524,Z5986,Z1524,Z1524⟩,⟨(R u37 Z2712 37),Z7396,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3441⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3823,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1072 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1712,(R (R Z6472 u46 46) u110 110),Z1712,Z1712⟩,⟨(R u116 (R u104 Z2902 104) 116),(R (R Z7841 u46 46) u110 110),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨(R u74 Z495 74),Z4184,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1206,(R Z5105 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2224 44),Z6824,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z705,(R Z4576 u36 36),Z705,Z705⟩,⟨(R u91 Z1391 91),Z5491,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u116 Z2570 116),Z7071,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3283⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4776 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1540,Z6064,Z1540,Z1540⟩,⟨(R Z2776 u38 38),Z7439,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3862,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1112,(R (R Z4884 u8 8) u72 72),Z1112,Z1112⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6551,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1236,Z5171,Z1236,Z1236⟩,⟨(R u101 Z2317 101),Z6883,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3176⟩,⟨⟨Z751,Z4660,Z751,Z751⟩,⟨(R u91 Z1423 91),Z5607,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2616 u52 52),Z7123,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3308⟩,⟨⟨Z918,(R (R Z4797 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1564 27),Z6162,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2806,Z7502,Z2806,Z2806⟩,Z3589⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z3988 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,Z4957,Z1134,Z1134⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6677,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u57 Z2952 57)⟩,⟨⟨Z596,(R Z4432 u36 36),Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5221,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2412,Z6949,Z2412,Z2412⟩,Z3219⟩,⟨⟨Z773,Z4728,Z773,Z773⟩,⟨(R u85 Z1487 85),Z5799,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2686 116),Z7318,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3352⟩,⟨⟨(R u91 Z964 91),(R (R Z4815 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1606,Z6312,Z1606,Z1606⟩,⟨Z2850,Z7558,Z2850,Z2850⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R (R Z4821 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,Z6339,Z1626,Z1626⟩,⟨Z2856,Z7640,Z2856,Z2856⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4008 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1140,(R Z5014 u36 36),Z1140,Z1140⟩,⟨(R u104 Z2054 104),Z6706,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z616 u108 108),Z4452,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1329,Z5288,Z1329,Z1329⟩,⟨Z2424,Z6958,Z2424,Z2424⟩,Z3245⟩,⟨⟨Z780,(R (R Z4740 u8 8) u72 72),Z780,Z780⟩,⟨Z1502,Z5834,Z1502,Z1502⟩,⟨(R u116 Z2691 116),Z7343,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1028 116),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1651,Z6390,Z1651,Z1651⟩,⟨(R u116 Z2890 116),(R (R Z7756 u46 46) u110 110),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4096,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),Z5088,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2131 44),Z6783,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u91 Z1379 91),(R Z5374 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2490 57),(R (R Z7024 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3272⟩,⟨⟨Z816,(R (R Z4762 u8 8) u72 72),Z816,Z816⟩,⟨Z1529,(R (R Z6008 u46 46) u110 110),Z1529,Z1529⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7406,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4868 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1761 u102 102),Z6496,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u74 Z502 74),Z4248,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1216,Z5129,Z1216,Z1216⟩,⟨(R u44 Z2233 44),(R (R Z6842 u46 46) u110 110),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z721 u110 110),Z4596,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1396 27),Z5518,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u116 Z2579 116),Z7085,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3294⟩,⟨⟨Z890,(R (R Z4783 u8 8) u72 72),Z890,Z890⟩,⟨Z1546,Z6098,Z1546,Z1546⟩,⟨Z2783,Z7450,Z2783,Z2783⟩,Z3548⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,⟨(R u85 Z1123 85),(R (R Z4889 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1899 101),Z6566,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z550 91),Z4348,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),Z5180,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2388,(R (R Z6926 u46 46) u110 110),Z2388,Z2388⟩,Z3193⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨(R u91 Z1428 91),Z5746,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2675 116),(R (R Z7160 u46 46) u110 110),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3314⟩,⟨⟨Z927,(R (R Z4802 u8 8) u72 72),Z927,Z927⟩,⟨(R u27 Z1572 27),Z6276,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2824,(R (R Z7516 u46 46) u110 110),Z2824,Z2824⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z4825 u8 8) u72 72),Z985,Z985⟩,⟨Z1635,Z6354,Z1635,Z1635⟩,⟨Z2861,(R (R Z7673 u46 46) u110 110),Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4024 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z5022,Z1158,Z1158⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),(R (R Z6725 u46 46) u110 110),(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,(R u121 Z2977 121)⟩,⟨⟨Z640,Z4468,Z640,Z640⟩,⟨(R u74 Z1345 74),Z5337,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2432,Z6977,Z2432,Z2432⟩,Z3259⟩,⟨⟨(R Z798 u8 8),(R (R Z4747 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1509,Z5861,Z1509,Z1509⟩,⟨(R u116 Z2695 116),Z7359,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3810,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1032,(R (R Z4855 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1655,Z6398,Z1655,Z1655⟩,⟨(R u104 Z2895 104),Z7762,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4140,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1190 85),Z5095,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2170,Z6794,Z2170,Z2170⟩,(R u116 Z3089 116)⟩,⟨⟨Z685,Z4548,Z685,Z685⟩,⟨(R u91 Z1383 91),Z5401,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2541,Z7029,Z2541,Z2541⟩,Z3276⟩,⟨⟨(R Z825 u72 72),(R (R Z4766 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7424,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3840,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4873 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6526,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z509 74),(R Z4276 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1225 u8 8),(R Z5151 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2242 44),(R (R Z6869 u46 46) u110 110),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z727,Z4616,Z727,Z727⟩,⟨(R u27 Z1400 27),Z5530,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u116 Z2583 116),Z7093,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3300⟩,⟨⟨Z898,(R (R Z4787 u8 8) u72 72),Z898,Z898⟩,⟨Z1550,Z6126,Z1550,Z1550⟩,⟨Z2794,(R (R Z7477 u46 46) u110 110),Z2794,Z2794⟩,Z3564⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1127 85),(R (R Z4898 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),(R (R Z6662 u46 46) u110 110),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z558 91),Z4368,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),Z5188,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2401,Z6936,Z2401,Z2401⟩,(R Z3205 u110 110)⟩,⟨⟨Z764,Z4700,Z764,Z764⟩,⟨(R Z1469 u21 21),(R Z5764 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2679 116),Z7296,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3319⟩,⟨⟨Z933,(R (R Z4806 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1586 91),Z6305,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2831,Z7528,Z2831,Z2831⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u52 52),(R (R Z4836 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1642,Z6360,Z1642,Z1642⟩,⟨(R (R Z2880 u40 40) u52 52),Z7679,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4040 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1176 85),Z5039,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2096 121),Z6736,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z648,Z4500,Z648,Z648⟩,⟨Z1351,Z5350,Z1351,Z1351⟩,⟨(R u44 Z2441 44),(R (R Z6986 u46 46) u110 110),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3264⟩,⟨⟨(R Z803 u8 8),(R (R Z4752 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1513,Z5957,Z1513,Z1513⟩,⟨(R u116 Z2699 116),(R (R Z7386 u46 46) u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6469 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u104 Z2899 104),(R (R Z7835 u46 46) u110 110),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨(R Z2219 u108 108),Z6803,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3105⟩,⟨⟨Z700,(R Z4564 u36 36),Z700,Z700⟩,⟨(R u91 Z1388 91),Z5478,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2564 u52 52),(R (R Z7062 u46 46) u110 110),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3280⟩,⟨⟨(R u65 Z859 65),(R (R Z4773 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,Z6054,Z1537,Z1537⟩,⟨Z2766,Z7432,Z2766,Z2766⟩,Z3509⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3859,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1109,(R (R Z4880 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u116 Z1860 116),(R (R Z6548 u46 46) u110 110),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z518 27),Z4300,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1231,Z5163,Z1231,Z1231⟩,⟨(R Z2299 u46 46),Z6875,(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3160⟩,⟨⟨Z739,Z4640,Z739,Z739⟩,⟨(R u27 Z1404 27),Z5579,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2592,Z7113,Z2592,Z2592⟩,Z3304⟩,⟨⟨Z910,(R (R Z4792 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1558 27),(R (R Z6147 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2803 u102 102),Z7487,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3574⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z3976 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1131 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1973 37),(R (R Z6668 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u44 Z584 44),Z4412,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5199,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2407,Z6945,Z2407,Z2407⟩,(R Z3209 u110 110)⟩,⟨⟨Z770,Z4716,Z770,Z770⟩,⟨(R u85 Z1481 85),(R Z5785 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u116 Z2683 116),(R (R Z7314 u46 46) u110 110),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3339⟩,⟨⟨(R u27 Z941 27),(R (R Z4812 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),Z6309,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2840,(R (R Z7554 u46 46) u110 110),Z2840,Z2840⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1021,(R (R Z4845 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1647,(R (R Z6378 u46 46) u110 110),Z1647,Z1647⟩,⟨(R u116 Z2886 116),(R (R Z7720 u46 46) u110 110),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z326,Z4072,Z326,Z326⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨(R u121 Z2109 121),Z6769,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z666 u69 69),(R Z4516 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1367 27),Z5368,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u104 Z2470 104),Z6998,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3268⟩,⟨⟨Z809,(R (R (R Z4758 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨Z1525,Z5990,Z1525,Z1525⟩,⟨(R u37 Z2714 37),Z7399,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1073 85),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6482,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u116 Z2903 116),(R (R Z7842 u46 46) u110 110),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4212,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1208,Z5113,Z1208,Z1208⟩,⟨(R u44 Z2226 44),Z6826,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z708 74),(R Z4580 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1392 91),Z5492,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2573,Z7072,Z2573,Z2573⟩,Z3284⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4777 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1541,(R (R Z6078 u46 46) u110 110),Z1541,Z1541⟩,⟨(R Z2777 u38 38),Z7441,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3864,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1113,(R (R Z4885 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1894 101),Z6552,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z541 91),Z4320,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,Z5174,Z1238,Z1238⟩,⟨(R u101 Z2320 101),(R (R Z6895 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3179 u46 46)⟩,⟨⟨Z752,Z4664,Z752,Z752⟩,⟨(R u91 Z1424 91),Z5660,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u116 Z2621 116),(R (R Z7131 u46 46) u110 110),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3309⟩,⟨⟨Z920,(R (R Z4798 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1565 27),Z6166,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2810,(R (R Z7506 u46 46) u110 110),Z2810,Z2810⟩,Z3593⟩⟩,⟨⟨⟨Z247,(R (R Z3992 u8 8) u72 72),Z247,Z247⟩,⟨Z1136,Z4959,Z1136,Z1136⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6682,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z602 74),Z4436,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5269 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2414,(R (R Z6953 u46 46) u110 110),Z2414,Z2414⟩,Z3233⟩,⟨⟨Z774,Z4732,Z774,Z774⟩,⟨(R u85 Z1493 85),Z5819,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2687 116),Z7319,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3353⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,(R (R Z6325 u46 46) u110 110),Z1614,Z1614⟩,⟨Z2852,Z7559,Z2852,Z2852⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28452 ok28452)
