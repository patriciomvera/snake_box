import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24287 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 109964250480692) (lf 90119) (lf 90119)) (node (lf 12953526453) (lf 135805256138760) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 130849266024460) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 1153030364848586822) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893331) (lf 1035953271707844708) (lf 10268893331) (lf 10268893331)) (node (lf 17114325179) (lf 17181335680) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 5369053198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 1843353) (lf 9372062967922403770396) (lf 1843353) (lf 1843353)) (node (lf 1794255) (lf 127550328242184) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 127555966140476) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3227973)) (node (node (lf 61026049810471) (lf 1035937878343729216) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967255) (lf 120952453726216) (lf 8120967255) (lf 8120967255)) (node (lf 2040055) (lf 8191246171619522560036) (lf 2040055) (lf 2040055)) (lf 3473791))) (node (node (node (lf 1204363) (lf 107214866874426) (lf 1204363) (lf 1204363)) (node (lf 9224227824150620029082) (lf 107756703342604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 120952453726220) (lf 140752589668572) (lf 140752589668572)) (node (lf 9408965512754617893054) (lf 1153043558988234832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590831888008332066826) (lf 1135043454868357240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559289) (lf 1112497972765573188) (lf 17248559289) (lf 17248559289)) (node (lf 136904835916005) (lf 108857020432398) (lf 136904835916005) (lf 136904835916005)) (lf 3326223)) (node (node (lf 99517145063557) (lf 1116985074618597416) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989319) (lf 130849265795080) (lf 6375989319) (lf 6375989319)) (node (lf 70926084186217) (lf 140750776959046) (lf 70926084186217) (lf 70926084186217)) (lf 3293521)) (node (node (lf 1417385) (lf 116561655234644) (lf 1417385) (lf 1417385)) (node (lf 14967070931) (lf 114700) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 1044942872669356074) (lf 8523849851) (lf 8523849851)) (lf 837755301926486044))) (node (node (node (lf 108862792450183) (lf 1135012668542779456) (lf 108862792450183) (lf 108862792450183)) (node (lf 11658900736126696718364) (lf 130849870561292) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 130307766132963) (lf 1071986461069115404) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889525313) (lf 9445795937305731367006) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 51131384569869) (lf 900812294920142876) (lf 51131384569869) (lf 51131384569869)) (node (lf 7822338331541218279556) (lf 108859637760070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 1044957166320730126) (lf 7315742763) (lf 7315742763)) (lf 3424553)) (node (node (lf 15503581351) (lf 125357748748388) (lf 15503581351) (lf 15503581351)) (node (lf 5839167571) (lf 882790193923571720) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 129757942218856) (lf 2023603) (lf 2023603)) (lf 3457383)) (node (node (lf 93091568025198314593337380) (lf 8265105231896812109908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441811996) (lf 12616957964) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492573) (lf 1153049056546455594) (lf 70926889492573) (lf 70926889492573)) (lf 107212987826206))) (node (node (node (lf 9961593097067773902854) (lf 139651400097918) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9298010295745849426076) (lf 140749501890574) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229124) (lf 738675003700232206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304224751809)) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147973) (lf 1044957167327445086) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639781) (lf 120957285662756) (lf 139104127639781) (lf 139104127639781)) (lf 3522871)) (node (node (lf 128105521160357) (lf 837768494254080052) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184283858) (lf 140746078633992) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564533) (lf 1044919782925271066) (lf 7852564533) (lf 7852564533)) (lf 3473779)) (node (node (lf 1466535) (lf 1144050653250650224) (lf 1466535) (lf 1466535)) (node (lf 53332690034719) (lf 1153006175592333324) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719069) (lf 999906875724660804) (lf 141304224719069) (lf 141304224719069)) (lf 107215270019136)))) (node (node (node (node (lf 286739) (lf 107214464221236) (lf 286739) (lf 286739)) (node (lf 16711688377) (lf 12012601356) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 1071960072789655564) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985967) (lf 8781641079862801956934) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14429708439) (lf 1117018065000661092) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 882803944261713956) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 891816085010481166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326217)) (node (node (lf 11208532131) (lf 954873083440300072) (lf 11208532131) (lf 11208532131)) (node (lf 1925315) (lf 114696) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 120959433146436) (lf 140203773255855) (lf 140203773255855)) (lf 3162439)) (node (node (lf 61027123585039) (lf 8412724209487914467392) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510256153) (lf 140746078945288) (lf 6510256153) (lf 6510256153)) (node (lf 2039929) (lf 8191345250811324891172) (lf 2039929) (lf 2039929)) (lf 125353654517827))) (node (node (node (lf 1597587) (lf 109964250579008) (lf 1597587) (lf 1597587)) (node (lf 35738222026805) (lf 108859637678092) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 140746078945292) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 8707863122861712195676) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 102814874558611) (lf 1144052856904466556) (lf 102814874558611) (lf 102814874558611)) (node (lf 680003) (lf 990899682174271556) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 1062958370958917646) (lf 128108608430249) (lf 128108608430249)) (lf 3326235)) (node (node (lf 125906229436549) (lf 1008905284121002036) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989263) (lf 344072) (lf 6375989263) (lf 6375989263)) (node (lf 13577380161132323242088) (lf 15838576720) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293533)) (node (node (lf 1466419) (lf 1026943873765376096) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 107756703039500) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 122052099571754) (lf 16980599019) (lf 16980599019)) (lf 109964250284060))) (node (node (node (lf 1138699) (lf 117661167542358) (lf 1138699) (lf 1138699)) (node (lf 139100906021045) (lf 1466382) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 11006148622) (lf 130307497681061) (lf 130307497681061)) (lf 70926620958785)) (node (node (lf 14832345243) (lf 9150341751067296202780) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 1112510067527876678) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1153049056546455566) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 57727112241189) (lf 1117015864433901664) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 90162772344840) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 140753327095916) (lf 1859795) (lf 1859795)) (lf 3309933)) (node (node (lf 134702859460773) (lf 9150593984532266614870) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218709) (lf 14764703756) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 8560172059089269456956) (lf 68726792364093) (lf 68726792364093)) (lf 109964250382376))) (node (node (node (lf 1204243) (lf 116561319690324) (lf 1204243) (lf 1204243)) (node (lf 4362592287) (lf 13154803780) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 1044919782924828686) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1157564759124410560)) (node (node (lf 12953313437) (lf 1008892085954936860) (lf 12953313437) (lf 12953313437)) (node (lf 15570903238) (lf 1153049059969204328) (lf 15570903238) (lf 15570903238)) (node (lf 1135037413930598604) (lf 12616957994) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178813)) (node (node (lf 10994520702000933650442) (lf 1135006070466281524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1761367) (lf 1071960072789655560) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 882795691481841700) (lf 16712114389) (lf 16712114389)) (lf 3424633)) (node (node (lf 2023615) (lf 16575987720) (lf 2023615) (lf 2023615)) (node (lf 123710025195735) (lf 990882084149297164) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224522429) (lf 8560280149878373056580) (lf 141304224522429) (lf 141304224522429)) (lf 125357413204068)))) (node (node (node (node (lf 1138821) (lf 864793392365174842) (lf 1138821) (lf 1138821)) (node (lf 33539064422427) (lf 98417296834572) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321745) (lf 1044942872669356044) (lf 6510321745) (lf 6510321745)) (node (lf 141304358756543) (lf 9445732873716808532038) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1677910025) (lf 126456924340326) (lf 1677910025) (lf 1677910025)) (node (lf 1441222253865320504) (lf 1044933530847346724) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 57731273498665) (lf 891820483057057806) (lf 57731273498665) (lf 57731273498665)) (lf 3260685)) (node (node (lf 55528894308389) (lf 109962437984296) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738501) (lf 103358119657480) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696787118) (lf 130855037943876) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342663)) (node (node (lf 16040583343) (lf 9371954901322555981888) (lf 16040583343) (lf 16040583343)) (node (lf 6376104027) (lf 1071977664975962120) (lf 6376104027) (lf 6376104027)) (node (lf 136905641238713) (lf 8781713118765142343716) (lf 136905641238713) (lf 136905641238713)) (lf 954870333587488792))) (node (node (node (lf 1105927) (lf 1008913531800387648) (lf 1105927) (lf 1105927)) (node (lf 68723570860085) (lf 135804584968204) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 1071977664975962124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808577) (lf 9445777921807710224476) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043492070650799079562) (lf 1117002668952191000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1728707) (lf 1112516664463523908) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 122052099571726) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440927)) (node (node (lf 8412526037914533249156) (lf 102266125025338) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040845519) (lf 655368) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 127558113624156) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3318163)) (node (node (lf 417811) (lf 1035953272043389028) (lf 417811) (lf 417811)) (node (lf 68725987057749) (lf 122052099031052) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 999920069864292394) (lf 17114816731) (lf 17114816731)) (lf 1026906486276390940))) (node (node (node (lf 352267) (lf 126457260105830) (lf 352267) (lf 352267)) (node (lf 103915996946589) (lf 12012830734) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132901) (lf 13288128526) (lf 130307766132901) (lf 130307766132901)) (lf 116061638501487749844697152)) (node (node (lf 1302559) (lf 109962706780188) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 140746079264848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846282987) (lf 10335420442) (lf 16846282987) (lf 16846282987)) (lf 3457327)) (node (node (lf 10920940896786378440740) (lf 138550008840304) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1744981) (lf 1153011673150554120) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 7305757414586021543962) (lf 8389599349) (lf 8389599349)) (lf 3342703)) (node (node (lf 1098981675319574692) (lf 1144037459111051360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103053717661) (lf 15972810764) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 8560280145480326545468) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1035935127954047016))) (node (node (node (lf 14161207443) (lf 1026943869671735392) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 1466448) (lf 8523341883) (lf 8523341883)) (node (lf 108203214755541699262988326) (lf 882795691481792526) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162371)) (node (node (lf 1843359) (lf 1026906484464451612) (lf 1843359) (lf 1843359)) (node (lf 876635) (lf 90162369495048) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 14764703786) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375425)) (node (node (lf 90068884532267569981440010) (lf 1008916280176803898) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122609976533143) (lf 999906875724562440) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 7231970443788607258660) (lf 16980549813) (lf 16980549813)) (lf 3219847)) (node (node (lf 3825639465) (lf 98416625664008) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 103358119886860) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104127525053) (lf 8560289157077627813956) (lf 139104127525053) (lf 139104127525053)) (lf 138551552737404)))) (node (node (node (node (lf 1138823) (lf 1008908580441292858) (lf 1138823) (lf 1138823)) (node (lf 138001394393243) (lf 7986298892) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490653) (lf 990900775847247884) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 999920069864292432) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 32437673631771) (lf 136352529055856) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559293) (lf 120958292295722) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642341) (lf 1044942872669356046) (lf 66528037642341) (lf 66528037642341)) (lf 3211535)) (node (node (lf 125905424130211) (lf 1026913081534218280) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465223) (lf 120952453185544) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946257) (lf 122059079008326) (lf 62129856946257) (lf 62129856946257)) (lf 3178833)) (node (node (lf 12953444521) (lf 9298276011418640646208) (lf 12953444521) (lf 12953444521)) (node (lf 14967087323) (lf 1071978764487606280) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 891820483057057834) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 107212585173016))) (node (node (node (lf 4764803079) (lf 105560633008192) (lf 4764803079) (lf 4764803079)) (node (lf 68723839311901) (lf 135805256138764) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430971941) (lf 1071978764487606284) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590897) (lf 8707908159957497610334) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 1112519962998456388) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117020816129196200) (lf 1044956066809085966) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309861)) (node (node (lf 6912548903) (lf 1116998272247857216) (lf 6912548903) (lf 6912548903)) (node (lf 184725470322766) (lf 15838576648) (lf 184725470322766) (lf 184725470322766)) (node (lf 2007251) (lf 127558247841886) (lf 2007251) (lf 2007251)) (lf 3457381)) (node (node (lf 1466515) (lf 1117019164847833190) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 140746078404620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 1044957166320730154) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1144021518205829148))) (node (node (node (lf 147336437276682) (lf 13423370352) (lf 147336437276682) (lf 147336437276682)) (node (lf 7084401006900703232156) (lf 135804584968206) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079493) (lf 15570108430) (lf 134706081079493) (lf 134706081079493)) (lf 141304358969569)) (node (node (lf 10551960982613777399830) (lf 8264979100320919928860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486466157489772093634) (lf 1062970465587003443) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 11006197796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473717)) (node (node (lf 128104447402149) (lf 1008916279371497518) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510330785989) (lf 5369053192) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 8117459189826991996954) (lf 8389566565) (lf 8389566565)) (lf 3539313)) (node (node (lf 1515687) (lf 9150621013826612281444) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 891797393312530444) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180253) (lf 8560181070686570725444) (lf 139105067180253) (lf 139105067180253)) (lf 107214464712756))) (node (node (node (lf 2080579607) (lf 1117015862219309152) (lf 2080579607) (lf 2080579607)) (node (lf 12953575599) (lf 15570722920) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 999889283538255886) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 1581213) (lf 1116978477548830748) (lf 1581213) (lf 1581213)) (node (lf 1794253) (lf 108856348868616) (lf 1794253) (lf 1794253)) (node (lf 62129856897071) (lf 108864268189756) (lf 62129856897071) (lf 62129856897071)) (lf 3522881)) (node (node (lf 130304812884133) (lf 1135009369001164858) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553853078) (lf 990900775847247880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 8191237164420267802660) (lf 991351) (lf 991351)) (lf 3359103)) (node (node (lf 4362543129) (lf 5369126920) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 120952453414924) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513899808129212) (lf 8781695121958818873412) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 107214061568046))))) (node (node (node (node (node (lf 155655) (lf 963869285632622644) (lf 155655) (lf 155655)) (node (lf 12416622761) (lf 130853897093128) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 140746078633996) (lf 1843297) (lf 1843297)) (node (lf 70927023726655) (lf 8191345269503022563398) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10268893319) (lf 125353654616164) (lf 10268893319) (lf 10268893319)) (node (lf 12819226783) (lf 806234503587856410) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394278) (lf 120952453414926) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178761)) (node (node (lf 1843393) (lf 900822190659158046) (lf 1843393) (lf 1843393)) (node (lf 1925327) (lf 129749619933192) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 129754989428796) (lf 140203773485231) (lf 140203773485231)) (lf 3260741)) (node (node (lf 34637770743823) (lf 109964048597056) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510272537) (lf 122052099571720) (lf 6510272537) (lf 6510272537)) (node (lf 2089207) (lf 9445624768634053771300) (lf 2089207) (lf 2089207)) (lf 3539327))) (node (node (node (lf 1335435) (lf 1116999922454822970) (lf 1335435) (lf 1335435)) (node (lf 1126003273486450842) (lf 107760126033932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 122052099571724) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 1153049056546455632) (lf 2105473) (lf 2105473))) (node (node (lf 85232590957989897477251082) (lf 1135043458626453624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2105537) (lf 107764152664132) (lf 2105537) (lf 2105537)) (node (lf 128108608659625) (lf 990900775847247886) (lf 128108608659625) (lf 128108608659625)) (lf 3162395)) (node (node (lf 125906229469349) (lf 837768498280611892) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731143) (lf 140746078404616) (lf 7449731143) (lf 7449731143)) (node (lf 62129722695761) (lf 14764703824) (lf 62129722695761) (lf 62129722695761)) (lf 3342673)) (node (node (lf 1581229) (lf 1117009269243183188) (lf 1581229) (lf 1581229)) (node (lf 16846151899) (lf 84664140283916) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 1071964470836232234) (lf 8389615675) (lf 8389615675)) (lf 878304192388087836))) (node (node (node (lf 1188972293469052934) (lf 1135014321366990912) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106115557187765) (lf 140746078707724) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425541) (lf 1153051255569743884) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889394241) (lf 9445804944504986124382) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1279072875734867994) (lf 8412471988117571960860) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8412634141899923931268) (lf 135802974240838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 1071978764487606286) (lf 7449960491) (lf 7449960491)) (lf 3457321)) (node (node (lf 8486285992611741450374) (lf 13423181936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107586579) (lf 891797393312530440) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 130857453863016) (lf 2056419) (lf 2056419)) (lf 3539303)) (node (node (lf 11363716799950966136882) (lf 9150548947436481200212) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709890978005) (lf 13153894412) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492541) (lf 1153052355081388074) (lf 70926889492541) (lf 70926889492541)) (lf 837761898996252712))) (node (node (node (lf 9961593105863866925062) (lf 963886881576763476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9298023808193998979228) (lf 12013830180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8707908163813707907236) (lf 882790193923571726) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304224555201)) (node (node (lf 14966841503) (lf 109961632677916) (lf 14966841503) (lf 14966841503)) (node (lf 127556839325892) (lf 1071984266676387944) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639725) (lf 127554355527716) (lf 139104127639725) (lf 139104127639725)) (lf 3359035)) (node (node (lf 15637881001) (lf 8265006135112823734324) (lf 15637881001) (lf 15637881001)) (node (lf 134154714497220) (lf 882808885621522440) (lf 134154714497220) (lf 134154714497220)) (node (lf 7852433461) (lf 1071941381092147226) (lf 7852433461) (lf 7852433461)) (lf 3252619)) (node (node (lf 1466519) (lf 1144052852273938544) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 90162772344844) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 1044942872669454404) (lf 141304224719037) (lf 141304224719037)) (lf 13423181963)))) (node (node (node (node (lf 548899) (lf 1116999922052169780) (lf 548899) (lf 548899)) (node (lf 16711622825) (lf 7986069516) (lf 16711622825) (lf 16711622825)) (node (lf 6510338129) (lf 107757508788236) (lf 6510338129) (lf 6510338129)) (node (lf 141304358985951) (lf 9445723866517553774662) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14429642887) (lf 1135032459752079460) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702584) (lf 891811143516471332) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 990895278289027086) (lf 1908841) (lf 1908841)) (lf 3178765)) (node (node (lf 15235063971) (lf 1008916278968844328) (lf 15235063971) (lf 15235063971)) (node (lf 1925339) (lf 84664140283912) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 122058944790596) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3211591)) (node (node (lf 11142328850567594852390) (lf 1008911877164236864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120868889) (lf 999920069864292360) (lf 8120868889) (lf 8120868889)) (node (lf 8658034793) (lf 8781641061171104284708) (lf 8658034793) (lf 8658034793)) (lf 878287699444989976))) (node (node (node (lf 1597603) (lf 954870336271843392) (lf 1597603) (lf 1597603)) (node (lf 35738222026781) (lf 12013142028) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789603) (lf 999920069864292364) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 8781650099156684619868) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 102815008776339) (lf 963880281621315608) (lf 102815008776339) (lf 102815008776339)) (node (lf 811075) (lf 990899678147739716) (lf 811075) (lf 811075)) (node (lf 136904835899593) (lf 1071965570347876366) (lf 136904835899593) (lf 136904835899593)) (lf 3473693)) (node (node (lf 6641602578041397330052) (lf 1135006073687605300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731087) (lf 12616957960) (lf 7449731087) (lf 7449731087)) (node (lf 13577380161132323209296) (lf 15972810832) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342685)) (node (node (lf 434227) (lf 1035951073020133472) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 108856348885004) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 127550328799274) (lf 16980599003) (lf 16980599003)) (lf 954870333855924252))) (node (node (node (lf 106507) (lf 123158725681248) (lf 106507) (lf 106507)) (node (lf 139100906021037) (lf 2023438) (lf 139100906021037) (lf 139100906021037)) (node (lf 125909316706469) (lf 344078) (lf 125909316706469) (lf 125909316706469)) (lf 70926084087873)) (node (node (lf 121508719730843) (lf 810742501396086812) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027664488512300269574) (lf 1112511167039520838) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726115) (lf 1153052355081388046) (lf 15906726115) (lf 15906726115)) (lf 3326251)) (node (node (lf 31338833158153) (lf 1135030262943416416) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698602707) (lf 90165322481672) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 140753461313646) (lf 1859763) (lf 1859763)) (lf 3342701)) (node (node (lf 9002857885867424759972) (lf 1035951067114553440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 14898937868) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 8781532987974186729532) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1008913530189774888))) (node (node (node (lf 1812127763) (lf 1135023667417153620) (lf 1812127763) (lf 1812127763)) (node (lf 8523358271) (lf 16577495108) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1153006175592333326) (lf 1892455) (lf 1892455)) (lf 1157564759124213952)) (node (node (lf 1302681) (lf 9150593952646429409308) (lf 1302681) (lf 1302681)) (node (lf 15570903236) (lf 939622408) (lf 15570903236) (lf 15570903236)) (node (lf 1135037413930598572) (lf 13153894442) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277117)) (node (node (lf 10994736874783047434250) (lf 1144013269855240244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376054855) (lf 891820483057057800) (lf 6376054855) (lf 6376054855)) (node (lf 16712114357) (lf 90165322530852) (lf 16712114357) (lf 16712114357)) (lf 3449251)) (node (node (lf 1368215) (lf 12012601352) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 999889283538255884) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527069) (lf 8707854102468317904964) (lf 139104664527069) (lf 139104664527069)) (lf 11543863408)))) (node (node (node (node (lf 1204357) (lf 878307492936286266) (lf 1204357) (lf 1204357)) (node (lf 94905178124558541550665770) (lf 90167939727372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8657838173) (lf 1071964470836232204) (lf 8657838173) (lf 8657838173)) (node (lf 140204578824415) (lf 8781695123058330501190) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3825410057) (lf 1117019164512288870) (lf 3825410057) (lf 3825410057)) (node (lf 1581247) (lf 1071955128611618852) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 107757508788238) (lf 66528037642343) (lf 66528037642343)) (lf 3293453)) (node (node (lf 1315079681179164706) (lf 1117002670025932840) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 15906480325) (lf 107756703039496) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712428351662) (lf 140750642741316) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3162443)) (node (node (lf 130854635823270) (lf 1116998268758130752) (lf 130854635823270) (lf 130854635823270)) (node (lf 8255152219) (lf 1153042459476590600) (lf 8255152219) (lf 8255152219)) (node (lf 141303956185273) (lf 9445804912619148918820) (lf 141303956185273) (lf 141303956185273)) (lf 963877532842246168))) (node (node (node (lf 1006706695) (lf 1026926277485690944) (lf 1006706695) (lf 1006706695)) (node (lf 68723570860061) (lf 127550328561676) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1153042459476590604) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 8781713149551467921500) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8043618172539944263818) (lf 7896161310237346398232) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1859779) (lf 1071964470836232243) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 127550328799246) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 1135009372222488634) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192783) (lf 14764703752) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 129757136912476) (lf 2023669) (lf 2023669)) (lf 3514795)) (node (node (lf 1482931) (lf 125357748256868) (lf 1482931) (lf 1482931)) (node (lf 53332555767837) (lf 127550328258572) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 1044956066809085994) (lf 17114816699) (lf 17114816699)) (lf 107212853608476))) (node (node (node (lf 1269899) (lf 126457260564582) (lf 1269899) (lf 1269899)) (node (lf 139100905971885) (lf 103366105989134) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 655374) (lf 134705812644037) (lf 134705812644037)) (lf 141304359002361)) (node (node (lf 52228882915343) (lf 1135001674567352348) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023060679) (lf 1044956066809086003) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 120956614574106) (lf 1941613) (lf 1941613)) (lf 3375413)) (node (node (lf 89464347826474012186542088) (lf 139649520484464) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 51132995625029) (lf 103358119886856) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131109) (lf 7305793443383040573466) (lf 8121131109) (lf 8121131109)) (lf 3375473)) (node (node (lf 93696104730989123072213014) (lf 9298276029010826690656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 17180917772) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768237) (lf 891820483728162884) (lf 141304224768237) (lf 141304224768237)) (lf 107213658914856))) (node (node (node (lf 14161240211) (lf 1026943873429831776) (lf 14161240211) (lf 14161240211)) (node (lf 4228243487) (lf 974928) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 891802890870751246) (lf 131407277777123) (lf 131407277777123)) (lf 3195139)) (node (node (lf 15101075615) (lf 9150611967044938924060) (lf 15101075615) (lf 15101075615)) (node (lf 12175328519692063621130) (lf 2818670600) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413527748780) (lf 15570108458) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408193)) (node (node (lf 12684992677) (lf 109963645943866) (lf 12684992677) (lf 12684992677)) (node (lf 1108007568553951430) (lf 1062957271447273480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 7305793448880598712356) (lf 16443547861) (lf 16443547861)) (lf 3391869)) (node (node (lf 3825639449) (lf 98417296834568) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 107756703268876) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345131228) (lf 8707863109667572662340) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 139651064365182)))) (node (node (node (node (lf 1204359) (lf 1008913531397734458) (lf 1204359) (lf 1204359)) (node (lf 138001528610971) (lf 16576233484) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101321437) (lf 999907975236206604) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099734106302) (lf 1044956066809086032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738740763) (lf 138547794247792) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559293) (lf 127555362160682) (lf 17248559293) (lf 17248559293)) (node (lf 62129454227497) (lf 1062957271447273486) (lf 62129454227497) (lf 62129454227497)) (lf 3244303)) (node (node (lf 125906229436579) (lf 9150611973642008690728) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 122052099031048) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202601) (lf 127556637229126) (lf 70926084202601) (lf 70926084202601)) (lf 3211601)) (node (node (lf 1433769) (lf 9372062987713613070400) (lf 1433769) (lf 1433769)) (node (lf 14832853203) (lf 1153043558988234760) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 107757508788266) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 94568470110236))) (node (node (node (lf 4764852231) (lf 107215269527616) (lf 4764852231) (lf 4764852231)) (node (lf 68723570810909) (lf 129749620252684) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 1153043558988234764) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889590881) (lf 8781695136252470034526) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 33537051025421) (lf 9150548914451132366872) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377215173) (lf 1153029268759904324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020815994978472) (lf 1062970465587003406) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3326245)) (node (node (lf 6912598055) (lf 1135012670757371968) (lf 6912598055) (lf 6912598055)) (node (lf 1513271053890756686) (lf 15972810760) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007219) (lf 129757271130206) (lf 2007219) (lf 2007219)) (lf 3359079)) (node (node (lf 1482805) (lf 136352864600176) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 10334978060) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 1071978764487606314) (lf 2072701) (lf 2072701)) (lf 837756401438113822))) (node (node (node (lf 147336437276682) (lf 136352864755832) (lf 147336437276682) (lf 147336437276682)) (node (lf 9298023808194401697964) (lf 127555362160654) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 15838576654) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969537)) (node (node (lf 10671579287) (lf 900825489059872796) (lf 10671579287) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 1062970466325332060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639371844329750628) (lf 107763145932836) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359031)) (node (node (lf 15637749927) (lf 1117002670428586030) (lf 15637749927) (lf 15637749927)) (node (lf 134705007206597) (lf 120952453414920) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 8191246166121964421146) (lf 8389566549) (lf 8389566549)) (lf 3359091)) (node (node (lf 1515671) (lf 1117018059967430756) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 84667764260876) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180221) (lf 8707755023276515573828) (lf 139105067180221) (lf 139105067180221)) (lf 102266125246522))) (node (node (node (lf 1677910023) (lf 1117015865977405536) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 15839158380) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 1153011673150554126) (lf 128108608413863) (lf 128108608413863)) (lf 3326211)) (node (node (lf 1843357) (lf 1134992876326748188) (lf 1843357) (lf 1843357)) (node (lf 1925325) (lf 5368807432) (lf 1925325) (lf 1925325)) (node (lf 69826572574767) (lf 12617121852) (lf 69826572574767) (lf 69826572574767)) (lf 3547567)) (node (node (lf 129754989961380) (lf 1144016568390123578) (lf 129754989961380) (lf 129754989961380)) (node (lf 6510272597) (lf 999907975236206600) (lf 6510272597) (lf 6510272597)) (node (lf 1040503) (lf 8707745998485074772004) (lf 1040503) (lf 1040503)) (lf 3383707)) (node (node (lf 8120705081) (lf 7986610184) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 122052099260428) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9335178535360133824700) (lf 9445777908613570691140) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 837768496066019380))))) (node (node (node (node (node (lf 286727) (lf 1008913530995081268) (lf 286727) (lf 286727)) (node (lf 12416622745) (lf 140749501890568) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 891816085010481164) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634747966) (lf 8560280150977884684358) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14429659287) (lf 125357412712548) (lf 14429659287) (lf 14429659287)) (node (lf 17114325167) (lf 882803943590625306) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 127550328487950) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211529)) (node (node (lf 1008911880251736216) (lf 9150593953745941037086) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1695883) (lf 130849265778696) (lf 1695883) (lf 1695883)) (node (lf 140203773452495) (lf 140750105870396) (lf 140203773452495) (lf 140203773452495)) (lf 3293509)) (node (node (lf 61026049810447) (lf 1117002671636545600) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120885273) (lf 127550328799240) (lf 8120885273) (lf 8120885273)) (node (lf 2023655) (lf 990882084149657636) (lf 2023655) (lf 2023655)) (lf 3277185))) (node (node (node (lf 1597579) (lf 1144021520219095098) (lf 1597579) (lf 1597579)) (node (lf 1126004372998078618) (lf 135802839924748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 127550328799244) (lf 7181475939) (lf 7181475939)) (node (lf 70927023841401) (lf 1153052355081388112) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 85232590957988797898440714) (lf 1144050654123114616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 565315) (lf 135802840023108) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 999907975236206606) (lf 136904835915977) (lf 136904835915977)) (lf 3195163)) (node (node (lf 125905424130181) (lf 864790096044884020) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302181903) (lf 10334978056) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186193) (lf 14898937936) (lf 70926084186193) (lf 70926084186193)) (lf 3195229)) (node (node (lf 1581225) (lf 1008923977697722454) (lf 1581225) (lf 1581225)) (node (lf 14967070875) (lf 2818686988) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 990900775847247914) (lf 8523833403) (lf 8523833403)) (lf 878307490923020316))) (node (node (node (lf 145137145552902) (lf 1144021520621748288) (lf 145137145552902) (lf 145137145552902)) (node (lf 139101174472891) (lf 140746079264780) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425509) (lf 1153052355081388044) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926621089889) (lf 8781713156148537688168) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1279072875734867980) (lf 8486258964412544385052) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8412670170696942895236) (lf 990900775847247923) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459499) (lf 1153043558988234766) (lf 7181459499) (lf 7181459499)) (lf 3162411)) (node (node (lf 1384489) (lf 136352865026168) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 84667764260872) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 140753058660456) (lf 2056403) (lf 2056403)) (lf 3195245)) (node (node (lf 11363716797751741530148) (lf 9150593983432754987092) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103322218715) (lf 13288128524) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889361469) (lf 7305793462074738245692) (lf 70926889361469) (lf 70926889361469)) (lf 878307491728326696))) (node (node (node (lf 9961593105864873598986) (lf 1008922877850550356) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362592315) (lf 1466410) (lf 4362592315) (lf 4362592315)) (node (lf 9003056068993060733092) (lf 891797393312530446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141303956119745)) (node (node (lf 999903581552459926) (lf 1117002669220626460) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490503876) (lf 1071984262649856104) (lf 13490503876) (lf 13490503876)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605)) (lf 3391803)) (node (node (lf 1044936279962468516) (lf 1008916279774150708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1098999269653364932) (lf 891816085010481160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980582645) (lf 8560280126788628873242) (lf 16980582645) (lf 16980582645)) (lf 3375481)) (node (node (lf 1564839) (lf 9372081032898448162936) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 846766893925957644) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653533) (lf 1153029265336959044) (lf 141304224653533) (lf 141304224653533)) (lf 13423370412)))) (node (node (node (node (lf 9518817198302440800262) (lf 1135014320561684532) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 16711622809) (lf 1466380) (lf 16711622809) (lf 16711622809)) (node (lf 8657838175) (lf 990899676335603724) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887647) (lf 8707863110767084290118) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 1135032463510175844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664705601592) (lf 990890335318802468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243941) (lf 1044938474622779406) (lf 62129454243941) (lf 62129454243941)) (lf 3195149)) (node (node (lf 1017911383462019235) (lf 1026930677478359080) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925259) (lf 90162369511432) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 127556503011396) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3227975)) (node (node (lf 11142328850567594819598) (lf 9150593972437638709312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967193) (lf 1044956066809085960) (lf 8120967193) (lf 8120967193)) (node (lf 113643749955258445950943288) (lf 8781650068370359042084) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878307490654584856))) (node (node (node (lf 7158066364012550996100) (lf 963877535526600768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 68723839311931) (lf 120952453488652) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772475619) (lf 1044956066809085964) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808625) (lf 9445732885811436437596) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 120409073901723) (lf 1008916277895102488) (lf 120409073901723) (lf 120409073901723)) (node (lf 1614019) (lf 999906881429028932) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 1153030364848504846) (lf 136904835899561) (lf 136904835899561)) (lf 3490077)) (node (node (lf 8412526040113757855906) (lf 864793394579767354) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14966972615) (lf 13153894408) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 17180917840) (lf 974965) (lf 974965)) (lf 3162463)) (node (node (lf 483379) (lf 123158725001312) (lf 483379) (lf 483379)) (node (lf 53332555817045) (lf 5368823820) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 130849266335786) (lf 16980598971) (lf 16980598971)) (lf 963877533110681628))) (node (node (node (lf 122891) (lf 125357748478052) (lf 122891) (lf 122891)) (node (lf 139100906021021) (lf 98416625664014) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081112293) (lf 12616957966) (lf 134706081112293) (lf 134706081112293)) (lf 116061638510497148659695712)) (node (node (lf 14832607389) (lf 837764099160358940) (lf 14832607389) (lf 14832607389)) (node (lf 12027736546106338197510) (lf 1153057307581481030) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 103364428267546) (lf 16846266603) (lf 16846266603)) (lf 3359023)) (node (node (lf 57728185999397) (lf 1144037462198173792) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134419) (lf 999889283538255880) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7231862351899992031258) (lf 1728691) (lf 1728691)) (lf 3285391)) (node (node (lf 1098981675520925874) (lf 1117015860944175200) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218701) (lf 15570108428) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658288700) (lf 9445615774628938547260) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1026913083346157608))) (node (node (node (lf 5570256915) (lf 1008923977362178134) (lf 5570256915) (lf 5570256915)) (node (lf 4228341807) (lf 13289021510) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 90162772344846) (lf 61029942616135) (lf 61029942616135)) (lf 1157564758855778496)) (node (node (lf 15100797081) (lf 9298167905236374257692) (lf 15100797081) (lf 15100797081)) (node (lf 745551) (lf 98312) (lf 745551) (lf 745551)) (node (lf 1067481769849749676) (lf 13288128554) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309885)) (node (node (lf 10994736881380318601226) (lf 8265006138411358617658) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 122609976631495) (lf 107757508788232) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 990882084149346340) (lf 16980549861) (lf 16980549861)) (lf 3539321)) (node (node (lf 9076653869361316282518) (lf 16576004104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 1071946878649925644) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 8781641078763290329156) (lf 139104664527037) (lf 139104664527037)) (lf 13087637616)))) (node (node (node (node (lf 1335429) (lf 109963646165050) (lf 1335429) (lf 1335429)) (node (lf 94905178124558541550665754) (lf 3422896140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313297) (lf 1153029265336860684) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824383) (lf 9445777909713082318918) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12349284502) (lf 1135033563021803622) (lf 12349284502) (lf 12349284502)) (node (lf 12953559225) (lf 1153019921904435236) (lf 12953559225) (lf 12953559225)) (node (lf 62129454243881) (lf 990899676335603726) (lf 62129454243881) (lf 62129454243881)) (lf 3326221)) (node (node (lf 1315106069458231330) (lf 1008898683024703528) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15906611405) (lf 108856348885000) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 13288210502) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3195211)) (node (node (lf 12953444525) (lf 1135012667536048192) (lf 12953444525) (lf 12953444525)) (node (lf 6241869851) (lf 1044957166320730120) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284712) (lf 1044938474622779434) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1008913529116033048))) (node (node (node (lf 1543577607) (lf 1026927930309902400) (lf 1543577607) (lf 1543577607)) (node (lf 35738221977629) (lf 127555362160652) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162520101) (lf 1044957166320730124) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023743041) (lf 9445795936206219739228) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8043618171440365453450) (lf 8265096191712208519192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 1071964475467087940) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 140746078945294) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 109964049088576) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1513271053890756686) (lf 14898937864) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056437) (lf 130856648556636) (lf 2056437) (lf 2056437)) (lf 3375461)) (node (node (lf 1532083) (lf 1117018065336205412) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 129749619949580) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 1062970465587003434) (lf 16846250171) (lf 16846250171)) (lf 1116999920441557020))) (node (node (node (lf 147336437276682) (lf 13422911600) (lf 147336437276682) (lf 147336437276682)) (node (lf 139100905971869) (lf 12013142030) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705812644005) (lf 14764703758) (lf 134705812644005) (lf 134705812644005)) (lf 141304359002337)) (node (node (lf 52231030431771) (lf 900818891990007836) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023109831) (lf 1044956071842349148) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712165) (lf 127553684439066) (lf 62129722712165) (lf 62129722712165)) (lf 3391797)) (node (node (lf 10920940896786378440712) (lf 1144050656337707128) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6241820741) (lf 107756703268872) (lf 6241820741) (lf 6241820741)) (node (lf 8121131093) (lf 882790194729222170) (lf 8121131093) (lf 8121131093)) (lf 3457393)) (node (node (lf 1515699) (lf 9372063005305799114848) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 84665214124044) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768221) (lf 8117459212916736180292) (lf 141304224768221) (lf 141304224768221)) (lf 1116999921246863400))) (node (node (node (lf 945853788618670227) (lf 123154631360608) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8523341871) (lf 2023504) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 90165322481678) (lf 128108608643271) (lf 128108608643271)) (lf 3252619)) (node (node (lf 1286297) (lf 1035913683719208988) (lf 1286297) (lf 1286297)) (node (lf 1695949) (lf 103358119641096) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 15838576682) (lf 1957999) (lf 1957999)) (lf 3440961)) (node (node (lf 15906218149) (lf 9298167921729048674362) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951382) (lf 1071964470836232200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 882795692287361060) (lf 16443547829) (lf 16443547829)) (lf 3416479)) (node (node (lf 8120639541) (lf 12012830728) (lf 8120639541) (lf 8120639541)) (node (lf 140202699579551) (lf 108856349114380) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131196) (lf 8781650085962545086532) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 109964250431534)))) (node (node (node (node (lf 1335431) (lf 1026922978950807610) (lf 1335431) (lf 1335431)) (node (lf 855787295844221082) (lf 103358119960588) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248821471) (lf 1044943972181000204) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 1153042459476590672) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738707987) (lf 138551552344176) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581241) (lf 130853897093162) (lf 1581241) (lf 1581241)) (node (lf 66527500738601) (lf 1071964470836232206) (lf 66527500738601) (lf 66527500738601)) (lf 3260687)) (node (node (lf 99517413531813) (lf 1035920280788975656) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449747535) (lf 127550328258568) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 129755660517446) (lf 62129856913489) (lf 62129856913489)) (lf 3244369)) (node (node (lf 1581231) (lf 9372081002112122585152) (lf 1581231) (lf 1581231)) (node (lf 16846135515) (lf 1071984262045827080) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315186360) (lf 990899676335603754) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 107213927710748))) (node (node (node (lf 13355901063) (lf 1116998270033264704) (lf 13355901063) (lf 13355901063)) (node (lf 11658900736126696767516) (lf 129750358917132) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 59930162274341) (lf 1071984262045827084) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590849) (lf 9445777922907221852254) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 51129237069837) (lf 9150593950447406153752) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377182341) (lf 108857020432435) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 1071977664975962126) (lf 1925227) (lf 1925227)) (lf 3375401)) (node (node (lf 15503532199) (lf 116561655726164) (lf 15503532199) (lf 15503532199)) (node (lf 1513271053890756686) (lf 17180917768) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056439) (lf 130856782774366) (lf 2056439) (lf 2056439)) (lf 3408231)) (node (node (lf 33538930286629) (lf 138551887888496) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839492374438441861148) (lf 11006148620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607277) (lf 1153043558988234794) (lf 70926889607277) (lf 70926889607277)) (lf 878307491057238046))) (node (node (node (lf 25840603750407) (lf 136352865214584) (lf 25840603750407) (lf 25840603750407)) (node (lf 9298023808194401697948) (lf 129754385448974) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 15972810766) (lf 130307497435301) (lf 130307497435301)) (lf 141304358772929)) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 1153042462899437660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441600868458) (lf 108862657576996) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408183)) (node (node (lf 12416524453) (lf 9150593962542034059310) (lf 12416524453) (lf 12416524453)) (node (lf 1098999269653364932) (lf 127550328487944) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 8560181047596826542106) (lf 8389566517) (lf 8389566517)) (lf 3391859)) (node (node (lf 2023609) (lf 1117019159479058534) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 999883785980035084) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067049149) (lf 9445624786226239815748) (lf 139105067049149) (lf 139105067049149)) (lf 107214867365946))) (node (node (node (lf 5838675991) (lf 1135030264486920288) (lf 5838675991) (lf 5838675991)) (node (lf 12819325103) (lf 15972810803) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 107756703268878) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 15101075613) (lf 1144000075715706908) (lf 15101075613) (lf 15101075613)) (node (lf 1679499) (lf 120952453169160) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567834702) (lf 120958896275516) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3178821)) (node (node (lf 1433647) (lf 963880284305670208) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 1044943972181000200) (lf 8120885333) (lf 8120885333)) (node (lf 974951) (lf 8781532974780047196196) (lf 974951) (lf 974951)) (lf 3408255)) (node (node (lf 3825541145) (lf 120958292295688) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 127550328487948) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872510601273245884) (lf 8781713136357328388164) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 878304193998700596))))) (node (node (node (node (node (lf 548871) (lf 1026919680415924276) (lf 548871) (lf 548871)) (node (lf 16711622837) (lf 3422666764) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 1044938474622779404) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711704186634616894) (lf 8707854103567829532742) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429642899) (lf 1117018061242564708) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 98417296883748) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 882808885621522446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227913)) (node (node (lf 2885984291) (lf 9150422822457658785832) (lf 2885984291) (lf 2885984291)) (node (lf 1794243) (lf 140746078388232) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 13153992772) (lf 140203773452463) (lf 140203773452463)) (lf 3342661)) (node (node (lf 61026049777679) (lf 1144024269400817728) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967253) (lf 130849266335752) (lf 8120967253) (lf 8120967253)) (node (lf 2023639) (lf 1071946878650286116) (lf 2023639) (lf 2023639)) (lf 3309953))) (node (node (node (lf 1335443) (lf 109964048818240) (lf 1335443) (lf 1335443)) (node (lf 1548349) (lf 108856349188108) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 130849266335756) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841393) (lf 8560289170271767347292) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 85232590957989897410068490) (lf 1144050657881211000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 581699) (lf 990899676335603763) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 1044943972181000206) (lf 136904835915945) (lf 136904835915945)) (lf 3277083)) (node (node (lf 125906229502117) (lf 109963243782196) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 11006148616) (lf 7449862223) (lf 7449862223)) (node (lf 70926084153425) (lf 15570108496) (lf 70926084153425) (lf 70926084153425)) (lf 3277149)) (node (node (lf 105564794618024) (lf 1117010368754810966) (lf 105564794618024) (lf 105564794618024)) (node (lf 14698569883) (lf 103358119657484) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 999907975236206634) (lf 17114833147) (lf 17114833147)) (lf 109961632899100))) (node (node (node (lf 145138219294726) (lf 116561655914580) (lf 145138219294726) (lf 145138219294726)) (node (lf 103916399665325) (lf 140754065293324) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681093) (lf 10334978062) (lf 130307497681093) (lf 130307497681093)) (lf 70926621089857)) (node (node (lf 12684861595) (lf 756690506821730332) (lf 12684861595) (lf 12684861595)) (node (lf 8412670172895966150788) (lf 990900777659367494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255266859) (lf 1071984262045827086) (lf 8255266859) (lf 8255266859)) (lf 3195179)) (node (node (lf 22542605918217) (lf 123156845953120) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 990876586591076360) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 130857722298476) (lf 2056371) (lf 2056371)) (lf 3244397)) (node (node (lf 103916265447589) (lf 1144030862041284692) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890928845) (lf 655372) (lf 123709890928845) (lf 123709890928845)) (node (lf 68727329366109) (lf 8117450201319434911804) (lf 68727329366109) (lf 68727329366109)) (lf 109962438205480))) (node (node (node (lf 81605370723245044522893318) (lf 1026937272601968724) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362592303) (lf 12617932860) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 990876586591076366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1157564759124410592)) (node (node (lf 1302685) (lf 8412724189696705167388) (lf 1302685) (lf 1302685)) (node (lf 127556839325892) (lf 1112519965414375528) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127590573) (lf 130852890460196) (lf 139104127590573) (lf 139104127590573)) (lf 3506491)) (node (node (lf 32438747488291) (lf 9298167918430513791028) (lf 32438747488291) (lf 32438747488291)) (node (lf 134155184283844) (lf 990895278289027080) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114405) (lf 9445777885523826507802) (lf 16712114405) (lf 16712114405)) (lf 3408249)) (node (node (lf 1564823) (lf 127555362283624) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 891802890870751244) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653501) (lf 8191345268403510935620) (lf 141304224653501) (lf 141304224653501)) (lf 125355869429860)))) (node (node (node (node (lf 1106053) (lf 1144021519816441908) (lf 1106053) (lf 1106053)) (node (lf 1531963) (lf 98416625664012) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 999906875724562444) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 8781650087062056714310) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 1144039659006836836) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 999897534573559844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755045) (lf 1153024867290284046) (lf 66527500755045) (lf 66527500755045)) (lf 3244301)) (node (node (lf 1351717) (lf 1035937876733116456) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226382986) (lf 2818686984) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1076488969238724782) (lf 129755526299716) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3293511)) (node (node (lf 16040452263) (lf 9298167925027583557696) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1062970465587003400) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 9445732855025110859812) (lf 141303956283625) (lf 141303956283625)) (lf 109964250251288))) (node (node (node (lf 13221798021) (lf 1008911878976176192) (lf 13221798021) (lf 13221798021)) (node (lf 33539064504349) (lf 120954265763852) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504007331) (lf 1062970465587003404) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 8781695135152958406748) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6862900449933387776138) (lf 109961364242456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630403) (lf 1112511166905303108) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 120952453726222) (lf 136904835670185) (lf 136904835670185)) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 109963646435386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040714439) (lf 13288128520) (lf 16040714439) (lf 16040714439)) (node (lf 1007733) (lf 122060555403356) (lf 1007733) (lf 1007733)) (lf 3211615)) (node (node (lf 417827) (lf 1117015866312949856) (lf 417827) (lf 417827)) (node (lf 68725987057755) (lf 120952453185548) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816747) (lf 140746078945322) (lf 17114816747) (lf 17114816747)) (lf 1008913529384468508))) (node (node (node (lf 221195) (lf 125357748936804) (lf 221195) (lf 221195)) (node (lf 139101174472885) (lf 98417296834574) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132933) (lf 13153894414) (lf 130307766132933) (lf 130307766132933)) (lf 116061638510497148122693696)) (node (node (lf 120958896808090) (lf 864785696924631068) (lf 120958896808090) (lf 120958896808090)) (node (lf 12027736550504384708614) (lf 140746078945331) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943843) (lf 107762474844186) (lf 16040943843) (lf 16040943843)) (lf 3440943)) (node (node (lf 57727112224777) (lf 136350985551984) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 1071946878649925640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 7231970438291049119770) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3309935)) (node (node (lf 1098979476296319140) (lf 1135030259722092640) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218653) (lf 15838576652) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 8117459208518689669180) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1026927928699289640))) (node (node (node (lf 10403111059) (lf 117660831318102) (lf 10403111059) (lf 10403111059)) (node (lf 4228341791) (lf 655411) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 846766893925957646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157563659344150720)) (node (node (lf 1581215) (lf 9371954881531346681884) (lf 1581215) (lf 1581215)) (node (lf 876623) (lf 84664140267528) (lf 876623) (lf 876623)) (node (lf 1135037413930401964) (lf 655402) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3350935)) (node (node (lf 10994736881380117200906) (lf 864793390553235514) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 990899676335603720) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 999889283538305060) (lf 16980549845) (lf 16980549845)) (lf 3187075)) (node (node (lf 4362543157) (lf 1466376) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862863) (lf 1153011673150554124) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664395965) (lf 9445723865418042146884) (lf 139104664395965) (lf 139104664395965)) (lf 136352529481848)))) (node (node (node (node (lf 1597573) (lf 109964250529850) (lf 1597573) (lf 1597573)) (node (lf 105016045559963) (lf 12012830732) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838161) (lf 108857020432396) (lf 8657838161) (lf 8657838161)) (node (lf 140203773386943) (lf 8781713137456840015942) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 136348770959472) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 107764152565802) (lf 1581245) (lf 1581245)) (node (lf 66527500754985) (lf 999906875724562446) (lf 66527500754985) (lf 66527500754985)) (lf 3162383)) (node (node (lf 1315106070263537698) (lf 8486529186987256873000) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1695823) (lf 5368823816) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 120959567364166) (lf 70926084202605) (lf 70926084202605)) (lf 3342667)) (node (node (lf 1433773) (lf 1144019866925006912) (lf 1433773) (lf 1433773)) (node (lf 6376087579) (lf 1062971565098647560) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 1153024867290284074) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1026904287253135384))) (node (node (node (lf 2617319431) (lf 105562445316160) (lf 2617319431) (lf 2617319431)) (node (lf 68723839311925) (lf 127551335628812) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971973) (lf 1062971565098647564) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023611969) (lf 9445804943405474496604) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043618172539877081226) (lf 9150539907251877609496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 178126521409602) (lf 1071964471440556100) (lf 178126521409602) (lf 178126521409602)) (node (lf 9150634525732254580904) (lf 999920069864292366) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227941)) (node (node (lf 3154452519) (lf 1008911881190768704) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 15570108424) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 140752253354076) (lf 2007267) (lf 2007267)) (lf 3391845)) (node (node (lf 1466531) (lf 126457259884646) (lf 1466531) (lf 1466531)) (node (lf 68725718556701) (lf 130849265795084) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 1071977664975962154) (lf 16846119099) (lf 16846119099)) (lf 1135014318951071772))) (node (node (node (lf 17985282058) (lf 13422690371) (lf 17985282058) (lf 17985282058)) (node (lf 139100905906333) (lf 120958292295694) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108474179749) (lf 14898937870) (lf 128108474179749) (lf 128108474179749)) (lf 141304359002305)) (node (node (lf 52228882882575) (lf 8264952078723155656732) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023044231) (lf 1044956067815817308) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930661) (lf 140747824168986) (lf 68727060930661) (lf 68727060930661)) (lf 3424565)) (node (node (lf 11342766245) (lf 900825490267832366) (lf 11342766245) (lf 11342766245)) (node (lf 64327672045637) (lf 108856349114376) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131061) (lf 8117450182627737239578) (lf 8121131061) (lf 8121131061)) (lf 3482023)) (node (node (lf 1564857) (lf 1035953266137808996) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 882790193923571724) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768189) (lf 8191246189211708604484) (lf 141304224768189) (lf 141304224768189)) (lf 1135014319756378152))) (node (node (node (lf 1677910035) (lf 123158389456992) (lf 1677910035) (lf 1677910035)) (node (lf 12953575611) (lf 14765416540) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 990882084149297166) (lf 131407277777095) (lf 131407277777095)) (lf 3293443)) (node (node (lf 15100780697) (lf 9150620974244193681436) (lf 15100780697) (lf 15100780697)) (node (lf 1679555) (lf 107756703023112) (lf 1679555) (lf 1679555)) (node (lf 69826572574823) (lf 107764756545596) (lf 69826572574823) (lf 69826572574823)) (lf 3473729)) (node (node (lf 15906349229) (lf 1035930176393625658) (lf 15906349229) (lf 15906349229)) (node (lf 1108003719927611542) (lf 1153029265336860680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 8117450188125295378468) (lf 16443416757) (lf 16443416757)) (lf 3539325)) (node (node (lf 4362543145) (lf 103366105989128) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 5369053196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345000124) (lf 8707908145663846449220) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1026916381881040942)))) (node (node (node (node (lf 1597575) (lf 102263910432826) (lf 1597575) (lf 1597575)) (node (lf 1126004373065261234) (lf 103362079457292) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821469) (lf 1153030364848504844) (lf 17248821469) (lf 17248821469)) (node (lf 9445881518900173848766) (lf 1044957166320730192) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85231410240267290920763402) (lf 139651063988336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248559289) (lf 135805658841130) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642281) (lf 1153029265336860686) (lf 66528037642281) (lf 66528037642281)) (lf 3293455)) (node (node (lf 125905692598437) (lf 9150620980841263448104) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465167) (lf 129749619949576) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202577) (lf 130855172161606) (lf 70926084202577) (lf 70926084202577)) (lf 3260753)) (node (node (lf 12953428137) (lf 1008922878186094676) (lf 12953428137) (lf 12953428137)) (node (lf 14832853147) (lf 1153052355081388040) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 999906875724562474) (lf 2056315) (lf 2056315)) (lf 878300893853155356))) (node (node (node (lf 13356032135) (lf 1116999922857476160) (lf 13356032135) (lf 13356032135)) (node (lf 11658900734477227950108) (lf 130849266098188) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 107598678076773038304280612) (lf 1153049056546455564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889525345) (lf 8781713150650979549278) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 51131384569883) (lf 1143997876692451352) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412670172896167502018) (lf 108863664291910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 1153042459476590606) (lf 7449976939) (lf 7449976939)) (lf 3408169)) (node (node (lf 15503515811) (lf 123158725492832) (lf 15503515811) (lf 15503515811)) (node (lf 184725470445649) (lf 846761396367736840) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023635) (lf 140752387571806) (lf 2023635) (lf 2023635)) (lf 3424615)) (node (node (lf 64325524299813) (lf 139651399532656) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492372788973043740) (lf 344076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 1062977062656868394) (lf 68727732019293) (lf 68727732019293)) (lf 1026907585788018718))) (node (node (node (lf 9961448981879698046982) (lf 138551888470140) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9298023808194401632412) (lf 135805658841102) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 17180917774) (lf 134705543946405) (lf 134705543946405)) (lf 141304224751841)) (node (node (lf 14966579355) (lf 864776897878818844) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 1044957166320730163) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 11006509092) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424567)) (node (node (lf 15637749925) (lf 8264979113515059462196) (lf 15637749925) (lf 15637749925)) (node (lf 120960574963908) (lf 129749620178952) (lf 120960574963908) (lf 120960574963908)) (node (lf 7852564565) (lf 990876586591518746) (lf 7852564565) (lf 7852564565)) (lf 3424627)) (node (node (lf 1564851) (lf 1135043453861691504) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1044919782924828684) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 990899676335702084) (lf 141304224719085) (lf 141304224719085)) (lf 105564659540032))) (node (node (node (lf 5838725143) (lf 1144037463741677664) (lf 5838725143) (lf 5838725143)) (node (lf 12819325087) (lf 15973376110) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 108856349114382) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 1581209) (lf 9298275991627431346204) (lf 1581209) (lf 1581209)) (node (lf 1695939) (lf 122052099014664) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 122058407919676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195205)) (node (node (lf 25841409253391) (lf 1008916280579457088) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167513) (lf 1153030364848504840) (lf 5839167513) (lf 5839167513)) (node (lf 974935) (lf 9445615761434799013924) (lf 974935) (lf 974935)) (lf 3441023)) (node (node (lf 8120639529) (lf 127555362160648) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 129749620178956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 9445804930211334963268) (lf 2089087) (lf 2089087)) (lf 878307492533633076))))))
set_option maxRecDepth 524288 in
private def p24287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114e22184530a9d01f618882ad05d20b0a031c03b009a0a9c34286990e160114023806100c60b2c03e82731ea304dc7624675887a19d27a7c46b09693b16023804503fa3b127a6c3310732106c1fc4e9d9d3a05427a5c74709b51a2637786888d2b1a54377872306713d261768f478b920ef2735c1d30a6239ac36e413582c207b2096c135002a04b27a2c39b0a9d1bee78d850a8dc3074c37d86e08d4b1dc43524f438b1e19ba7a0c2e509693cfe2b285f49e7b1a14346c7710d193cee158830e9e730ab401782c29b9b371c2e08dcc9c9f06d47274f3787120efa79ac5b10c393cce2e484dc844306d413f82208e7f1dac39f4f31978e3cbe0608d229e5b0d142a7475d8eba14c2795cb4504222d62794c01d025d3c9e21b86749e4b1c9438d47458e8a1dc438d4f1f86223c7a791c1e701293c7e1568f1f07a53c861ad83591e353c7e1ad83591e393b562c38ed4843f06d410f4eef87323bba78ecf1b061d3b4e2c38ed29e371344267854e9e3300a41874eff883a3bfa78bc61707f93c5630685109e2716b410f4f118566153a375c74d0dd53c3e37786948e4b1dc439243778b0e0dda786c3990c1a10641fe4f0b882e0cfa784c2ef1df53c1e2c3858308013c162c3858307ed152e0f0854b09053c0e17d82f51e0311dc28745918b22153a353c74d0d4d3bfe30683fc8bc7175c2f1854e9df73bec02b40598b92030426e8e5900b13bf60dc81b700593bee72c84dc8e931cc43a484dc9df310446154e2d88ee0b8416e4e1d882e37ba206c40d1c32102c2088e2c9c33103470e84051c41103620684170826386277bc1391c8d0ffe3988748858b00bc16243fb87fe0c041fd4ef586060c2c1fc4ea9810e0dd2450c58305023aa230ec5830c3921062d0857b0c4e13ec3024205836608140e6483d908220f44508641112d3bce08386b69de3011434bc6970ede1a0a777c41b07b13bb601980570d1a1dc434280448e2f1c5c1794eeb854a0cdc15b8ee98dfe1c6a773c057066e3b9634a86ef0e4516662c0859886cf16041b34ee380ae1a3c02386878ec61a1a770c7710e89229631a88a49cdf160473748a58c8e2292756cead03853b7e1068e6e842b06b404c82149dbb06b410a47798ef61de276dc5810416165a76cc39701a6028240fc64b103d3b5e76680568dff1dc437f4ecf8d461a2a02ac2a51d9e01521b3c4af06cd3b560448ed3868a0dda768c2a500ae3b3e15b8ecd8d2a1bbc38347778e1a1d8c34d472d8e5a1dbc38c46f98df21bec3bb46d78ed61b5a371c77b0dc53b2e09182589d9302f466746d5827a121233ec67d0daa070a763c4410a9d3a9e2c0820b1d4d21d62c084ad0b2d20de2c08ea6905f0a1428743f587ea21d444b8649106d0fd61fa8ec70c8a20ba763c6470c9221d2762c1511ccf074c73386bc9d8703046804ebd85023af20e1c1ab03853b062c185a70c313afe0d9824f040215c40e6489b893e2152420c8410c7a18e441b48419136191c42046c38eae1b0a75ec053036a16cc1124ebb8dea1da63b587689d7315b42fb41d18366074275bc5a70be93ad60d98201039933f6755876681cb0a1c0724ccd999a02f467e4eb38ae217da33fc67f0df10396029808901c91d063ab87409d6316042b38eaf03b2165a3adc5810ad6081c2cb46818d021d6c2984eaf88521212756c6f31d571dd436a4ea98b66187236dc6810db6074a360c76b0d811cee3bd873a9d4f15942cb47558eae1d52752c54703d93a8e2d3854e85171bc41454ea18b060a1430e861f0a8e063c0f648798b4e17cc0bb85f687eb20f4325887881cb0fd40724e51836a394274fc1b50b0616cc2a741cb8366072a0e7c1b3039d084e0d682129ca316cc7284e9d8e761dec35e4e9b8982137274cc5a70c353a5e0428094828704240a14e95868a0d8a2fec39f016117e62fe85350bf13a4e0da85ad04453a462c08567116d08760da821c9d1f15bc2fd4e8d84ce0a440e98e670de13a2e2c2813f085e120a234c5350a8a0d82231c4630a6e11a2744c35518a93a1e4c889d10c8e27524efc1d703ca05924c9c99313be18ac4f047478e8e1c063b187008b3b08242ce48bd831a074c367876b0dbd0b7615782dc8a7316041b3c20b0b390d7e1af853906cd22ee29a854506b91b463ab86d0916f082c2cd48b5916a22dc45d837b117922e6106859c916b22cc45c837d116922ce1c0838711653a160a0842909053a0e2b3859482d701440b546c58ede1b12740c2a5086e0ae233ac0570d1e19d438082b89cff1a44393c74d0e4d39f6152843d05711b260a780468cf319e43644e7b854a0ae408b8e798e0a1ae639886b89cef0e842a74e75899213b2363c7710d8d396e72d86c69ce70e9418746b78d6e015e02580569ce300e40234e6f8aca1662736c04d00c539ae3ba875c8e131dbc3844e6983a61b4c733c77b0db53996362876f0d15398e01d80629cab0a1c2d38e549cc3014403182ef02d5397e3458e5d8ede1a5a351c76f0d45396e3b886989cb31d2439886928d6f045434787630d6d395e1d8855b0b9939562c183f10caa1872729c3310a25394614082249c9f0a042d982209c9b160c28389dd8282122248fce4d13ba126c48f4e4d891a12444904e4b891a26ea254c13d0905058e09e84a905a612120adc16302b607b2724c1ef04520a32723c42308dd) (q (ReplayFast.packedGroup 6 0x1c8a3a5c7191cba3bda35dc523098210e426d90390d761d2a821c5231fd21dd4344c6890e4540ae81582cca083053c35b503f8bca0f4a03ec45d00f940f63ab80b699130c7c644503b8d261a2c35c8709059a12542468114a073041c08a5033863240c47ee9032a06f1c3438e50359dca016a819c0390d0a1c2c16684951ce1396626d8e5900ad40c63ba902f9dca015a816c39505e5322618c8c88a05712447385019855e4062814c6ff056d409e2648510a03b15d480e502585721c1438386b90d12045400280469cf339e408a426d84da22f2811c3a30742401a810c4c10db9407e01d832500c1407609381caa03713041795019865e3c7280bc4c102d53fb605a8fed016140560fa8578a0270614731501187b20f542b785a90a9d403e2d982810c3540360688ef6a0170d141b0500987520e9c803c44708b2153a802c1851eca396c731500388ae04c2800c3270db93ffe18780b50b6a087a7c2cf850d093ff608d802c9ff7130c0b54feb86263faa78bc3231e2d3fe67ed830e9d3b04e474e87629fef00740984fe7855e3f9a7fac0d100c13fce01f81ec9fe309fc10f4e5f9cbe01827f7c4c91ce7014c7394fed84fe1d5a7f5c45d1f613fa60a78e709d9b3b3402d48b3865e22ca730c1071cc13f9e2648f529f8715ac7e14fe58652034c0324fe3883e0f627f0c43b1fbf015c766cecd05713f7634680569fb713347ecc4cb0a9d3f5e095812f08b607327eac2cd02fa11ac2874fd386d60b2a7b2c4c3020e3d927e8c43305713f3e1568313061d3f36757850e9f9705140234fbf86263efa7e4c4c91dfd3ebe1948fae9f8b3f142a74fc782163f1623a84309f87081c2cc4fc1804e04ba7dfc45d1e713ef610381cc9f770b343bb8e629f73001435b4f59829e3e2c7ac80469f6f0e9c2a74fb5862a13a47d9c5eb1e7717647a28f3b0a9d3ec6264817509d93cf679e80569f5f034c0304fad8bbe153a7d5c3151f531794274477b8d261a2c33c8e5d0ef53e9e0028e6c9f4b1a2c02d4fa3805e11741634fa188d60b327cfcf931cbf397c02d4f9d850216cc3104ec7889a3b1a7cdc42909053e6621f87390dbd3e5e7238f9585de05aa7c9c32b030a391a7c8c2f5060613b27c7c34506e902361b8808c9f1b3c3c02d4f8b88760ae27c4c45109d93e1e3858f858d1a016a7c1c56f0bed3e0638486829eff0c4c22784ec9ed71dc43068f6a9efb19e40b54f7b8c1a0fda110c5b704411a9e72e80608d3b1a9c34e80609ef3037405a821f0eae151429a8f7786c60f6a7bac57306c93dce083816a9ee311dc16c4e73866239ca7b7c30b0ee13db67ac82b89ed70c2c2854f69817a016a725c10b1c953d9e24d80469ecb06140b54f6388d60da41684f6186aa0ada7afc10900593d761ca80a288bf112c22f854e9eab0e943b84f278c1a19aa78bc46d05991c3e16684ff0e9e1c3a789c03300893c361b587869e0303840f64eff865e3c0277bc03300c13b6619782da9c971114724c4730861391e0198e6c9c5b16cc140821e8ed7034c3b5800300c122ce23b82dc8f0f00ec165478580661a2c72e8e6c8ef739b4002816a8eeb0c6419c4773854a3c9a02ac04b00a919d615286748ee30cc477f476f86623c5a3b5c04f1db11d8e2be8ef68ec30e34459416980a205a20b7c05102dd16362be8e4688e315f4238446f8afa11ba15bc2a5056d05c6028817082db01440b642b9854a0ae22bcc5790b19181e2bd86068c0b15ec30242d1854e0b42053c04f014d027e027809e814b013c05240a3809e028a167c2a7059d0b3615382cc8ebf123c72540a1809e0282032c04d00c907060d581c0838b06ac0e2405f809a017a033c04d00cd0186026806085970a9c165475d84ca392202dc04b00b51d5e0da8f128e670cbc71646ef86623c32298c76b0a61074e3b581d28cf71bbc33d46cb8dde1b2a35dc6ef0d751aa637786a88d431bbc35042f38ee20bca006c77100191ad63b886b48d5b1ccc35647398eae1ce23a6c7750eb91cde3ba87728e631dd439b46e58eea1b92366c77b0d991abe3bd86ae8e2b1cc43c346ed8e621bb2389c74d0f091c363b1870c8dbb1dbc36e46718ede19c2298c75f0a611b7e3b0853085e71c5417946dd8e260bca0e9c6df03a519ce36e81d2801b19cc006467b8cf6003233bc677001919c6338800c9cc70c940268e629dbf160476f484184ea210236ac5850da93aa61a68ea89d33160c74c4875841621d2162c2ad05893ac62508eb09d5f161475745fd80a617f245cc58111713a0e2c08e828b3b16042ce48b78b0222da742c5851d0902ce02980b2815f014c05740b580a602d205bc053016d0b7e15782de85b30abc16c46198b061862112c1b50449088e0da82228c43160c310461b8b06186a058c05301610d3e158834e8b3716042cd45978b02165a2cac5810b290b0615682c08c3f160c30f4075837201d20e6c1b3039912162c2848493bb16144ee44898b0a1222240c585090112a62c284a88907161424144878b0a121a16dc2af05b510c61598430857f0ab415f42c7855a0b1a161c2ad058504360db810c82c7161c0b143738b0e0dca1bac58706e90de62c383788a970ab47aa45418a82152a748c4ad1d213d6e1a883d49eb31bfc3424f5788ea153a7aac02f06220d6c22f82c69ea70cbc1874f45873a3d123a7c7310e9d) (ReplayFast.packedGroup 6 0x1efc07880eb22a5455618682fd034613b28a9c87122a30e343cb514f80a6087411181d70a6a166a8a6c5570381080610085710395452e33082091cdd452611488070ae208a40e88806a28f1e5c1c58866a28b033489851438aca165284cc4fb0c6a169484c511d80a644728a0c2850c3d44fe13e8510a27b3f0c29c8130a277159443c51398046004409981a1026144de029824b1d2544d63bc86048d8b065c3ed416d8d8a1a8c0b6816905e2002405251338836041287ed02f06753b3e1ca8ecf21f944c62f483d8a25f16943034f8580663e14023512d840615d409181cea25710cc76651298ad602827cbc68b1cba1a4c33c8f969d1f0f442348e8e8143081c2cd407b80f60282893c2070ad6072a375c3251fa908fe05d821100b608fc3758690a24b0c3417e817509dd028603c80a105da018208ec30d05fa080c08e817b039615d42b884e8a247179c27751218d82054288fc7790d79447613e821ca237039c3b851198be213ba88bc0071cd9021615782b1010944563298e6ea227184407183fca223104419d414382b211ec0a150dd8bde153a050c06b00f20282868c03521b922c672e88b08cfb0ca486845618ce6158433e4f259e4a0ef2887c56b04094436068808f02093ca60078f28a217007474582dc8ea31b2c3a8510988521202883c31f00660ce43448046a20b1dd43448e709f0300e47388f811e2d440e33c816ea203084405f80a4a1ff01bc06d80b0a1fb02f405050fb88b611242a750bb880e42ea87cc31d063637d2832c2f920c940ae38d87190e3a1bfc384868720560ae287bc31d0a320cea78cc0530752086478c4787864a1e1a87ac31d067143ce264831520fa3cd418750b7a16e3a027eac03b1cba1c247ea8e6ca1e304bc096810b0392153a877c009214d43b620b83368f0f1c2472e803b0f0e01841b48e7e9eb300cc7ac50eb80720b32874cf4507a53d6e34686ff00b60adc05c8f5aa1cf11442754f8d86aa3b42395c3bd1f1a1caa872c56f06c13b3e767805a852b0a540d350e38bce13aa81fc399083240fa1ddc3bb00b509b6136816e9e730b8479c4ff3807a3fca870c76b0d15437e293833e867b105c19e48d98b16268a46bc8d911ba08a446b50dd806e1b6a7a9c2af1ea53bc6019831f1de23bda7b8c32f1ee102160428376848304441204f199e3202d286dc033063e416e82d80449fef003c7fb50d98d8a05a286bc311058d3fc605a8ff1016143561928786a1a70c7c19b50d181a63bda867c5f10bde1182866c3f1050e187a4e4c3750ec1251622f802f058d248e4918945119608a44674945924608ac1178924921f27244898493121d250e0ba90808d4f00cc35380469283250c4a084991289240e06982111205432e18d893388160cda496c1b31266432c49582331195248e4668923046a24b2865c933046208bc4694933836a06cc4998923047623324d3c1b50366269a7a1c5e11e854326864893b125608a449950c9a19224b41188924a19308b411b89228da31b4437b40839eda0112040c083010200b2863cee9066d431618f8e6ca1870c7c0198ef11cd90f5e06685e907ad269e066829b0bd20972458c71906711dae3518e5d06521daa220c4411e8922b6043802c915711f416f405f8066017a1c0c8ab134e22b41c088b0934f0e141c189ae91572694455838d134d430609b8e8ca17f0c7c03250bd9bc2034c64950bb86360cf285cc31f067142de7748338a02b155c80a48f5892e23d24e4c49f092a26e24e2c5850b06142a4e1c033008d270601e82dc916b00cc8414761916a1d844e0838306fe27124e0c9c3071227223b0c38b0ec20e144e0490d921a42dc4d9849d137542de24d849f1369243648889130932243285ac4bf063a1b7273fc0d107f10eee73f83baa1671c6c85650b187220c6c179501b80a2406a857c68f0d1a1c0438d82b7066e0d4420183d687bb00ec16643d787ae0be41ee50ad88220cda2fec0c90bf942ae1d280df07f13b96772833a9ef33de40584f518066391c0308047008a09cc03c8f50a1531c6419b50a7898205ba852c03905953bae20883551dd5428e77482b689e714d42cc44eb89d60bec27950a18282120a84fc1eb090942761d280b2a13716a42d5830ea13309d43025097891e163284ac00f003a04ca849c2ad06220c3a45bc66d0cd6159445b509188723962847c5a70caa17ca846c5a51db9422e2d08604a113095410250878ae20812842c31b066a1cb639683e6a1070c7c19c90451cd9420626484eea0ff169c30e50698d1e1a343808e7d20d20ae283ec39920f70cc4187407d805e01f283cc31d0a3a0ce2729c60d1ca541de01c90759e2e1474839d0370ee941c61438620a0df105428f8334a0db0d3c7ec506b897a16ec277506980721a143858045008e0b340fe8e9ca0cf1b0c36c46bf82a21afc21f5065861613b2398c0c9073e0f5235fc7310d7d418e2bc8ebb0519418620c8f7aa0bf411419b505d86d23dea82dc689066d3dee1988f7a8d4f1a9c34150598b0212ca7ecc4f309da16a47ec5051a0a22caa82bcebf025941562278e74a0a333e467d8c8920a1414e2f2841f07b20c2c274505199f62f04827c057208f1a34823871b066d41361e9904b899a132c1ad904986b2153a823c0390d161a3c3848687008a0e0c165474b863e1d2c19b50458d42))) (q (ReplayFast.packedGroup 6 0xda48524159898205628c0c17d0a0545fe2da8222a2fb11fc16f517b8e361bfc15b871d0d0e1c64384831922f342941bf8882a2ef0c647755175821610c2800c051200145ce25f84dca2e3184c2dc516f8e9a1cf43b14dad897e36b28b6c251026145ae30684190cd945a611b81f49e9710f47a55167836606dc09851659dd630ba7b9c4c11ee53d2e25f8f4a82b3170c26e413582b204d28b1c06f016d45861cf80b29ffb04a47fe4fc180263f028afc395017a0ef28aecb7f081e2dea8adc29704c5456617c830b09dd455e05d8b24867b0c7428f833ca2ab0c7418d8e2aa2a7147428f8e30a2a30a5c1518d04a29f0c6418d8b7aa29b05dc8a5c5f109d5452681783388a5b10ec083852ca28f161416f513982ee3c427fdc1071ff544de18a84e906160f4a7d1c2f51f4544be18c902b807240aa800c39109864002860c15d2181447e18e83191c1144663c483bc9f6f06e40da80b487770d441dd43a987523eda889c71b2175440684a81cd8ae20732772cee500b51a5602b831d0d29434600b802b025543060e3812ca16f15d40e550b384b642660638224a11b161c04481eca0b3161482c5089862a17c40668eeea10f15b4232506f9cae1dd237bc6f70e31418e15c8ee99dd21efa829c1f721813b3e05e8ecea09f0c548294f6b863a41ba1f2c3311ed50166025805883eb07d41f25041872a44027e9c41d2225154631c85509e1b0c94786408d807a02327c4c1751f1103ae24680ea87bb0c941ee4fd184e244ba455c32f11550f5e20f83d69eab037c7aa476389221d8a7a5cf4b0571080612782009dbf197c76f4e4b899e392a754c5871d5121d62b388749f470c0c2774f5f898605ba78ece5706713c4618a91189dbb07340964e8f8986365a73cce6502dd395e77482b89b2f06b40d7816e99fb0e7c06483d8991f0ae47749078911f1a2c02b482f905e142a214c429094612a2445c39908360f52443c31f1dd51c8e29190b6858b115c162467b863e0a9402681b1035e00cc19c867b0e45220e01c804490e30c6487540af818e085c06e80ae90cf037c1d280c70161213621d8ecc841b08342cc48338e36207618f90ac900f135436e47f7865a0c3a3f3c0791d891f361e2830e8f7f0c6c20383368f63041c21d90408f2f0ac4788478985da0cda3c1c5690b290f0e156835907863c723bec31d0a320ce23b4c319209d1bde153839106421b7236bc50f0a060a1c26883f10c391aee0a786ba8cef0c64303c6870e3a42b22e6c039051d0efe1c883be8b970c7c05e805b0b1b1a34859455786263e8a110c14f220d02b605682208a5b39e415c45139fa213b2286c32d06621202281c513060614321f2d14d19fa40521dac2af007e3d7a147c3211fa5094e2818509061d04762ac85a309ae172a075c13b09f21632050c553093a07fc2bc40498fce01240d188330142222c89b881d01d6089c114822b2292201c3d881751f8615c48448e8f228e221a075c1a31066065c3fb826703421f340fb8883009204740758887093e191c14682530dea134c360877c81d70474050888b034620cc0d087cd03ee220c0cb87f70092008c00885651f861654098848b02f6134c129863501d6223a129c267051a365c64786f7030a059e3aa8528823b028444581a31066065c3fb8267110606843e68049061a0c141298807023a221c075888f0a2218d427d8d4a823b07dc24f85570c8e418a075c049061a0c142b28e6f0b2a075c74c850f094a2132050c1a31066065c3fb826703421f340fb888300920c3417e85bb0c8213a4050828d0dea1bc437986d70ed21de439b85511082221c4478fc31d7a201c89c881d0aba05ec2d1825d01f60ed443840a1861a0bf42dd84e9034620cc0d087cd03ee220c0cb87f70092089c1168237103a201c75e8fc3111e221c420911f0ef90126311811d0092207475e888f0fce44dc44581a10346065c3e688330fee220c33481f7026e09ac420877f0f061b0433f828f044e05ec8a7810f09160542024c0491066068c3f340498fce220c08e80eb0c0e0f9437a86c1009205ec08791390342065c3e687f703ee04dc3be8151110e122c8944049823a03ac30383e50de21b8c13286f50dae1da436087971116168c1098edd0de61cdc0d686230342065c3e687f703ee04dc0b38551110e19644388e5710ce15a4024848b0142201c2ae83b480931b0436b8789009205440aa83b50a5a15740e990d1022e01ac35c8676876b17341da87b104a2070c40345518aa2127c2bc47978c46194c44381fb0efa094c4039015093e06843e6477d82f6043c0d081970f9a1fdc24f86e5826e0542303c227045a08a444588070caa194c843887122a2221a1f2c2650c460a3e0d0828d03ee1f32075c623111e181c3c1867f0efa1b9414480eb0f6203ec438866b04ae0f92075c265045603aa08ec623061a0bf4029888309d213b42f38e93103a0474443914b0ca6197c419888f10e209941f287b10456181c3be87830dca19fc075d08d051e02640fc87bf01d61e5a303d099032e1fda1f2c0531d2620742d2826501ea039c3cb87bf03f20f9430387830cfe0a4208ec053061a0bf427485e71d26207427688830c464554419811d0f6203ec07a9152823b09940fd822b051e1bd437886d70ed21b8c8ab8edd0a5e070c2bc8807093e04743e651578132) (q (ReplayFast.packedGroup 6 0x411a8e8c17721c5473e18583daa39b0c746614f4f88663d3a851c4c321451e167688eed063e1e128d9c31f21a646cc03051cb891212ca836d06520d946ce20191b2a393391c4e191c782fa05140d351c58e3243b28c0c46b2301470e7e185990ace04c28e0c27b0a213f5619283311fa946fe0c791be897316142c084b8a37f06440f651bd9cc613e41ee51b9829e40e28dbce6f0b3215a41ed51ad863e1c8a8cec7090d153d062358f40a31702ec10890a70012027a3c2c3891dcd1b463c28056831b099c09b81f7031a1b441484d5f818202ec6af512fa25e1dd2740c5c31d0143060b990c089bf10f426f4335881e0cd28b9c4771ee22704285882f06ea151430e50698b823a026d6c17d0ef528060b981a68ee73e5c02b46758aea0812167c773140219d416780570d1a1c6c6938dad1a89280633a8c5893ff28044ff81ec9e7f3fcc1b882de9d87148c85c4dad8a4a42e25a8cec31a612b9621e843719c52b461c883b8959f10548af4a55849202d233ac67518a60b3c02b868d0e36469c62f4675859e2d441678675052e05cc0af8fdf086604b47e18ae502be015c3458e5d1fbe10cc59882b5034e12ec259817d05ca11dc723832b1a5519d6167867500ae1a3438d8ed114aa3bb45678ca11a592b3e02b868f0e023b5c8c54a55a35a3b5c1aa8b808ceb057c02b868d0e363b447ef84330cea122c16782b514aa04b47e184bb09660b9423b8dad1dda2b446508ace95a33b5c67d8d2b0b862b426d6d069171246945cf4a5580ae1a3438d8ed10cea122c167819722e63bb452a8ca11b5a2b3a52ac2cf032e45cc02b8ed11dae29546d6d17302be3b441a88fdf0866015c24584d309ea36b468a832f08ee3c0c8ce84b30a1e03ec18584d11e7e01528cec32f08ee3c0c259850f0616134479f83daa2e72cf4834ced7166141760608d369ea30d5468b4ad18a2e2b4276bc52511653b1683f85109d03145c8b94b51a33a015c18f88b30d1e3b9c33a8ed10a4a1a1c5a883891e2536b6192906895a3015c34983ff09ba3a6c6d64acf97122b3c5688e2507c2015a572c8b30a4a015c3478687063e3b9c76883891e262cf253ec5810b0619b2459c31f22910f8619580330d161a3c72e868700c239b482e8044859f0b3c1f087731a4d0f8645982cf07c20c7c391867514f90f8633a83e094fb015c34786870d16397418f91a514fa2e745728f50970f11f42a743e19d02015c346871b0d1e1a1c3458e5d063e1c8c15283371fbe46e45c38b5d0066391c0308047026e09cc1f04b879d020a9402b868b1fbe1a3438d91b9063e0cdc34786871cba1c8c5c3817f03062cdc1f0c03300c2011406883e100f21bbc56f8ae11d893a0602b868d0e361a3c343868b1cba0c7c39182a5066e3b447ef91b9075a2e345698ad71b6600cc3f3ce4700c201140bf81830fcd22ce76b82cf1d02316226ac32f08ee22cc4e083d702b50b3e26a82cf0cea2c9a851c32b202f06143bdc77b00ad3e9e1d480b6970f0c7c02b86930d1619e472e8fa7202d201e851833889ab0b3c8db84d5100e015c3458e5d0d2619e48de8b59170e061480b832b1f4d46f68d28b3aa36b1d5c716866a900f057c15a8fdf00ae3b44219868b06a246d438482e5096a11ac1ee8b2e89ab46dc16784d48df707640c944d589aa1bec02582a5063e015c7ef8ed1234a3b9c8a4868b17220eb440344d582be0a8c26a86fb9f1a2e0226ac04b054a0c7c02b8ee722923f7c768868b09aa10cc36e9059071e0eb44fe80570d161c2418f8ee708063b448d0837b1716435430683311ef62de4336847706da163c37d51bba34a31728dbc2cf16113a260608c4c859f0b3c8db8e88a373012c18f8807217146de01980570d1e1a1c022868d0e361c047688ca123153a261678abd9d123b4222ac4550ae204b2459c32f08ee22cc25c89c1007e164c0f683d78322183c28142cf80ae19d476882cf14aa0f5c55e4ac182f6069a55ec68f0d0e00cc022868d0e3646da1ebc0570d1e1a1c0198045008e3f7c2198ed106a20ad48da82a3083e1a2c0a283510d1a1c6c3848f430c460b9425d84b50b2611ac1eb83dd19422af45608389012225fc829895880bf03440be805ea36f328466f51b381a2041282ec07904e6061c7624a558d1e1a1c01980450d1a1c6c3458a5519430e248694a559cba34ac7c98cee859f19d462491b31da20d447ef843300ae1a2c384841f05463d0c24582b51c96057c82c91b505ca12d423582cf10e23142167c4f50d161c2452a8ca1236e3d1401c905d059d46de6508cb1064241a28dac15f083e0a8c7a1832f08ee12cc2c983d71e06143c281830b0ca601521ebc3d7032e3b728d9c0570d1a1c6c629877d18b946c610880bb02da3e928d7c1d9012946b61aa8b9280ab0f4c1ec8351017201528d5c57b0afa13f28d4c39f01960f628d3c5251e15469628c8694a34708440b651a18636467e2058ee6a2c30c64773427781924582122c277048a1d5a8cec67519bd23c624e88f0a3370e7c05b51998ada119a8cbc6ff1cf91dbe20d83990edd46462a784552321465628384b29e9714647a55193863a3baa147d037051d40860289020a32307b409a85910965463e20b89ac8e8f1c6c80d8af289bf0ae43a384dea31b085c0f6518b9ec2348a8c4c36908060fe28c3c36b1091461613d861ea307) (ReplayFast.packedGroup 6 0x3dcc72389f4903f22cc52447db8a4642441779148836b396c7fd4041836a01045344261863e391a0daca0d1f1a28342718a7b036a299c53d89e7141a06d4130853b03aa015c34786870fb62a6456a87b1151a05d476e81451386295a3edca0d1f2a0c5402b868d0e361a3c3808f8b20f21f6c5438fb115391f6e02b868d0e3641e434787011f1606dc18a868b0d461a4c33c87db15062a4c10880bb099202947d591490a4e2a523edcfb114fd09860f081df03aa078c4ff89fd062a015c347868d0e021c6c7c5907913e63ec450141b5941a27ac40f80b900b61a3438d86910e4e05dc0da81b3052e096c2dd82610fb627bc56e8ad50a4e42e453049ef80b61a3438d86910e4e446420a8a8093d7138c50649e788663f7c506481f836a06cc14b817704b109860bb826090232a343df8a8e90070e940da81b914d91fee1988f148f8705d40af8451025906de0648fb68353132418a907c8083010453d418da42239b2024d03b2061010653182ad03c2078c0d487a100823bf41868f7f03420c4c531818d03521e8422782ad03c2078c0208efd061a3dfc0bb90510092014c1638ed3036e27bc0ef81d5036a06cc4018a17141e08443fd81110f85200e01981b300ae3bb4771868d02221c6c401838321a506a6531818d13de06dc019831f0352204451a89e71536015c0838f97030a1a2c347868d1cba1a1c38d8061008e052c776914900f2476c40cc75321da14a2408ca63031a06dc4f78033029e3b8c50641b7836e484c50841b793de0c4c15681e103c606dc3d080411dfa0c347c48769151506de4f79213152206dc8198a8a836f00cc18f81b503723b8c02b8eed22920514345868d011e147429381b71cba1c6c5498a951cda0184264832f054605f406891b30a2202e43068a8f0ed61efc541919b15191f6e0da81b302ee485a3d0c31314c906de0db81b308ba04c20c6ca6314ba06349098a4e831b282415681b70372015c34786910d0e1c9c5308a53031a27ac016418d94a2015c3498679036a014c5268211017646c43ed87a1143606840d180fb0f86204440c881f031927ae4f5831303c2078c01880410d92296c532c44f05c20b0a530c1b5036605dc14b826104b6096452b85bb0bce031c5308acf1499298e506802f14c629945244a6d81be02da532c0570d1e1a1c4f7803314ca1b2453c4a6593de015c3498679001e29947b28a7f0e66411c536521d893622ca130c1b5036617c40668260a15f3b3402b80b9215d486e189844f09d1258611b822d12c13e867d08502a433148c8a4521382ea484a90bc5e704b548560c284c30ef5484e0db81b308ba04ca908ce5d0e3242b2907c383066d400e0db81b3200548367ac8f94a3d70c4c17091eaa4170c547f34fb7873e3eda904c17702be11448738255025942d618a8fd90bd613aa003c1730be2439a000c001000e42d2903c66f0cd6164c902c61103d947f617091fca1ef40bc87b52039f1e0f6a900c42d090547fe2ba854ea3fb115c8fb51fb8e462f3238fc3ff0e424442220c44d08811c4e82c8fda8ca31944389871ea22742c488951f985d247de0178311058547d638e8774a3530ba47df51378bca44da834c31523513dae21991368e8b3dac3a29068a3e7179427551f19e8a0c4420c83d30cd60d64305854ea3df082c0b251ed8a3245228f5c44f057d3e061088a1a8fd3053c7c047d98fb204443f44a1b820e3d7a50bca1b142e07b2843c2b305ee0c24277908709d9334e2938c44866b149c19a4ccd999a02ec0608cd298931bfc62450dd87320c5420c90dca3d314748a44d938a3a149c6c948af934222bc1c589baa3bb02dc05880c7043d46a62f891a8a1bb179402a4ea59cca3fea2eec5dd21b914f629e8ea4919f233c10e8922919f232c05a88cf0eae08dc46942f1921e26ec4db84971221028e8ab8b2a813f1a6434d8e5d0dfe1a1c38c82b91ece0ce2004c09f01460024178816ea3a7452c7e04a55825a3f0452a514b82ba055c0f64f9589c63e546938785166d3e562718c5898930ae421984ea957b0c6419b44e389c62cc455e84e300ae1a3c38082b908661a1c34587091da2478c8ee8d1518920c54738c3551a45312602b8cef214634ac2648fb11dfe337c0be81071f2d2af662984e3a3c6138c3c28abd0f0a311e4438b32957b015c346871b21a6100c18f868f0e020ae42198ed106a244dc2f290ed1679292e18d8cb689c7452c8f18b09157a015c346871b0d1e1c0415c843323d23134768835109c6292c62f85e5083e44da525c0570d1e1c0415c8433062a312c346871b23d205d462481070d2619e419e8c5d099213a42dd8a4b18a23bfc0be8f9521d9292e02b868f0e020ae434386930dda0c648188e711dce192c12044e3862a31345258a49017202ec8278c4718be0e7c8e9833d07b6009c0398c5d0bd617642718e490a9d47a618a84eb1cea179462e833d18bd452e02b868f0e020ae4219868d0e36478c0bb914b23a22af486987851666105459e51df834e07660ec91dea3cf04b47e0906514a947968ce8f0ca3c7478c1678d29059e1e1459c51e3859e316a8f0c0bd0ed5477e0eb8192a3bb0c948bc51db8066391c030813704e61b6a8ecc103034d475e07c81a6814b0bb417780a5001205ba8eac17709d617b47ec51d3816202d406e821f0eae133427450478632)))) (q (q (ReplayFast.packedGroup 6 0x1bf438087870e3a100c55e4fbb876a48027dbc36d05bd3e661a590fa9893312438d4f6d9eda270a23fc03f08fe0b727c7c4331f553e1e2088ee69e6713047994f3d8a46088279bc4c922710f0e1ad83c29e4f105486f4f218b921caa734c06f23a51f360d582691cd23bf21e6c3cd0f993c5e329907e9e2b08242cb4f0d84f63cd277ec55d046e070276ac2551d6522b62b58fbc839f15ac10381ce8117022c4564ed38b5e3b042774ecf863e0c745db4ec9941a29a273fc2a313ed39ee1c884050779396e1e4835c941b2834567496782be04b226fc107087a130473e84df1cf61c1411889669c8f00cc6e6c18521053706375868a941b0b3c5064ccd88221caa574c49310a129c679e86c887cb28341f28a708ee7041c3b94ae39cba1c643df4abba1c2015a50bc033157526764cc8a1713392b567c986990d361bfc3438ad505712b767b28e5b1f252b5624889c2959f01045384abb9cba431255ac17d21890d16399800f05c23dc417d84d105820b0c1a28452950f09cc03c86da813b027485342cb80660c7c342870b0e363c4c90782ca91ff116454340838066020a460c8e51182127c47148fb85620ab417b83d906c923b647d88eb11da23a247dc8fb11fe18fc47c48fb8c8a23ea556c9511e212a3e13d861c8a7f16c473b43618a7e0d82530c32d05cd1ea618f8a6084df34dc05e8bd2842b09bc10a47a78f4e1ea4016491f89ae2a3c294475f8ebe247a554c2f505f20ff24edcd0519fe103c67d49d9807e0cbc8be48fb8c7623ea476c63911d926e664f8f95177126de084812e936b33344da8bc0936726cc67b495185f6473a498c951046624c248cc5810b06199a47bc451097523d647a8dcd1a0523d62e285c31bd523b647f864511d9231647b88f5118a124c46348f5893e23d247bc8c911f2125447b475f8ebe26e424c89b6893b10cc24e8918936b33345dd80bf179126ce0608d08936341745e9491f936a26c424989b2893b127424c87d292331f5444c849b1111245e48b891f13b624644ec4a9d81a61d2a54dc3951e6e457a4f7c0d313dd2a660268e5d0dba01841c78e7e927700ec78b851d1275283e01d8325141d2a5e2ca8e830aca13a254ac31f0dfa1c0472e87090e3a275e80f90d507c60cda2a9c553093215e22d7c5af0c31259e2609102928b0a94800491d88be25142a78577026510e621e84391bd110ae72d8168821b10ac086491b92ce08a44c74919892a246a48bc91713ae2464247891c93af127424b89d6922f127c2498499122d129e25386d48a5713dc2954a939d5200b416b808b06f12a4627d852b8c0a14ac547c7550f012a366828d6704223702545c11119c51a9e06986a6950f0ab48118ff8950b3e1c1ee4a5b89920cc47e749ef88161d2a49dd037217124ae01c8a5a87df3c6c1f749258f0e1be618586ea8ba315bc74a4239847224ec11d8924847308e411a892a823b1904116828d0df204722e7c49d022227ba297c5cf0a5e1742541c6531d8128464c889939332264c5088996933317fc4cc4a09862a2822536c2ad210d22d629188b493d7112453642718ac627aa109c27104251dbe071876e8aa305d487343c783fe1542031c32500c50f0e1e383c29503014c7ff4a7fa2ce43c253dc30b202129e634387011ece0ae2499c719126529de01d860d0662283e288850b02fa11ac7dd4321863e283a147c3210072102c1474a6d8216299e23e892c94cb17948ac8a0894c705f42884a6186721a2478944d585c2135252ec733001e1e8252dc31920b5295e18184e894a7152429b836094a30b64527c9c11f1d29363bb90d4949345b40974a359d92342250bca111326279650889e4933326644c98a11142d266631686350c4e26624f2c64113c9284632386311421285e31686251329284631e89e2884b10947cc428f851e0cda507c40b066e40dc7864a098bca3f8a502c34505b51fde1d28053055e1fda501c6990e161c6c8de90b893ff037c2fe49fd8d1a3da24fbc41d1e4d27d679083ee93e7179c840442f862a40fa09fc13f085e12124f8c5692015166610485670cca16624f7c63d22d127ae0f981c493cf15f4211916e93ab23f447c862f11d126464c889e7131a18d44ea49e78c66192c4cd49399272192c4a449918c8e19143168990925b132c21841eb83d646ba2d2c3991ef63b5437743ef855a0c4483e42138b4a084a1f5c3ef07d60c3a40fc3150bca4202408c34d010e01d2401c5690b311536839887087cb292402082cf103e0f9445980410a32148c5498ab513ce2b8a1f2c81f00820b3c1f28a49116601042928523152a2aec4f38ae887cb207c5248041059e24b41f28fdd0e3615344f38a85036e200c55487bf1559153654181b7100620421f2c041059e24b44f5831f1fba1a6438d90d30806015c349868b0cf21a8c1f280612316000c0198ecf13fa269c4fb43e58a9a078c06880d313de18341f283fb08ee0dda4f7caad13ce2a3a4f5ca97150e279e017815f200524b681780411d8629e240fc041103e14945248041021e134c2a3853b13ce0a8c14b915102f617d407c892c93cf010402b86930cf21a3438d90d3063e1a2c72e89e702fa134c08789eb1dda00cc34786871386051404791b3034e05ec06690d3082229da4f5c04113ea1304083816f140a10444fe81b7134e27c410889f693cf) (q (ReplayFast.packedGroup 6 0xabc15682e291ff212c1bd83890fef2124042878e8e0f0ab41af4661855a344a30dc7a5102608cc4214615862623fa308c18517f117de029839f2415143643e88050462206a282c35f069d138606380df2139121618a85450bb23dda1f4c1b91fe10e9e30a9026837306e403990fa81b7036c8b1433586ea1fdc1bb425388a22f320fac31b066907ae69b840f1a5d07862fb8125002e0044007844908a21384272825303ea07ac20e83a703aa078441b82f10a1a3abc18783e905b50e9e092825303ea07ac20e845109c21394242861a83d704940fa838704a607ac009845d0c22179c2e9865f0a0a43ec1d380fb11810e9e05c89b5074e3fb230dca9705e118460f5842104a5120e8788eaf0a1507d6129840303d6117422884330c2207d42418de91c4e0ae418d90c683eb134c308804103d6004c22e8451086607d2308c4511a4d094e22882531a4e094c0f5801308ba114421984d3008218440fac1f51a62186c60891931879186e6988d0d1d9a02f45a8886719a9184669884839a1a0ae47748d38870f16142c082f083eb07d427084850662142a16ac6611e29094e0f5845d09ce0d7c129893d1ce2341a129c4e108a213941298a970bce11740f5835f09ce10cc16a82b90e0e1c04787871d070e2f2449f840b00b641e469789b51eaa34d21c3c35512790b566848411127d094e22e81eb06be0494178846b0b0a0b541298483070d12162c280170022112422884e109ca1434187909b074243ea1c3c35f1a120e1c20889ad093e26ba241c4d3008207ac00884e508660ae437e87010e121c741aa8b3320f221c48658d351a2e34bc4898fe7074643ea16ac35f05aa341a129c25312110b561c38e7104a7268424f89a283d704942fb84830c220bc42c284490ada117427284510a0a3d1400884e1002e0c3c28682d5024a17dc241861105e2161412980110892117422884e109ca15b42828f4503d63d4c30d41eb83d6121246ac6ff0595186e7cd81eb83d60e02308c45d08a2343429fcf951799121e243853f129a18b44a443cd9f2a2c02129c5e508a213842728a9708a2112409285e50bee005c00884e1079a094c30883c9078a176417885850026112422e845105aa0d3c28290fa85ab0b5484f83788c23143474182f084a7106c1e785f70be204a422e845109ce18447498d0104a6186c5d98c3517be240c5fe461b966e349c686878518b1094e07982528c23004c1e783c50be23fb2282c4d30a0917de228845d05d515067ca8c988a7f18cc3228954890f253c4a9862f128d120e2f2845109c2139454b41f588ba3b240fa85a70b0604a409280170022112422e845109c21394273856d086643ec29f84830a82121c1d383470c223cd47868f451142075c2fb88370c3609623b0cba10c432f2c33e8bba8c3703ec07ac0f50ec118462f385e50cae033c727892319ee26d47668bc08a833d4c17344838b4e160c00985411d8241c43108f9d0bce179432b8fa70906033c4da8923118a37243088c068a7f160c29f8a61061d18462f285e70b4e160c00990711f3a3e9c4da8ecc84a7248c68041f588ba134c28284e504a6169c2c18129024a112422884e109ce15b40fa90fa84a7169c224845d09c213942b684d304a6185c306861b0a0b01045068aa284a71384272812508921144273856d0a0a150417882531d3209ec7cc45418ca620dc0eb8e988a0b160c00b80110a82143429f830e84a7184432b85e50bce1384272801700220fac2d384511a0246d4094801309ce248c06783a501be47720fac5a70b06004c08781f515063b0483886211f3a188c2f385e50cae3e9c24180cf136a0bc489841f5802e0044087907b0c46179c2f2860f0cae194c12985050eae0c3c1d380cf136a239449188d5118207d2129c10f05e2069c12983a7019e393c4da913191ca248c0fa88d4a0f7169c30d8a8f1f330a140d349138022003c19782db06963f9a30dd07f002e00442c1861b0a7e41ea243c5870b563e621c3c91312120e1c485442d890a121c2168617066214427b8c46502ea1182241c1e50c1e120a38bc2e11ee11c3e152871686470c8c3874ebb8b4e159432985f4876318fc1d8455383f6154c75d9130a0cf16b42fd4e958ae63a52134c07904d21b6a0a9c1fd02a6419c13843b1876214ba8a2c6410519405680a876d0cfe1d72898c2670519055609c8154a23321d4275510d9fe60b7a881c57d02762a1a878c50b028214424dec31308ba13b24b9c983137a08b44b950e186260b0286fc13f090a0acc01650918992142a21ccdeb087235da465c231119541ae208906aa10f1044839c31f1dcd41ae18f90fca0b7130477d504f939a273c31e898aa08f107c8985023a046282281fce830f06435a4fbc29b13ed408e220904e812b02541c0439d8b0e161416c439b859e340a00ec31107360e7422982bf06b60c041858f4508ea10c400e82dca02f443403050119e8a0d6478d90929d2b0aec74a500389c213941874aad8be22ab27ffd02314b51e263c484ee9ff73fb47494ff98ba6177c3cb4ad586ce20a23c4c5db0bda1e5a381c39922890ee638187010e4e1c743c483b894f31c94179906b07791be619886fd0df23ef234fc4bf063e405a27fcf930d3e1d3c34d8033098606141958ad514f213fa7f1d04b1f5506d60c281b52189196e32d861a9f7b) (ReplayFast.packedGroup 6 0x3fc3d2863d1dbe1e2c1e487ab060e0bdc15882af236e076c1bb837f0f5918f6120830705ee0ab415887b707b618f43da8a638ad20d8a07fc10301fd23ee1bf886e890b226444f8625113903fe07c829701e60c1c17b82ad056203fc2fc894f07a903fe120848511f603fc531887710d20e243cc4a6380520c1c07780b114c6090247dc3070ad223ea531c30705ee0ab41ec89530f6e18fc3d74a6194d2177251ac10307b1286e01580170412470a4dcc15f21a1268e13c91c09343067428849559a1212762e08d0e87e30fc44504385893a0e124a9ca351785253e2b78362927b20240888cda910320a4255850c8fbb12ac42f47cf927a14323d3c56f1cb51e261058e6e8cc30fb41b9449791261264440449182061212236c661092e2262232c48d09221f4a226c5830b4e1e5a21bc1ef1df908062b3846481e703cc23687cf07ca0abc159848104820c2417b802505fe11343c484ed1f6a13a40ba87a7040210dc442848f0922226475387d2886f123421b84931d4e2222100c241089a0f941568dc91bf236846718de91822080406084f91d4a016a3d3c30905ee03cc3e783e50f1213b4274824105660abc24082ad112222043d38df90a3e378a3d3c43709323a9c449478986120bdc12080f30f9e1e9c277844d08da1e243ee444d855e0acc24082ad15422ac42268ab88fbb03cc12087a714da1f74484c02b002e1d6c43a812a8fbb090407989530f4f0acc1568f7109ce159c3d34497892e1f4a3e7c0f3055a1f743e78d0c8fbb0c2417b8a968f9f03cc12082ad0fba149c64982ad055e0904079846d07ca1f742938dd305fe0c244e28325007624243e7878909051f3e17f82f7055a0f941598309138a00947d982af1ba63ec46cd8d751816041c3e7903b00b52426120830905ee1e9c27747dd855a0abc17188588f130c2417b82b3004a0bfc7d985a71d7111b6079824106120ab417f8789156211b44e28ab888db0ab41578aa10b0a1136236851b112103ce12080f3089a1e261f28788889b05dc2c0858312a503ce1208309060e0ab417f844d0b02160c55289c51572147c44f88990c0218bc3188aaf10ee20ec0798f06889b11344a7420184822214100883b12122264318889f0b4e38b475987dd10112426893856510121e5c2d687dc8403067c10087d302222022226c44d055e4142226c2ad07ca0c2417b8f89048211346ba890909de13a412081a30a1a449c255880110be08dc414490986120bdc7c482ad055e35cc18c82b3004a0bfc7d98d77082a3b9a3d3c1a30a1b242444e88990c7a20ea242c9b910f621f431c8876889b0f9418482f71f120904158895509d21134763848513421e9c0e880fb134612ac28689b99372227432288a2937318fc31d88989347212c42f863f10b11e9e156802b002e007c01482af05ca1e9a4d0c30705ee0ab401482af0172030405d80b51aae35546a983d90632100c7734485855a268405c80c1090a34224d0c9a10dda1a4c02d49a1848238b4454820f055a0bfc11e85c513421214064821d00b609f43498c4f204e19e46888f6519d5268618482ad05fe367402d81070d2619e450d816914c637b24aac2ad19d60ab417f82f707ca0acc18480251f661f3c02d86930cf225541078e2d0eae286c13e90271a21255615687cf00b61a3438d8955019e1e8c1088d551aae207463147dd848208a43ee88210c6a191c412913b1045255618380291fda039c05b4805900a18dc40749538fe61fb431687ee929f0ab45e14913922618d432388a69153253c31a86411151253e44f862b113924f6255885892272114316883e921321e44218639107d21e6323864111451f56323887a8f9f0c1c156802901721f3c7f68dc7017a353a3e7c307055a00a405c80c101763fb46ab46e99cba1c248de443789160acc15686e90fa2126c24f8881086e224a3accdc100ad1c467ca8dfa8dd30acc1568493092a12343ea84370f9d198624984950fa910de2b38f70876704f4244423b860e00a43d2823b1ff6210a1c2c8850f9e127c4444291870a20b2120c93d0cc20c2417b82af1852307c5838bb90076242415c8437187e09041488c431f122fbc8028c028523146484181851805090649e82f70cc230a41578c1f160e2ee448482b9086e10cc5218a45061200ac00b82ff188a1bac3418883138607f40a28241188639f45f7812f032e143c23588710e221a84731901f026e2a1c35e81508483198449e8b07055e2ee417b8c29183e242415c8437187e311417f83090dd61a0c4e1888303fa1c6455e87750dd2283c21982b706a2291c1f284d31f1239d4489878909d214a45f78c331a0a38b42dd88790eb204441d982410ae219fc3fe8265052110de219803b086e41d47ac8c43188a3ec45f7493d8cc20ab4157893d23c63e5424582e7129e2dfc7ac8d8302ea1f924a7cd2d055a0abc49e86611f2a122c173830905fe00ec83a894f20662e7c37588590dfa126c15c494f855a0abc49e86611f2a122c173830905660bfc3e486d50336214c42c850f091a3db45cf494d9f0a2a142488ecc927b0ab41578b23196a26e48198cac8f130c2417b81770f11244e1578c1f148e0c2418382f70566009417f8fb50866113415c8f3b0dfa0f4c384841b21aa0dac61d4909855e307c18382ff152a3ef461d4485860e0ab429a84849207))) (q (q (ReplayFast.packedGroup 6 0x210a0e7c20501fe090411a8251039e0ef2128c20501fe09040e78830846b08d40e48581019602e418382f705660ab4158802901e246dc05881d50bba092e67b8ccf01762f0a11ac2f7055a032c18480b905fe07242b280f30be617e478c8952840b081407f824b046a210c0e480cb017203cc12082b3055a0ac411d88f504ba3a7c2b4882b076e3422125c1c9019602e4079830705ee15942d3844d0be607548db4235846a032c05c81c90f6608ee18382f7055a0ac453183da846b032c05c8205005203fc17b82ad101a08d467b825d1142219c77782508427084c44e864b10f9084e320864310ed08167e181c9848203fc0e4850c83df0c1c01480b507e202c20e4c0ff0482072410981b30ae2113448981ef0c62227a0f7c0ff048206cc2b8844d108a18bc4188029019602e418380f303de02d415682b1055e254c10283c908361e34415837306fe20b2115c56f055a0ac41ae421381fe08ac3ff8213055a0d7c415838b06fa1e34042882c842703fc06580b9055a084c67b822f0476204a115c241055a0ac4318894f0456032c156895301e617e406580b9060e00a405a82170496219c83f87f284a30ab44a9422b819602e418382f7055a0f541098cf7046a08ac40787fd08362282109c2b3055a0ac45358a608393032c07f82b3055a0ac441f81c904a2202c11a8a6b14d2084a128c0cb01fe20fc07982b3055a0ac40d981ef104608ac53582138bba33da102c57103660acc15682b1040a29ac2ee41ef8ae216b412485f48393090406580ff107e095c05c8307055a00a444c89131caa02c44a940cb8392032c128821301fe09040f7850d0c8e19241e7887683df07240658251042609040f783cf04af119c43d41ef8e9207260f780cb04a2084c079824103920f3c75d81cf88c6192c31a887e8393073c0e480cb01fe03cc12082b3055a00ac00b8fc302621e2c2b386410939073e12080cb028a10e40e741ef83de032c120821304ae07243c5864101fe03cc15982ad0056005c5248567093b1f3c23041ef8196090412b81cf83921e2c32087ac839307240e781c90196094410980ff01e609042868241079e09542b88eb703dd072607f8241039214340e480cb04a2084c12083cf08ce1f5443b44678c96192444c41ef83de21fc318887a83df192431b88a6839307bc0e48439842609441e780cb04821e2421c4463913e18dc43b44398fa6192c3e542578b02094415982b10bba075473741c983de15941098251079e072421980cb01e6090415684390a8e2a242fa82570fb110e62b2858105660ab415885dd0f2e3aec2d68805022235c4114881b0c6e20920f7c1c90872203442f81ef06ce1f5a0f7c0cb03de03cc12082ad022235ec2318ce3094a227444a85171d39118e1208521113910e60e480cb048210e432082ad127910e606582410c821ed20e4c0cb04a2084c079824103920acc15683cf087246644398649111110e639488730c9622120e4c0cb0482072444686411109072612082ad01e6118c07f80cb0e5221e43e740cb81fe03cc12082b3055a032c0e4846708c615b444041c981fe20d40658251042603fc0798241055a20ec0e488430a1a135c6bd84390f8a04443ff879f0fc110e607f8ad483930f3c41886330c8a211441f84391d75032e109802b002e032c0e4849d04aa095c09941c9855a090407f81c9108603cc68785c319ed127607f80cb0482143424e8fc30f6d1276015801722790726128821301fe03cc12083cf106220ec3198645108a3aec41f40cb84a2084c07f80f30482032c0e483cf0ada17d441885a7077b2114319883a839303fc07982411102210c1568d0f0b860acc6e484610ace162c41f40cb82e6084c12880cb01fe03cc12082b3055a0ef424e81c91102118224ec843048200ac00b825b025621d441f86251ca221121dec2b3055a433c12a89b884a3084c1de80ff04a2210c07985f90873095c3f0425181fe03cc12082ad0f7209442318835093a10e2128c2ad048203cc3dc87af11ea03fc3718729106a1f743e2811104a11f7625788288dc709042dd86e284a31f8412887fe8f7309042dd80ff0a1a090407982ad11ea16ec7e180ff0056005c3db8173121204ca3dbc2410056005c4408829095e04c21dec2ad048203cc4aa83bc8f6b1eb43e947af9af617046bb47ad86ce2162330c2b1055e19821dec213077a1eb407985f904ae09043f786470fd91eb61de874984821b8e07f850c8aeb15d423343bd84260ef4371878b0e921e7e12891268e931e2c3a4880d01e61ca444687d702221e7a3d5c73b0a2e1d8a3d1c56906b91e7e1568cda8e530acc15687288f1703cc15982ad0f16159c3ee84608f1700ac00b8fc302621d261b3885e8e53159c23346e38fe20ef610980f3048217e41de863504ae1fb21dec21301e617e412b85650be6169c3f9421381fe03cc12087a50f161eb43da82130c8618dc3db87b90aca169c2f942138f5a1ed41098fc30f3d084e3d787ad0f6a1e2c07f87a501e6090418482f7055a0ac417f81ef14da1edc2fc8565044e0d942f9908f0f563c642d687b90ac6070c3d186351a1e342466786d3072a1b8c1de82130e5213043a44a6d8f161ece0798241055a25523d6c0ff0f4a1eb4120478b81fe1e94120878b0f6a1eb632387b28f1703fc3d282410f161ebc32587b28f17) (ReplayFast.packedGroup 6 0x1964414886103ee168413580290516007c42984f7092a04e4295908b1c262af43bf87810e361b043aa86ff02a239f42944029814221740e1885f010a1994414865910c209ac2d087c910b207dc3118029228a1bc43bc88410c0a1fd427b820d10a500a642c87c90386217c050885d010a1994414865910c2168413581d51002164c245862308060c2417f82af044e449c01487e5024e213c25a84d7041a14443fa84fb03c631048b08e1683ab07dc2ae82371d5a45120e1c0a110ba216432f824103aa218431a8099105102863e488590b12070c25d884f03fe217c05082410c8e040c4144213900204c454540a190b2188c32a80a110c20a2c3b2827110a507fe4278859093e0c2417b85bb010a0f1c26b84e90eda19fc0ff865d1052173c10988010fca205c1238e2c83ff2164430828b003e214c27b8e448387070c42c8241010a18b442f88610ada283422641c390b21f240e188290cc6197442f8861078e1d943bc8841033a1fd20e1c6230f9207fc42c849f05660ac450681c310be15b432a886104d608ac3b6867f051a09947fc854f0baa095c40082690fc9099642c830905fe16144e284b915ce13dc4294257844e15b411488170fca139c833422b8af21554148884683870a240ff858910b20acc15885bb078e097433487670eda3aac33f8213102e16cc74f82650ae620044238237038508061be838b0fed009624582b3055e14ec2b68257004907562b2844d03aa4452044c0890456080216ac2290eba33ec68186f10a3244d2148c2ad05621e9a012c2b3056200941c28585051615b4751428b85660abc00f848084eb0ebc36e42718e7613dc3b14269824e09a2014c30905ee13a480e84ee804b11b43e88891093e224a00fc309002e009400f82ff00520abc87890df0a15095e36a825684d30acc156857484cb0acc15881b323fd09762c085830cd10946128889904af0944448848f1109094624b848d0926222208fc4ad023d08ee15982af0765080611d879304021e4211dc23b04020e0c432423b90da0e244314089860e0ac417f82af06e60ddc04483fc84030dfc1bd8794823f0c2417b82b3055a08042b3811f09de118211ac4f91c8908562c7854e842707dc132822d2289083624580850c460acc15789dd094213d4427891f0c090826132822d0519080615982ad0401078e13a8a9081ff078c07f41f1819a411a0e1c563038507be0bb912283b7106438141cf8c6a27920e4c4451f8d071622b8f3882870c4c82a403f807e050a0e0c56505a906b6197847e810b16ec04241ab844e233a0caca7d240d054e1928a7682230cbc8b940ff83b63cfa07bc2fb14f503ce18a8a6481db10642d240c385660abc253409983461f92042c0f30186090404288310c7e20ea042c0c301e6026407f8085108a1984416810110560dfc3c640c38206030a074c2ad05621e8a061c241010a03a414980990412030c279865a8187026418482f705fe0abc06181950a1e3ac427480990186067c14b8a1b02f503a644f863f10fd030e14b80990412021418380290fe638b406180e9016e200c18382f701d9030e14b808505ee1fcc716830707b2030a076c3d3019d030e1838029016a26d43ce40998482124412081110c7603cc41880f101e60444120863b106202643c680c3010a03cc42288a107da0a4204cc241022218ec0798831010a211407680f703de394404c40c381f6026607987bd1026168c15687a50c36085404c86e70d5a030c1d583b706be20aa088c0f3107e12441204085810a09042ff84850c5a189c4514085848200ac00b81ad039203fc0888fc302a620342b1859d0b32122c042885e82a709040e480ff0222156c31381ad0056005c2ce859909162164042c367094a04c4042411190d6189c434408584820214446889d101a1f5c44a81f1022213dc3b1873d1d560712042c5ff05fe0c24285857b0c4e168440488850fa622440d581f10222108c09c8153010a21bc1a086810da61cd40e085c3087d054e40481f1035615ec3cc827102a6339c369860301221b6a0e4c1c90c4e18a443b41c9913a18cc43e41ad81e609044218627107503ce12080f30bfe22a2079c2890482143407981ad10be12ac48141ad81e60904446889d01fe21ac2af885f12060d9c24584a50fae3f0c44a81f702722034211811102a21afc3d586bc81ff0ab41588a6281e7090410981ad01e603fc0e481cf0482190415982af115221a444286611c9a156c42c886f11220d9c2bf834108ca108c3e98fc3101206ac08884370da61b6434087390b7a10fa0e7c2410c82159c10688a910d21e6433088fa835b03fc12081ad039e22a41208641219a216417f8903094a1b5a0e7c213048106b612081ad0425072615682b10ad2072431e835c835b03fc120864105660ac445487f90f821984133886f0afe01fc0e7888510ea159c3e9820d1d3e07dc09b8799104206b4116820584d20a2a0e7c2410c8221641b387d31f8607dc09b880902221f320e4c2ad05620f2c3d140ff84820a2428640f384820a2428680b904821904015801704761c1c7e180f301fe12ac2578885026221a440487d302220edc67040ff8482190442c40f3817208ec38389030482190c425884710c222e4330878f06fe2122065c241040a073c45480cb017207240e7823b01fe03cc12082ad12aa)) (q (ReplayFast.packedGroup 6 0x11b41f2846f0ed2113c18c89ed1dce118c20b8b1b085e2c8a237c769162511b63b49031163e2c4c02b91a50a4a0c4423186930d162c845918b1b0cf21a8c3778f5503b603445858b1123162c3a233ceeb185511967758bae885f3f8c21744638632467a13ac04b098209d474d4461866200ec72e87091cda407c0be80d10a1e3d8c7a643e789921fea1e3cf6f0ff50b46385872f05a20f9c23583c6889b0c64773837721aa0f8c5c54445873e3de221fc391080e3c9485d443996763d3459a4437898e1314735426984d21efa21ac4c90df2144a213c3211669002610880090d3110962f289192045108e01c86c90d0a1ad48dc43f18d92362a101c33104050fae17c82f50c2e038c20043d58dee1efa1e5c3310746134417b43c78bfe140a138c271177d002635286c700110ef62648fa883c701440b381e282a718340a9830b1ef60ff41b480d1214a1ddc80f43b7898e0bca166c71d0d0e00e47e5871b0e321bfc38482b91e9e0b321d9c47312590ec619889c51cee0bda1d7c2b9056e157c1a98424870b013c81642b180760ac2085c31102ea155c22e8359209613c42ec810a86ff05dc2ed908086f70c647c340498632041c024805686ef0cc418c80571dce1a2c201892486cf149420a8ee486c716142c084b6802f005c801408b802e022a040c01701010d7e00b8a9286bb005c7f74343802e0faa0d4c01703510d0600b8ffc8647005c879430f802e426a184c01720f90c1e00b8a8085ff005c73942f7802e0c3a016c01700590b5618c8ed11dce42bc1a884031ed501c603890fa856705f48d842b1830a130c19142afa0ca3fb2156c4c91fa90a4626483190eea3c7438c84331f221baa146c17d0ff50a2e291824684e3404c822877c84db3974135c719103909a63b5871884cb13240a942578b8a105479290d284a31a747ae42478e3e3cca11dc03907321bbc20c823b1ef5090601c82a70e32059c38c820d0e1215f4438423b81a20da40308777214908d646a8e7c84570ae47b686fd028a08243758509151e069a111c3e32149084e856820d809a00e418c82a70e361c6438e8e5d0e121a1c731901f10e24294023813b04e601fc0a581d30dc21ac43a1846f084e0bcc858839501b1082601c8e5d0e1243148c0887084071834241413986323c744038775225e153488284230abe1c7409c86870d7e07f44414201873241820ffd20f2149078e08384c104da3dca0eac6890f7d070e0608f46836314942e084151e120cea006c033063e013488387a90672420c0a3814b0e361c6477086c71cba018403c82730ce6074c367818b020e130485384dd09b6168c2ac84350e9a0aa40068343203506be28e8220832f00cc18f87190e3a397434387e6821704bc096810b0aee153a0b3c1af036219c209ec2270446248a093c13d09463aba08fc40309a601042f2844708b2113c48c83151e8a0f4c1ac9007023e0f6405c805b08161a3438d82a30cd618240938d3d0d1a1c6c0b390791729059e346871b0d16397483c8f931981049e6dd90791b71047e48c91f1053e182c2cd8666823b179418a8055215e0c2c7c740ed81a60ca405e8e5e813b13040838e7d0e0a1bf433c86dd013a19c2075c017201e06a445040e98406048c85b40cb8c8e154a061c2f11d0a2432050c90d1d5e0bc204cc51d1bed00ae4388029a33a015a00fc19b0a1d005e014801f108e026400f884711fe216400b80cb0c460c2417f86650cb2197c414886110be09ac0508e910f92030c429850b09ee125484587810056059a061c4a10515028600b80cb0cbe217c32c88610b421994414826b10b20c2417b82ad05fe13a442784d7014237dc061820d0fea144427d8dfc8187218442c801706120ab417f88530a1613dc6fe40a190b2122c246828b10a50266100885c803f0ac415683630ae615a400f402b802e0ab426987290fca068c0b981271052372c11b8800803f1c1c00b82ad003e02840158ab10131028600f87070962161404cc0170196213c42c84d710be15bc2ea83e50f2d007e383801701960c247d582ad05620abc6ed885d109e216424c8df7003e03b41b991871be5022618c8abd206e0b32042c7bf128a1c62015c2b3055e094436a8384802f005c014c2ad055e0b92012c1990a21007e25d823b0961005e00f884b013220a442c864b0482005c335866d0aca21841358a7d05660ac45068ff90bc6153c2cf85ad0baa205c16a8801221e022200bc099003e212c41488590c96090418482f705660ac4012885f0cde005c26984e9023e159c3e48e9f03ee205c11682090de61cdc1d8852f108e0eac07440178132007c425882910b2192c12080250cde217c15982ad0562005c08f856708c21ca43e48e9f0916128408781f7102e214c104813922421bd200bc0250132007c425882910b2192c120866f10be0acc015801705620abc42784d700521f240fb849b010a214c72687f504ce047440b8e9f0ad6163c1094085909e21643e4849b06120bfc23584b50fca065c3fa850f046900a6012885f10b2135c04c801f109620a432582410cde030c429848d03361fd407584f90e761d4c2944025941a0264414801f1096216432582410ca6217453e82b3056211342f18571004a200480a8e2d102d007e00f81a10fc9007e42c8403055e1f24050885d0386217c04286230cca) (ReplayFast.packedGroup 6 0x1c640fa42098642059a031c167059a2f3c085804506323fac2648175181a018c60782650662105437590a880c72894264803b009a011418c82a700c6101c1c887bf0e32397410486eb203e3ebc17a83011f463e440688bd714f2169c0dc80b901610b360858045179e3fac57b4167821601140878bb5099205d41668aeb0272059c18a881f1f122ee42938bb282cf01140858bb502ce0b32024c31920560122166cfeb17510b2e5dd80d317950ac618a83bc84e3042c38c8e5d0e12407c86a80d106d23d345e540898a9600bc86b9175209101462038ad08093014401c8045021e0c64153871b0e3a1bfc1bb80490d0e0adc15c8089008e0d5c1a989e682172f440858bcf04e22e82111c0c7043202ca0f1c3590aad042e5e884d3008201140878319044611440f183150596042c0ba855102be47cc2f58fc120b20b3415881390a3e1ba460186fd20260adc34d83510e1a460c83642b1808a11441648bf3182a147c7a082b0859b01140878ba91772147c09c410b808a11442698041005e057c82c810a85970114228831902ea47cc5758af3160e404c28f88b083c70114111845109a6043c1658aed02ea3e4483282cd03c60bcc44181390dd21bf438c8ca1056d0bce0268319054e30345f9901309861a6434d8e5d07aa0e143868719181e2f5c85290d301be4622166c2230596059c5d442cb808a11441648313005e05d43e1815f1f1226dc265848909663f0c8e888ac84470b2402282cd044601f483b8bb31822078c8bd88830596434c1c49028859b0b24022831904460ba483b8fbf185a3bac608422395d624ec580404980a21bfc1bb82b7075e0eb41794045808a01245de40458092011418c834320861fa47f486831cba1c24852836906f6407c068822307c60b346208c371e9a30ba166c223008a0d0c7f486831cba0dec731817d06321c24875846b00920edc26482cd0a1d0ede02283431fd21a1c38e87e900920edc1c98c44876f01141a18fe90d0a1bfc7c587e90092304c189822318720f8c61886831cba0dec80f80d106321c2485283690832179477a84e908660eda1f1c045068619dc7f443b7809201141a187e908463002111c04506863fa4341837b06321a1c38e8223066d0dee1a1804506323fa43418709214a0da4343871d00920dec2e690ad07262ec45d7820117710e4e2938f0a86f701141a187e900922eda1bbc393076d0d0e0248aec84cb303c1328c14859b0cc45e5428f862a17941de841f08b2111c15d90e8846b0cc4200830b0a29051e20e8490813b1bbc10080d106d2293480f4049809240cc022404980922c9a031c3190d321c2c38d89d680930114819837b008a08d40318049013a051c18984c92062118c2938c83197e32dc1f381ef06ba05f464591b118cd051e147893b028d0a3e18c91e91979012611a8063008a0a3c16683210076012418c90311dce0ddc29382a11b790b36147831920623b9c2938b2305430c4c08f83bc851f40c428e852705420a3a163c3130bca107c8ac8919209a13ba150c03b00920c843ed804106323b9c6e18dbb153e10ba147d0310a4e14743ed804106323b9c2318a5f199610bc661423b86b2401c30486670cd60a842cd4063808a1f6c031803b00922d7a031c063008908d602282352062149c11d8fe116de015c346871b21962ddc5b882418bca39fa11dc51d1fc22dd211ac0450fb6015c34787011f162dca109c41f20d1051e01d80491b6d027601d804916b5018e3ed8b1e808b113423683e30592018c18c828f008a0ad404e81471742084c24a82e50df20cc426482cd056e1bac55e86830712220a109c06307c60a3c0a3848f1741059e18c8464828f00e42428ba0813b0c640b3809d028e08d48b2409d82ce0c6420d809d046a310411d8491041b4714621409d80720c64153809d22f643b45dc409d97a23d545da8ba51746014404e41679e962f3a022c28f07c600e40318481091a059c247820d089e0c4c24a8265066213240a1835d0dd6283c90d81770d06184c0228f83011e0b1c00880cf14b60d0c1f981a30209083618c8a2314423034609820d04ca0cdc20a8c1482cf1234240804d051e0f8c0318319091e059c24b821321da149412042138632290c52282131865125e03183e309021234147848f0632107424a84910e3242b45e44495863228fc5208213186112461988924891f106c1cc8319091e2f4c87687190f0e0cc45e8448f863208ec5e8448d89020f8c0318039090b06d45df41e38d061a1c37491f4828f00e418c82a714162ed45d78411215a24ac38d87190e3a024c04886c70d0e011c0a381e3174912060318ba0848309046174167809a00e4153854d0eea15f438c824102ce0034617447f873e3fb41e48013058d11ce01c8e5d0412407c7d788a101a209dc5eb42239cba1c24111901e88df146428f8c42810b30cc0428c02851f0f8c031828f179511b60318bbc889b018c5e643e395da018e7ca83e2805700ec02582a700ae00ac345868d0afa059c03143e387c611b41bd876900ae1a2c72e901f0e121a34501844d172111b61f1876906f62c6221cccc90a3e331a217c11f085d0f8e21c87690632015c77391490d1639743848b1d203e435437483e3173a0ddc5ca443988da0c6402b8ee722921da434586e91cba1c2480f90d501a20f8c1b4843888db))))) (q (q (q (ReplayFast.packedGroup 6 0xc066b3830101763412180cd670ed638f2046c32f0992271407f80e106e211f4283808d0802008417c91590bda0b32147ce7f17710a36293914884770ac4147841f0bca116411d90e084af3abc281416d82da3e1c177831f191231cc63f8c6500ae041c1088e7882db2fd45d58c0517b220741ca8211017e1c6412b816d051a307a161c31b063e32920a1c1b90285012614b817523a2179c0918fa302f2132402485e70906098c12d860921310ade89582b080a31c6c3928050855b42cc8ad429186620644216882e82870c54064844481d7179c4fb40af95d63e54589404789d6419481e404580562f1c022802b099203ac89c8047015e011426480eb2272011c0af817521ce1f0c12781a708a23e448e88fc3232a283a057cfeb06ad01a615b80b6807700ec01584e31aaa03b46f04045808a0b0c14884c92272011c0bb8143091600ac1ab836b015e01a42f38fa30eb102be156888e80d300ec06384c92272011c0bb8143009600ac153830116da366c08380570d163e5c72e867102fa407c03480d1015d0c06264913909c6011a057c0af01620c0479a9026852313241619139008e122c0bb814300560d5c1688291055a1a2c7b48376852300ac2649139008e05dc0a180570d16397480f84e305210b0e0158bc701d70b0c075804706f600ac67d8caf0182016c345870906ae0c4c1ae831686af122c1ab42c381d60b0c1bd436b9f2a35d2161c02b19f60b0c797805b008e132490d85bb06260d74015868b0d221c9c692870900561734184ce7b17010b0e023848b005633ec18482c3055a3e92161c02b19f6011c24582c306130304168cf951bbd0b0e015805b0d161a3472e8e6302fa00ec19284e31bc2377c1c8840506d60b42075c0eb00890afe1cf82c3057e004c1e88fec81d70dec44783150992014c184802b0e1203ac18bccb10b9a2c5a075c03b073e0324504805309920c5417b83171cba1c2480f8e6301a205f413b80eb1f410dee0158cd1070a26d41bd8331005613245e3805b0d161bac629438589920e140158bc7005633ec05d805b0d16314c1928460870b0dec0158cd086f700ac629802b178e00ac67d80bb157634921bbc4e31aa90d5e5d68f9519250d4e05f8bda8687191447042f38176334216ac0bd15350b361e583b084e3102461440478056348c13880450992011c01d802b19a23da4076868b1faa3492023c271008e0114189835d005634948f28056852342f46aa42518422034c128404780560114023822b9f2a378a023c04504e200ac0238cfb0182341c015894d1661011e16482e7005605dc683803b00562cc4148894d017202f4668822b0d061bf402382b9028a10cc096912912190ade71690268523337c7ac8b3084e300ac629426b92b2256c324895684cb27cc7eb420d8caa41fa0ffc05320120bda0a9c8c711861264464404580562f1a01cc1e51d5e20ba015c1ff0056054c584803916521a7c59d402b85920114015820d04c9054e13581530eea14941328b09167a0274213426584ca054e0a9871a84d701140158feb16710996584881d166508d659580c11665083659c82098a960f9422e807d03c605d40af87131efd00ae01581ff8632054c342870b0e3607fc441410b82be0a5c500402b965a00e48f18039041200ac16a83150bca3e5449d8b3b00723e5402281751f620a4421a84330a4e042c5cd4209841200e41678b38841300ac01c8f95041200e416a85e5206214742938b9e841300e416a85e5062a01142648fb11f1210cc8378b230a4e2c72015c03904120834022810f206600aa115c70907ba11ac72e901f01a2398c0be84c90dd6140c1808f911f46160c2d381b9016108261048c4e841b2cb4104c039041240cc7ca4209a2ee2cca0fdcc9702cf107c0e941539fba00e20a3d03520f104ee2938d488273030467b410b952a0ae203fc3a514b5018e2bd857f210901260bc90e28073042c0248ba10072018c3ba852500fe02745e9407f82ce2f2a031c0391742059c13840399742059c576804902160c6401c8775066e04e4292840300c6207461940638662054a01ccba102ce012408584f50e421c6438a8e5d0e12398c80f90d507ba05f409d80d104e601fc1b4857f08d62f2c0a382350bfe018c5e4871902160cc41538aed00720c640248ba10e1243541b484c11532100c1ee846b1cba398c0be901f01a208d42ff814700fe09cc09d87210e2a1c6c770816709ea0e1406c86b10e7e2f4c29285c10c9a425c26c406397f22854601818b082214942e080630d9d074e3b782a314fa0804377916b01c2164c8df908d08f2394a0b3c321174104e640e8c2a80c7193432781fb03a50126085831902ce018c57680490272082461b83310732106c04e8787041904e602284c902ea0c5440f8fb1128610d421985d9045501265768063021613d409c8a3b147a2ffc61780490f7e2af461b841504ca310a09ccaed00c6059c0858319099204e423383310df21bac15b86830e32220c1c48abc827301140ba810b09922bb4031810f0272059c01d8a95057210cc7c884eb0dd6283c341871913863d9c3df8abd028a30b42078c330546194c8ca81a684cb059c085814704d5018e0b38063059a2f3c1f2810b059201147f584c902ea0c5440f8f891f62250c60a8c1105ce116c22485d90a4e21541d88c0f08e6) (q (ReplayFast.packedGroup 6 0x13240d4839904da0a34010801908b2111c88e80d480ff00d4576803500f601fc7e4817d14ba122c2fb8f371f2a029203fc07b006a134c0208f37052a04548d0807e822b0cbc26489c50bee06a41cc826d051a008400c817d223a029422c844701ab07bc2ec9170814b2d540ea8b4080ff2c6c5ca8b71063e4524773852705422e6a01ac035008a01fc5e2403580fe01ec01a8477065e134c0209091099220bc0c6801905be0da401185ff1f9205f42fb8f37035a029418d80d500660bba06ac31b17460e5c20583b6814b2ec45fd8cff17ba00cc08382110856431201bc033174100d608a80a500f601fc19784c9138a3cdc18d85f709a6010427a8bcd029e090411d82b103ea1c6c38e86a50d6a1b1c34389c30d92282c5038ba717462e940028003006a00dc1cb8211014e03540898169037a22f2158cbb90d4e2f8211dc2b108b2111c7a2920b002208ea120cba90d4e2f5a08ac0a500fe01ec2fb836b17be27bc5d940a580fe01ec26980411e6e02940a78115063e00cc4e186831cba39b40be828d179504562fb8bb1174e2e8c5d2826d051a041c108843302fa0dec08a40a59e6e17dc2698041186a2f7c6038bfd03520a34108911d0d8901fe8d0804500f6029403f84e309a601042648d19066206a44e280110046090490d844f0bd6176486b83b32091090602b868d0e36324418f824121da377203fc0a5008a015c347868700fe053c4e18c50852b015c34787011f163e52052c0a500f5063626489c5062a0bdc1918441056102968d084d3008206340d48019004606b4136843309a601040c681a90032008c0d68f37014a053c7dc8ee2851b09b40d4801900420e6419784c9138a0c54813850f0c2611f40f785eb08b215cc17583d307da3b62136c1a900460064010832f0992271418a84e90bd6176453381ef8732153c1b68ed9069e0d6417541ad865e13244e28fc908ee064484880ff05be184c0ad91bf06da3b1c25983b30b2102961cc832f035217dc18a84c900ae1a4c345868d0cf23974351871b014a0c7c01990b921a60984030840302fa03441fe83e70a1e0fe47168a9705a6216c40a8645151902966348c85191a02ec8d8821102fa02941f390ed199106360c680570d1e1a1c0d6814f1386315a0d6c0570d1a1c6c34786870d16397426984f5035a0c7c01990b904c2270c789806102fa04dc0a58fc915c22b7c5438818835b325c52e8cc0831b0f747ca407b80f62c9c03d8ce100f62ef403d804519ba0ebc03d8f8d035a338c136818d082241cc2648c7118f60c4c79382ff0e3627f4630418d87ce05f40c683e702fa13246388c6d06260bfc0f78c61236231ba136c07b210e31e20d6cfc914ba05f4638818d84da0982075c0331fbe4874771407b80f606340d680eb051a46845c5428d852a0acc5b7831316320c7c1e5828d17250f2e26482ff168e0f9c0f78b5b02fa46c45b342b39fc20a565c68a5d1f2a2dba075c18d234203aa105c40b20e503ae0c681ad00f6082c0198a71052a3e54197907301d6297423b90910c1a3872075c4c91bd20c4c17f8d65082e38c41f380eb1b6605f48d88dd0852b389c52e8f951bcd082e0c681ad00f6132410583cb052a32dc64a831305fe319c20b8cbf01d60f9c64582b319050a561e5814f09160cbc26489c509a6010465b8c9506260a5465f8a970a4e162c44b89211ffe068473a429587ce320c0be829487971ec4641420b9f2a325452e8cb882db082c0b641ad831a421c0d641d5a3622d8a0d6cb09031a0ebc1ea814f031a0f2c1ea818d00f60f8c208814f035a015c189814f0d1e1a34343871b0d920cdc00282ed09921adc2198e7509d205dc2dd8e890e5506b62458c9705d606b40ea8c9f0a4e162c48891ef13750f8e1ea83dd829e10ec81243d5882201ec0c683d51f9229740be8f9520e60a5463e43d5a0e631621dbc72d066d0a5608380571dce0a5434942efa18a3974499418d831a2f2214ac2ef1ef9063603d84c915da0a540c6836b110e2ecc77f8465174a05f41778f61020e3df4382436b829e3d647c5843b0e0a1ae481c8ba483ab183420e82a3116e242a0c6c4c917520c7c01981d5181e0dac6088eff02fa06321b5c03304421b242938683182a397455a83e683ab00cc18f84c903aa304477f817d15c639b214acaed00f60a5452e8bcc852b2e840a7831f0c0e270a0b6c177052901fe0228d1a80f701145e2807f02da2de465183b11c0a01ec7ca8dd480f700cc18f8d59158e2b142648f7f243605dc2dd8da500ae373c8d886930d1602ec1088eed1dce3b8c3768e5d0d4608f403d841720a505b60228bc5076e3e540228bc5076e01fc1b584c902da32446538c65243602f41ca85bb199905b62e584c91aa635746ad8f7f02ee05b21dbc07f076e01141d88c50879700cc77143b7808a2d0c2e58b1486d701141b5831b008a13241d78b79194635646ea803301a6397c1d880bb1c0a373c0bb8f7e80ff01fc1e58045076e01147ca8f8b0e021c7479383d51eb232947aa8cac87ab2dec7aa8b7e879701141b5c36b076f2de49068ca286d70dac7ca407fa342011403f83b7077b421c64843b786260d7402b82c30b190ec60198a70875f101c1d6c31b1dcd0e1601986c883ab0754364437ba1b21aca1bbc0bb15750dae7748f8a80ff014c701807f1ba90c5e21d8e5703e9) (ReplayFast.packedGroup 6 0x42540968757019e452c49182a30332409c08b907e839f30841388c22837f0ea405841ad834a248a009c013019e06b20dec2eb118106b600989b500123fac0ba82eb11a104ae27281e11d720c3c011812a82a7234c46588cc825f183420e866c822f0dc4034411591c6236c32388e481e3153c1b78068816f264474389cd0c62262a037c06f02a502a6475862d11dd01be037849f11e101be47c849b11e501a617582da80270cbc26489c507ca00240ba89eb00260d741d28f5501be00f422d84e5008e05a40dc88ad1d6a184c072850b0b72100468280a905a626c4468404781be0e9419789c501623e9c71680fb155100f626489c502ea13ac0c180b7008e05bc7e0401380a60cbc26489c507ca00240ba8feb13d601a445680b7007a004c013806f229604bc7eb843308b60a741d481a7002e05f407880b901f619bc08a8113209e149c59b825300b6150450b868a8227045c7668d1281e300241978069016e0f9426489c5007a01bc8a581750026009c7eb829d034e05f402989eb025e116c1d48017037219d421988ad1fd603c4337810501a202ac08985b90a0e053447689310a4e2d44129414d8356053446240f1801205d41f28069065e02dc01e8013004e13244e2806f229604bc02989eb08b60ea400b8fd7053a22b407880b31c5a19a421041ab8e2230fa0a6d05d022f30ec60a9063186503964cc899d1326073c31c899a816f05d40eb80e3039a048c275403d915a014c19784c9138a3fac4f5804708b619d41a083a9007a039407380fb23ba151405b40e5865e00f426489c51fd60fa4058854501e202de7ba89c8808f05d407280e7008d01a619784c9138a0f9400489eb02d2060c22d83a900d2002419783e5030627ac26489c508b60ea42198169029a02e40ba8feb01ce03ec07c80b7236a06ac08ac117022a30ac7668de683570bac49f418d9252252c11b8936830705a426489c502ea13ac832812d02de01a60c880dd00d105be8a5875701b505a626489c502ea004c013806f00e604ac09990fb02ba452c8df83a6829b0024029832f099227141f2817513d6039422d83a9002e0fa487f80b5016238b410d80d121e2144429e817d053a03c48da8113029308e40d54117881e101c6f78ecd1865045620a8d3e822733fc682831b081e313482f90be81d705d427580e5039a05747e040e5855e13aa071c191204e09ec0d340d59fe63b62052c0330652270c34b8e6c80f716dc10f405180a21efa03bce2d227e087a033c0e30c2e0fea01ac2eb1db10026004803519bd012e11380330096041c02b86930d161a3c7cb86b90ce21a1c0be818302fe019c0a28297034d019e0838ef30226010c0f980770ac1002601a80451a2a00d4264832f001211dc848882f00f628ac5d680a50bee06345ed801900463af45fb82df01ca3cdc0d68cfb1846084403340a5806a01ec610807b006a00245fb8afb175a00cc52e8c0b1f9205f47b087050dfa19e472e8e6080f7002401a8fc902fa29742458f9516da366c3b98c9280db188c210406b87523f9a004c035178e01ac79b803519f601ac2fb832f09920f944e2806d014a01ec004814f162e2d141bb8b8280ff11f4285407b806a01ac2fb8cfb065e01b466884c9138a0f940528009062a08ec03d89df0342066c840907f204d01ee67d80bb00b61a2c03d8c810ed636a203dccfb062a0cbc2648211234605f48138d2d1c5a2a5c2c5890680132e146598d611c3e36ac05d80d3001219f2036c3e500d600d467d85f700f62db46aa8c931b3602ec083805b0d163e5c3b5817d051a3782035c035178e01ec01a807f16da2e0458b8313170a0cbc26489c507ca015c349868b0d7219e435180d517060bfc5a280bd022a10cc7ff80eb029205345ac8107022e01ac67d817713e61e6c3f58b89152e03ec07c849f127101ae5ac8107168a27e44fd81bf1e5641048d8816f00d601b40c18436822b02f402b86910e4e1a2c35186930dda27e44fd84c91cea13a40bb8b590b7633ec82091b1047e08448af806b02fe06f411e84131d1903ae219903916b1035634887270d162e0406a91e1168903561898b81065e13244e283e503fe39d427481770b7633ec060830880ff00d403d807f00ae1a3c343814f1386314a03fcde31c36015c3488cb300661c9c189832f1dda01fc6b080bd01da387c54d85bb1cfe420471181770b8a33ea03fc0570d221c9c18984c9138a0f9402981ff06ba3f3c73a84e91c3e0e3c0bb85bb19f603043958389077d01ee01a8bc700f600d47f08b8480f700d47ca8f59029e14b46404035808a00d466e8035177a01ec03f80351f9205f452e848b0bee3cdc7ca8d711a9a46c46b4407f806a2c9c03d8035065e13244e284d30082338c02b868b0d1a397438d807f014a035445990d30a4e0a848658d8e81ab338c269804118f207d411d8c7a80ff01fc26980410bee31c46a682610cfa05f41468d7880ff134c0208f3719c617dc02b80eb0d1e1a346308c6f0e021c6c05d82b9056e10cc63d826d03ea31e201ac07b008a00d403f8af901aa011426480570d1a1c6c58a831f09163e545b5921b0bca43b45bf40d5806a011403f8af900f63cdc5b28b5716fa03548a78ee71fc245741508b6a81ab0c5426482ff16862c548d888b302fa149c1f38b7e80cf034c3dd4003814e000c03340a59e6e))) (q (ReplayFast.packedGroup 6 0x13ac0468039009207d4500818f22520282065c99511be08cc4b7408d89920bd4241407195422b0c5649063159501ae07d838080d3096c864802480cf00240ba8fa3002613242758483007218742a28943062a3fac17384211d0622ec2068373133e26bc1be89a480bb43244b98123121e069c0a080a0808f30747ca8dd8804b33ec6e78cff20c63712009c00909a6004c0128acf065e11dc84885a7099220bc4e2845113d6011c07f860d026a12cc7e185651fee3edc2a74047865e132423b882f212227142288fc913d641fc1068f170cae46540238161026a0dbc886402580261544004402181f228d2009c32f002600940d480190256008418a800913d63ec44a183e508b617640f74025804a00240098035862a3ec2012c009006a05d4009881f004a002422e8013062a0cbc2648293053a250c1f28ff30bb241fc17590fb21e23b641b781ec804b00240ba800908b6004c4f5802503d2077c7a2920b0012117417587e2804b002422e80130bee009401a82eb103e3a0c18a89eb065e13244a183e5030617647d9907f21f6006476c836f2296215440a885b104e1f1c452849f151900d619784c91389009679b8012802f1d6c29c812c8027005c009800913d60cbc2648feb07ca2714012837f1f6243ec22d836d059a006403440258012005c1f2832f099227147f5801302f227ac01284eb218217b42ed854f06da0fac17580d4804b005c012801309ca0f940048179065e00d481391d9024607d201ac297065e13244e28179032203ec0808263011a071c8df40258026005c19784c9138a0f940048feb13d600941bf8fb121f6116c1b682cd003200d2012c0090026005c1f282f9065e13244e2817913d6009427590c10bda176c2a7836d13b20fe40338f00804b0cbc26489c502f227ac22d84e5004a138443382190371009614b82f9065e27140128297065e185c30982250a9e097c1b680e707f1009617c82fd065e2aa41fb850b01ce204416b805c802f0094004801302f2005c4f9832f09920dfc54789a080bb0d0413140258012004c0bc801713e6108400489eb065e13244e283e5002e3ec422d806b002605e44f9802500ba086c264832f001205e44f98fb1128602e403889eb138a0f9422d806b023602da038c17920fe228476580e280bb002400b8fb10866004c0bc89f31fd6044c012807100ba073a038c00907ca0cbc26489c5002e3ec4009837f21f600941fa8fe7068e0d2c07a40258012005c7d8845b002605e44f98594802f00240098179065e132403885db09ca179c00b824f151e00940964017802601c42f38421002601c42f3840d002d017602e88f90c92237a02ec64b0685005e1978009002605e403885e701e241fc2648017114217b427281b306260be402e80cb0166086c47588e911ce12640d540cb8172044c4a481ab0932251a02ec32f0012004c0bc80710bce03c483f82850bda13244f58017105e228427281b306260be406582550166073c4a9853f128e149c0b180ed120a257402e8c5281db2f1c6298d2519a203b469141cf91d623a432388dc819728041139095019601a20b1c64709322622065c16304d626bc4d6897f019626a20d9c75b1db604b2078c4c900e20cbc28890f1138a004c27285db0bda0c4c00489eb218206441f28ff301e207b208dce19043610540f54087880e30ea038c31305f20bf4004801302f20cbc26489c509d6073c0d981c7023604a40f9824313463fcc0168071065e27144d18ff305322a3c2a28069010e0dd2038c4c9138a43c42dc807103d907ce004801302f213ac0e781290236048c0e381b3065e13244e2831305fa07cc50042298226086e1378cd683ff27444e7862b1315073e00481cf02ba004c0bc84eb023204941f2832f0992271418982fd03ea14440f9c2eb03e507d614b825b050216cc0ea41f3865e06448df8ff301160b6a0eac2970559073e004801302f20cbc0718313001205e42758433052e456c12d80b9018e03ec11285b30cd610347418169022506f649a8927045224ba0a9c15311da3412089c1131a5901ae029806a835b3cc467d418d936234120c1ce2d227e08720b4d04f02d2274c323898e82d3190431f8639131905261d191708257161c8a340eb81d6246c4ba40eb81d608dc118896c81d7257c1168962815b25844b4822912f1011e33786091f5900f60568cfa802f0a1c14185108027011c0048013065e13244e283e502ea3fac4f588ad01d6033c029803d08b6048c75a83a901f6069c00b8d270cde34b45088507022f0bac178403d82ea419401e40eb802633ec7988047115a00247f580eb024606f469340eb915a06ec67d817509d603ac2dd81cd136a05740378c251ac208fc6d540ad9abe0d4c61040ab84563092023c01319f60cbc26489c507ca00240ba89eb008e06441499027050e38b449180cf02d2060c22d8fa6808f00240ba8013065e13244e283e51fd627ac08b843308b602ac067805302d20ea47f38017008e033c05c8cfb01f2039c07d8fa7031a46d40e78ecd1bbe37842048de48157002467d83e502ea0cbc05580ad0eae06b409540ad82ea45640a480ad136904ae0ba875702560a8c491414982ea45640a9821d015b05a405840ab99f603bc4918757043a02ac0568148822f00240ba801319f60cbc26489c507ca3fac2759065007a) (q (ReplayFast.packedGroup 6 0x13ac22e80091da645647d18069002e039468282eb017e069c02281aa817f10a407482d91382432490180c922fd02060cd804480e30024038808102ea13ac22e845b22123c540d282e705e2011c01580aa810305d47d184eb08ba0204275845d1f46002403480710b3a449414e82931fe60bac16e82db22160d7c7548129052613ac22d844901de040c07c81bf136a08740a9407b80f6087402982f680e305d403840958c3e18640eb85350b2d02363c1855681170bd452b4077831a044a038c4eb08b61174034800900e23b6c074807701ca3e7486489db084205a203bc4eb0866341411c811280e313ac22d844908ba00240d39141214201c40eb859701ca045c0d54071801213ac22481a72142450422d845d086601a404580e51a0a01c40a68d2c80e302e4089406980d205e40048071062a3c4406689511da61e0c14b817909d6117417180092212098c072812305e2385471e8e2306423322038c06902f213ac004910908b61174219829705ce01dc30f808d1db6048c072807104c5023630f8297011a039417881aa811b0a5c500808b8df6165a034c17909d611747d1806901030bac1ce406982f213ac22d80691e2203344a88fdb069205e40668f11061a2544275845d1f4600248ad82eb02523eec5284069810213340bc84eb08b63f6c186844908ba3e8c004829700ee01a40ea8a010252071c85081931fe60b7c1a683b4810305e427782fd09d6116c224845d1f46002414b80770c3e01a4500859505d6428407282f11a8901de14b84eb0866075c2cb8077034e44b40fa825b01ca085c114407783ae079c14b827d1d42097c0728071818e08a2034c11902ba12a48a5812501164432024d17f0305011624580c2802f3a0c00b4039865a03fa01ac4d10291007e18c82c2803b00bc48e401385c20072004c0130012007c2a88ebf0f85004e04a8012804b3f0c73781610259004e004801f08a2122c2698045002601a426481751f1215443e1815f1f22419418a81a720b2038c0c782e511ee3f0c10385e703da1d5c06d802501c21dc2012c049004a00e46e982c3006901ae60f8f951bb9009604680c1004901266ea8f95183100e67ca8048806b36646488d531b8a2dac6eb803304a1009605f8bd8803f00240ba8039006a177c2f3801f0cae0a7c0128f91204e066476e4025803e00d400980390cae03b4272800903c20a7c0ba819d0a0604fc132401f806a00240ba801f1fd6011400980390bce01ac1f382e7008e066c012406b806a13240048175003e3e444e284d3008a004c03480390bce174c03b8fb105fa41947f585e505ce011c012806b0ebe04fc0cd85110c1e08348a5816f00e20204045838080e30484067892319f101ae01c80350ca6066c8134025825a22b4486401f806a004c26482030012134c022801300d200e40f0843302ea3fac01a85e70bca0b9c07381190246049c1eb875701e2007c1828071004a452c4918081011601aa00fc01301ce049c264801e81e300d400980e7024e00e432980f081cf011400980091fd60b9c2198175007200d42f385e5034e064401280e70eae44a40de403580123fac01a4067804604c201ac06709a601140098069007200d40e0800905ce011c08481a512190426264844908b61394166885b10aa226c24987c7024e2142050c5431d65019e0048175006a0114009803909920b9c02380671f22046c4d181991d89019e01a80130072019c83f80a101db049c0cc85028143004c0228039006a00240f0804705ce05d40e080a1052e0a740848fd6806b00d404acfeb001100d604a8009006a004c0228d210026002404a817505ce0114023811b09a601a401c8ea70ebe1b5429b854906ca03b419884c9138a055c148914b20ca04d407d811521fe254c7a888d8826b057419880e107f23a5c09a88af0c9619144c24135935a058c4d7411b825a1d6c48640f59c02384421f8e0a81db00240768013235103b604a8009006a004c07682e7012a011401c8ea7008e108420689ad135e12644d440ed812a00247f58175025a1d6c073409589a60114009806900720024264844908ba116c2728095059a03b4753812705ce216c0238ae910a9039e0098045034e063c17380e6812b002400980450072139c076812301ea025421085d9079e0f1408d81e907d204f467c4095801203b4009815d00723a9c22e82e70236079c1bc80948237004c093907f01e103d600980ed024e011401c8ea70012117402382e71e6e108420689af1356124c4d640f18336140a076c0450026002422e82e70072139c076406980822afa01cc0130012132401c833101e201a2046cc051aa202f46e740698012250c00480d50012004c01c833100d203d404686130b060c5417c82e91f7e16740228047052e03e41f489b5118103d626481750332055c7e684ea80d300e419880130012132403480f18c1a120c06a40ed834e063c74180e78142011a034c01305d2002406a8039066213240348013024e007a034c00900d203560ba84ea80d300240ba8e8300123efc0098045008e069c0c780a0807300240ba803880cf079413d827904ad012660d8c1718322eac1348bd880730024009806709d6420404680391c5a011426489bd008e0a8c1738433103e01a4012912900b900e602280130992002403389bd2102011c15182e71f46) (ReplayFast.packedGroup 6 0x78c7ec402da1ca47aa010c03b081e134c020803d0626188c00480a50c02147c016844f01522744010806d0bd60f3c1e488fd08fe155c8f58e9303a241444bd822f12d500860048623007a02a422783130aa2486c275830b0842021490d830b13c60c4c2c09127209625ac8f58021132e08dc828402d814a180401d840f0a3e188c0048077005a3b0408088bf00da17ac1e48595138e0e2c4f0402d8012147c03b803d0626188c04a80ab00fa187c7ce85af230a186476990cd03ce07940eb84e9107a151429a85b102ea09dc0868f9b02ca072c07d805d07b60af415d8075005a0bc40188ce31b2a06d464640ab8f062a5c07d8950812b0024036807680fb040c07240778c4601f403b8623034607fc04a8168810b03940cf80850041029600480a4815316bc760921a814b103c1d68bd0810b4164825403b881e00ec0048085007a0c4c31181771da610840bb844f014a13aa01dc03d00120214189862302ee3b4c207803b0842029614b8623016e39bc0ec816c80fb188c03e89d105123b048a081692232069a050c0091a210236176872a80fb27448c2898a807b00f45e3803d00fa00245e88ba101032bb40288bbe80fb00f431183e5002e2ef201ec08d09c60204692808118a6020401e80a101560c9c300851b00fa33ba050c0091a5500f631183e5002e023404080090079023668380818102122c7ca80090c460f9400b808d0012103c87c8ee68103002431183e5002e020405680a1014a1a545cc8cc3044238ea052cb4d1b1a31e467184ff1add028618d9148811b325c6fa8d7900ae1a4c33c8f651b3d020604080ad16e2325c6f882211af1021631185f1227203340bb829722b616bc7e180e481030c6c2078ee680fb130c0c28f650ea2140203bcec113a101be7ed8fc480d7221c57e4051806606d2022c19717c500f66c38b4b19c631d427f8d6a80770c4c0bb829709d63b4c277845901ca13342cb875b03ae0752012c0c70165005e00b8009007a1f0c0128ebf02ea11442f8815f08aa01da012c03d08a2057c00b8175001200ec01783130aae07144db802514a6472a01dc017007a05d40af87c300123afc0d381d9039a005c0ba803d08a21f0c75f804502be3f0482c845520ca122c2ed920914aa00ec0358025096623dc23a82d30a0a153a01dc02b007630a2022c03d02ea114400480171d820094061403b89160d5c01d82d0807b05d400b803d0be201f40288045010205d418a84ed099617ac0d9807d0be200240d5807709520232022c01703c200f403e80510be2002402281c103560bac0d2829d02ea0bc47458fd6808b005c01e806f0be201f402881750012033c0d5804501d20bac0de8d04808b05d403e8009034e0bac022407d8be205d422e855706b23e4485a807d00d30774880812a80a3005c01e85f102ea01440348081834a0a740424069802e01440e0803d0bd617c42ec80091d8202040d280ab05d633ec224800900d20e1c08180f90a3602a47a283e9184e02ec6b140818382002405682eb00d326ec4df81030c5e26b2028c017007a0c540ba80091d82033c03484ed0996014404084a901560236175875e8103036c05540518012014203bc1a703b23b72034c00902ea033c2f88ec100de01a467d8077034e03a449183cf090d01de00480cf05d602040554051815a0142037c5f10bb23a4c3ab80c9073e07a41f44069801205d405680cf1d8201461758983137618c44df403d82ea002400b8ec1007a11742ab808d137a16a42658f83052e030c0288daf1c4a388c65a8e211712036c0c281450149014600480171d8200f42ab808d084211740ba89bd0b52132c7c18297018643041a88f9120ca16ec0158069028a055c254806f00ee02848a9851d00a238f2050cf83005615bc2dd80a11daa02c45bf9107195902c6065840d043623a2050c259212a02e407a900b05bd01de8608297005e093412490950266009c03b80b1020a3c8c112407782ae09fc846822505be43fc566914a80df390c0288e3680d305d400480db1a8900f6037803d002e01dc034829d02ea0694042c12d0ae23b72034c1750012033c03481ab01c201dc042812d0142036a042c145031a02d487a871b0d1a016c6898085187501de219807680df00f40ba8297002e00240678069035602fc070806f028a02d487a87190e3a035434389c318bd02d66659107173d01be83285db025a3f041248ed5016a086c03740e18a3a352a034cdaf1c4a388c65a80691bc902fe21981ab017e323c68940d597262ddc5cd894516c102fe7218e3720c637fa01ec01701aa00f40ba81a520ad00f600b80d503820a5c12280091d8210cc75c85ab017e040c07780f9016600f44ea80a9815219143198900817f0914210829701de03e405980ad017e26d447440db834e428448b40d5802e00247608175019e030a05fc41522aa3c7405f40cf9d4e477c41b40cba1fe032c12480b50166006c06e812b03d9032e84a825902564632061c40d084202da05fc415081e379a056c5270a3e30f47ca8df8802f154400b407188ba0352010c3d301fa0f6a00bc01700e20c540ba9159004101a627f8b8880bb02b4065401780e20c54034800902ea13ac76984ef08ba116c05f82e7002e34142ca80c300ba06aa061c4cd08ba087c8bf81e90285005e00b80e4817f01c418a817509de)))) (q (q (ReplayFast.packedGroup 6 0x2c7a05ec31d21ee02c690a8b5e80b30cec38d868d1ed22c92016c7191cba061488b9000803f2bb4058851f0a3a01641d5801f167a2cdc151841d0059016659c8059165502c618e841121f9007e1d58235063a007c28e8b35075608d42038391166e0eec8f5401f966a101c772400b8086002c00f407b85c247ac22789f10975018e10f85b500f5002e05e80b100c6039c164800b0a320c7420880c11dc9039e28c831d01ce03c45d340e78066146441980e71b9a2fc2073cee11e662efa031c0b101ce03fc5d08bbf01aa018a07fcba105c203fc7df808081ff207438c8e5d01c62ffa040c081177903a656e80d519c502ae06f80aa805b0cb417087a1001e0b6c16e837106da11ec01681948183030467440e18e3239740718bbe817b02c416480e1017a03a45d080fd8a3203ee019908301eb06145df40e980160c7490c8cf280170c7490c800a817b038405880e9234a2e941f283ab016202f417082970e8a00cc28c8a19142a2f8c84191070f52260c0c3814b01223a32074c2e109161464164831d001603a420891110e321d145dc8857135a400420e8bb081d31464723400b8a3212fc18e80571df61d14349868b0d1a171c2df83ff0e9e19e438d91ab1d1e0cec85d827500160aac154816b1ebe14c436f81810efe1d047e8847109f9038607080e9177e1a5418e851d190a0a5c6df8177103a1c6438e8e5d0d0e4722074c0e101ce018c06a8ba080c7018c5d940e599b206bc67940e181620f941d5807d01c20f941d5807d19e903860738063176901f6170831323d61e84227817700fa003c7c88a0523a9035e37281870312399a058c0e700562eac5fa8063903a4114071401f8086007c03180b0818f030c6a140bd838a0bec0e4845702be0b841b182c505ea05cc4b38f2908d20b6c2bb8f2c8157107419682e1074a42ac7e983fd06e20db40ad860b08a612ec05584b48163421c5e8408d9a0a008467f406d820201b2031d08700c5021e26080570ef61a2c0be8e5d1fea0f1a031c08d01da00ac1f28063010e2f145e6806d865e0b841ce806c810f3cf45de40638056043c03180f5010e289c51480e0810f00ac07a810f01d228cc51b80e080c7021c31182a3177e0c7c019852306721c6472e80610e361b1c45a804d09822f2c203839100c6035c88991071072365c8294087977e0eac21080870a460c7c19c87191cba02c4063862081630c7c14588b50a46341450e8a1f017a02c2063c31f00660ce438c8e5d00c2034414b80c7020a023c86d408d80122f3c0158033063e0f9404680e501fa040407f881d0a4a1c6460f8e5d01f5040619882e10e2e11dc1ce837106da0d14285882f0c26056c22984b481ff00ac5138a29001a2f9a07ec033063e28cc51b8ce3103a003438c85251cba30fc07dd0c500c203e60be80d1078d039604680e481eb2ff40748bf481cb00ac5e680e917890096111807308be009205ec31f00660ce438c8e5d00c209cc0bf87a901260812046c8b502fa0c7c019852306721c6472e806101a20f1c5df8523063e0ce438d8ee109822f4c2e084dc804b05cc1d280251cd2219a00fc04301ca31741f28ba101ea023420880bd003e3e1a05ec0571dce1a3418d871b198229648d384d5198901b617084d500d9023620880f9072a02f4046872b0b7639fc62f40f9882200ac02b86910d1a3b9c393871b05da070c8d38c4d18b2314419882e10e660e7400d84d510ce31aa07ac523082240bc19f40f1848e2e92077c5bb0b820a3a046c4150b8202341b340ed80122f3a074c2e101d102c629185c1016103a623b845702be12d2072cc5d0012316a071c033030a4312070c1971039010e5e180e70086038400480ee81c30384072805681c3015c348868d0e4e1c6c856831f190e04e407040438086421c589404381ce010a050c1af1b41012e18e8add23d23262021c02b077a0284071800902ee2adc5598c9d1afa0a5c6d18033063e089c02581070fbe015c7cb82670d161a3c0be817f1cba1a1c0d38061028a010c0fc820481c7038c8438c7c81c7015c346871b01d2038c07680570d1a1c6c349867903623dcc0be80ef08ee42b418f831b193e394c64b40ef80ae1a3438d881d193903b602b868d0e36207463840e980ae1a3438d868f0d0e03a40768c9b070a37da076c6bb103a3262074cd7b19c63b0c63840e7863a3e1a02cc4bf0a320162072c68d0e36038a065c68b0d1a397438d80ca81c7207464d40e18b923d241998f0881432f0c05080e0819741e40658da081c304e402d868d0e36207462740db9936148c7849218819f482406740a19786028467580db1a1e313c260810b063e36b206dcd0f189e3434061c31f2431028606180a1018e033c6278b2d19d6343406acf93208a41e2067c1730aa211440af91e681973e4c83c8c9881870eac4a980a119d6313c7cf8b2c817f03341cc8eef08360cc478285dc8177034c5ea40b78622076a05ac02b1831000e1cb80d30005025618d8094810f105404340b3863e0c6c5d840b1882e162c3288392815b00ac62840ab88ea0852054c02b1a3d029600b8d7e812b0c7c8e64085883e047203ec53306c101de0158bc480eb311420f8c3080db0d14088405d81823c82012c0dd042e0092020c311134e07c414d8a7d002500ee1708477065e293c38b403187ca05d42a5831308ba) (q (ReplayFast.packedGroup 6 0xac20d804b065a032c02d80b90496222c77785d12155012e6cc80d5008d010602580a080631a5428c8098800f0f9400580111a2200545e18031008201646388175000e057c3e1855108a2321c0dd85bb0bca3f0463e823f002e27fc6314059862a0c7402c8c9f0bca107c2128cfd017203346318c7d00b6321c7328f8080b3105c7734041863a0104030803d014a17942a8805880c30c74844805902ea057c3e185511d7e477c0e64059a42a35a2020cadd19d500c65e191a51a1d005664a8ded002a37a406a8d9c802b32545e18ded002a122c5538aab192a00c46bb83e100b6254c06789b280632b746ce40159bda37ac34f8d9c8027102c61a40118016004400980ad002a02a4015803104123472018c02b19da2b7466e4015808201da009c0b5223e00ac7048ca3242a3692008c01300160f9400a80590062315462e8011063a316c8a48ee7021203aa008c399065a0b841ce801118b500c6005801300b2005419683e500c201a40378d470732106c782803080df00cc196839900e201d418f805711663b9c34781090d0e01bc3648d4280eb39145388d9080e30b841ce80111a8d01a61cc832d00d201c41cc841b1e0a00c467a80d51a8101c607480e480d30b841ce801123fa33d456e8ce480c301640308d35063e01a469880d519e101a601787a10219018669a8059002a0f9403080e91b6606bc6b6406180660cb417080610f42003c16d807b028a3b8a030cadb15b20cb41ce8033063e015c4598eed1dce3b8c345851f070602441c68e5d1c6a098415184fb09f2414c4c2897d1302261c2c9837108f6481202cc0152376005402c806123fa4694063406180c200cc18f80570d163974130817d00ae1a3438d84d306723b8c29281451a9602dc1518ac080c30c7c8f64059802a469469a40159742005407e8bd0802b00545d0401186221e848f5801120960bda028c0df04ed00565e4801507320cb420d8f0500622f3a00ac08117a1004e005801300ee00ac00a8041234a32aa020c02b1a3e00ac34f8cec802b01dc01580152342329200ac015008200ac7068e0f0412360456e8da68083010403b40158056380c0158ca31c12432c38c8e5d1f263692009c00b07ca004c00a8095008247b469e4041812a467a00acba1002a014402c85190a4a148c03a8c45008230f202cc0fb17a101465d080510a322f42028c05117962f4404a8bd3081e0cec38d8ee11d022f02028c09517960a8c20f803306721c6472e806101a219f40288105011e1ea2028c0c91775005604a801523da467c7154015975e30c401985190c22420a009c051002a01640348095002601c4773841708163902038c46f1881004e03483110bd20a6412e8bcf0116004c0f8406982ee44e48a68303020203345564059812a01a461780591dcd01a603e811102ee0254055833700e2005c03440ab82ee100c20682970bce19bc335912903e901a608880330e3a01c4343915300de1b24717401580a202ac04a801500d2023605e8ee68117025477380b10a3a102c71f40718e3a1a1c38c8e5d04c2270c0be81450546069a034c06905c247ac227808b06b60d642ec80ff0342039a034c069012a023406080ea80d305d422e803100e23e4403440c1806601bc02b868b0d1e1a347738e5d0d0e1c6c201806101a2040c06080c904ee09140784103862233f406040eb887214742938cca818300cc3648301067a350a046c1091dcd01be6c98ce2802b2f3c18880eb05c21e848f5844f038a022c00a835b06b20f241e885d90bca0afc0e8808d1d2603fc060810300dd03060608971045e259207fcf91073a42d2075c0210bca01c40898033022a03fc151841f0cd619bc7ce912701d504565f28bf1036a3022089cbb30a3a2eda080c10120950086010851d19a5008661a8021187d02ae04a80ab021903060d188d681570c4c04a80ab01820714773840b1c56362465b8add1b61030608883130156030420682a300ae00cc345868f1cba1a1c13089c302fa05140d38175022614741f841139b6606147174111997a147465c40f18d1e1a1c3458e5d0066405c78940c1812a3b9a055c0f1038a30c428e8c2c80a301440608bb518822ffc05580e2821b38cc6178cbb242a36d2084c4030bca047c7d58919209644da073d0591eae12d2028c051018302548a440518182039c0288175058e005a028c40b18722ec45fd805117d5022e22791eb05c2486c045839d2095040e518840f148d03060608e5d0e32010c19f40ab9cba1c64055833e82030aec1ce40ff88162f2a078cbaf18622fa40288bf881cf0cfc38c8e5d174200cc8628bbf030a2f42060cbaf1862038c5fc40bd881634ea058c40b1c7102ae2058c3680b3102c714404388163be201bc0370d922ef200fc45f14fd002e005801f005b00ac597401f8016010c1f2801f005a016459d806d1672148c59b405995da41ac584402d80122cea00fc3e515da00b400f80e7082202ac1d5807d063a01640608519016102ae19682e1073a0eac27a807d074a138406f80ab201e0ff420180bc81cf00b4073801e80b30c7402c40e781ce1044584831d00b2147490a8b5c81cf0cb402983a510ce037c783807301ce0c4c30a91d481cf2c2459c869f165100b600f83ab0822039c2088b3516120c7459b851d067600b459440e780fa02f605e80c1a1ee) (ReplayFast.packedGroup 6 0xf45e985e50aa20202007c005001a003c05991fb179d003e00680b3000a006403b8015000a0f945e8801b08ee0044007817d01a2140c45082770595006e00d80d1001d006e20f82a31e860044007817d1e063bfc18581f100620b2a00cc01d179d003600a8005001a478c7ca878521ba0c54004839908363d6c38d90790726332a006cba1001a00640768bd08033001418f80f50021003e18f874b1de2003c77b400d800a00341678ba0801b00ac00d8005059e005415a83e5063e1c8c006810f003230f451b8a331472011c1988bfd032e0ce429281ab004f183473f82010bc217541b6854f1e3601fa00cc00d000a005400d82cf07ca0064292841b17a2074c5e94019821e001418f8723006600ac00d82cf07be0a9419c91070f5219ec841871b0e3204dc0fe817d1cba054477b86bd00f209cc35786cd22062a1c06c818b1452290404b901b065a11dc0858049013625da006c005063e1c8c00d82cf002a0ad400c8c3d146e28cc5728ce3001a0ae429286fd0356397480686ee80330c7c16784d307ca009c2928037087a39f404186fd0dfe023c72e8ef70076034400c9133019a05ea01dc2a322a2137c601403788362fb40e98bee804f0c7c39183391e3a19ec21e8a130089007625f8519063a1df4390874f23561c6472e87231e9600cc88387a90cf6420c77b807903fa035a00dc005059e1df438c8e5d0036038c5d0401b859e2efa00ac005002a00248f18005003600740598eea803b02cc00a8009000a28bc5168baf185e1c8c5fc804321a61c6c8cb81968037006c00a8005001200744438bb4803b10441aa88871ec203bc1dc401b802a002427a8005145e28b45d780b5185e0c7c3918c2d08ee2fe4008817d1ca630cc29291a7001a065a00ac005002a34d44438c5c802b0c74002801523d23e5200ac0052326005200cc0330d0a1a644e191c7218900565d7831d0c2200460198e6d20be00cc8618e6d001f0e24814869880170c44399871705c2003c00c8587058227d401d4007819a222a002c005000e2cb2002c007005a001c1f2800516122bb40368009166e0c7c90c8b38800b001c584800716762bb418f9215165100060c28519097e0c7c3be90830e361c6400286c71cba00040b8809b00c9001e0058007002a004400d802b00120f9400e8c911bb60b9418f80272432011a013c31f0056009c8cf8dd6804f00246ed841b03a63774292918e803b002c00380150022006c00483e5003a326c0138c9901b6015c2dd92190d1a0c6c38d8c97234e39fc64f40278012326c02b868d0e36469c86581fb193d00760058007002a004400d800907ca343c00e802700660c7c90c8037010e368201bd2191dce105c0d5401d803a009e02b868d0e36432c685401d803a009c01acfdd0d31009e72584770732106c1978f050ede00e418f82611dee05f40688eff007e3d34268836d232100761cc841b065e3c143b784770072056c18f800900ae1a2c72e82611dee05f40688f031dfe3d34267836d017e03dc0bd91d6803732540198d9d063e00246f58ed71dce37bc20580871bcd00460058007002a00440158009003600741748027194e32a43ed852318e647dc63f843309823962013c02b0012347418f802b2432346a00ec00b000e0054008801b07ca00748178009005632a48d390cb195a059c652401d800e002c00a80110056002468e831f0056015c7738ed70d16102c72e8d1900560074690401b8056328c015831f0012381c02b8ee71dae1a2c2058e0b1cba0074701401187ca01b4004801b004e316c0088009063e0232008c06d0012350462d8009006a004409d88b2806b00240198ee3029e3392013c3e500da006c01380350186486418d8c56806b0f9403680352342330201ac31f1dce102c69c402786220cbc1cc841b0ede3c140138523006e152c0618c4b0982015c77d86930b760ffc7778cfd1e3e0f4c26d80cd043a0c341ac8433006a2e1c04440378a461f6c4598c6d0982015c77d868d0b761c6c73f839318f5009e0368c5900ae1a2c72e88b30a4a00746a2401b8012006c699401d863e098407c8ef68037007400d810f004e148c90c88b31495009e65c8ad715a6389c6d981972195006e00d8cb90416389a00ec01d0a4633c4260805711663bec34685bb0e3639fc1c98cbe803b32e46d9831f0066021c76b8e3080371f6c29188b318ed00560058007178601dc1f28bc900122f3c0208015016601b41978311179a148c19c87190e3a3974343803702e61d84029839f21261344267801b0bfa034477b8ba08037006c013807302560072020c009179e0054059806d065e0c445e6852306721c6438e8e5d0d0e00dc2a5876100a60e7c064803101ba0c1c00d807302564062018c39f00a60cbc13b85fd00c601cc0f4901880272ecc0098bdf153a30d200ac32f06220e6420d8f05002a0334777888b0bde0d644fa80bf1e360064011847d115610c474a82dc802b03b400a831f174100560368bcd0a460ce438d871d1dc21a1c01b8011177e2f040ac8bd28023152c017839908360cbc782806d1cfe0a8c100860d0baa45ac1b688b708be44a403383ee800f0044688831d000e002c0088015178600c48f4854080630f940188041009605dc84480cd01e6005c66d404b806201040258cdb0196016c05c817501e6005a025c031062a))) (q (q (ReplayFast.packedGroup 5 0x14c1cf82f680870f9403640398026041c018402b808600aa00ac015076200e2022c35b2021010e002832b001e00c40c286d0804b0e940128866806f478c01b4001800206b2020c00105e500fe0008cfa807b0004693403b800234a201cc0011c3500de0008d06806700045394031800233ba016c0011a4900ae0008d2a80430004696401d800229d200dc00114dd00660008cd0802f000468a401580023612009c00119bd00460008c52801f0004598400d8002348a002c001178d000e2218e48800300340168003001a0014000800f0012005a007c01702ee003c2f882132112004a007cc4716110006002800d0006003c000800923c62bbc575831f0022006c1cb840b00410046002800d0006003c000800923c600441f28005001a000c00780010ede106c0048b0313d203341d58297044e122c23b81d300722c1c0ad84170a4a24544c588e9139603140fb81550d861aaa000c01523c62c945758b0500022c0a00ac0cd0be242240bb80f30027025400a8c4920f20cdc5cc840f173d003e0068005001e002400c800923c62bbc5758395063e1044010400f801a003c0024011a3c60f3457591ad1605003e59d8b25001e41e438d868d15da3da4599400f856a003a000c00115e5000e006800507ca004c00e80030022005e8f18aec80230e7c0648a09002e004200dcaff059e2e5a008c39f0192282400a800900222c9c18b843b191e2e7a00ac2b51f2a0052008caff052a2d32001c01d001a00140018b3f19fe006c027831b072e00245b48b5309861c3c3508b11030a3f92001c01d0026003400283e500222bbc5798aff009e084418d839715d6034c0018b0500122c0c260870f0d521b2c87780a680070e5c18d804f0986061438786a10d52000a008d15723c600440ba8ecd086647cc00b4011a3c63e54004884d00222d3a00ec0130732106c00e80c901be01444ff90ff00e638b455483fd07f60c0c19a401d800a007400682cf15d90076009800d000a00748f18b02803b0074015817508362bb41cc8315056a3b347ca90dd00aa10cc245914305d62502015c00900560074576884d1f2900ae5788b49161a428c5a7401d81462bb2009c013001a001400e801880432c0c1528747066d00768f1888715d5006e1cd8af480332bf41678b8e8027001400680090025005601e8b068027004c57e8ecf1dd5004e11a8b3b0023051c7ca400f9f2a01ac057400d802a0014006800f23c6002404a8f95091602143c280eb2291003e5d0800d002a0014007800917a2004400480b300260084070833880270c5401980b3083e179467e8013013e035477b80bb17f500460048bd1056a) (ReplayFast.packedGroup 4 0xd6478d8023000602fa00ac325054e013436e84bd0dd5004e002801500260074006401f81be0f940124015801e004c00580151cfe0a8c09785651eaa26d42fd805b09a20e8c34587fb0ee2397402f4015801e002c7aa80131cfe16ec20e82a314fa00dc00c801f002a015c77686910e4e0b5200fc02f1cfe0a8c09785650b36075c894860d083a22dc7aa83e502e6175c112801f04b20e8488d4013801600f4009809d004e005a009c00f006e002c00283b1004200c40098521098200a477d85c3007d009e198839908363c141f28026805300bc81f83310732106c782831107ca0a5c00383f513e9002e005803a803706dc022400b800a00dc00583e500da00a2005c02d0016001400d801d804200f401885c10a42416a00dc623001610141c88005001e017401f8329052e00f4019801b00620ec477680570da2004c04980910d1605fc74681730fbe4082005c00d000a0f9401b801d001600a6007802d002e00a42e6401d806e003c0238035006e0c441f28053073e032401e801d00420ec429080130062130477d8e590b7610cc1ec83db23f20cbc1e1404787ca0a8c20f8a7d008e00d600c802d006a19f2023c41f062233f43988045007a17542f08359065e0ec42a78013089647e2022c31100a61cc402384cf008900de01b8004808f)) (q (ReplayFast.packedGroup 2 0xe5400a868a800f000c00640018662037c1d28f551e0e001c01f800100b61a2c34786910e121a1c393800d0b92008400b8413064a45e41e04007803e138402b820f0d2619e40188039214d000e02183e506620e6420d8f050036000c01f804100b61a2c3c3801680070cc420d83991e0a0c44003835b13ea) (ReplayFast.packedGroup 1 0x4401580090076004c00580370086003c00280030002001c01b804300160cc400c801700ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24287 : (runProg 6 (evenMask 217) (s24287,get4 s24287 0) p24287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h22 h24 h36 h38 h44 h72 h74 h80 h85 h88 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24287 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4432 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1421 91),(R Z6016 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,(R (R Z6969 u70 70) u85 85),Z2434,Z2434⟩,⟨Z3219,(R Z7775 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z541 91),Z4676,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1592 91),(R (R Z6230 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2641,(R (R (R Z7099 u71 71) u85 85) u104 104),Z2641,Z2641⟩,Z3341⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5191,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1895 101),(R (R Z6727 u68 68) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,(R (R Z7244 u10 10) u74 74),Z2830,Z2830⟩,Z3635⟩,⟨⟨Z1161,(R Z5712 u36 36),Z1161,Z1161⟩,⟨(R u44 Z2229 44),(R (R Z6857 u68 68) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7534,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4500 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1496,(R Z6061 u70 70),Z1496,Z1496⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7010 u70 70) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3263,(R Z7811 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z640,Z4722,Z640,Z640⟩,⟨(R u80 Z1651 80),Z6536,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2675,(R (R Z7137 u71 71) u104 104),Z2675,Z2675⟩,Z3390⟩,⟨⟨Z923,(R Z5412 u120 120),Z923,Z923⟩,⟨(R u37 Z1969 37),(R (R Z6746 u68 68) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2870,(R (R Z7264 u10 10) u74 74),Z2870,Z2870⟩,Z3694⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5757 u36 36) u120 120),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z6884 u10 10) u70 70) u71 71) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R Z7593 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4546,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1526 u22 22),(R Z6095 u70 70),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2568,(R Z7034 u70 70),Z2568,Z2568⟩,⟨Z3279,Z7847,Z3279,Z3279⟩⟩,⟨⟨Z691,(R Z5078 u36 36),Z691,Z691⟩,⟨Z1760,(R Z6571 u104 104),Z1760,Z1760⟩,⟨(R u37 Z2710 37),(R Z7163 u71 71),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3510⟩,⟨⟨(R u91 Z980 91),(R (R Z5467 u22 22) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2067 57),(R Z6769 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),(R (R Z7287 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3789⟩,⟨⟨Z1329,Z5789,Z1329,Z1329⟩,⟨(R Z2355 u38 38),(R (R (R Z6906 u10 10) u70 70) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3172,(R Z7629 u85 85),Z3172,Z3172⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4588 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1551,(R Z6166 u71 71),Z1551,Z1551⟩,⟨Z2588,(R Z7054 u71 71),Z2588,Z2588⟩,Z3303⟩,⟨⟨(R u80 Z757 80),Z5145,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1847,Z6675,Z1847,Z1847⟩,⟨Z2784,(R (R Z7209 u10 10) u74 74),Z2784,Z2784⟩,Z3579⟩,⟨⟨Z1030,(R Z5594 u120 120),Z1030,Z1030⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6817 u68 68) u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2955 57),(R Z7373 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3839⟩,⟨⟨(R u91 Z1384 91),(R Z5870 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2386,(R Z6931 u70 70),Z2386,Z2386⟩,⟨Z3196,(R Z7743 u104 104),Z3196,Z3196⟩,(R Z4328 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4456 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1427 91),(R (R Z6030 u70 70) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R Z6990 u70 70),Z2438,Z2438⟩,⟨Z3239,Z7785,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z557 91),Z4684,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1606,Z6362,Z1606,Z1606⟩,⟨Z2646,(R Z7119 u71 71),Z2646,Z2646⟩,Z3359⟩,⟨⟨(R u65 Z859 65),(R Z5373 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1899 101),(R (R (R (R Z6731 u10 10) u68 68) u71 71) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,(R (R Z7251 u10 10) u74 74),Z2852,Z2852⟩,Z3642⟩,⟨⟨Z1168,Z5732,Z1168,Z1168⟩,⟨(R u44 Z2236 44),(R (R Z6862 u68 68) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3052,Z7552,Z3052,Z3052⟩,Z3951⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4516 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1501,(R Z6067 u70 70),Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R (R Z7015 u70 70) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,Z7834,Z3267,Z3267⟩⟩,⟨⟨Z650,Z4732,Z650,Z650⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6546,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2683,(R Z7142 u71 71),Z2683,Z2683⟩,Z3449⟩,⟨⟨Z929,(R Z5436 u22 22),Z929,Z929⟩,⟨(R u37 Z1973 37),(R (R (R (R Z6751 u10 10) u68 68) u74 74) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2881 u24 24),(R (R (R Z7269 u10 10) u74 74) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3747⟩,⟨⟨Z1254,(R Z5768 u36 36),Z1254,Z1254⟩,⟨(R u101 Z2322 101),(R (R Z6891 u70 70) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R (R Z7607 u85 85) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z194,(R Z4560 u36 36),Z194,Z194⟩,⟨Z1533,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1533,Z1533⟩,⟨Z2574,(R (R (R Z7039 u10 10) u71 71) u74 74),Z2574,Z2574⟩,Z3283⟩,⟨⟨(R u80 Z701 80),Z5085,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨(R u101 Z2729 101),(R Z7169 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3524⟩,⟨⟨Z993,(R Z5491 u22 22),Z993,Z993⟩,⟨(R u121 Z2100 121),(R (R Z6793 u68 68) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),(R (R Z7291 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3816⟩,⟨⟨Z1351,Z5820,Z1351,Z1351⟩,⟨Z2367,(R (R (R Z6911 u10 10) u70 70) u74 74),Z2367,Z2367⟩,⟨Z3178,Z7693,Z3178,Z3178⟩,(R Z4276 u36 36)⟩⟩,⟨⟨⟨Z406,(R Z4608 u120 120),Z406,Z406⟩,⟨(R u27 Z1559 27),(R (R Z6194 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2593,(R Z7064 u71 71),Z2593,Z2593⟩,(R Z3312 u120 120)⟩,⟨⟨(R u80 Z806 80),(R Z5174 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6698,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2800 u120 120),(R (R (R Z7216 u10 10) u74 74) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3598⟩,⟨⟨(R Z1063 u22 22),(R Z5648 u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2170,(R Z6837 u68 68),Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R Z7491 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3860⟩,⟨⟨(R u91 Z1389 91),(R (R Z5956 u68 68) u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,(R Z6953 u70 70),Z2409,Z2409⟩,⟨Z3200,Z7755,Z3200,Z3200⟩,(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1455,(R Z6046 u70 70),Z1455,Z1455⟩,⟨(R u44 Z2446 44),(R Z6997 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3247,Z7790,Z3247,Z3247⟩⟩,⟨⟨(R u44 Z574 44),(R Z4696 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6386,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2651,(R Z7128 u71 71),Z2651,Z2651⟩,Z3376⟩,⟨⟨Z898,(R (R Z5378 u36 36) u120 120),Z898,Z898⟩,⟨(R u101 Z1936 101),(R (R Z6737 u68 68) u71 71),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2856 u120 120),(R (R Z7255 u10 10) u74 74),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3651⟩,⟨⟨(R u88 Z1183 88),Z5737,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z2278 37),(R Z6872 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3093,Z7564,Z3093,Z3093⟩,Z4088⟩⟩,⟨⟨⟨Z88,Z4528,Z88,Z88⟩,⟨Z1507,(R Z6084 u70 70),Z1507,Z1507⟩,⟨Z2537,(R Z7025 u70 70),Z2537,Z2537⟩,⟨Z3271,Z7839,Z3271,Z3271⟩⟩,⟨⟨Z666,(R Z5018 u36 36),Z666,Z666⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6556,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u120 120),(R (R Z7147 u71 71) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3463⟩,⟨⟨Z933,(R (R Z5450 u22 22) u120 120),Z933,Z933⟩,⟨(R u101 Z1998 101),(R (R (R (R Z6756 u10 10) u68 68) u74 74) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),(R (R Z7279 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3756⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z5774 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2341,(R (R Z6896 u70 70) u71 71),Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R Z7618 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4166⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4570 u36 36),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1543,(R (R Z6118 u71 71) u85 85),Z1543,Z1543⟩,⟨Z2580,(R (R (R Z7044 u10 10) u71 71) u74 74),Z2580,Z2580⟩,Z3290⟩,⟨⟨Z724,(R (R Z5092 u22 22) u36 36),Z724,Z724⟩,⟨Z1791,(R Z6627 u104 104),Z1791,Z1791⟩,⟨(R u101 Z2740 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3540⟩,⟨⟨(R Z1011 u24 24),(R (R Z5504 u22 22) u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2117,(R Z6805 u68 68),Z2117,Z2117⟩,⟨(R u57 Z2947 57),Z7344,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3825⟩,⟨⟨(R Z1358 u74 74),(R Z5849 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2374,(R (R (R Z6915 u10 10) u70 70) u74 74),Z2374,Z2374⟩,⟨Z3184,Z7719,Z3184,Z3184⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4650,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1566 27),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2618,(R Z7085 u71 71),Z2618,Z2618⟩,Z3317⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5179 u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u37 Z1885 37),(R (R Z6717 u68 68) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,(R (R (R Z7221 u10 10) u74 74) u85 85),Z2804,Z2804⟩,Z3614⟩,⟨⟨Z1068,(R Z5665 u36 36),Z1068,Z1068⟩,⟨Z2214,(R Z6843 u68 68),Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7512,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3868⟩,⟨⟨(R u27 Z1396 27),(R Z5966 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R (R Z6960 u70 70) u85 85),Z2418,Z2418⟩,⟨Z3204,Z7759,Z3204,Z3204⟩,(R Z4364 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4486,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1483,(R (R Z6051 u70 70) u85 85),Z1483,Z1483⟩,⟨Z2464,(R Z7003 u70 70),Z2464,Z2464⟩,⟨Z3258,(R Z7803 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z621,(R Z4712 u120 120),Z621,Z621⟩,⟨(R u88 Z1647 88),(R Z6426 u85 85),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2658,(R Z7133 u71 71),Z2658,Z2658⟩,Z3384⟩,⟨⟨Z913,(R Z5404 u120 120),Z913,Z913⟩,⟨(R u37 Z1959 37),(R (R Z6742 u68 68) u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2862,(R (R Z7260 u10 10) u74 74),Z2862,Z2862⟩,Z3689⟩,⟨⟨(R u88 Z1232 88),Z5750,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2304 101),(R Z6876 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),(R Z7588 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4539 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1516,(R Z6088 u70 70),Z1516,Z1516⟩,⟨Z2554,(R Z7029 u70 70),Z2554,Z2554⟩,⟨Z3275,Z7843,Z3275,Z3275⟩⟩,⟨⟨Z671,Z5029,Z671,Z671⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6564,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R Z2698 u120 120),(R Z7159 u71 71),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3495⟩,⟨⟨(R u27 Z945 27),(R Z5461 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z6761 u10 10) u68 68) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7283 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3780⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z6900 u70 70) u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R Z7623 u85 85),Z3155,Z3155⟩,Z4188⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z4576 u36 36) u120 120),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1547,(R Z6152 u71 71),Z1547,Z1547⟩,⟨Z2584,(R (R (R Z7049 u10 10) u71 71) u74 74),Z2584,Z2584⟩,Z3296⟩,⟨⟨(R Z747 u16 16),Z5131,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1812,Z6661,Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R (R (R Z7202 u10 10) u74 74) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3568⟩,⟨⟨Z1019,(R Z5544 u36 36),Z1019,Z1019⟩,⟨Z2148,(R (R (R Z6810 u68 68) u85 85) u104 104),Z2148,Z2148⟩,⟨(R u57 Z2951 57),Z7364,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3832⟩,⟨⟨(R u91 Z1380 91),Z5854,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R Z6923 u70 70),Z2379,Z2379⟩,⟨Z3192,Z7737,Z3192,Z3192⟩,(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u27 Z518 27),Z4662,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1584 91),(R (R Z6218 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,(R Z7090 u71 71),Z2627,Z2627⟩,Z3326⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5187 u120 120),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1891 101),(R (R Z6722 u68 68) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2813,(R (R Z7239 u10 10) u74 74),Z2813,Z2813⟩,Z3619⟩,⟨⟨Z1139,(R Z5703 u120 120),Z1139,Z1139⟩,⟨(R Z2221 u108 108),(R Z6850 u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7526,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3880⟩,⟨⟨(R u27 Z1400 27),(R (R Z5997 u68 68) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,(R (R Z6965 u70 70) u85 85),Z2430,Z2430⟩,⟨Z3208,Z7764,Z3208,Z3208⟩,(R Z4408 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4438,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1422 91),(R Z6022 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,(R (R Z6970 u70 70) u85 85),Z2435,Z2435⟩,⟨Z3220,Z7782,Z3220,Z3220⟩⟩,⟨⟨(R u91 Z546 91),(R Z4678 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1596 91),Z6238,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2642,(R (R Z7101 u71 71) u85 85),Z2642,Z2642⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5248 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1896 101),(R (R Z6728 u68 68) u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,(R (R Z7245 u10 10) u74 74),Z2847,Z2847⟩,Z3637⟩,⟨⟨Z1162,(R (R Z5713 u36 36) u120 120),Z1162,Z1162⟩,⟨(R u44 Z2230 44),(R (R Z6858 u68 68) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7538,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4504,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1498 u85 85),(R Z6063 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),(R (R Z7011 u70 70) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,(R Z7814 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z642,Z4724,Z642,Z642⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6538 u104 104),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2677,(R Z7139 u71 71),Z2677,Z2677⟩,Z3441⟩,⟨⟨Z924,(R Z5431 u22 22),Z924,Z924⟩,⟨(R u37 Z1970 37),(R (R Z6747 u68 68) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2871,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2871,Z2871⟩,Z3696⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5758 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u101 Z2316 101),(R (R Z6885 u70 70) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R Z7595 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4144⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4548,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1527,(R Z6097 u70 70),Z1527,Z1527⟩,⟨Z2570,(R Z7035 u70 70),Z2570,Z2570⟩,⟨Z3280,Z7848,Z3280,Z3280⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5082,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1761,(R Z6572 u104 104),Z1761,Z1761⟩,⟨(R u37 Z2716 37),(R Z7165 u71 71),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3512⟩,⟨⟨Z985,(R (R (R Z5469 u22 22) u36 36) u120 120),Z985,Z985⟩,⟨(R u57 Z2083 57),(R Z6770 u68 68),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2939 121),(R (R Z7288 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3792⟩,⟨⟨(R Z1330 u10 10),Z5793,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2356,(R (R (R Z6907 u10 10) u70 70) u74 74),Z2356,Z2356⟩,⟨Z3173,(R Z7632 u85 85),Z3173,Z3173⟩,Z4266⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4592,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1552,(R (R Z6178 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2590,(R Z7058 u71 71),Z2590,Z2590⟩,Z3306⟩,⟨⟨(R u80 Z760 80),(R (R Z5153 u36 36) u120 120),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6694,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2788,(R (R Z7211 u10 10) u74 74),Z2788,Z2788⟩,Z3589⟩,⟨⟨(R u88 Z1033 88),Z5601,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6829 u68 68),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u57 Z2956 57),(R Z7375 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3854⟩,⟨⟨(R u91 Z1385 91),(R Z5871 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R (R Z6946 u70 70) u85 85),Z2389,Z2389⟩,⟨Z3197,(R Z7744 u104 104),Z3197,Z3197⟩,(R (R Z4330 u22 22) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4460,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1429 91),(R (R Z6031 u70 70) u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2440 44),(R (R Z6993 u70 70) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3240,Z7786,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z558 91),Z4686,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6366,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2647,(R Z7122 u71 71),Z2647,Z2647⟩,Z3372⟩,⟨⟨(R u65 Z866 65),(R Z5375 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1901 101),(R (R Z6732 u68 68) u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),(R (R Z7252 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3644⟩,⟨⟨(R Z1170 u24 24),(R Z5734 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2239 44),(R Z6869 u68 68),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u44 Z3069 44),Z7555,(R u44 Z3069 44),(R u44 Z3069 44)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4520,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1503,(R (R Z6070 u70 70) u104 104),Z1503,Z1503⟩,⟨(R u121 Z2523 121),(R Z7022 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,Z7835,Z3268,Z3268⟩⟩,⟨⟨Z656,(R Z5013 u36 36),Z656,Z656⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6547,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2687,(R Z7143 u71 71),Z2687,Z2687⟩,Z3455⟩,⟨⟨Z930,(R Z5441 u22 22),Z930,Z930⟩,⟨(R u37 Z1974 37),(R (R (R Z6753 u10 10) u68 68) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2884 u24 24),(R (R (R Z7270 u10 10) u74 74) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3749⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5769 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R (R Z6892 u70 70) u71 71),Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R (R Z7608 u85 85) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4156⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4564 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1535,(R (R (R Z6104 u10 10) u71 71) u74 74),Z1535,Z1535⟩,⟨Z2577,(R (R (R (R Z7040 u10 10) u71 71) u74 74) u85 85),Z2577,Z2577⟩,Z3284⟩,⟨⟨Z707,(R Z5089 u22 22),Z707,Z707⟩,⟨(R Z1787 u36 36),Z6584,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2732 101),(R Z7172 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3525⟩,⟨⟨Z1003,(R Z5492 u22 22),Z1003,Z1003⟩,⟨(R u121 Z2102 121),(R (R Z6798 u68 68) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2943 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3817⟩,⟨⟨Z1355,(R Z5843 u120 120),Z1355,Z1355⟩,⟨Z2368,(R (R (R Z6912 u10 10) u70 70) u74 74),Z2368,Z2368⟩,⟨Z3180,Z7695,Z3180,Z3180⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4616,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1560 27),(R (R Z6196 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,(R Z7067 u71 71),Z2594,Z2594⟩,(R Z3314 u120 120)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5175,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z6713 u68 68) u70 70) u71 71),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R Z2801 u120 120),(R (R (R Z7217 u10 10) u74 74) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3602⟩,⟨⟨(R Z1065 u22 22),(R Z5649 u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u44 Z2175 44),(R Z6839 u68 68),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2976 121),(R (R Z7493 u85 85) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3861⟩,⟨⟨(R u91 Z1390 91),(R (R Z5958 u68 68) u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,(R Z6954 u70 70),Z2411,Z2411⟩,⟨Z3201,Z7756,Z3201,Z3201⟩,(R (R Z4354 u22 22) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1469,(R Z6047 u70 70),Z1469,Z1469⟩,⟨(R u44 Z2447 44),(R Z6999 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3251,Z7792,Z3251,Z3251⟩⟩,⟨⟨(R u44 Z585 44),Z4700,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6394,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2652,(R (R Z7129 u71 71) u104 104),Z2652,Z2652⟩,Z3378⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R Z5379 u36 36),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R u101 Z1937 101),(R (R Z6738 u68 68) u71 71),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2857 u120 120),(R (R Z7256 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3661⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5747 u120 120),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2284 37),(R Z6873 u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3096,Z7566,Z3096,Z3096⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4530,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1510,(R Z6085 u70 70),Z1510,Z1510⟩,⟨Z2541,(R Z7026 u70 70),Z2541,Z2541⟩,⟨Z3272,Z7840,Z3272,Z3272⟩⟩,⟨⟨Z668,Z5021,Z668,Z668⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6561,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),(R (R Z7148 u71 71) u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3488⟩,⟨⟨Z934,(R Z5452 u22 22),Z934,Z934⟩,⟨Z2019,(R (R (R Z6758 u10 10) u68 68) u74 74),Z2019,Z2019⟩,⟨(R u121 Z2930 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3763⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5775 u36 36) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2342,(R (R Z6897 u70 70) u71 71),Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R Z7619 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4572 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1544,(R Z6126 u71 71),Z1544,Z1544⟩,⟨Z2581,(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),Z2581,Z2581⟩,Z3291⟩,⟨⟨Z739,(R Z5100 u22 22),Z739,Z739⟩,⟨Z1799,Z6657,Z1799,Z1799⟩,⟨Z2753,(R (R Z7182 u10 10) u74 74),Z2753,Z2753⟩,Z3563⟩,⟨⟨Z1013,(R (R Z5505 u22 22) u120 120),Z1013,Z1013⟩,⟨Z2122,(R (R Z6807 u68 68) u85 85),Z2122,Z2122⟩,⟨(R u57 Z2948 57),Z7353,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3826⟩,⟨⟨(R u27 Z1377 27),Z5850,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R (R (R Z6916 u10 10) u70 70) u74 74),Z2376,Z2376⟩,⟨Z3186,(R Z7733 u104 104),Z3186,Z3186⟩,(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4652,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1570 27),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,(R Z7086 u71 71),Z2621,Z2621⟩,Z3319⟩,⟨⟨(R u80 Z813 80),Z5180,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6718 u68 68) u70 70) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2805 u120 120),(R (R (R Z7223 u10 10) u74 74) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3615⟩,⟨⟨(R u88 Z1132 88),(R (R Z5668 u36 36) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2217 u108 108),(R Z6845 u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),Z7522,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3874⟩,⟨⟨(R u27 Z1397 27),(R Z5974 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2424,(R (R Z6961 u70 70) u85 85),Z2424,Z2424⟩,⟨Z3205,Z7760,Z3205,Z3205⟩,(R Z4368 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1489,(R (R Z6052 u70 70) u85 85),Z1489,Z1489⟩,⟨(R u80 Z2465 80),(R Z7004 u70 70),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3259,(R Z7804 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z634,(R Z4714 u120 120),Z634,Z634⟩,⟨(R u80 Z1648 80),(R Z6434 u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2660,(R Z7134 u71 71),Z2660,Z2660⟩,Z3385⟩,⟨⟨Z918,Z5405,Z918,Z918⟩,⟨(R u37 Z1960 37),(R (R Z6743 u68 68) u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2864,(R (R Z7261 u10 10) u74 74),Z2864,Z2864⟩,Z3690⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5751,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z2307 101),(R Z6877 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),(R (R Z7589 u85 85) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4540 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1519,(R Z6089 u70 70),Z1519,Z1519⟩,⟨Z2557,(R Z7030 u70 70),Z2557,Z2557⟩,⟨Z3276,Z7844,Z3276,Z3276⟩⟩,⟨⟨Z679,Z5033,Z679,Z679⟩,⟨Z1752,Z6566,Z1752,Z1752⟩,⟨(R Z2699 u120 120),(R Z7160 u71 71),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3496⟩,⟨⟨(R u27 Z954 27),(R Z5462 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R Z6762 u10 10) u68 68) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3784⟩,⟨⟨Z1307,(R (R Z5783 u36 36) u120 120),Z1307,Z1307⟩,⟨(R Z2351 u38 38),(R (R (R Z6901 u10 10) u70 70) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R Z7625 u85 85),Z3158,Z3158⟩,Z4206⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R Z4578 u36 36),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1548,(R Z6154 u71 71),Z1548,Z1548⟩,⟨Z2585,(R (R (R Z7050 u10 10) u71 71) u74 74),Z2585,Z2585⟩,Z3297⟩,⟨⟨(R u80 Z751 80),(R Z5138 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1813,Z6663,Z1813,Z1813⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7205 u10 10) u74 74),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3572⟩,⟨⟨(R u88 Z1022 88),(R Z5548 u36 36),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2160,(R (R Z6812 u68 68) u85 85),Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z7365,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3833⟩,⟨⟨(R u91 Z1381 91),(R Z5857 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R (R Z6924 u70 70) u104 104),Z2380,Z2380⟩,⟨Z3193,Z7738,Z3193,Z3193⟩,(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u27 Z520 27),Z4664,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1586 91),(R (R Z6222 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,(R Z7094 u71 71),Z2630,Z2630⟩,Z3327⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5188 u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1892 101),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2815,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2815,Z2815⟩,Z3620⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5704 u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u44 Z2224 44),(R Z6851 u68 68),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7528,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3881⟩,⟨⟨(R u27 Z1401 27),(R (R Z5999 u68 68) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,(R (R Z6966 u70 70) u85 85),Z2431,Z2431⟩,⟨Z3209,Z7765,Z3209,Z3209⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4444,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1423 91),(R Z6026 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2436 44),(R Z6983 u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3233,Z7783,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z548 91),(R Z4680 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1597 91),Z6254,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2644,(R (R Z7103 u71 71) u85 85),Z2644,Z2644⟩,Z3352⟩,⟨⟨(R u80 Z826 80),Z5295,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1897 101),(R (R Z6729 u68 68) u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2849,(R (R Z7247 u10 10) u74 74),Z2849,Z2849⟩,Z3639⟩,⟨⟨Z1164,(R Z5714 u36 36),Z1164,Z1164⟩,⟨(R u44 Z2233 44),(R (R Z6859 u68 68) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7540 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z3890⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1499 u85 85),(R Z6064 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2493 57),(R (R Z7012 u70 70) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3265,(R Z7817 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z643,Z4726,Z643,Z643⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6540 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2681,(R Z7140 u71 71),Z2681,Z2681⟩,Z3443⟩,⟨⟨Z925,(R Z5432 u22 22),Z925,Z925⟩,⟨(R u37 Z1971 37),(R (R (R Z6748 u10 10) u68 68) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2873,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2873,Z2873⟩,Z3743⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z5761 u36 36),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u101 Z2317 101),(R (R (R Z6888 u70 70) u71 71) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R Z7599 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4148⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4552,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1530,(R Z6099 u70 70),Z1530,Z1530⟩,⟨Z2571,(R Z7036 u70 70),Z2571,Z2571⟩,⟨Z3281,Z7849,Z3281,Z3281⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5083,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1762,Z6577,Z1762,Z1762⟩,⟨(R u37 Z2719 37),(R Z7166 u71 71),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3517⟩,⟨⟨Z989,(R (R Z5470 u22 22) u36 36),Z989,Z989⟩,⟨(R u121 Z2093 121),(R (R Z6771 u68 68) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),(R (R Z7289 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3811⟩,⟨⟨(R Z1331 u10 10),Z5799,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2358,(R (R (R Z6908 u10 10) u70 70) u74 74),Z2358,Z2358⟩,⟨Z3174,Z7688,Z3174,Z3174⟩,Z4272⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4596,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1554 27),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2591,(R Z7059 u71 71),Z2591,Z2591⟩,Z3309⟩,⟨⟨(R Z776 u71 71),(R Z5154 u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6695,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2796,(R (R Z7212 u10 10) u74 74),Z2796,Z2796⟩,Z3591⟩,⟨⟨(R Z1039 u68 68),(R Z5610 u36 36),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z2168 u74 74),(R Z6830 u68 68),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2973 121),Z7384,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3858⟩,⟨⟨(R u91 Z1387 91),Z5872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R Z6948 u70 70),Z2392,Z2392⟩,⟨Z3198,(R Z7747 u104 104),Z3198,Z3198⟩,(R (R Z4332 u22 22) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4464,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u91 Z1430 91),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2441 44),(R Z6995 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3245,Z7788,Z3245,Z3245⟩⟩,⟨⟨Z560,Z4688,Z560,Z560⟩,⟨(R Z1628 u24 24),Z6378,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2648,(R Z7124 u71 71),Z2648,Z2648⟩,Z3373⟩,⟨⟨(R Z878 u85 85),(R Z5376 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z6734 u68 68) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2854 u120 120),(R (R Z7253 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3645⟩,⟨⟨(R Z1173 u24 24),Z5735,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2242 44),(R Z6870 u68 68),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3074,Z7559,Z3074,Z3074⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1504,(R Z6077 u70 70),Z1504,Z1504⟩,⟨(R u121 Z2525 121),(R Z7023 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3269,Z7836,Z3269,Z3269⟩⟩,⟨⟨Z660,(R Z5014 u36 36),Z660,Z660⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6550,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2688,(R Z7144 u71 71),Z2688,Z2688⟩,Z3456⟩,⟨⟨Z931,(R Z5443 u22 22),Z931,Z931⟩,⟨(R u101 Z1995 101),(R (R (R Z6754 u10 10) u68 68) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2914 57),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3750⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5770 u36 36) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2330,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2330,Z2330⟩,⟨(R u121 Z3138 121),(R (R Z7610 u85 85) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4160⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4566 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1536,(R Z6106 u71 71),Z1536,Z1536⟩,⟨Z2578,(R (R (R Z7042 u10 10) u71 71) u74 74),Z2578,Z2578⟩,Z3285⟩,⟨⟨(R u80 Z713 80),(R Z5090 u22 22),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1788 u36 36),Z6600,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2734 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3536⟩,⟨⟨Z1004,(R Z5493 u22 22),Z1004,Z1004⟩,⟨(R u121 Z2106 121),(R Z6801 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),Z7310,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3823⟩,⟨⟨(R Z1356 u74 74),(R Z5847 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2369,(R (R (R Z6913 u10 10) u70 70) u74 74),Z2369,Z2369⟩,⟨Z3181,Z7696,Z3181,Z3181⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4624,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1564 27),(R (R Z6198 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2600,(R (R Z7082 u71 71) u85 85),Z2600,Z2600⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z810 80),Z5176,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 Z1879 37),(R (R (R (R Z6714 u10 10) u68 68) u70 70) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2802 u120 120),(R (R (R Z7218 u10 10) u74 74) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3603⟩,⟨⟨(R Z1066 u22 22),Z5656,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨Z2207,(R (R Z6840 u68 68) u104 104),Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z7495 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3864⟩,⟨⟨(R u91 Z1393 91),(R (R Z5960 u68 68) u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R Z6957 u70 70),Z2414,Z2414⟩,⟨Z3202,Z7757,Z3202,Z3202⟩,(R (R Z4356 u22 22) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4474 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1470,(R (R Z6049 u70 70) u85 85),Z1470,Z1470⟩,⟨Z2449,(R Z7000 u70 70),Z2449,Z2449⟩,⟨Z3252,Z7793,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4704,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u88 Z1643 88),Z6398,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2654,(R Z7131 u71 71),Z2654,Z2654⟩,Z3380⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R Z5399 u120 120),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u101 Z1939 101),(R (R Z6739 u68 68) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2858,Z2858⟩,Z3663⟩,⟨⟨(R u88 Z1229 88),(R Z5748 u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u37 Z2285 37),(R Z6874 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3099 u108 108),(R Z7584 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4532,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1512,(R Z6086 u70 70),Z1512,Z1512⟩,⟨Z2548,(R Z7027 u70 70),Z2548,Z2548⟩,⟨Z3273,Z7841,Z3273,Z3273⟩⟩,⟨⟨Z669,Z5022,Z669,Z669⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,⟨(R Z2696 u120 120),(R (R Z7151 u71 71) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3489⟩,⟨⟨Z935,(R (R Z5454 u22 22) u36 36),Z935,Z935⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R (R Z6759 u10 10) u68 68) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3775⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5776 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2345,(R (R Z6898 u70 70) u71 71),Z2345,Z2345⟩,⟨(R u121 Z3149 121),(R Z7620 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4180⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R (R Z4574 u36 36) u120 120),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1545,(R (R Z6138 u71 71) u104 104),Z1545,Z1545⟩,⟨Z2582,(R (R (R Z7047 u10 10) u71 71) u74 74),Z2582,Z2582⟩,Z3293⟩,⟨⟨Z740,(R Z5117 u36 36),Z740,Z740⟩,⟨Z1808,Z6658,Z1808,Z1808⟩,⟨Z2754,(R (R Z7184 u10 10) u74 74),Z2754,Z2754⟩,Z3564⟩,⟨⟨(R Z1014 u24 24),(R Z5507 u22 22),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z2128 44),(R (R Z6808 u68 68) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2949 57),(R Z7354 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3829⟩,⟨⟨(R u91 Z1378 91),Z5851,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,(R (R Z6919 u70 70) u85 85),Z2377,Z2377⟩,⟨Z3187,Z7735,Z3187,Z3187⟩,Z4304⟩⟩,⟨⟨⟨(R Z455 u74 74),(R Z4658 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1571 27),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,(R (R Z7087 u71 71) u104 104),Z2623,Z2623⟩,Z3322⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5183 u120 120),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1889 101),(R (R Z6720 u68 68) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2806,Z2806⟩,Z3616⟩,⟨⟨(R u88 Z1134 88),Z5691,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2219 u108 108),(R Z6846 u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7523 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3875⟩,⟨⟨(R u27 Z1398 27),(R (R Z5978 u68 68) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2427,(R (R Z6962 u70 70) u85 85),Z2427,Z2427⟩,⟨Z3206,Z7761,Z3206,Z3206⟩,(R Z4384 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4490,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1494 u85 85),(R Z6057 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u80 Z2471 80),(R Z7005 u70 70),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3260,(R Z7807 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z637,(R Z4716 u120 120),Z637,Z637⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6442 u85 85),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2662,(R Z7135 u71 71),Z2662,Z2662⟩,Z3386⟩,⟨⟨Z920,(R Z5408 u120 120),Z920,Z920⟩,⟨(R u37 Z1961 37),(R (R Z6744 u68 68) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2865,(R (R Z7262 u10 10) u74 74),Z2865,Z2865⟩,Z3691⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5752,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z2310 101),(R Z6879 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3103 u108 108),(R Z7591 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4542,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1524 u22 22),(R Z6091 u70 70),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2560,(R Z7032 u70 70),Z2560,Z2560⟩,⟨Z3277,Z7845,Z3277,Z3277⟩⟩,⟨⟨Z680,Z5039,Z680,Z680⟩,⟨Z1758,(R Z6569 u104 104),Z1758,Z1758⟩,⟨Z2700,(R Z7161 u71 71),Z2700,Z2700⟩,Z3508⟩,⟨⟨(R u91 Z971 91),(R (R Z5464 u22 22) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R (R Z6763 u10 10) u68 68) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2935 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3786⟩,⟨⟨Z1318,(R (R Z5784 u36 36) u120 120),Z1318,Z1318⟩,⟨(R Z2353 u38 38),(R (R (R Z6903 u10 10) u70 70) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3160,(R Z7626 u85 85),Z3160,Z3160⟩,Z4212⟩⟩,⟨⟨⟨Z317,(R Z4580 u36 36),Z317,Z317⟩,⟨Z1549,(R Z6158 u71 71),Z1549,Z1549⟩,⟨Z2586,(R (R (R Z7051 u10 10) u71 71) u74 74),Z2586,Z2586⟩,Z3300⟩,⟨⟨(R u80 Z753 80),Z5141,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1814,Z6670,Z1814,Z1814⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7206 u10 10) u74 74),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3574⟩,⟨⟨(R u88 Z1026 88),Z5569,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z2164 u108 108),(R (R Z6814 u68 68) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2953 57),Z7366,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3835⟩,⟨⟨(R u91 Z1382 91),(R Z5863 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R Z6927 u70 70),Z2381,Z2381⟩,⟨Z3194,Z7740,Z3194,Z3194⟩,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u27 Z522 27),Z4668,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1590 91),(R (R Z6225 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R (R Z7097 u71 71) u85 85),Z2632,Z2632⟩,Z3331⟩,⟨⟨(R u80 Z819 80),(R Z5189 u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 Z1893 101),(R (R Z6725 u68 68) u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2827,(R (R Z7242 u10 10) u74 74),Z2827,Z2827⟩,Z3632⟩,⟨⟨Z1148,(R Z5709 u36 36),Z1148,Z1148⟩,⟨(R u44 Z2226 44),(R Z6852 u68 68),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7529,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3882⟩,⟨⟨(R u27 Z1402 27),(R Z6006 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,(R (R Z6967 u70 70) u85 85),Z2432,Z2432⟩,⟨Z3210,Z7766,Z3210,Z3210⟩,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4446,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1424 91),(R (R Z6029 u70 70) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R Z6988 u70 70),Z2437,Z2437⟩,⟨Z3234,Z7784,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z554 91),Z4682,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1598 91),(R Z6350 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2645,(R Z7118 u71 71),Z2645,Z2645⟩,Z3353⟩,⟨⟨(R u1 Z836 1),Z5360,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1898 101),(R (R Z6730 u68 68) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2850,Z2850⟩,Z3641⟩,⟨⟨Z1167,(R Z5716 u36 36),Z1167,Z1167⟩,⟨(R u44 Z2235 44),(R (R Z6861 u68 68) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7544 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4514 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1500,(R Z6065 u70 70),Z1500,Z1500⟩,⟨(R u57 Z2499 57),(R (R Z7014 u70 70) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3266,Z7833,Z3266,Z3266⟩⟩,⟨⟨Z644,Z4728,Z644,Z644⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6545,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2682,(R Z7141 u71 71),Z2682,Z2682⟩,Z3446⟩,⟨⟨Z927,(R (R Z5433 u22 22) u36 36),Z927,Z927⟩,⟨(R u37 Z1972 37),(R (R (R Z6750 u10 10) u68 68) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2876,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2876,Z2876⟩,Z3746⟩,⟨⟨(R (R u88 Z1249 88) u120 120),(R Z5765 u36 36),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u101 Z2320 101),(R (R Z6890 u70 70) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z7600 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z4556 u36 36),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1531,(R Z6100 u70 70),Z1531,Z1531⟩,⟨Z2573,(R (R (R Z7037 u10 10) u71 71) u74 74),Z2573,Z2573⟩,Z3282⟩,⟨⟨(R u80 Z700 80),(R Z5084 u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1763,Z6579,Z1763,Z1763⟩,⟨(R u37 Z2720 37),(R Z7168 u71 71),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3519⟩,⟨⟨Z992,(R (R Z5490 u22 22) u120 120),Z992,Z992⟩,⟨(R u121 Z2096 121),(R Z6773 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3813⟩,⟨⟨Z1344,(R Z5813 u120 120),Z1344,Z1344⟩,⟨Z2366,(R (R (R (R Z6909 u10 10) u70 70) u74 74) u104 104),Z2366,Z2366⟩,⟨Z3175,Z7691,Z3175,Z3175⟩,(R Z4274 u36 36)⟩⟩,⟨⟨⟨Z326,Z4598,Z326,Z326⟩,⟨(R u27 Z1558 27),(R (R Z6190 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,(R Z7062 u71 71),Z2592,Z2592⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5172,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6696,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2797,(R (R Z7213 u10 10) u74 74),Z2797,Z2797⟩,Z3595⟩,⟨⟨Z1053,Z5636,Z1053,Z1053⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z6833 u68 68),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2974 121),Z7394,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3859⟩,⟨⟨(R u91 Z1388 91),Z5939,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,(R Z6950 u70 70),Z2403,Z2403⟩,⟨Z3199,Z7754,Z3199,Z3199⟩,(R Z4346 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1447,(R Z6038 u70 70),Z1447,Z1447⟩,⟨Z2443,(R Z6996 u70 70),Z2443,Z2443⟩,⟨Z3246,Z7789,Z3246,Z3246⟩⟩,⟨⟨Z565,Z4690,Z565,Z565⟩,⟨(R Z1629 u16 16),Z6382,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2649,(R Z7127 u71 71),Z2649,Z2649⟩,Z3375⟩,⟨⟨Z883,(R Z5377 u36 36),Z883,Z883⟩,⟨(R u101 Z1904 101),(R (R (R Z6735 u68 68) u71 71) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2855 u120 120),(R (R Z7254 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3649⟩,⟨⟨(R u88 Z1181 88),Z5736,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2276,(R Z6871 u68 68),Z2276,Z2276⟩,⟨Z3089,Z7560,Z3089,Z3089⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4526,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1506,(R Z6079 u70 70),Z1506,Z1506⟩,⟨(R u121 Z2529 121),(R Z7024 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,Z7838,Z3270,Z3270⟩⟩,⟨⟨Z665,(R (R Z5017 u36 36) u120 120),Z665,Z665⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6552,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,(R (R Z7146 u71 71) u104 104),Z2693,Z2693⟩,Z3460⟩,⟨⟨Z932,(R (R Z5444 u22 22) u36 36),Z932,Z932⟩,⟨(R u101 Z1996 101),(R (R (R Z6755 u10 10) u68 68) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2915 57),(R (R Z7278 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3752⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z5771 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2332,(R (R Z6895 u70 70) u71 71),Z2332,Z2332⟩,⟨(R u121 Z3142 121),(R (R Z7611 u85 85) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4164⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4568 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1539,(R Z6114 u71 71),Z1539,Z1539⟩,⟨Z2579,(R (R (R Z7043 u10 10) u71 71) u74 74),Z2579,Z2579⟩,Z3288⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z5091 u22 22),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R Z1789 u36 36),(R Z6625 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2738 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3539⟩,⟨⟨Z1005,(R (R Z5503 u22 22) u120 120),Z1005,Z1005⟩,⟨Z2112,(R Z6804 u68 68),Z2112,Z2112⟩,⟨(R u121 Z2945 121),Z7343,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3824⟩,⟨⟨(R Z1357 u74 74),(R Z5848 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2371,(R (R (R Z6914 u10 10) u70 70) u74 74),Z2371,Z2371⟩,⟨Z3182,Z7699,Z3182,Z3182⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4636 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1565 27),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2616,(R Z7084 u71 71),Z2616,Z2616⟩,(R Z3316 u120 120)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5177,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1880 37),(R (R Z6715 u68 68) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2803 u120 120),(R (R (R (R Z7219 u10 10) u74 74) u85 85) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3613⟩,⟨⟨(R Z1067 u22 22),(R Z5659 u120 120),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2211,(R Z6842 u68 68),Z2211,Z2211⟩,⟨(R u121 Z2978 121),(R Z7496 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3866⟩,⟨⟨(R u27 Z1395 27),(R (R (R Z5962 u10 10) u68 68) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2416,(R Z6958 u70 70),Z2416,Z2416⟩,⟨Z3203,Z7758,Z3203,Z3203⟩,(R Z4360 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4476 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1476,(R (R Z6050 u70 70) u85 85),Z1476,Z1476⟩,⟨(R u44 Z2452 44),(R (R Z7001 u70 70) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3257,Z7794,Z3257,Z3257⟩⟩,⟨⟨Z618,(R Z4710 u120 120),Z618,Z618⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6410 u85 85),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2656,(R Z7132 u71 71),Z2656,Z2656⟩,Z3382⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z5403,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1958,(R (R (R Z6740 u68 68) u71 71) u104 104),Z1958,Z1958⟩,⟨Z2861,(R (R Z7259 u10 10) u74 74),Z2861,Z2861⟩,Z3670⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5749 u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u37 Z2291 37),(R Z6875 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,(R Z7587 u85 85),Z3100,Z3100⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4538 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1513,(R Z6087 u70 70),Z1513,Z1513⟩,⟨Z2553,(R Z7028 u70 70),Z2553,Z2553⟩,⟨Z3274,Z7842,Z3274,Z3274⟩⟩,⟨⟨Z670,Z5026,Z670,Z670⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6563,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2697,(R Z7158 u71 71),Z2697,Z2697⟩,Z3491⟩,⟨⟨(R u27 Z941 27),(R Z5457 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6760 u10 10) u68 68) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3776⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5779 u36 36) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2348,(R (R Z6899 u70 70) u71 71),Z2348,Z2348⟩,⟨(R u121 Z3150 121),(R Z7621 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4184⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R Z4575 u36 36) u120 120),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,⟨Z1546,(R Z6146 u71 71),Z1546,Z1546⟩,⟨Z2583,(R (R (R Z7048 u10 10) u71 71) u74 74),Z2583,Z2583⟩,Z3294⟩,⟨⟨Z742,Z5120,Z742,Z742⟩,⟨Z1811,Z6659,Z1811,Z1811⟩,⟨Z2764,(R (R Z7187 u10 10) u74 74),Z2764,Z2764⟩,Z3566⟩,⟨⟨(R u88 Z1016 88),(R Z5532 u36 36),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2134,(R (R Z6809 u68 68) u85 85),Z2134,Z2134⟩,⟨(R u57 Z2950 57),Z7356,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3830⟩,⟨⟨(R u91 Z1379 91),(R Z5853 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R Z6922 u70 70),Z2378,Z2378⟩,⟨Z3188,Z7736,Z3188,Z3188⟩,Z4308⟩⟩,⟨⟨⟨(R u27 Z515 27),(R Z4660 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1580 91),(R (R Z6210 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,(R Z7089 u71 71),Z2626,Z2626⟩,Z3325⟩,⟨⟨(R u80 Z816 80),Z5184,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u101 Z1890 101),(R (R Z6721 u68 68) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2811,(R (R Z7238 u10 10) u74 74),Z2811,Z2811⟩,Z3617⟩,⟨⟨(R u88 Z1136 88),(R Z5698 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2220 u108 108),(R Z6847 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),Z7525,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3879⟩,⟨⟨(R u27 Z1399 27),(R Z5986 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,(R (R (R Z6963 u70 70) u85 85) u104 104),Z2429,Z2429⟩,⟨Z3207,Z7763,Z3207,Z3207⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4498 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1495 u85 85),(R Z6059 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u80 Z2477 80),(R Z7008 u70 70),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3262,(R Z7808 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z639,(R Z4720 u120 120),Z639,Z639⟩,⟨(R u88 Z1650 88),(R Z6444 u85 85),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2665,(R Z7136 u71 71),Z2665,Z2665⟩,Z3388⟩,⟨⟨Z922,Z5409,Z922,Z922⟩,⟨(R u37 Z1962 37),(R (R Z6745 u68 68) u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2867,(R (R Z7263 u10 10) u74 74),Z2867,Z2867⟩,Z3692⟩,⟨⟨(R u88 Z1238 88),(R Z5754 u36 36),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2311 101),(R Z6883 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R Z7592 u85 85),Z3105,Z3105⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4544,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1525 u22 22),(R Z6093 u70 70),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2563,(R Z7033 u70 70),Z2563,Z2563⟩,⟨Z3278,Z7846,Z3278,Z3278⟩⟩,⟨⟨Z681,(R Z5053 u120 120),Z681,Z681⟩,⟨Z1759,(R Z6570 u104 104),Z1759,Z1759⟩,⟨(R u37 Z2703 37),(R Z7162 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3509⟩,⟨⟨(R u91 Z977 91),(R (R Z5466 u22 22) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6768 u68 68),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7286 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3787⟩,⟨⟨Z1325,(R (R Z5785 u36 36) u120 120),Z1325,Z1325⟩,⟨(R Z2354 u38 38),(R (R (R (R Z6904 u10 10) u70 70) u74 74) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3166,(R Z7627 u85 85),Z3166,Z3166⟩,Z4230⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4584 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1550,(R Z6164 u71 71),Z1550,Z1550⟩,⟨Z2587,(R (R (R Z7052 u10 10) u71 71) u74 74),Z2587,Z2587⟩,Z3302⟩,⟨⟨(R u80 Z754 80),(R Z5144 u120 120),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1817,Z6673,Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7207 u10 10) u74 74) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3575⟩,⟨⟨(R u88 Z1028 88),Z5591,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z6815 u68 68) u85 85),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2954 57),(R Z7371 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3837⟩,⟨⟨(R u91 Z1383 91),(R Z5869 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R Z6928 u70 70),Z2382,Z2382⟩,⟨Z3195,(R Z7742 u104 104),Z3195,Z3195⟩,(R Z4327 u22 22)⟩⟩,⟨⟨⟨(R u27 Z531 27),Z4672,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1591 91),(R (R Z6226 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R (R Z7098 u71 71) u85 85),Z2639,Z2639⟩,Z3339⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5190,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1894 101),(R (R Z6726 u68 68) u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,(R (R Z7243 u10 10) u74 74),Z2829,Z2829⟩,Z3633⟩,⟨⟨Z1160,(R Z5710 u36 36),Z1160,Z1160⟩,⟨(R u44 Z2227 44),(R Z6855 u68 68),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7530,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3883⟩,⟨⟨(R u27 Z1403 27),(R Z6014 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,(R (R Z6968 u70 70) u85 85),Z2433,Z2433⟩,⟨Z3211,Z7768,Z3211,Z3211⟩,Z4428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24287 ok24287)
